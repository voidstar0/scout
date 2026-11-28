//! Lowering of decoded bytecode into a C# VM listing.
//!
//! Readable listings keep straight-line stack values in temporaries and run the multi-stage
//! optimization, idiom-recovery, and structuring pipeline (`pipeline.rs`). Raw listings preserve
//! every stack operation verbatim. Instructions whose semantics or context are unknown become
//! calls to `Unresolved(...)` recording the original operands.

mod aggregate_scratch;
mod callbacks;
mod calls;
mod collections;
mod const_fold;
mod control;
mod copy_prop;
mod element_loads;
mod event_views;
mod expr_prop;
mod expr_simplify;
mod extended;
mod float_literals;
mod frame_escape;
mod frame_sroa;
mod handle_pairs;
mod hash_constants;
mod jump_threading;
mod late_control;
mod late_structure;
mod math;
mod memory;
pub(crate) mod modref;
mod named;
mod object_views;
mod options;
mod param_views;
mod pipeline;
mod presentation;
mod records;
mod recovered;
mod registry_records;
mod return_records;
mod scratch_values;
mod script_calls;
mod slots;
pub(crate) mod source;
pub mod stack_depth;
mod stack_escape;
mod stack_lift;
mod stack_sroa;
mod typed_locals;
mod values;

pub(crate) use recovered::{conversion as recovered_conversion, intrinsic as recovered_intrinsic};

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::Write;
use std::sync::{Arc, LazyLock};

use crate::analysis::{self, Frame, ReturnKind, Signature};
use crate::error::{bail, Result};
use crate::instruction::Instruction;
use crate::op::{self, VM_STACK_SLOTS};
use crate::opcodes;
use crate::program::{Program, TypeInfo};
use crate::symbols::{Dependencies, Symbols};
use crate::text::hex_list;

/// What to include in a listing.
#[derive(Clone, Copy, Default)]
pub struct ListingOptions<'a> {
    /// Only emit functions starting at these PCs.
    pub functions: Option<&'a HashSet<u64>>,
    /// Source description for the preamble.
    pub source: Option<&'a str>,
    /// Include every local type record in the preamble.
    pub show_types: bool,
    /// Preserve the original instruction-by-instruction stack listing.
    pub raw: bool,
    /// Retain the VM stack for larger functions in the source viewing pipeline.
    pub source_stack_limit: Option<usize>,
    /// Keep canonical type identities for downstream source analysis.
    pub source_input: bool,
    /// Opt-in source-language assumption for the SROA passes (`docs/modref.md`): a callee uses
    /// the address of a temporary only within that temporary and does not keep it, and no
    /// escaped frame address reaches a compiler scratch cell. Never applied by default.
    pub assume_bounded_pointers: bool,
}

/// Program-wide context shared by every function in a listing.
struct Context<'a> {
    program: &'a Program,
    symbols: &'a Symbols,
    dependencies: &'a Dependencies,
    function_starts: Arc<HashSet<u32>>,
    local_signatures: Arc<HashMap<u32, Signature>>,
}

/// Generated helper classes, wrappers, and constant tables accumulated across one listing.
#[derive(Default)]
struct EmittedHelpers {
    packed_options_used: bool,
    float_literals_used: bool,
    vehicle_preset_used: bool,
    object_views: object_views::Definitions,
    collections: collections::Definitions,
    callbacks: callbacks::Definitions,
    records: records::Definitions,
    scratch_values: scratch_values::Definitions,
    stack_sroa: stack_sroa::Definitions,
    aggregate_scratch: aggregate_scratch::Definitions,
    return_records: return_records::Definitions,
    registry_records: registry_records::Definitions,
    handle_pairs: handle_pairs::Definitions,
    event_views: event_views::Definitions,
    presentation: presentation::Definitions,
    dispatcher_methods: BTreeSet<u64>,
    hash_constants: BTreeMap<(u64, bool), hash_constants::HashConstant>,
    hash_bits_count: usize,
    hash_bits_cache: HashMap<String, u64>,
    native_wrappers: BTreeMap<(u64, u64, u64), named::NativeWrapper>,
    native_modref_count: usize,
    native_modref_cache: HashMap<String, Arc<Vec<modref::Use>>>,
    boxed_type_sizes: HashMap<String, Option<i64>>,
    registered_vehicle_preset: bool,
    registered_pair_keys: HashSet<(u64, u64, u64)>,
}

/// Per-function emission state reset before lowering each function body.
struct FunctionState {
    lines: Vec<String>,
    body_pcs: HashSet<u32>,
    return_kind: ReturnKind,
    ins: Instruction,
    temporaries: usize,
    virtual_stack: Vec<String>,
    stack_escaped: bool,
    parameter_names: Vec<String>,
    parameters_addressed: bool,
    locals_addressed: bool,
}

impl Default for FunctionState {
    fn default() -> Self {
        Self {
            lines: Vec::new(),
            body_pcs: HashSet::new(),
            return_kind: ReturnKind::Void,
            ins: Instruction::default(),
            temporaries: 0,
            virtual_stack: Vec::new(),
            stack_escaped: false,
            parameter_names: Vec::new(),
            parameters_addressed: true,
            locals_addressed: true,
        }
    }
}

/// Emits one function at a time, tracking the instruction being lowered.
pub struct Emitter<'a> {
    context: Context<'a>,
    /// Unresolved instruction sites per opcode.
    unresolved: BTreeMap<u16, usize>,
    /// Virtual calls left unresolved only for want of a return count: (PC, call identity).
    unknown_virtuals: Vec<(u32, crate::virtual_signatures::Key)>,
    /// Slot counts of array value-element loads (`183`) proven for this program by `element_loads`.
    element_slots: HashMap<u32, u64>,
    /// Set while the raw listing that proves `element_slots` is produced.
    probing_elements: bool,
    verified_types: RefCell<HashMap<u64, Option<&'static str>>>,
    /// Stop `function` at the flat statement form used by Mod/Ref summarization (`flat_function`).
    flat_only: bool,
    /// Opt-in assumptions of this listing (`ListingOptions::assume_bounded_pointers`).
    assumptions: stack_sroa::Assumptions,
    /// Emitted function name -> entry PC, for Mod/Ref summaries of direct local calls.
    local_names: HashMap<String, u32>,
    readable: bool,
    function_roles: source::FunctionRoles,
    body_hints: HashMap<u32, crate::roles::SemanticHint>,
    function_names: HashMap<u32, String>,
    emitted_functions: HashSet<u32>,
    hash_hints: HashMap<u32, String>,
    func: FunctionState,
    helpers: EmittedHelpers,
}

impl<'a> Emitter<'a> {
    pub fn new(program: &'a Program, symbols: &'a Symbols, dependencies: &'a Dependencies) -> Self {
        Emitter {
            context: Context {
                program,
                symbols,
                dependencies,
                function_starts: Default::default(),
                local_signatures: Default::default(),
            },
            unresolved: BTreeMap::new(),
            unknown_virtuals: Vec::new(),
            element_slots: HashMap::new(),
            probing_elements: false,
            verified_types: Default::default(),
            flat_only: false,
            assumptions: stack_sroa::Assumptions::default(),
            local_names: HashMap::new(),
            readable: false,
            function_roles: BTreeMap::new(),
            body_hints: HashMap::new(),
            function_names: HashMap::new(),
            emitted_functions: HashSet::new(),
            hash_hints: HashMap::new(),
            func: FunctionState::default(),
            helpers: EmittedHelpers::default(),
        }
    }

    /// Total unresolved instruction sites emitted so far.
    pub fn unresolved_sites(&self) -> usize {
        self.unresolved.values().sum()
    }

    /// Virtual call sites of the last listing whose only missing fact is the return count.
    pub fn unknown_virtuals(&self) -> &[(u32, crate::virtual_signatures::Key)] {
        &self.unknown_virtuals
    }

    /// Number of distinct opcodes with unresolved sites.
    pub fn unresolved_opcodes(&self) -> usize {
        self.unresolved.len()
    }

    pub fn listing(
        &mut self,
        instructions: &[Instruction],
        out: &mut dyn Write,
        options: ListingOptions,
    ) -> Result<()> {
        if !self.probing_elements {
            let _p = crate::profile::span("lower.prove_element_slots");
            self.element_slots = self.prove_element_slots(instructions, options)?;
        }
        self.readable = !options.raw;
        // `SC_ASSUME=temporaries|scratch` selects one half, for measurement only.
        let half = std::env::var("SC_ASSUME").ok();
        self.assumptions = stack_sroa::Assumptions {
            temporaries: options.assume_bounded_pointers && half.as_deref() != Some("scratch"),
            scratch_cells: options.assume_bounded_pointers && half.as_deref() != Some("temporaries"),
            partial_frame: options.assume_bounded_pointers
                && half.is_none()
                && std::env::var_os("SC_NO_PARTIAL_FRAME").is_none(),
        };
        self.verified_types.get_mut().clear();
        self.helpers = EmittedHelpers::default();
        self.unresolved.clear();
        self.unknown_virtuals.clear();

        let starts = analysis::entry_points(self.context.program, instructions);
        self.context.local_signatures = Arc::new(analysis::signatures(instructions, &starts));
        self.context.function_starts = Arc::new(starts);
        self.prepare_source_names(instructions, options.functions);
        self.prepare_hash_hints(instructions);
        let bodies = analysis::bodies(instructions, &self.context.function_starts);
        if let Some(functions) = options.functions {
            let present: HashSet<u64> = bodies.iter().map(|body| u64::from(body[0].pc)).collect();
            require_entries(functions, &present)?;
        }

        self.write_preamble(out, options)?;
        // Everything after the preamble is buffered so the final presentation pass can rename
        // identifiers across functions and generated helpers as one text.
        let target = out;
        let mut buffer: Vec<u8> = Vec::new();
        let out: &mut dyn Write = &mut buffer;
        let mut functions: Vec<Vec<String>> = Vec::new();
        for body in bodies {
            if options.functions.is_none_or(|f| f.contains(&u64::from(body[0].pc))) {
                let retain_stack = self.readable && options.source_stack_limit.is_some_and(|limit| body.len() > limit);
                self.function(body, retain_stack);
                functions.push(std::mem::take(&mut self.func.lines));
            }
        }
        if self.readable {
            let _p = crate::profile::span("lower.finish_script");
            self.finish_script(&mut functions);
        }
        for lines in &functions {
            let mut text = lines.join("\n");
            text.push('\n');
            out.write_all(text.as_bytes())?;
        }
        self.write_emitted_helpers(out)?;
        writeln!(out, "}}")?;

        if self.readable && std::env::var_os("SC_NO_PRESENTATION").is_none() {
            let _p = crate::profile::span("lower.wrap_and_type_spellings");
            let text = String::from_utf8(buffer).expect("the listing is assembled from Rust strings");
            let text = presentation::wrap_comments(&presentation::shorten_type_hashes(&text), pipeline::COMMENT_WRAP_WIDTH);
            self.write_type_spellings(target, &text, options.source_input)?;
        } else {
            let text = std::str::from_utf8(&buffer).expect("the listing is assembled from Rust strings");
            self.write_type_spellings(target, text, options.source_input || options.raw)?;
        }
        Ok(())
    }

    fn write_emitted_helpers(&self, out: &mut dyn Write) -> Result<()> {
        let h = &self.helpers;
        if h.packed_options_used {
            out.write_all(options::PACKED_OPTIONS_HELPER.as_bytes())?;
        }
        if h.float_literals_used {
            out.write_all(float_literals::HELPER.as_bytes())?;
        }
        h.object_views.write(out)?;
        h.collections.write(out)?;
        h.callbacks.write(out)?;
        h.records.write(out)?;
        h.scratch_values.write(out)?;
        h.stack_sroa.write(out)?;
        h.aggregate_scratch.write(out)?;
        h.return_records.write(out)?;
        h.registry_records.write(out)?;
        h.handle_pairs.write(out)?;
        h.event_views.write(out)?;
        self.write_dispatcher_wrappers(out)?;
        self.write_script_wrappers(out)?;
        h.presentation.write(out)?;
        self.write_hash_constants(out)?;
        self.write_native_wrappers(out)?;
        if !self.unresolved.is_empty() {
            out.write_all(UNRESOLVED_HELPER.as_bytes())?;
        }
        Ok(())
    }

    fn write_type_spellings(&self, out: &mut dyn Write, text: &str, source_input: bool) -> Result<()> {
        // Only generated type operands and their comments. Keep user strings and identifiers intact.
        static TYPES: LazyLock<regex::Regex> = LazyLock::new(|| {
            regex::Regex::new(
                r#"(?m)(VmType\("|Vm\.Virtual\("|Vm\.Intrinsic\("[a-z0-9_]+<|Unresolved\(0x[0-9A-F]+U, 0x[0-9A-F]+U, "[0-9a-f]*", "sub_[0-9A-F]+ virtual |^\s*// (?:Virtual methods resolved through|Dispatcher interface) ")type_([0-9A-F]{16})([".>])"#,
            )
            .expect("type operands")
        });
        let names = self.verified_types.borrow();
        if source_input {
            out.write_all(text.as_bytes())?;
        } else {
            let rendered = TYPES.replace_all(text, |m: &regex::Captures<'_>| {
                let hash = u64::from_str_radix(&m[2], 16).expect("hex type identity");
                names.get(&hash).copied().flatten().map_or_else(
                    || m[0].to_owned(),
                    |name| {
                        let literal = crate::text::ascii_string_literal(name);
                        format!("{}{}{}", &m[1], &literal[1..literal.len() - 1], &m[3])
                    },
                )
            });
            out.write_all(presentation::annotate_field_hashes(&rendered).as_bytes())?;
        }
        Ok(())
    }

    fn write_preamble(&self, out: &mut dyn Write, options: ListingOptions) -> Result<()> {
        let program = self.context.program;
        writeln!(
            out,
            "// VM version 0x6F, {:#x} code bytes, {} local types",
            program.code().len(),
            program.type_count
        )?;
        if let Some(source) = options.source.filter(|s| !s.is_empty()) {
            writeln!(out, "// {source}")?;
        }
        if options.assume_bounded_pointers && !options.raw {
            writeln!(
                out,
                "// ASSUMPTION (--assume-bounded-pointers), not proven from the bytecode: a callee given the address of an\n// evaluation-stack temporary or local uses only that object's cells and does not keep the address, and no\n// escaped frame address is used to reach unrelated local cells. See docs/modref.md."
            )?;
        }
        writeln!(
            out,
            "// Type table +0x{:X}, constant pool +0x{:X} ({:#x} bytes)",
            program.type_offset,
            program.data_offset(),
            program.constants().len()
        )?;
        if options.show_types {
            for index in 0..u64::from(program.type_count) {
                if let Some(t) = program.type_info(index) {
                    let name = program
                        .type_identity(index)
                        .and_then(|(hash64, hash32)| crate::type_names::lookup(hash64, hash32))
                        .unwrap_or(&t.name);
                    writeln!(out, "// type {index}: {name}, {} bytes, flags 0x{:08X}", t.size, t.flags)?;
                }
            }
        }
        for (n, import) in program.imports.iter().enumerate().skip(1) {
            writeln!(
                out,
                "// import {n}: program_0x{:08X}, types [{}, {})",
                import.program_id, import.type_start, import.type_end
            )?;
        }
        for export in &program.exports {
            writeln!(out, "// entry 0x{:08X}: func_{:06X}, flags 0x{:08X}", export.name, export.pc, export.flags)?;
        }
        let name = if self.readable {
            self.context
                .symbols
                .hash_names
                .for_program(program.identifier, program.identifier)
                .filter(|name| !name.starts_with('?') && crate::names::joaat(name.as_bytes()) == program.identifier)
                .map(|name| format!("Program_{}", source::identifier(name).trim_start_matches('@')))
        } else {
            None
        };
        write!(out, "{}", class_header(program.identifier, name.as_deref()))?;
        Ok(())
    }

    fn function(&mut self, body: &[Instruction], retain_stack: bool) {
        let readable = self.readable;
        self.readable &= !retain_stack;

        let entry = body[0];
        let frame = Frame::of(&entry);
        let local_count = body.iter().filter_map(analysis::local_extent).fold(frame.reserved_locals, u64::max);
        let labels: HashSet<i64> = body.iter().flat_map(|i| self.branch_targets(i)).collect();
        let packed_options =
            if self.readable { options::recover(body, &labels, self.context.symbols) } else { Vec::new() };

        self.func.lines.clear();
        self.func.virtual_stack.clear();
        self.func.stack_escaped = self.readable && values::requires_physical_stack(body, &labels);
        self.func.body_pcs = body.iter().map(|i| i.pc).collect();
        self.func.return_kind = ReturnKind::of(body);
        self.func.parameter_names = self.source_parameters(&entry, frame);
        self.func.parameters_addressed = !self.readable || body.iter().any(|ins| ins.opcode == op::LOAD_PARAM_ADDR);
        self.func.locals_addressed = !self.readable
            || body.iter().enumerate().any(|(index, ins)| {
                matches!(ins.opcode, op::LOAD_LOCAL_ADDR | op::LOAD_LOCAL_ADDR_WIDE)
                    && !packed_options.iter().any(|fold| (fold.start..fold.end).contains(&index))
            });

        self.write_signature(&entry, frame, retain_stack);
        if retain_stack {
            self.write("// VM stack layout retained to bound memory for this function.");
        }
        self.write_frame(frame, local_count);
        if body.len() > 1 || !op::is_enter(entry.opcode) {
            self.write(format!("VmValue[] stack = new VmValue[{VM_STACK_SLOTS}];"));
            self.write("int sp = 0;");
        }
        self.emit_raw_body(body, &labels, &packed_options);

        if self.readable {
            self.optimize_function(entry.pc);
        }
        self.readable = readable;
    }

    /// Lower each bytecode instruction of `body` into flat statements (with immediate peephole
    /// folds for packed options and 1-slot value constructors when readable).
    fn emit_raw_body(&mut self, body: &[Instruction], labels: &HashSet<i64>, packed_options: &[options::PackedOptionsFold]) {
        let mut index = 0;
        while index < body.len() {
            let ins = &body[index];
            if labels.contains(&i64::from(ins.pc)) {
                self.flush_stack();
                self.func.lines.push(format!("    L_{:06X}:", ins.pc));
            }
            self.func.ins = *ins;
            self.func.temporaries = 0;
            if let Some(fold) = packed_options.iter().find(|fold| fold.start == index) {
                self.helpers.packed_options_used = true;
                self.push(fold.expression());
                index = fold.end;
                continue;
            }
            if let Some(next) = body.get(index + 1) {
                if !labels.contains(&i64::from(next.pc)) && self.fold_value_constructor(ins, next) {
                    index += 2;
                    continue;
                }
            }
            self.lower();
            index += 1;
        }
        self.flush_stack();
        self.write("throw new InvalidOperationException(\"Unexpected bytecode fallthrough.\");");
        self.func.lines.push("    }".into());
        self.func.lines.push(String::new());
    }

    /// The flat statement form of one function of this program, as the SROA passes see it, and
    /// its parameter names. Used to summarize callees (`modref`); nothing is written.
    pub(super) fn flat_function(
        &mut self,
        body: &[Instruction],
        starts: &Arc<HashSet<u32>>,
        signatures: &Arc<HashMap<u32, Signature>>,
    ) -> (Vec<String>, Vec<String>) {
        self.readable = true;
        self.flat_only = true;
        self.context.function_starts = Arc::clone(starts);
        self.context.local_signatures = Arc::clone(signatures);
        self.function(body, false);
        (std::mem::take(&mut self.func.lines), self.func.parameter_names.clone())
    }

    fn write_signature(&mut self, entry: &Instruction, _frame: Frame, retain_stack: bool) {
        let is_function = self.context.function_starts.contains(&entry.pc);
        self.write_role_comments(entry.pc);
        if is_function {
            self.func.lines.push(format!("    [VmFunction(0x{:06X})]", entry.pc));
        }
        let prefix = if is_function { "func" } else { "sub" };
        let parameters = join(self.func.parameter_names.iter().map(|name| format!("VmValue {name}")));
        let return_type = self.func.return_kind.csharp();
        let name = if self.readable || retain_stack { self.function_names.get(&entry.pc).cloned() } else { None }
            .unwrap_or_else(|| format!("{prefix}_{:06X}", entry.pc));
        self.func.lines.push(format!("    public static {return_type} {name}({parameters})"));
        self.func.lines.push("    {".into());
    }

    fn write_frame(&mut self, frame: Frame, local_count: u64) {
        if !self.readable {
            self.write(format!(
                "// Entry reserves {} local slots, alignment exponent {}.",
                frame.reserved_locals, frame.alignment
            ));
        }
        let arguments = self.func.parameter_names.join(", ");
        if self.func.parameters_addressed {
            self.write(format!("VmValue[] parameters = new VmValue[] {{ {arguments} }};"));
        }
        if self.func.locals_addressed {
            self.write(format!("VmValue[] locals = new VmValue[{local_count}];"));
        }
        if self.func.parameters_addressed {
            for index in 0..frame.parameters {
                self.write(format!("ref VmValue p{index} = ref parameters[{index}];"));
            }
        }
        for index in 0..local_count {
            if self.func.locals_addressed {
                self.write(format!("ref VmValue local_{index} = ref locals[{index}];"));
            } else {
                self.write(format!("VmValue local_{index} = default;"));
            }
        }
    }

    /// Lower the current instruction, trying each instruction family in turn.
    fn lower(&mut self) {
        let ins = self.func.ins;
        if self.readable && op::escapes_stack(ins.opcode) {
            self.flush_stack();
            self.func.stack_escaped = true;
        }
        let operand = ins.u(0, 1);
        let handled = self.lower_control(&ins)
            || self.lower_slots(&ins, operand)
            || self.lower_memory(&ins, operand)
            || self.lower_math(&ins, operand)
            || self.lower_call(&ins, operand)
            || self.lower_extended(&ins)
            || self.lower_recovered(&ins)
            || self.lower_element_load(&ins);
        if !handled {
            self.unresolved(None);
        }
    }

    // ---- line and stack helpers ----

    fn write(&mut self, line: impl AsRef<str>) {
        let line = self.source_frame_line(line.as_ref());
        if self.readable && expr_simplify::uses_stack(&line) {
            self.flush_stack();
        }
        self.func.lines.push(format!("        {line}"));
    }

    /// A fresh temporary name unique within the current instruction.
    fn temporary(&mut self, prefix: &str) -> String {
        let name = format!("{prefix}_{:06X}_{}", self.func.ins.pc, self.func.temporaries);
        self.func.temporaries += 1;
        name
    }

    fn push(&mut self, expression: impl AsRef<str>) {
        let name = self.temporary("v");
        self.write(format!("VmValue {name} = {};", expression.as_ref()));
        if self.readable && !self.func.stack_escaped {
            self.func.virtual_stack.push(name);
        } else {
            self.write(format!("stack[sp++] = {name};"));
        }
    }

    /// Pop `count` values, returning their names bottom-first.
    fn pop(&mut self, count: u64) -> Vec<String> {
        if count == 0 {
            return Vec::new();
        }
        if self.readable && !self.func.stack_escaped {
            let available = (count as usize).min(self.func.virtual_stack.len());
            let split = self.func.virtual_stack.len() - available;
            let tail = self.func.virtual_stack.split_off(split);
            if available as u64 == count {
                return tail;
            }
            let mut values = self.pop_physical(count - available as u64);
            values.extend(tail);
            return values;
        }
        self.pop_physical(count)
    }

    fn flush_stack(&mut self) {
        for value in self.func.virtual_stack.drain(..) {
            self.func.lines.push(format!("        stack[sp++] = {value};"));
        }
    }

    fn pop_physical(&mut self, count: u64) -> Vec<String> {
        self.write(format!("sp -= {count};"));
        (0..count)
            .map(|offset| {
                let name = self.temporary("stack");
                let slot = if offset == 0 { "sp".to_string() } else { format!("sp + {offset}") };
                self.write(format!("VmValue {name} = stack[{slot}];"));
                name
            })
            .collect()
    }

    fn pop_one(&mut self) -> String {
        self.pop(1).remove(0)
    }

    /// Emit a placeholder for the current instruction.
    fn unresolved(&mut self, detail: Option<&str>) {
        self.flush_stack();
        let ins = self.func.ins;
        *self.unresolved.entry(ins.opcode).or_default() += 1;
        let handler = opcodes::info(ins.opcode).map_or(0, |info| info.handler);
        let mut description = format!("sub_{handler:07X}");
        if let Some(detail) = detail.filter(|d| !d.is_empty()) {
            description.push(' ');
            description.push_str(detail);
        }
        self.write(format!(
            "Unresolved(0x{:06X}U, 0x{:03X}U, \"{}\", \"{description}\");",
            ins.pc,
            ins.opcode,
            ins.hex("")
        ));
    }

    /// Emit a call `expression, args...)` that pops `arguments` values and pushes `returns` slots.
    ///
    /// `expression` is the call text up to (not including) its argument list's closing parenthesis.
    fn call(&mut self, expression: &str, arguments: u64, returns: u64, comment: &str) {
        let args = self.pop(arguments).join(", ");
        let call = if args.is_empty() { format!("{expression})") } else { format!("{expression}, {args})") };
        match returns {
            0 => self.write(format!("{call};{comment}")),
            1 => {
                let note = if comment.is_empty() {
                    String::new()
                } else {
                    format!(" /*{} */", comment.strip_prefix(" //").unwrap_or(comment))
                };
                self.push(format!("{call}[0]{note}"));
            }
            _ => {
                let name = self.temporary("v");
                self.write(format!("VmValues {name} = {call};{comment}"));
                for slot in 0..returns {
                    self.push(format!("{name}[{slot}]"));
                }
            }
        }
    }

    /// Emit a call to a named runtime intrinsic returning zero or one slot.
    fn intrinsic(&mut self, name: &str, returns: bool, args: &[String]) {
        let mut call = format!("Vm.Intrinsic(\"{name}\", {}", u8::from(returns));
        for arg in args {
            call.push_str(", ");
            call.push_str(arg);
        }
        if returns {
            self.push(format!("{call})[0]"));
        } else {
            self.write(format!("{call});"));
        }
    }

    // ---- program context ----

    fn type_info(&self, index: u64) -> Option<TypeInfo> {
        let context = &self.context;
        let info = context.symbols.type_info(context.program, index, context.dependencies)?;
        if let Some(hash) = info.name.strip_prefix("type_").and_then(|name| u64::from_str_radix(name, 16).ok()) {
            let identity = context.program.type_identity(index).or_else(|| {
                let (provider, local) = context.program.imported_type(index, context.dependencies)?;
                provider.type_identity(local)
            });
            if let Some((hash64, hash32)) = identity.filter(|&(hash64, _)| hash64 == hash) {
                let name = crate::type_names::script_lookup(hash64, hash32);
                self.verified_types
                    .borrow_mut()
                    .entry(hash)
                    .and_modify(|known| {
                        if *known != name {
                            *known = None;
                        }
                    })
                    .or_insert(name);
            }
        }
        Some(info)
    }

    fn record_boxed_type_size(&mut self, name: &str, size: u64) {
        let size = (size > 0 && size <= 65536).then(|| size as i64);
        self.helpers
            .boxed_type_sizes
            .entry(name.to_owned())
            .and_modify(|known| {
                if *known != size {
                    *known = None;
                }
            })
            .or_insert(size);
    }

    fn type_expression(&self, index: u64) -> Option<String> {
        self.type_info(index).map(|t| format!("new VmType(\"{}\", {}, {index}U, 0x{:08X}U)", t.name, t.size, t.flags))
    }
}

fn require_entries(requested: &HashSet<u64>, present: &HashSet<u64>) -> Result<()> {
    let mut missing: Vec<u64> = requested.difference(present).copied().collect();
    if missing.is_empty() {
        return Ok(());
    }
    missing.sort_unstable();
    bail!("Requested PCs are not function entries: {}", hex_list(&missing));
}

fn join(items: impl Iterator<Item = String>) -> String {
    items.collect::<Vec<_>>().join(", ")
}

fn class_header(identifier: u32, name: Option<&str>) -> String {
    let name = name.map(str::to_owned).unwrap_or_else(|| format!("Program_{identifier:08X}"));
    format!(
        "using System;\n\
         using Rage.ScriptDecompiler.GTA6.Runtime;\n\
         using static Rage.ScriptDecompiler.GTA6.Runtime.Vm;\n\
         #nullable enable\n\
         #pragma warning disable CS0162, CS0164, CS0219\n\
         namespace Americas.Decompiled;\n\
         [VmProgram(0x{identifier:08X}U)]\n\
         public static class {name}\n\
         {{\n"
    )
}

const UNRESOLVED_HELPER: &str = "    // Placeholder for instructions requiring additional VM context or semantics.
    private static void Unresolved(uint pc, uint opcode, string operands, string detail) =>
        throw new NotSupportedException($\"PC {pc:X6}, opcode {opcode:X3} ({operands}): {detail}\");
";
