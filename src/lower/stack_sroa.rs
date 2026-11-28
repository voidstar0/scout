//! Static cell lowering for a private evaluation stack.
//!
//! `stack_lift` keeps `VmValue[] stack` whenever any statement still names the array itself:
//! `INSERT` (`Array.Copy` + `Array.Clear` + `Vm.Address(stack, n)`), stack-relative field loads
//! (0x49..=0x4e) and in-place sub-struct moves (0x4f, 0x1f7). In most such functions no pointer
//! into the array ever becomes observable: every address is consumed by a typed store, a typed
//! load or a block copy whose byte access range is a compile-time constant. Each cell is then an
//! ordinary variable, and this pass says so.
//!
//! The proof is a forward dataflow over the flat statement CFG. Every variable and stack cell is
//! `Plain` (not a stack address; with a mask of bytes known to be zero), `Ptr(byte position)`
//! (exactly this stack address on every path) or `Conflict`. A statement is rewritten only from
//! the state that holds on all paths into it:
//!
//! * creating or copying a stack address emits nothing (the address is symbolic from here on);
//! * a store, load or block copy through a `Ptr` becomes the same operation on the named cell;
//! * `Array.Copy`/`Array.Clear` become ordered cell assignments;
//! * every other read of a `Ptr` or `Conflict` value (a call argument, a return, arithmetic, a
//!   store to memory, a spill to an addressable local, a reference store) is an escape and
//!   keeps the complete input function. There is no partial result.
//!
//! Values that are `Plain` are computed by identical statements in both forms, so they are equal
//! by induction; a deleted address assignment leaves a variable whose every later read is either
//! a rewritten consumer (which does not read it) or a refusal. See `docs/stack-mode.md`.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

use super::stack_lift::tokens;
use super::stack_escape::NativeOutputEffect;

thread_local! {
    /// Diagnostic only: "PROGRAM\tPC" of the function being surveyed (`SC_CELL_SITES`).
    static SURVEY_CONTEXT: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

pub(super) fn set_survey_context(program: u32, pc: u32) {
    SURVEY_CONTEXT.with(|context| *context.borrow_mut() = format!("{program:08X}\t{pc:06X}"));
}

pub(super) const DECLARATION: &str = "VmValue[] stack = new VmValue[16384];";
/// Resource bounds; exceeding one only costs coverage.
const MAX_STATE_CELLS: usize = 40_000_000;
const MAX_ROUNDS: usize = 200;

/// Helper members required by the rewritten listings of one program.
#[derive(Default)]
pub(crate) struct Definitions {
    loads: BTreeSet<&'static str>,
    stores: BTreeSet<&'static str>,
    clears: bool,
}

impl Definitions {
    pub(crate) fn merge(&mut self, other: Definitions) {
        self.loads.extend(other.loads);
        self.stores.extend(other.stores);
        self.clears |= other.clears;
    }

    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        if self.loads.is_empty() && self.stores.is_empty() && !self.clears {
            return Ok(());
        }
        writeln!(
            out,
            "    // Fields of a by-value stack cell: the original typed load or store applied to a one-cell copy of that value."
        )?;
        writeln!(out, "    private static class ValueBytes\n    {{")?;
        for kind in &self.loads {
            writeln!(
                out,
                "        public static VmValue {}(VmValue cell, ulong byteOffset) =>\n            load_{kind}(Vm.Address(new VmValues(cell), 0), byteOffset);",
                kind.to_ascii_uppercase()
            )?;
        }
        for kind in &self.stores {
            writeln!(
                out,
                "        public static VmValue With{}(VmValue cell, ulong byteOffset, VmValue value)\n        {{\n            var copy = new VmValues(cell);\n            store_{kind}(Vm.Address(copy, 0), byteOffset, value);\n            return copy[0];\n        }}",
                kind.to_ascii_uppercase()
            )?;
        }
        if self.clears {
            writeln!(
                out,
                "        public static VmValue Cleared(VmValue cell, ulong byteOffset, int count)\n        {{\n            var copy = new VmValues(cell);\n            Vm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(copy, 0), byteOffset), count);\n            return copy[0];\n        }}"
            )?;
        }
        writeln!(out, "    }}")
    }
}

/// What a callee does through one pointer argument (docs/modref.md).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Use {
    /// Every access through the pointer is a typed load, typed store or literal-size block
    /// operation inside `[lo, hi)` bytes relative to it (`lo == hi`: none). The pointer value is
    /// not observed in any other way, not kept beyond the call and not returned.
    Bounded { lo: i64, hi: i64, reads: bool, writes: bool },
    /// Anything else, including "not analysed".
    Unbounded,
}

/// Summaries of script callees, by callee identity. `None`: no summary (unknown consumer).
pub(super) trait Callees {
    /// `Vm.Script(program, pc, …)`.
    fn script(&self, program: u32, pc: u32, arguments: usize) -> Option<std::sync::Arc<Vec<Use>>>;
    /// A direct call of a function of the listing's own program, by its emitted name.
    fn local(&self, name: &str, arguments: usize) -> Option<std::sync::Arc<Vec<Use>>>;
    /// `Natives.Name(…)`: a native whose machine code was analysed (`native_modref`).
    fn native(&self, name: &str, arguments: usize) -> Option<std::sync::Arc<Vec<Use>>>;
    /// `Vm.Builtin(ty, method, …)`: a builtin whose machine code was verified (`builtins::install_modref`).
    fn builtin(&self, _ty: u64, _method: u64, _arguments: usize) -> Option<std::sync::Arc<Vec<Use>>> {
        None
    }
    /// Unambiguous payload byte size of a type named in `box_from_address<T>`.
    fn type_size(&self, _name: &str) -> Option<i64> {
        None
    }
    /// Opt-in assumptions about the source language (`--assume-bounded-pointers`); never a proof.
    fn assumptions(&self) -> Assumptions {
        Assumptions::default()
    }
}

/// What the listing's reader has agreed to assume (docs/modref.md). All default to off.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Assumptions {
    /// A callee given the address of an `INSERT` temporary of n cells reads and writes only
    /// those n cells and does not keep the address.
    pub temporaries: bool,
    /// A frame cell that holds an evaluation-stack address is a compiler temporary that no
    /// escaped frame address is used to reach.
    pub scratch_cells: bool,
    /// Scalarization of non-escaping frame cells (`locals`/`parameters`) while keeping only
    /// cells whose address reaches an un-summarized consumer in the backing array.
    pub partial_frame: bool,
}

/// Why a function was left alone, or what was rewritten. Used for the cause table and tests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    /// No fixed-slot evaluation stack array: nothing to do.
    Skipped,
    Refused(&'static str),
    /// The backing array was removed and every cell became a plain local.
    Recovered {
        /// Address creations and address copies that became symbolic.
        addresses: usize,
        /// Typed stores through a stack address.
        stores: usize,
        /// Typed loads through a stack address.
        loads: usize,
        /// `Array.Copy`, `Array.Clear` and block copies/moves/clears.
        blocks: usize,
    },
}

fn width(kind: &str) -> Option<(&'static str, i64)> {
    Some(match kind {
        "i8" => ("i8", 1),
        "u8" => ("u8", 1),
        "i16" => ("i16", 2),
        "u16" => ("u16", 2),
        "i32" => ("i32", 4),
        "u32" => ("u32", 4),
        "f32" => ("f32", 4),
        "i64" => ("i64", 8),
        "u64" => ("u64", 8),
        "f64" => ("f64", 8),
        _ => return None,
    })
}

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Additive integer expressions as printed by the emitter: `5 - 1 + 2`, `0x14`, `(3)`.
fn integer(text: &str) -> Option<i64> {
    fn sum(bytes: &[u8], pos: &mut usize) -> Option<i64> {
        let mut total = 0i64;
        let mut sign = 1i64;
        let mut expect = true;
        while *pos < bytes.len() {
            match bytes[*pos] {
                b' ' => *pos += 1,
                b'+' | b'-' if !expect || bytes[*pos] == b'-' => {
                    if bytes[*pos] == b'-' {
                        sign = -sign;
                    }
                    expect = true;
                    *pos += 1;
                }
                b'(' if expect => {
                    *pos += 1;
                    let value = sum(bytes, pos)?;
                    if bytes.get(*pos) != Some(&b')') {
                        return None;
                    }
                    *pos += 1;
                    total = total.checked_add(sign.checked_mul(value)?)?;
                    sign = 1;
                    expect = false;
                }
                b')' => break,
                b'0'..=b'9' if expect => {
                    let start = *pos;
                    while *pos < bytes.len() && bytes[*pos].is_ascii_alphanumeric() {
                        *pos += 1;
                    }
                    let text = std::str::from_utf8(&bytes[start..*pos]).ok()?;
                    let value = match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
                        Some(hex) => i64::from_str_radix(hex, 16).ok()?,
                        None => text.parse().ok()?,
                    };
                    total = total.checked_add(sign.checked_mul(value)?)?;
                    sign = 1;
                    expect = false;
                }
                _ => return None,
            }
        }
        (!expect).then_some(total)
    }
    let mut pos = 0;
    let value = sum(text.as_bytes(), &mut pos)?;
    (pos == text.len()).then_some(value)
}

/// The 64 VM bits of an integer literal as the emitter prints it (`7`, `-1`, `0x2AU`, `0x..UL`).
fn literal(text: &str) -> Option<u64> {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (digits, unsigned, long) = match digits {
        d if d.ends_with("UL") => (&d[..d.len() - 2], true, true),
        d if d.ends_with('U') => (&d[..d.len() - 1], true, false),
        d if d.ends_with('L') => (&d[..d.len() - 1], false, true),
        d => (d, false, false),
    };
    let hex = digits.strip_prefix("0x");
    let magnitude = match hex {
        Some(hex) if !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()) => {
            u64::from_str_radix(hex, 16).ok()?
        }
        None if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) => digits.parse().ok()?,
        _ => return None,
    };
    // C# literal typing: the implicit conversion to VmValue sign-extends `int` and `long` values
    // and zero-extends `uint` and `ulong` values. Only unambiguous spellings are folded.
    match (negative, unsigned, long, hex.is_some()) {
        (false, true, false, _) => u32::try_from(magnitude).ok().map(u64::from),
        (false, true, true, _) => Some(magnitude),
        (false, false, false, false) => i32::try_from(magnitude).ok().map(|v| v as u64),
        (true, false, false, false) => (magnitude <= 1 << 31).then(|| (magnitude as i64).wrapping_neg() as u64),
        _ => None,
    }
}

/// Split a parenthesized argument list at top-level commas. `open` is the index of `(`.
/// Returns the index just past the matching `)` and the trimmed argument ranges.
fn arguments(text: &str, open: usize) -> Option<(usize, Vec<Range<usize>>)> {
    let bytes = text.as_bytes();
    if bytes.get(open) != Some(&b'(') {
        return None;
    }
    let mut depth = 0usize;
    let mut start = open + 1;
    let mut result = Vec::new();
    let mut i = open;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' => return None,
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
                if i >= bytes.len() {
                    return None;
                }
            }
            b'(' | b'[' => depth += 1,
            b')' | b']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    if !(result.is_empty() && text[start..i].trim().is_empty()) {
                        result.push(trim(text, start..i));
                    }
                    return Some((i + 1, result));
                }
            }
            b',' if depth == 1 => {
                result.push(trim(text, start..i));
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn trim(text: &str, range: Range<usize>) -> Range<usize> {
    let slice = &text[range.clone()];
    let start = range.start + (slice.len() - slice.trim_start().len());
    start..start + slice.trim().len()
}

/// `name(args...);` as a complete statement.
fn statement_call<'a>(text: &'a str, name: &str) -> Option<Vec<&'a str>> {
    let rest = text.strip_prefix(name)?;
    let open = text.len() - rest.len();
    let (end, args) = arguments(text, open)?;
    (&text[end..] == ";").then(|| args.into_iter().map(|r| &text[r]).collect())
}

/// `Vm.Address(stack, N)` exactly.
fn stack_address(text: &str) -> Option<i64> {
    integer(text.strip_prefix("Vm.Address(stack, ")?.strip_suffix(')')?)
}

fn member(text: &str, range: &Range<usize>) -> bool {
    text[..range.start].trim_end().trim_end_matches('@').trim_end().ends_with('.')
}

/// `Vm.Address(new VmValues(a, b, ...), 0)`: a block source that is a list of values.
fn value_list(text: &str) -> Option<Vec<&str>> {
    let (end, args) = arguments(text.strip_prefix("Vm.Address").map(|_| text)?, "Vm.Address".len())?;
    if end != text.len() || args.len() != 2 || &text[args[1].clone()] != "0" {
        return None;
    }
    let inner = &text[args[0].clone()];
    inner.strip_prefix("new VmValues(")?;
    let (end, items) = arguments(inner, "new VmValues".len())?;
    (end == inner.len()).then(|| items.into_iter().map(|r| &inner[r]).collect())
}

/// `[TYPE ]NAME = VALUE;` as a complete statement: (declared type, target, value).
fn assignment(text: &str) -> Option<(Option<&str>, &str, &str)> {
    let (left, value) = text.strip_suffix(';')?.split_once(" = ")?;
    if identifier(left) {
        return Some((None, left, value));
    }
    let (kind, name) = left.split_once(' ')?;
    let plain = kind.strip_suffix("[]").unwrap_or(kind);
    let keyword =
        matches!(plain, "return" | "goto" | "throw" | "new" | "await" | "yield" | "else" | "case" | "ref" | "out");
    (identifier(plain) && !keyword && identifier(name)).then_some((Some(kind), name, value))
}

enum Callee<'t> {
    Script(u32, u32),
    Local(&'t str),
    Native(&'t str),
    Builtin(u64, u64),
    /// A virtual or unmodeled builtin call: never summarized.
    Opaque,
}

/// A script call that is a whole statement, with or without a result.
struct CallSite<'t> {
    /// `TYPE target = `, `target = ` or nothing.
    prefix: &'t str,
    target: Option<&'t str>,
    /// `Vm.Script` or the local function's name.
    name: &'t str,
    /// Leading arguments that are not parameters (`Vm.Script`: program, PC, return count).
    fixed: Vec<&'t str>,
    args: Vec<&'t str>,
    /// Everything after the closing parenthesis: result selection, comments and the `;`.
    suffix: &'t str,
    callee: Callee<'t>,
}

impl<'t> CallSite<'t> {
    fn parse(text: &'t str) -> Option<Self> {
        let (prefix, target, call) = match text.split_once(" = ") {
            Some((left, _)) if identifier(left) => (&text[..left.len() + 3], Some(left), &text[left.len() + 3..]),
            Some((left, _)) => {
                let (kind, name) = left.split_once(' ')?;
                if !matches!(kind, "VmValue" | "VmValues") || !identifier(name) {
                    return None;
                }
                (&text[..left.len() + 3], Some(name), &text[left.len() + 3..])
            }
            None => ("", None, text),
        };
        let open = call.find('(')?;
        let name = &call[..open];
        let (end, ranges) = arguments(call, open)?;
        let suffix = &call[end..];
        // `[N]`, a block comment, then the terminator and at most a line comment.
        let mut rest = suffix;
        if let Some(index) = rest.strip_prefix('[') {
            let (digits, after) = index.split_once(']')?;
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            rest = after;
        }
        rest = rest.trim_start();
        if let Some(comment) = rest.strip_prefix("/*") {
            rest = comment.split_once("*/")?.1.trim_start();
        }
        let tail = rest.strip_prefix(';')?.trim_start();
        if !(tail.is_empty() || tail.starts_with("//")) {
            return None;
        }
        let all: Vec<&str> = ranges.into_iter().map(|range| &call[range]).collect();
        let hex =
            |text: &str, suffix: &str| u32::from_str_radix(text.strip_prefix("0x")?.strip_suffix(suffix)?, 16).ok();
        if name == "Vm.Script" {
            if all.len() < 3 || integer(all[2]).is_none() {
                return None;
            }
            let callee = Callee::Script(hex(all[0], "U")?, hex(all[1], "")?);
            return Some(Self {
                prefix,
                target,
                name,
                fixed: all[..3].to_vec(),
                args: all[3..].to_vec(),
                suffix,
                callee,
            });
        }
        if name == "Vm.Builtin" && all.len() >= 3 && integer(all[2]).is_some() {
            let (fixed, args) = (all[..3].to_vec(), all[3..].to_vec());
            let callee = match (
                integer(all[0]).and_then(|v| u64::try_from(v).ok()),
                integer(all[1]).and_then(|v| u64::try_from(v).ok()),
            ) {
                (Some(ty), Some(method)) => Callee::Builtin(ty, method),
                _ => Callee::Opaque,
            };
            return Some(Self { prefix, target, name, fixed, args, suffix, callee });
        }
        if name == "Vm.Virtual" && all.len() >= 3 && integer(all[2]).is_some() {
            let (fixed, args) = (all[..3].to_vec(), all[3..].to_vec());
            return Some(Self { prefix, target, name, fixed, args, suffix, callee: Callee::Opaque });
        }
        if name.strip_prefix("Natives.").is_some_and(identifier) {
            let callee = Callee::Native(name);
            return Some(Self { prefix, target, name, fixed: Vec::new(), args: all, suffix, callee });
        }
        identifier(name).then(|| Self {
            prefix,
            target,
            name,
            fixed: Vec::new(),
            args: all,
            suffix,
            callee: Callee::Local(name),
        })
    }
}

/// What a variable or stack cell holds on every path into a statement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    /// Not a stack address. The mask marks bytes known to be zero; the second field is the
    /// exact 64-bit value when every path assigns the same literal.
    Plain(u8, Option<u64>),
    /// Exactly the address of this byte position in the stack array.
    Ptr(i64),
    /// A stack address on some paths: no read of this value can be rewritten or kept.
    Conflict,
}

impl Val {
    fn join(self, other: Val) -> Val {
        match (self, other) {
            (Val::Plain(a, x), Val::Plain(b, y)) => Val::Plain(a & b, x.filter(|_| x == y)),
            (Val::Ptr(a), Val::Ptr(b)) if a == b => Val::Ptr(a),
            _ => Val::Conflict,
        }
    }
    fn plain(self) -> bool {
        matches!(self, Val::Plain(..))
    }
    fn unknown() -> Val {
        Val::Plain(0, None)
    }
    fn constant(bits: u64) -> Val {
        let zero = (0..8).filter(|byte| bits >> (byte * 8) & 0xFF == 0).fold(0u8, |mask, byte| mask | 1 << byte);
        Val::Plain(zero, Some(bits))
    }
}

type State = Vec<Val>;

/// Byte positions at or above this base belong to a frame array (`locals`, `parameters`), whose
/// addresses are real values that stay in the listing; below it they are stack positions.
const FRAME_BASE: i64 = 1 << 40;

fn stack_position(position: i64) -> bool {
    position < FRAME_BASE
}

/// Summary mode: the pointer a caller passed as parameter `index` is tracked as the centre of
/// its own position block, far above every frame array, so offsets of either sign stay inside.
const PARAM_BASE: i64 = FRAME_BASE << 12;

fn param_center(index: usize) -> i64 {
    PARAM_BASE + index as i64 * FRAME_BASE + FRAME_BASE / 2
}

/// (parameter index, byte offset relative to the passed pointer) of a parameter position.
fn param_of(position: i64) -> Option<(usize, i64)> {
    (position >= PARAM_BASE).then(|| {
        let index = ((position - PARAM_BASE) / FRAME_BASE) as usize;
        (index, position - param_center(index))
    })
}

/// A value that must never be read from memory by code this model does not follow: a stack
/// address (it exists only symbolically after the rewrite), possibly one, or, in summary mode,
/// the caller's pointer.
fn symbolic(value: Val) -> bool {
    match value {
        Val::Plain(..) => false,
        Val::Ptr(position) => stack_position(position) || param_of(position).is_some(),
        Val::Conflict => true,
    }
}

const ESCAPE: &str = "address: stack address read by a call, return, expression or memory store";
const SPILL: &str = "address: stack address held in a frame cell while a frame address is observable";
const FRAME: &str = "address: frame access overlapping a cell that holds a stack address";
const UNNAMED: &str = "stack cell without a name";
const CROSSING: &str = "access crossing a cell boundary";

#[derive(Default)]
struct Emit {
    lines: Vec<String>,
    addresses: usize,
    stores: usize,
    loads: usize,
    blocks: usize,
    used_loads: BTreeSet<&'static str>,
    used_stores: BTreeSet<&'static str>,
    used_clear: bool,
    /// Fresh `VmValues` temporaries introduced for partial and memory-to-cell block copies.
    temporaries: usize,
}

struct FastCheck {
    array_escape: bool,
    /// Variable IDs read; `usize::MAX` sentinel represents a direct `"stack"` token error.
    read_ids: Vec<usize>,
    mutated_cell_err: bool,
    mutated_ids: Vec<usize>,
}

struct CachedCall<'a> {
    site: CallSite<'a>,
    uses: Option<std::sync::Arc<Vec<Use>>>,
}

struct Model<'a> {
    lines: &'a [String],
    declaration: usize,
    /// Cell index -> (alias name, declaration line).
    aliases: BTreeMap<i64, (String, usize)>,
    /// Alias declaration line -> cell index (for O(1) lookup in step).
    alias_line_cell: HashMap<usize, i64>,
    /// Variables that can hold a stack address at all: cell aliases and every target of an
    /// assignment whose value is a name, an address expression or a load.
    ids: HashMap<String, usize>,
    cells: HashMap<usize, i64>,
    /// Frame arrays (`locals`, `parameters`) and their position bases.
    arrays: HashMap<String, i64>,
    /// Frame cell position (base + 8 * index) -> id of its `ref` alias. A frame cell is memory
    /// that a frame address can observe, unlike a stack cell after this rewrite.
    frame_sroa: HashMap<i64, usize>,
    frame_ids: HashSet<usize>,
    /// Pseudo-variable: `Conflict` once a frame address has reached an unknown consumer.
    escape: usize,
    /// The array is a private frame array renamed by `frame_sroa`: sub-cell stores keep their
    /// field form and reference stores keep their barrier call on a one-cell copy.
    frame: bool,
    /// Every identifier of the function, lazily collected only when introducing temporaries.
    names: std::cell::OnceCell<HashSet<String>>,
    /// Per-line cached parsed call site and Mod/Ref summary.
    call_cache: Vec<std::cell::OnceCell<Option<CachedCall<'a>>>>,
    /// Per-line cached FastCheck for unmodified whole lines (no `load_`/`bytes_equal`).
    line_check_cache: Vec<std::cell::OnceCell<FastCheck>>,
    /// Per-line cached FastCheck for unmodified assignment RHS (no `load_`/`bytes_equal`).
    rhs_check_cache: Vec<std::cell::OnceCell<FastCheck>>,
    /// Natives whose output pointers have an executable-proven bounded, nonescaping Mod/Ref summary.
    effects: &'a [NativeOutputEffect],
    /// Summaries of script callees; without them every script call is an unknown consumer.
    callees: Option<&'a dyn Callees>,
    /// Names this function declares: locals, cell aliases and parameters. An address may only
    /// be assigned to one of these; any other target is storage the model does not follow.
    declared: HashSet<String>,
    /// First cell -> cell count of every `INSERT` temporary (`Array.Clear(stack, cell, count)`),
    /// the largest count when a cell starts several. Used only under `Assumptions::temporaries`.
    temporaries: HashMap<i64, i64>,
    /// Summary mode: ids of the function's parameters, each seeded with the caller's pointer.
    parameters: Vec<usize>,
    /// Summary mode: what was done through each parameter, recorded on the converged states.
    record: std::cell::RefCell<Vec<Recorded>>,
    recording: std::cell::Cell<bool>,
}

/// Summary mode: accesses through one parameter's pointer.
#[derive(Clone, Copy, Default)]
struct Recorded {
    range: Option<(i64, i64)>,
    reads: bool,
    writes: bool,
    escaped: bool,
}

fn structured(text: &str, has_goto: bool) -> bool {
    (text.starts_with("if (") && !has_goto)
        || ((text.starts_with("case ") || text.starts_with("default:")) && !has_goto)
        || ["while", "for", "foreach", "else", "do", "try", "catch", "finally", "using", "lock", "switch"].iter().any(
            |word| text.strip_prefix(word).is_some_and(|rest| rest.is_empty() || rest.starts_with([' ', '(', '{'])),
        )
}

impl<'a> Model<'a> {
    fn new(
        lines: &'a [String],
        frame: bool,
        effects: &'a [NativeOutputEffect],
        callees: Option<&'a dyn Callees>,
        summary: Option<&[String]>,
    ) -> Result<Option<Self>, &'static str> {
        let declarations: Vec<usize> =
            lines.iter().enumerate().filter(|(_, l)| l.trim() == DECLARATION).map(|(i, _)| i).collect();
        if declarations.is_empty() && summary.is_none() {
            return Ok(None);
        }
        if declarations.len() > 1 {
            return Err("several stack declarations");
        }
        let mut aliases: BTreeMap<i64, (String, usize)> = BTreeMap::new();
        let mut names: Vec<String> = Vec::new();
        let mut frame_aliases: Vec<(String, String, i64)> = Vec::new();
        // Set by the first statement that can run more than once: anything after a label or
        // inside a loop. An alias declaration becomes `VmValue name = default;` at its own
        // position, so one that could execute again would reset its cell (audit SC1/FC1).
        let mut repeatable = false;
        for (index, line) in lines.iter().enumerate() {
            let text = line.trim();
            if text.starts_with("Unresolved(") {
                return Err("unresolved site");
            }
            repeatable |= text.split_once(':').is_some_and(|(label, _)| identifier(label))
                || ["while", "for", "foreach", "do"]
                    .iter()
                    .any(|word| super::stack_lift::begins_with_keyword(text, word));
            if repeatable && text.starts_with("ref VmValue ") {
                return Err("cell alias declared after a label or inside a loop");
            }
            if !line.is_ascii() || line.contains("=>") || line.contains("@\"") || line.contains("$\"") {
                return Err("unsupported text");
            }
            let check_goto = text.starts_with("if (") || text.starts_with("case ") || text.starts_with("default:");
            let need_tokens = line.contains("sp")
                || line.contains("delegate")
                || line.contains("unsafe")
                || line.contains("fixed")
                || line.contains("stackalloc")
                || (check_goto && line.contains("goto"));
            let has_goto = if need_tokens {
                let spans = tokens(line);
                if spans.iter().any(|r| &line[r.clone()] == "sp" && !member(line, r)) {
                    return Err("dynamic stack pointer");
                }
                if spans.iter().any(|r| matches!(&line[r.clone()], "delegate" | "unsafe" | "fixed" | "stackalloc")) {
                    return Err("unsupported text");
                }
                check_goto && spans.iter().any(|r| &line[r.clone()] == "goto")
            } else {
                false
            };
            if structured(text, has_goto) || text.starts_with('(') || text.starts_with("var (") {
                return Err("structured control flow");
            }
            if let Some(rest) = text.strip_prefix("ref VmValue ") {
                let Some((name, target)) = rest.strip_suffix(';').and_then(|s| s.split_once(" = ref ")) else {
                    return Err("unsupported reference declaration");
                };
                if !identifier(name)
                    || names.iter().chain(frame_aliases.iter().map(|a| &a.0)).any(|known| known == name)
                {
                    return Err("duplicate stack alias");
                }
                if let Some(cell) = target.strip_prefix("stack[").and_then(|s| s.strip_suffix(']')) {
                    let Some(cell) = integer(cell).filter(|n| (0..16384).contains(n)) else {
                        return Err("dynamic stack alias");
                    };
                    if aliases.insert(cell, (name.to_owned(), index)).is_some() {
                        return Err("duplicate stack alias");
                    }
                    names.push(name.to_owned());
                } else {
                    let frame = target.strip_suffix(']').and_then(|s| s.split_once('[')).and_then(|(array, cell)| {
                        Some((array, integer(cell).filter(|n| (0..1 << 20).contains(n))?)).filter(|_| identifier(array))
                    });
                    let Some((array, cell)) = frame else {
                        return Err("unsupported reference declaration");
                    };
                    if frame_aliases.iter().any(|(_, known, at)| known == array && *at == cell) {
                        return Err("duplicate stack alias");
                    }
                    frame_aliases.push((name.to_owned(), array.to_owned(), cell));
                }
            } else if text.starts_with("ref ") {
                return Err("unsupported reference declaration");
            }
        }
        let mut ids: HashMap<String, usize> = HashMap::new();
        let mut cells = HashMap::new();
        for (cell, (name, _)) in &aliases {
            cells.insert(ids.len(), *cell);
            ids.insert(name.clone(), ids.len());
        }
        let mut arrays: HashMap<String, i64> = HashMap::new();
        let mut frame_sroa = HashMap::new();
        for (name, array, cell) in frame_aliases {
            let next = FRAME_BASE * (arrays.len() as i64 + 1);
            let base = *arrays.entry(array).or_insert(next);
            frame_sroa.insert(base + cell * 8, ids.len());
            ids.insert(name, ids.len());
        }
        let mut declared: HashSet<&str> = HashSet::new();
        let mut declared_names: HashSet<String> = summary.unwrap_or_default().iter().cloned().collect();
        let mut temporaries: HashMap<i64, i64> = HashMap::new();
        for line in lines {
            let text = line.trim();
            if let Some((kind, target, value)) = assignment(text) {
                if kind.is_some() {
                    declared_names.insert(target.to_owned());
                }
                if arrays.contains_key(target) {
                    // The aliases stay bound to the array object created by the one declaration.
                    if kind != Some("VmValue[]") || !declared.insert(target) {
                        return Err("frame array reassigned");
                    }
                    continue;
                }
                let capable = identifier(value)
                    || value.starts_with("Vm.Address(")
                    || value.starts_with("byte_offset(")
                    || value.starts_with("load_");
                if capable && target != "_" && !ids.contains_key(target) {
                    ids.insert(target.to_owned(), ids.len());
                }
            } else if let Some(rest) = text.strip_prefix("ref VmValue ") {
                declared_names.extend(rest.split_once(" = ").map(|(name, _)| name.to_owned()));
            } else if text.starts_with("public static ") {
                // The signature: every `VmValue name` or view-typed `Type name` parameter.
                if let Some((_, list)) = text.strip_suffix(')').and_then(|head| head.split_once('(')) {
                    declared_names
                        .extend(list.split(", ").filter_map(|p| p.rsplit_once(' ')).map(|(_, n)| n.to_owned()));
                }
            } else if text.starts_with("Array.Clear(") {
                if let Some(["stack", cell, count]) = statement_call(text, "Array.Clear").as_deref() {
                    if let (Some(cell), Some(count)) =
                        (integer(cell), integer(count).filter(|n| (1..=4096).contains(n)))
                    {
                        let known = temporaries.entry(cell).or_insert(count);
                        *known = (*known).max(count);
                    }
                }
            }
        }
        let mut parameters = Vec::new();
        for name in summary.unwrap_or_default() {
            if !identifier(name) || aliases.values().any(|(alias, _)| alias == name) {
                return Err("unsupported parameter name");
            }
            let next = ids.len();
            parameters.push(*ids.entry(name.clone()).or_insert(next));
        }
        if let (Some(names), Some(base)) = (summary, arrays.get("parameters")) {
            // The `parameters` array starts with the arguments: each of its cells must be a
            // tracked frame cell, or a caller's pointer could be read without being followed.
            if (0..names.len() as i64).any(|index| !frame_sroa.contains_key(&(base + index * 8))) {
                return Err("parameter cell without an alias");
            }
        }
        let escape = ids.len();
        let frame_ids = frame_sroa.values().copied().collect();
        let alias_line_cell: HashMap<usize, i64> = aliases.iter().map(|(&cell, (_, line))| (*line, cell)).collect();
        let record = std::cell::RefCell::new(vec![Recorded::default(); parameters.len()]);
        let nlines = lines.len();
        Ok(Some(Self {
            lines,
            declaration: declarations.first().copied().unwrap_or(usize::MAX),
            aliases,
            alias_line_cell,
            ids,
            cells,
            arrays,
            frame_sroa,
            frame_ids,
            escape,
            frame,
            names: std::cell::OnceCell::new(),
            call_cache: (0..nlines).map(|_| std::cell::OnceCell::new()).collect(),
            line_check_cache: (0..nlines).map(|_| std::cell::OnceCell::new()).collect(),
            rhs_check_cache: (0..nlines).map(|_| std::cell::OnceCell::new()).collect(),
            effects,
            callees,
            declared: declared_names,
            temporaries,
            parameters,
            record,
            recording: std::cell::Cell::new(false),
        }))
    }

    /// Summary mode: an access of `bytes` bytes at `relative` through parameter `index`.
    fn record_use(&self, index: usize, relative: i64, bytes: i64, write: bool) {
        if !self.recording.get() {
            return;
        }
        if let Some(entry) = self.record.borrow_mut().get_mut(index) {
            let (lo, hi) = entry.range.unwrap_or((relative, relative + bytes));
            entry.range = Some((lo.min(relative), hi.max(relative + bytes)));
            entry.reads |= !write;
            entry.writes |= write;
        }
    }

    /// Summary mode: the pointer of parameter `index` reached a consumer that is not followed.
    fn record_escape(&self, index: usize) {
        if self.recording.get() {
            if let Some(entry) = self.record.borrow_mut().get_mut(index) {
                entry.escaped = true;
            }
        }
    }

    fn id(&self, name: &str) -> Option<usize> {
        self.ids.get(name).copied()
    }

    fn alias(&self, cell: i64) -> Result<(&str, usize), &'static str> {
        let (name, _) = self.aliases.get(&cell).ok_or(UNNAMED)?;
        Ok((name.as_str(), self.ids[name]))
    }

    /// The stack byte position an address expression denotes in this state, if it is one.
    fn resolve(&self, text: &str, state: &State) -> Option<i64> {
        if let Some(cell) = stack_address(text) {
            return cell.checked_mul(8).filter(|position| (0..FRAME_BASE).contains(position));
        }
        if let Some((array, cell)) =
            text.strip_prefix("Vm.Address(").and_then(|s| s.strip_suffix(')')).and_then(|s| s.split_once(", "))
        {
            if let (Some(base), Some(cell)) = (self.arrays.get(array), integer(cell)) {
                return (0..1 << 20).contains(&cell).then(|| base + cell * 8);
            }
        }
        if text.starts_with("byte_offset(") {
            let (end, args) = arguments(text, "byte_offset".len())?;
            if end != text.len() || args.len() != 2 {
                return None;
            }
            let base = self.resolve(&text[args[0].clone()], state)?;
            let offset = integer(&text[args[1].clone()]).filter(|offset| (-(1 << 30)..1 << 30).contains(offset))?;
            // A frame address stays inside its own array's position range.
            return Some(base + offset).filter(|position| *position >= 0 && position / FRAME_BASE == base / FRAME_BASE);
        }
        match state[self.id(text).filter(|_| identifier(text))?] {
            Val::Ptr(position) => Some(position),
            _ => None,
        }
    }

    /// A bounded access through a frame address. The statement keeps its text; the cells it
    /// covers must not hold a stack address, and a write leaves them plain.
    fn frame_access(&self, position: i64, bytes: i64, write: bool, state: &mut State) -> Result<(), &'static str> {
        if bytes <= 0 || bytes > 1 << 20 {
            return Err(FRAME);
        }
        if let Some((index, relative)) = param_of(position) {
            self.record_use(index, relative, bytes, write);
            return Ok(());
        }
        for cell in position / 8..=(position + bytes - 1) / 8 {
            if let Some(&id) = self.frame_sroa.get(&(cell * 8)) {
                if symbolic(state[id]) {
                    return Err(FRAME);
                }
                if write {
                    state[id] = Val::unknown();
                } else if !state[id].plain() {
                    // A frame address read back from memory is a copy the model does not
                    // follow: from here on a frame address may be observable anywhere.
                    state[self.escape] = Val::Conflict;
                }
            }
        }
        Ok(())
    }

    fn cell(position: i64, bytes: i64) -> Result<(i64, i64), &'static str> {
        if !(0..16384 * 8).contains(&position) {
            return Err("stack address outside the array");
        }
        if position % 8 + bytes > 8 {
            return Err(CROSSING);
        }
        Ok((position / 8, position % 8))
    }

    /// Replace every typed load through a stack address by a read of the named cell.
    fn rewrite_loads<'b>(
        &self,
        text: &'b str,
        state: &State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<std::borrow::Cow<'b, str>, &'static str> {
        let compared = self.rewrite_compares(text, state)?;
        if !compared.contains("load_") {
            return Ok(compared);
        }
        let mut text = compared.into_owned();
        let sites: Vec<Range<usize>> = tokens(&text)
            .into_iter()
            .filter(|r| text[r.clone()].starts_with("load_") && text[r.end..].starts_with('(') && !member(&text, r))
            .collect();
        // Right to left: an inner load is rewritten before the call that contains it.
        for site in sites.into_iter().rev() {
            let Some((end, args)) = arguments(&text, site.end) else { continue };
            if args.len() != 2 {
                continue;
            }
            let Some(base) = self.resolve(&text[args[0].clone()], state).filter(|base| stack_position(*base)) else {
                continue;
            };
            let kind = &text[site.start + "load_".len()..site.end];
            let (kind, bytes) = width(kind).ok_or("reference load through a stack address")?;
            let offset = integer(&text[args[1].clone()]).ok_or("dynamic offset through a stack address")?;
            let (cell, inner) = Self::cell(base.checked_add(offset).ok_or(CROSSING)?, bytes)?;
            let (name, id) = self.alias(cell)?;
            let replacement = if bytes == 8 {
                name.to_owned()
            } else {
                if !state[id].plain() {
                    return Err("partial read of a stack address");
                }
                if let Some(emit) = emit {
                    emit.used_loads.insert(kind);
                }
                format!("ValueBytes.{}({name}, 0x{inner:X})", kind.to_ascii_uppercase())
            };
            if let Some(emit) = emit {
                emit.loads += 1;
            }
            text.replace_range(site.start..end, &replacement);
        }
        Ok(std::borrow::Cow::Owned(text))
    }

    /// `Vm.Address(new VmValues(cells...), 0)` (plus an inner byte offset): a by-value image of
    /// the `bytes` bytes at a stack position. Every covered cell must hold a plain value.
    fn image(&self, position: i64, bytes: i64, state: &State) -> Result<String, &'static str> {
        if position < 0 || !(1..=65536).contains(&bytes) {
            return Err("unsupported block size");
        }
        let (first, inner) = (position / 8, position % 8);
        let mut names = Vec::new();
        for offset in 0..(inner + bytes + 7) / 8 {
            let (name, id) = self.alias(first + offset)?;
            if !state[id].plain() {
                return Err("address: stack address copied to memory");
            }
            names.push(name);
        }
        let values = format!("Vm.Address(new VmValues({}), 0)", names.join(", "));
        Ok(if inner == 0 { values } else { format!("byte_offset({values}, 0x{inner:X})") })
    }

    /// `Vm.Intrinsic("bytes_equal", 1, a, b, n)` reads `n` bytes at each address and nothing
    /// else; `Vm.Intrinsic("box_from_address<T>", 1, a)` reads `sizeof(T)` bytes at `a` and
    /// copies them into a boxed heap object. An operand that is a stack address becomes the
    /// by-value image of those bytes.
    fn rewrite_compares<'b>(&self, text: &'b str, state: &State) -> Result<std::borrow::Cow<'b, str>, &'static str> {
        const CALL: &str = "Vm.Intrinsic(\"bytes_equal\", 1, ";
        const BOX: &str = "Vm.Intrinsic(\"box_from_address<";
        let has_call = text.contains(CALL);
        let has_box = self.callees.is_some() && text.contains(BOX);
        if !has_call && !has_box {
            return Ok(std::borrow::Cow::Borrowed(text));
        }
        let mut text = text.to_owned();
        if has_call {
            let mut from = 0;
            while let Some(found) = text[from..].find(CALL) {
                let open = from + found + "Vm.Intrinsic".len();
                from = open;
                let Some((_, args)) = arguments(&text, open) else { continue };
                if args.len() != 5 {
                    continue;
                }
                let size = integer(&text[args[4].clone()]);
                // Right to left, so the earlier argument range stays valid.
                for index in [3, 2] {
                    let operand = &text[args[index].clone()];
                    let Some(position) = self.resolve(operand, state).filter(|p| stack_position(*p)) else { continue };
                    let image = self.image(position, size.ok_or("dynamic size through a stack address")?, state)?;
                    text.replace_range(args[index].clone(), &image);
                }
            }
        }
        if let (true, Some(callees)) = (has_box, self.callees) {
            let mut from = 0;
            while let Some(found) = text[from..].find(BOX) {
                let open = from + found + "Vm.Intrinsic".len();
                from = open;
                let Some((_, args)) = arguments(&text, open) else { continue };
                if args.len() != 3 || &text[args[1].clone()] != "1" {
                    continue;
                }
                let Some(type_name) =
                    text[args[0].clone()].strip_prefix("\"box_from_address<").and_then(|s| s.strip_suffix(">\""))
                else {
                    continue;
                };
                let Some(size) = callees.type_size(type_name) else { continue };
                let operand = &text[args[2].clone()];
                let Some(position) = self.resolve(operand, state).filter(|p| stack_position(*p)) else { continue };
                let image = self.image(position, size, state)?;
                text.replace_range(args[2].clone(), &image);
            }
        }
        Ok(std::borrow::Cow::Owned(text))
    }

    /// Blank the address argument of every typed load through a frame address after checking
    /// its Mod/Ref range: such a load is a bounded consumer, not an escape of that address.
    fn mask_frame_loads<'b>(&self, text: &'b str, state: &mut State) -> Result<std::borrow::Cow<'b, str>, &'static str> {
        const COMPARE: &str = "Vm.Intrinsic(\"bytes_equal\", 1, ";
        const BOX: &str = "Vm.Intrinsic(\"box_from_address<";
        let has_load = text.contains("load_");
        let has_compare = text.contains(COMPARE);
        let has_box = self.callees.is_some() && text.contains(BOX);
        if !has_load && !has_compare && !has_box {
            return Ok(std::borrow::Cow::Borrowed(text));
        }
        let mut text = text.to_owned();
        if has_load {
            let sites: Vec<Range<usize>> = tokens(&text)
                .into_iter()
                .filter(|r| text[r.clone()].starts_with("load_") && text[r.end..].starts_with('(') && !member(&text, r))
                .collect();
            for site in sites {
                let Some((_, args)) = arguments(&text, site.end) else { continue };
                if args.len() != 2 {
                    continue;
                }
                let Some(base) =
                    self.resolve(&text[args[0].clone()], state).filter(|base| !stack_position(*base))
                else {
                    continue;
                };
                let Some(offset) = integer(&text[args[1].clone()]).filter(|offset| (0..1 << 20).contains(offset)) else {
                    continue;
                };
                let bytes = width(&text[site.start + "load_".len()..site.end]).map_or(8, |(_, bytes)| bytes);
                self.frame_access(base + offset, bytes, false, state)?;
                let blank = " ".repeat(args[0].len());
                text.replace_range(args[0].clone(), &blank);
            }
        }
        if has_compare {
            // `bytes_equal` with a literal size reads exactly that many bytes at each operand.
            let mut from = 0;
            while let Some(found) = text[from..].find(COMPARE) {
                let open = from + found + "Vm.Intrinsic".len();
                from = open;
                let Some((_, args)) = arguments(&text, open) else { continue };
                let Some(size) = args.get(4).filter(|_| args.len() == 5).and_then(|size| integer(&text[size.clone()]))
                else {
                    continue;
                };
                for index in [2, 3] {
                    let Some(position) =
                        self.resolve(&text[args[index].clone()], state).filter(|position| !stack_position(*position))
                    else {
                        continue;
                    };
                    self.frame_access(position, size, false, state)?;
                    let blank = " ".repeat(args[index].len());
                    text.replace_range(args[index].clone(), &blank);
                }
            }
        }
        if let (true, Some(callees)) = (has_box, self.callees) {
            let mut from = 0;
            while let Some(found) = text[from..].find(BOX) {
                let open = from + found + "Vm.Intrinsic".len();
                from = open;
                let Some((_, args)) = arguments(&text, open) else { continue };
                if args.len() != 3 || &text[args[1].clone()] != "1" {
                    continue;
                }
                let Some(type_name) =
                    text[args[0].clone()].strip_prefix("\"box_from_address<").and_then(|s| s.strip_suffix(">\""))
                else {
                    continue;
                };
                let Some(size) = callees.type_size(type_name) else { continue };
                let Some(position) =
                    self.resolve(&text[args[2].clone()], state).filter(|position| !stack_position(*position))
                else {
                    continue;
                };
                self.frame_access(position, size, false, state)?;
                let blank = " ".repeat(args[2].len());
                text.replace_range(args[2].clone(), &blank);
            }
        }
        Ok(std::borrow::Cow::Owned(text))
    }

    fn analyze_fast_check(&self, text: &str) -> FastCheck {
        let mut array_escape = false;
        let mut read_ids = Vec::new();
        let mut mutated_cell_err = false;
        let mut mutated_ids = Vec::new();
        for span in tokens(text) {
            if member(text, &span) {
                continue;
            }
            let name = &text[span.clone()];
            if name == "stack" {
                read_ids.push(usize::MAX);
                continue;
            }
            if self.arrays.contains_key(name) {
                let literal = text[span.end..]
                    .strip_prefix('[')
                    .and_then(|rest| rest.split_once(']'))
                    .is_some_and(|(index, _)| integer(index).is_some());
                array_escape |= !literal;
                continue;
            }
            if let Some(id) = self.id(name) {
                read_ids.push(id);
                let before = text[..span.start].trim_end();
                let after = text[span.end..].trim_start();
                let by_reference = before.ends_with('&')
                    || before.ends_with('@')
                    || ["ref", "out", "in"].iter().any(|word| {
                        before
                            .strip_suffix(word)
                            .is_some_and(|rest| !rest.ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_'))
                    });
                let mutated = (after.starts_with('=') && !after.starts_with("=="))
                    || super::stack_lift::begins_with_update(after)
                    || [".", "[", "!."].iter().any(|operator| after.starts_with(operator))
                    || before.ends_with("++")
                    || before.ends_with("--");
                if by_reference || mutated {
                    if self.cells.contains_key(&id) {
                        mutated_cell_err = true;
                    } else {
                        mutated_ids.push(id);
                    }
                }
            }
        }
        FastCheck { array_escape, read_ids, mutated_cell_err, mutated_ids }
    }

    fn apply_fast_check(&self, fc: &FastCheck, state: &mut State) -> Result<(), &'static str> {
        let mut escaped = fc.array_escape;
        for &id in &fc.read_ids {
            if id == usize::MAX {
                return Err("address: stack address expression passed to a call, returned or stored");
            }
            match state[id] {
                Val::Plain(..) => {}
                Val::Ptr(position) if !stack_position(position) => match param_of(position) {
                    Some((index, _)) => self.record_escape(index),
                    None => escaped = true,
                },
                _ => return Err(ESCAPE),
            }
        }
        if escaped {
            state[self.escape] = Val::Conflict;
        }
        if fc.mutated_cell_err {
            return Err("stack cell passed by reference or mutated in place");
        }
        for &id in &fc.mutated_ids {
            state[id] = Val::unknown();
        }
        Ok(())
    }

    /// Every remaining value read must be a plain value; the stack array may not be named.
    /// Returns whether a frame address reaches a consumer that is not understood.
    fn check_reads(&self, text: &str, state: &State) -> Result<bool, &'static str> {
        let mut escaped = false;
        for span in tokens(text) {
            if member(text, &span) {
                continue;
            }
            let name = &text[span.clone()];
            if name == "stack" {
                return Err("address: stack address expression passed to a call, returned or stored");
            }
            if self.arrays.contains_key(name) {
                // A literal element access touches one cell that has no alias, so it cannot
                // hold a tracked value; every other use of the array is an unknown consumer.
                let literal = text[span.end..]
                    .strip_prefix('[')
                    .and_then(|rest| rest.split_once(']'))
                    .is_some_and(|(index, _)| integer(index).is_some());
                escaped |= !literal;
                continue;
            }
            match self.id(name).map(|id| state[id]) {
                None | Some(Val::Plain(..)) => {}
                Some(Val::Ptr(position)) if !stack_position(position) => match param_of(position) {
                    Some((index, _)) => self.record_escape(index),
                    None => escaped = true,
                },
                Some(_) => return Err(ESCAPE),
            }
        }
        Ok(escaped)
    }

    /// An opaque expression or statement: bounded frame loads, plain reads, in-place updates.
    fn check(&self, text: &str, state: &mut State) -> Result<(), &'static str> {
        let masked = self.mask_frame_loads(text, state)?;
        if matches!(masked, std::borrow::Cow::Borrowed(_)) {
            let fc = self.analyze_fast_check(text);
            return self.apply_fast_check(&fc, state);
        }
        if self.check_reads(&masked, state)? {
            state[self.escape] = Val::Conflict;
        }
        self.mutations(text, state)
    }

    /// In-place updates and by-reference uses inside an otherwise opaque statement.
    fn mutations(&self, text: &str, state: &mut State) -> Result<(), &'static str> {
        for span in tokens(text) {
            let Some(id) = self.id(&text[span.clone()]).filter(|_| !member(text, &span)) else { continue };
            let before = text[..span.start].trim_end();
            let after = text[span.end..].trim_start();
            let by_reference = before.ends_with('&')
                || before.ends_with('@')
                || ["ref", "out", "in"].iter().any(|word| {
                    before
                        .strip_suffix(word)
                        .is_some_and(|rest| !rest.ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_'))
                });
            let mutated = (after.starts_with('=') && !after.starts_with("=="))
                || super::stack_lift::begins_with_update(after)
                || [".", "[", "!."].iter().any(|operator| after.starts_with(operator))
                || before.ends_with("++")
                || before.ends_with("--");
            if by_reference || mutated {
                if self.cells.contains_key(&id) {
                    return Err("stack cell passed by reference or mutated in place");
                }
                state[id] = Val::unknown();
            }
        }
        Ok(())
    }

    /// `to[i] = from[i]` for whole cells with memmove ordering; addresses stay symbolic.
    fn copy_cells(
        &self,
        from: i64,
        to: i64,
        cells: i64,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<(), &'static str> {
        if !(0..=4096).contains(&cells) || from < 0 || to < 0 {
            return Err("unsupported block size");
        }
        if from == to {
            return Ok(());
        }
        let mut sources = Vec::new();
        for offset in 0..cells {
            let (name, id) = self.alias(from + offset)?;
            sources.push((name, state[id]));
        }
        let order: Vec<i64> = if to > from { (0..cells).rev().collect() } else { (0..cells).collect() };
        for offset in order {
            let (name, id) = self.alias(to + offset)?;
            let (source, value) = sources[offset as usize];
            state[id] = value;
            let address = matches!(value, Val::Ptr(position) if stack_position(position));
            if let (Some(emit), false) = (emit.as_mut(), address) {
                emit.lines.push(format!("{indent}{name} = {source};"));
            }
        }
        Ok(())
    }

    /// A clear that does not cover whole cells: whole cells become zero, a partial range of a
    /// cell is cleared in a one-cell copy unless those bytes are already known to be zero.
    fn clear_bytes(
        &self,
        position: i64,
        size: i64,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<(), &'static str> {
        if position < 0 || !(1..=65536).contains(&size) {
            return Err("unsupported block size");
        }
        let end = position + size;
        let mut at = position;
        while at < end {
            let (cell, inner) = (at / 8, at % 8);
            let count = (8 - inner).min(end - at);
            if count == 8 {
                self.clear_cells(cell, 1, indent, state, emit)?;
            } else {
                let (name, id) = self.alias(cell)?;
                let Val::Plain(zero, known) = state[id] else {
                    return Err("partial overwrite of a stack address");
                };
                let target = (((1u16 << count) - 1) << inner) as u8;
                if known == Some(0) {
                    // Already zero on every path. Saying so costs nothing and gives the cell a
                    // visible value at this point.
                    if let Some(emit) = emit {
                        emit.lines.push(format!("{indent}{name} = 0;"));
                    }
                } else if zero & target != target {
                    let bits = (u64::MAX >> (64 - count * 8)) << (inner * 8);
                    state[id] = match known {
                        Some(value) => Val::constant(value & !bits),
                        None => Val::Plain(zero | target, None),
                    };
                    if let Some(emit) = emit {
                        emit.used_clear = true;
                        emit.lines.push(format!("{indent}{name} = ValueBytes.Cleared({name}, 0x{inner:X}, {count});"));
                    }
                }
            }
            at += count;
        }
        Ok(())
    }

    fn temporary(&self, prefix: &str, emit: &mut Emit) -> String {
        let names = self.names.get_or_init(|| {
            self.lines.iter().flat_map(|line| tokens(line).into_iter().map(|r| line[r].to_owned())).collect()
        });
        loop {
            let name = format!("{prefix}_{}", emit.temporaries);
            emit.temporaries += 1;
            if !names.contains(&name) {
                break name;
            }
        }
    }

    /// `[target = ]Vm.Script(program, pc, returns, args…)…;` or a direct call of a local function,
    /// when the callee has a summary (`Callees`). An argument that is an address and whose
    /// parameter is `Use::Bounded` is a bounded access instead of an escape: a stack address
    /// becomes the address of a by-value image of the cells the callee can reach, assigned back
    /// right after the call when the callee may write; a frame address is a bounded frame access
    /// and keeps its text. Every other argument is treated as in an opaque statement.
    fn bounded_call(
        &self,
        index: usize,
        text: &'a str,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<bool, &'static str> {
        let Some(callees) = self.callees else { return Ok(false) };
        let cached = self.call_cache[index].get_or_init(|| {
            let site = CallSite::parse(text)?;
            let uses = match site.callee {
                Callee::Script(program, pc) => callees.script(program, pc, site.args.len()),
                Callee::Local(name) => callees.local(name, site.args.len()),
                Callee::Native(name) => callees.native(name, site.args.len()),
                Callee::Builtin(ty, method) => callees.builtin(ty, method, site.args.len()),
                Callee::Opaque => None,
            }
            .filter(|uses| uses.len() == site.args.len());
            if uses.is_none() && matches!(site.callee, Callee::Local(_)) {
                // Not a function of this listing: `store_i32(…)` and other helpers have this shape.
                return None;
            }
            Some(CachedCall { site, uses })
        });
        let Some(CachedCall { site, uses }) = cached.as_ref() else { return Ok(false) };
        // Opt-in assumption: an `INSERT` temporary passed to a callee without a summary is used
        // within its own cells only and not kept.
        let assumed = |position: i64| {
            let cells =
                self.temporaries.get(&(position / 8)).filter(|_| position % 8 == 0 && self.parameters.is_empty())?;
            callees.assumptions().temporaries.then_some(Use::Bounded {
                lo: 0,
                hi: cells * 8,
                reads: true,
                writes: true,
            })
        };
        let uses: Vec<Use> = site
            .args
            .iter()
            .enumerate()
            .map(|(index, argument)| match uses.as_ref().map(|uses| uses[index]) {
                Some(known @ Use::Bounded { .. }) => known,
                _ => self
                    .resolve(argument, state)
                    .filter(|position| stack_position(*position))
                    .and_then(assumed)
                    .unwrap_or(Use::Unbounded),
            })
            .collect();
        let bounded = |index: usize| match uses[index] {
            Use::Bounded { lo, hi, reads, writes } if 0 <= lo && lo <= hi && hi <= 1 << 16 => {
                Some((lo, hi, reads, writes))
            }
            _ => None,
        };
        let positions: Vec<Option<i64>> = site.args.iter().map(|argument| self.resolve(argument, state)).collect();
        if !positions.iter().enumerate().any(|(index, position)| position.is_some() && bounded(index).is_some()) {
            return Ok(false);
        }
        let mut texts = Vec::new();
        // (argument index, first byte position, byte count, callee may write) per stack image.
        let mut images: Vec<(usize, i64, i64, bool)> = Vec::new();
        for (index, argument) in site.args.iter().enumerate() {
            match (positions[index], bounded(index)) {
                (Some(position), Some((lo, hi, reads, writes))) if stack_position(position) => {
                    // An argument the callee never dereferences still has to be an address:
                    // it gets the image of its own cell.
                    let _ = reads;
                    let hi = if hi == lo { lo + 8 } else { hi };
                    let bytes = position % 8 + hi;
                    let first = position - position % 8;
                    if images.iter().any(|(_, other, size, _)| first < other + size && *other < first + bytes) {
                        return Err("overlapping call argument buffers");
                    }
                    images.push((index, first, bytes, writes));
                    texts.push(String::new());
                }
                (Some(position), Some((lo, hi, reads, writes))) => {
                    if hi > lo {
                        if reads {
                            self.frame_access(position + lo, hi - lo, false, state)?;
                        }
                        if writes {
                            self.frame_access(position + lo, hi - lo, true, state)?;
                        }
                    }
                    texts.push((*argument).to_owned());
                }
                _ => {
                    let value = self.rewrite_loads(argument, state, emit)?;
                    self.check(&value, state)?;
                    texts.push(value.into_owned());
                }
            }
        }
        let mut cells: Vec<Vec<(&str, usize)>> = Vec::new();
        for (_, first, bytes, _) in &images {
            let mut names = Vec::new();
            for offset in 0..(bytes + 7) / 8 {
                let (name, id) = self.alias(first / 8 + offset)?;
                if !state[id].plain() {
                    return Err("address: stack address in a buffer passed to a call");
                }
                if site.target == Some(name) {
                    return Err("call result assigned to a cell of its own argument buffer");
                }
                names.push((name, id));
            }
            cells.push(names);
        }
        for ((_, _, _, writes), names) in images.iter().zip(&cells) {
            for (_, id) in names.iter().filter(|_| *writes) {
                state[*id] = Val::unknown();
            }
        }
        if let Some(id) = site.target.and_then(|target| self.id(target)) {
            state[id] = Val::unknown();
        }
        let Some(emit) = emit else { return Ok(true) };
        let mut after = Vec::new();
        for ((index, _, _, writes), names) in images.iter().zip(&cells) {
            let temporary = self.temporary("buffer", emit);
            let list = names.iter().map(|(name, _)| *name).collect::<Vec<_>>().join(", ");
            emit.lines.push(format!("{indent}VmValues {temporary} = new VmValues({list});"));
            let position = positions[*index].unwrap();
            texts[*index] = match position % 8 {
                0 => format!("Vm.Address({temporary}, 0)"),
                inner => format!("byte_offset(Vm.Address({temporary}, 0), 0x{inner:X})"),
            };
            for (at, (name, _)) in names.iter().enumerate().filter(|_| *writes) {
                after.push(format!("{indent}{name} = {temporary}[{at}];"));
            }
        }
        let arguments: Vec<&str> = site.fixed.iter().copied().chain(texts.iter().map(String::as_str)).collect();
        emit.lines.push(format!("{indent}{}{}({}){}", site.prefix, site.name, arguments.join(", "), site.suffix));
        emit.lines.extend(after);
        emit.blocks += images.len();
        Ok(true)
    }

    /// `[target = ]Natives.Name(args);` for a native with a proven output contract: each output
    /// pointer may be written within its byte count, is never read and is not retained. A
    /// stack address in such a position becomes the address of a by-value image of the cells,
    /// which are assigned back right after the call; a frame address is a bounded write.
    fn bounded_native(
        &self,
        text: &str,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<bool, &'static str> {
        if self.effects.is_empty() {
            return Ok(false);
        }
        let (prefix, call, target) = match assignment(text) {
            Some((declared, target, value)) => {
                let kind = declared.map(|kind| format!("{kind} ")).unwrap_or_default();
                (format!("{kind}{target} = "), value, Some(target))
            }
            None => match text.strip_suffix(';') {
                Some(call) => (String::new(), call, None),
                None => return Ok(false),
            },
        };
        let Some((name, arity, outputs)) = self
            .effects
            .iter()
            .map(NativeOutputEffect::contract)
            .find(|(name, ..)| call.strip_prefix(name).is_some_and(|rest| rest.starts_with('(')))
        else {
            return Ok(false);
        };
        let Some((end, args)) = arguments(call, name.len()) else { return Ok(false) };
        if end != call.len() || args.len() != arity {
            return Ok(false);
        }
        let output = |index: usize| outputs.iter().find(|(at, _)| *at == index).map(|(_, bytes)| *bytes as i64);
        if !args
            .iter()
            .enumerate()
            .any(|(index, range)| output(index).is_some() && self.resolve(&call[range.clone()], state).is_some())
        {
            return Ok(false);
        }
        let mut texts = Vec::new();
        // (argument index, position, byte count) of every output that is a stack address.
        let mut images: Vec<(usize, i64, i64)> = Vec::new();
        for (index, range) in args.iter().enumerate() {
            let argument = &call[range.clone()];
            match output(index).and_then(|bytes| Some((bytes, self.resolve(argument, state)?))) {
                Some((bytes, position)) if stack_position(position) => {
                    if images.iter().any(|(_, other, size)| position < other + size && *other < position + bytes) {
                        return Err("overlapping native output buffers");
                    }
                    images.push((index, position, bytes));
                    texts.push(String::new());
                }
                Some((bytes, position)) => {
                    self.frame_access(position, bytes, true, state)?;
                    texts.push(argument.to_owned());
                }
                None => {
                    let value = self.rewrite_loads(argument, state, emit)?;
                    self.check(&value, state)?;
                    texts.push(value.into_owned());
                }
            }
        }
        let mut cells: Vec<Vec<(&str, usize)>> = Vec::new();
        for (_, position, bytes) in &images {
            let (first, inner) = (position / 8, position % 8);
            let mut names = Vec::new();
            for offset in 0..(inner + bytes + 7) / 8 {
                let (name, id) = self.alias(first + offset)?;
                if !state[id].plain() {
                    return Err("native output over a stack address");
                }
                if target == Some(name) {
                    return Err("native result assigned to its own output cell");
                }
                names.push((name, id));
            }
            cells.push(names);
        }
        for (_, id) in cells.iter().flatten() {
            state[*id] = Val::unknown();
        }
        if let Some(id) = target.and_then(|target| self.id(target)) {
            state[id] = Val::unknown();
        }
        let Some(emit) = emit else { return Ok(true) };
        let mut after = Vec::new();
        for ((index, position, _), names) in images.iter().zip(&cells) {
            let temporary = self.temporary("output", emit);
            let list = names.iter().map(|(name, _)| *name).collect::<Vec<_>>().join(", ");
            emit.lines.push(format!("{indent}VmValues {temporary} = new VmValues({list});"));
            texts[*index] = match position % 8 {
                0 => format!("Vm.Address({temporary}, 0)"),
                inner => format!("byte_offset(Vm.Address({temporary}, 0), 0x{inner:X})"),
            };
            for (at, (name, _)) in names.iter().enumerate() {
                after.push(format!("{indent}{name} = {temporary}[{at}];"));
            }
        }
        emit.lines.push(format!("{indent}{prefix}{name}({});", texts.join(", ")));
        emit.lines.extend(after);
        emit.blocks += images.len();
        Ok(true)
    }

    /// Run the original `copy_bytes`/`move_bytes` into a by-value image of the destination
    /// cells, then assign the cells from it. `source` is the final source expression text.
    #[allow(clippy::too_many_arguments)]
    fn copy_into_cells(
        &self,
        call: &str,
        target: i64,
        size: i64,
        source: &str,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<(), &'static str> {
        if target < 0 || !(1..=65536).contains(&size) {
            return Err("unsupported block size");
        }
        let (first, inner) = (target / 8, target % 8);
        let count = (inner + size + 7) / 8;
        let whole = inner == 0 && size % 8 == 0;
        let mut names = Vec::new();
        for offset in 0..count {
            let (name, id) = self.alias(first + offset)?;
            let partial = (offset == 0 && inner != 0) || (offset == count - 1 && (inner + size) % 8 != 0);
            if partial && !state[id].plain() {
                return Err("partial overwrite of a stack address");
            }
            names.push((name, id));
        }
        for (_, id) in &names {
            state[*id] = Val::unknown();
        }
        let Some(emit) = emit else { return Ok(()) };
        let temporary = self.temporary("block", emit);
        let initial = if whole {
            format!("zero_slots({count})")
        } else {
            format!("new VmValues({})", names.iter().map(|(name, _)| *name).collect::<Vec<_>>().join(", "))
        };
        emit.lines.push(format!("{indent}VmValues {temporary} = {initial};"));
        let address = if inner == 0 {
            format!("Vm.Address({temporary}, 0)")
        } else {
            format!("byte_offset(Vm.Address({temporary}, 0), 0x{inner:X})")
        };
        emit.lines.push(format!("{indent}Vm.Intrinsic({call}, 0, {address}, {source}, {size});"));
        for (index, (name, _)) in names.iter().enumerate() {
            emit.lines.push(format!("{indent}{name} = {temporary}[{index}];"));
        }
        Ok(())
    }

    fn clear_cells(
        &self,
        cell: i64,
        cells: i64,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<(), &'static str> {
        if !(0..=4096).contains(&cells) || cell < 0 {
            return Err("unsupported block size");
        }
        for offset in 0..cells {
            let (name, id) = self.alias(cell + offset)?;
            state[id] = Val::constant(0);
            if let Some(emit) = emit {
                emit.lines.push(format!("{indent}{name} = 0;"));
            }
        }
        Ok(())
    }

    /// Assign `value` to a variable or cell: a symbolic address, a copy, or a plain expression.
    #[allow(clippy::too_many_arguments)]
    fn assign(
        &self,
        line_index: Option<usize>,
        target: Option<usize>,
        left: &str,
        declared: Option<&str>,
        value: &str,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<(), &'static str> {
        let value = self.rewrite_loads(value, state, emit)?;
        let position = self.resolve(&value, state);
        let held = self.id(&value).filter(|_| identifier(&value)).map(|source| state[source]);
        if (position.is_some() || held.is_some_and(|held| !held.plain()))
            && left != "_"
            && !self.declared.contains(left)
        {
            // Not a local of this function (a field, a global): the address would be kept in
            // storage that outlives the model.
            return Err(ESCAPE);
        }
        let result = match position {
            Some(position) if stack_position(position) => {
                if let Some(id) = target {
                    state[id] = Val::Ptr(position);
                }
                if let Some(emit) = emit {
                    emit.addresses += 1;
                    if let Some(kind) = declared {
                        emit.lines.push(format!("{indent}{kind} {left} = default;"));
                    }
                }
                return Ok(());
            }
            // A frame address is an ordinary value in both forms; it is tracked, not rewritten.
            Some(position) => Val::Ptr(position),
            None => match self.id(&value).filter(|_| identifier(&value)) {
                Some(source) => state[source],
                None => {
                    if let (Some(idx), std::borrow::Cow::Borrowed(raw)) = (line_index, &value) {
                        if !raw.contains("load_")
                            && !raw.contains("Vm.Intrinsic(\"bytes_equal\", 1, ")
                            && !raw.contains("Vm.Intrinsic(\"box_from_address<")
                        {
                            let fc = self.rhs_check_cache[idx].get_or_init(|| self.analyze_fast_check(raw));
                            self.apply_fast_check(fc, state)?;
                        } else {
                            self.check(raw, state)?;
                        }
                    } else {
                        self.check(&value, state)?;
                    }
                    literal(&value).map_or(Val::unknown(), Val::constant)
                }
            },
        };
        match target {
            // A frame cell is memory: a callee holding a frame address may change its content,
            // so no literal or zero-byte knowledge is ever attached to it.
            Some(id) if result.plain() && self.frame_ids.contains(&id) => state[id] = Val::unknown(),
            Some(id) => state[id] = result,
            // An untracked target only ever receives values that are never addresses.
            None if !result.plain() && left != "_" => return Err(ESCAPE),
            None => {}
        }
        if let Some(emit) = emit {
            if declared.is_some() || left != &*value {
                let kind = declared.map(|kind| format!("{kind} ")).unwrap_or_default();
                emit.lines.push(format!("{indent}{kind}{left} = {value};"));
            }
        }
        Ok(())
    }

    /// `store_K(address, offset, value)` whose address is the stack byte position `base`.
    fn store(
        &self,
        kind: &str,
        base: i64,
        offset: &str,
        value: &str,
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<(), &'static str> {
        if kind == "ref" {
            // The barrier call stays at this point and sees the same old and new bits; its
            // destination is a one-cell copy of the private cell. This holds for evaluation-stack
            // cells exactly as for frame cells: both are VM stack memory no other code can name.
            let offset = integer(offset).ok_or("dynamic offset through a stack address")?;
            let (cell, inner) = Self::cell(base.checked_add(offset).ok_or(CROSSING)?, 8)?;
            let (name, id) = self.alias(cell)?;
            let value = self.rewrite_loads(value, state, emit)?;
            if self.resolve(&value, state).is_some() {
                return Err("address: stack address stored as a reference");
            }
            self.check(&value, state)?;
            if !state[id].plain() {
                return Err("reference store over a stack address");
            }
            state[id] = Val::unknown();
            if let Some(emit) = emit {
                emit.stores += 1;
                emit.used_stores.insert("ref");
                emit.lines.push(format!("{indent}{name} = ValueBytes.WithREF({name}, 0x{inner:X}, {value});"));
            }
            return Ok(());
        }
        let (kind, bytes) = width(kind)
            .filter(|(kind, _)| matches!(*kind, "i8" | "i16" | "i32" | "u64"))
            .ok_or("unsupported store through a stack address")?;
        let offset = integer(offset).ok_or("dynamic offset through a stack address")?;
        let (cell, inner) = Self::cell(base.checked_add(offset).ok_or(CROSSING)?, bytes)?;
        let (name, id) = self.alias(cell)?;
        if let Some(emit) = emit {
            emit.stores += 1;
        }
        if bytes == 8 {
            return self.assign(None, Some(id), name, None, value, indent, state, emit);
        }
        let value = self.rewrite_loads(value, state, emit)?;
        if self.resolve(&value, state).is_some() {
            return Err("partial store of a stack address");
        }
        self.check(&value, state)?;
        let Val::Plain(zero, known) = state[id] else {
            return Err("partial overwrite of a stack address");
        };
        let target = (((1u16 << bytes) - 1) << inner) as u8;
        let shift = inner * 8;
        let bits = u64::MAX >> (64 - bytes * 8);
        let input = literal(&value).or(match self.id(&value).filter(|_| identifier(&value)).map(|id| state[id]) {
            Some(Val::Plain(_, constant)) => constant,
            _ => None,
        });
        // Writing literal zero into bytes already known to be zero on all paths is a no-op.
        if input == Some(0) && (zero & target == target) {
            return Ok(());
        }
        // Literal input into a cell of known content: the constructed bits are a literal too.
        // A frame cell with several fields keeps one store per field: merging two keys into a
        // 64-bit literal would hide both. Only the first store at offset 0 is a plain value.
        let fields = self.frame && !(zero == 0xFF && shift == 0);
        if let (Some(cell), Some(input), false) = (known, input, fields) {
            let result = cell & !(bits << shift) | (input & bits) << shift;
            state[id] = Val::constant(result);
            if let Some(emit) = emit {
                let text = match u32::try_from(result) {
                    Ok(result) => format!("0x{result:08X}U"),
                    Err(_) => format!("0x{result:016X}UL"),
                };
                emit.lines.push(format!("{indent}{name} = {text};"));
            }
            return Ok(());
        }
        state[id] = match (known, input) {
            (Some(cell), Some(input)) => Val::constant(cell & !(bits << shift) | (input & bits) << shift),
            _ => Val::Plain(zero & !target, None),
        };
        let Some(emit) = emit else { return Ok(()) };
        let field = match bytes {
            4 => format!("(ulong)as_u32({value})"),
            2 => format!("(ulong)(ushort)as_u32({value})"),
            _ => format!("(ulong)(byte)as_u32({value})"),
        };
        let text = if fields {
            emit.used_stores.insert(kind);
            format!("ValueBytes.With{}({name}, 0x{inner:X}, {value})", kind.to_ascii_uppercase())
        } else if zero == 0xFF && shift == 0 && bytes == 4 {
            // Zero extension of the low DWORD cannot overflow in any context.
            field
        } else if zero == 0xFF && shift == 0 {
            // `store_i8`/`store_i16` truncate. The narrowing cast must not throw where the
            // listing is compiled with overflow checking.
            format!("unchecked({field})")
        } else if zero == 0xFF {
            format!("unchecked({field} << {shift})")
        } else if zero & target == target && shift == 0 {
            format!("unchecked(as_u64({name}) | {field})")
        } else if zero & target == target {
            format!("unchecked(as_u64({name}) | ({field} << {shift}))")
        } else {
            emit.used_stores.insert(kind);
            format!("ValueBytes.With{}({name}, 0x{inner:X}, {value})", kind.to_ascii_uppercase())
        };
        emit.lines.push(format!("{indent}{name} = {text};"));
        Ok(())
    }

    /// `copy_bytes`, `move_bytes` and `clear_bytes` with a stack or frame address on either side.
    /// Returns false when the statement involves neither array through a known address.
    fn block(
        &self,
        args: &[&str],
        indent: &str,
        state: &mut State,
        emit: &mut Option<&mut Emit>,
    ) -> Result<bool, &'static str> {
        const UNALIGNED: &str = "unaligned or partial block operation on stack cells";
        let aligned = |position: i64, size: i64| position >= 0 && position % 8 == 0 && size > 0 && size % 8 == 0;
        if args.len() == 4 && args[0] == "\"clear_bytes\"" && args[1] == "0" {
            let Some(position) = self.resolve(args[2], state) else { return Ok(false) };
            let Some(size) = integer(args[3]) else {
                return if stack_position(position) { Err(UNALIGNED) } else { Ok(false) };
            };
            if stack_position(position) {
                if aligned(position, size) {
                    self.clear_cells(position / 8, size / 8, indent, state, emit)?;
                } else {
                    self.clear_bytes(position, size, indent, state, emit)?;
                }
            } else {
                self.frame_access(position, size, true, state)?;
                if let Some(emit) = emit {
                    emit.lines.push(format!("{indent}Vm.Intrinsic({});", args.join(", ")));
                }
                return Ok(true);
            }
        } else if args.len() == 5 && matches!(args[0], "\"copy_bytes\"" | "\"move_bytes\"") && args[1] == "0" {
            let (target, source) = (self.resolve(args[2], state), self.resolve(args[3], state));
            if target.is_none() && source.is_none() {
                return Ok(false);
            }
            let stack = |position: Option<i64>| position.filter(|p| stack_position(*p));
            let Some(size) = integer(args[4]).filter(|size| (1..=65536).contains(size)) else {
                // A dynamic size through a frame address is an unknown consumer of that address.
                return if stack(target).or(stack(source)).is_some() { Err(UNALIGNED) } else { Ok(false) };
            };
            let listed = value_list(args[3]).filter(|items| size == 8 * items.len() as i64);
            if let (Some(target), Some(source)) = (stack(target), stack(source)) {
                if args[0] == "\"copy_bytes\"" && target != source && (target - source).abs() < size {
                    return Err("overlapping copy_bytes on stack cells");
                }
                if aligned(target, size) && source % 8 == 0 {
                    self.copy_cells(source / 8, target / 8, size / 8, indent, state, emit)?;
                } else if target != source {
                    // Unaligned or partial: the source bytes are taken by value first, which is
                    // the memmove order for overlapping ranges.
                    let image = self.image(source, size, state)?;
                    self.copy_into_cells(args[0], target, size, &image, indent, state, emit)?;
                }
            } else if let Some(target) = stack(target).filter(|target| listed.is_none() || !aligned(*target, size)) {
                // Bytes arriving from frame or heap memory, or a partial block: the original
                // copy runs into a by-value image of the destination cells.
                let values = match (source, value_list(args[3])) {
                    (Some(position), _) => {
                        self.frame_access(position, size, false, state)?;
                        args[3].to_owned()
                    }
                    (None, Some(items)) => {
                        let mut values = Vec::new();
                        for item in items {
                            let value = self.rewrite_loads(item, state, emit)?;
                            self.check(&value, state)?;
                            values.push(value.into_owned());
                        }
                        format!("Vm.Address(new VmValues({}), 0)", values.join(", "))
                    }
                    (None, None) => {
                        let text = self.rewrite_loads(args[3], state, emit)?;
                        self.check(&text, state)?;
                        text.into_owned()
                    }
                };
                self.copy_into_cells(args[0], target, size, &values, indent, state, emit)?;
            } else if let Some(target) = stack(target) {
                let items = listed.ok_or(UNALIGNED)?;
                // Every value is evaluated before any cell is written.
                let mut names = Vec::new();
                for offset in 0..items.len() as i64 {
                    names.push(self.alias(target / 8 + offset)?);
                }
                let before = state.clone();
                let mut values = Vec::new();
                for item in &items {
                    values.push(self.rewrite_loads(item, &before, &mut None)?.into_owned());
                }
                for (earlier, (name, _)) in names.iter().enumerate() {
                    let reread = values[earlier + 1..]
                        .iter()
                        .any(|item| tokens(item).iter().any(|r| &item[r.clone()] == *name && !member(item, r)));
                    if reread && values[earlier] != *name {
                        return Err("block store reading a cell it overwrites");
                    }
                }
                for (item, (name, id)) in items.iter().zip(&names) {
                    let mut scratch = before.clone();
                    self.assign(None, Some(*id), name, None, item, indent, &mut scratch, emit)?;
                    // Effects of the value expression itself (frame writes, escapes) persist.
                    for (index, value) in scratch.iter().enumerate() {
                        if index == *id || *value != before[index] {
                            state[index] = *value;
                        }
                    }
                }
            } else {
                // The destination is frame or heap memory and the statement keeps its shape.
                let destination = match target {
                    Some(position) => {
                        self.frame_access(position, size, true, state)?;
                        args[2].to_owned()
                    }
                    None => {
                        let text = self.rewrite_loads(args[2], state, emit)?;
                        self.check(&text, state)?;
                        text.into_owned()
                    }
                };
                let values = match (stack(source), source, value_list(args[3])) {
                    (Some(source), _, _) => {
                        let (first, inner) = (source / 8, source % 8);
                        let mut names = Vec::new();
                        for offset in 0..(inner + size + 7) / 8 {
                            let (name, id) = self.alias(first + offset)?;
                            if !state[id].plain() {
                                return Err("address: stack address copied to memory");
                            }
                            names.push(name);
                        }
                        let values = format!("Vm.Address(new VmValues({}), 0)", names.join(", "));
                        if inner == 0 {
                            values
                        } else {
                            format!("byte_offset({values}, 0x{inner:X})")
                        }
                    }
                    (None, Some(position), _) => {
                        self.frame_access(position, size, false, state)?;
                        args[3].to_owned()
                    }
                    (None, None, Some(items)) => {
                        let mut values = Vec::new();
                        for item in items {
                            let value = self.rewrite_loads(item, state, emit)?;
                            self.check(&value, state)?;
                            values.push(value.into_owned());
                        }
                        format!("Vm.Address(new VmValues({}), 0)", values.join(", "))
                    }
                    (None, None, None) => {
                        let text = self.rewrite_loads(args[3], state, emit)?;
                        self.check(&text, state)?;
                        text.into_owned()
                    }
                };
                if let Some(emit) = emit {
                    emit.lines.push(format!("{indent}Vm.Intrinsic({}, 0, {destination}, {values}, {size});", args[0]));
                }
                if stack(source).is_none() {
                    return Ok(true);
                }
            }
        } else if args.len() == 7
            && args[0] == "\"address_field_hook\""
            && args[1] == "0"
            && self.parameters.is_empty()
            && self.callees.is_some_and(|c| c.assumptions().temporaries)
        {
            let Some(position) = self.resolve(args[5], state).filter(|p| stack_position(*p)) else {
                return Ok(false);
            };
            if self.resolve(args[2], state).is_some_and(stack_position) {
                return Ok(false);
            }
            let target = self.rewrite_loads(args[2], state, emit)?;
            self.check(&target, state)?;
            let value_addr = if args[6] == "0x1D0" {
                "Vm.Address(zero_slots(1), 0)".to_owned()
            } else {
                let Some(size) = integer(args[4]).filter(|s| (1..=65536).contains(s)) else {
                    return Ok(false);
                };
                self.image(position, size, state)?
            };
            if let Some(emit) = emit {
                emit.lines.push(format!(
                    "{indent}Vm.Intrinsic(\"address_field_hook\", 0, {target}, {}, {}, {value_addr}, {});",
                    args[3], args[4], args[6]
                ));
            }
        } else {
            return Ok(false);
        }
        if let Some(emit) = emit {
            emit.blocks += 1;
        }
        Ok(true)
    }

    /// Transfer function of one statement; with `emit`, also its rewritten text.
    fn step(&self, index: usize, state: &mut State, emit: &mut Option<&mut Emit>) -> Result<(), &'static str> {
        let line = &self.lines[index];
        let text = line.trim();
        if index == self.declaration {
            return Ok(());
        }
        // Fast path for structural/control statements that cannot reference any variable or array.
        if text.is_empty()
            || matches!(text, "{" | "}" | "return;")
            || text.starts_with("//")
            || text.starts_with('[')
            || (text.starts_with("L_") && text.ends_with(':') && identifier(&text[..text.len() - 1]))
            || text
                .strip_prefix("goto ")
                .and_then(|s| s.strip_suffix(';'))
                .is_some_and(|s| s.starts_with("L_") && identifier(s))
        {
            if let Some(emit) = emit {
                emit.lines.push(line.clone());
            }
            return Ok(());
        }
        let indent = &line[..line.len() - line.trim_start().len()];
        if text.starts_with("ref VmValue ") {
            if let Some(emit) = emit {
                match self.alias_line_cell.get(&index).and_then(|cell| self.aliases.get(cell)) {
                    Some((name, _)) => emit.lines.push(format!("{indent}VmValue {name} = default;")),
                    None => emit.lines.push(line.clone()),
                }
            }
            return Ok(());
        }
        if text.starts_with("Array.") {
            for (call, copy) in [("Array.Copy", true), ("Array.Clear", false)] {
                let Some(args) = statement_call(text, call).filter(|args| args.contains(&"stack")) else { continue };
                let numbers: Vec<Option<i64>> = args.iter().map(|arg| integer(arg)).collect();
                match (copy, args.as_slice(), numbers.as_slice()) {
                    (true, ["stack", _, "stack", _, _], [_, Some(from), _, Some(to), Some(cells)]) => {
                        self.copy_cells(*from, *to, *cells, indent, state, emit)?
                    }
                    (false, ["stack", _, _], [_, Some(cell), Some(cells)]) => {
                        self.clear_cells(*cell, *cells, indent, state, emit)?
                    }
                    _ => return Err("unsupported use of the stack array"),
                }
                if let Some(emit) = emit {
                    emit.blocks += 1;
                }
                return Ok(());
            }
        }
        if !self.parameters.is_empty() && text.starts_with("public static ") {
            // Summary mode: the signature names the parameters; it reads nothing.
            return Ok(());
        }
        if !self.parameters.is_empty() && text.starts_with("VmValue[] parameters = ") {
            // Summary mode: the array starts with the arguments, which the entry state already
            // gives to its cells. Anything but the emitter's exact declaration is not modelled.
            let names: Vec<&str> = self
                .parameters
                .iter()
                .filter_map(|id| self.ids.iter().find(|(_, known)| *known == id).map(|(name, _)| name.as_str()))
                .collect();
            if text != format!("VmValue[] parameters = new VmValue[] {{ {} }};", names.join(", ")) {
                return Err("unsupported parameters declaration");
            }
            if let Some(emit) = emit {
                emit.lines.push(line.clone());
            }
            return Ok(());
        }
        let has_paren = text.contains('(');
        if has_paren && self.callees.is_some() && self.bounded_call(index, text, indent, state, emit)? {
            return Ok(());
        }
        if has_paren && !self.effects.is_empty() && self.bounded_native(text, indent, state, emit)? {
            return Ok(());
        }
        if text.starts_with("Vm.Intrinsic(") {
            if let Some(args) = statement_call(text, "Vm.Intrinsic") {
                if self.block(&args, indent, state, emit)? {
                    return Ok(());
                }
            }
        }
        if text.starts_with("store_") {
            if let Some(kind) = text.strip_prefix("store_").and_then(|rest| rest.split_once('(')).map(|(kind, _)| kind) {
                if let Some(args) = statement_call(text, &format!("store_{kind}")).filter(|args| args.len() == 3) {
                    match (self.resolve(args[0], state), integer(args[1])) {
                        (Some(base), _) if stack_position(base) => {
                            return self.store(kind, base, args[1], args[2], indent, state, emit);
                        }
                        (Some(base), Some(offset)) if (0..1 << 20).contains(&offset) => {
                            // A bounded store through a frame address keeps its text.
                            let value = self.rewrite_loads(args[2], state, emit)?;
                            self.check(&value, state)?;
                            let bytes = width(kind).map_or(8, |(_, bytes)| bytes);
                            self.frame_access(base + offset, bytes, true, state)?;
                            if let Some(emit) = emit {
                                emit.lines.push(format!("{indent}store_{kind}({}, {}, {value});", args[0], args[1]));
                            }
                            return Ok(());
                        }
                        _ => {}
                    }
                }
            }
        }
        if text.contains(" = ") {
            if let Some((declared, target, value)) = assignment(text) {
                return self.assign(Some(index), self.id(target), target, declared, value, indent, state, emit);
            }
        }
        let rewritten = self.rewrite_loads(line, state, emit)?;
        if let std::borrow::Cow::Borrowed(raw) = &rewritten {
            if !raw.contains("load_")
                && !raw.contains("Vm.Intrinsic(\"bytes_equal\", 1, ")
                && !raw.contains("Vm.Intrinsic(\"box_from_address<")
            {
                let fc = self.line_check_cache[index].get_or_init(|| self.analyze_fast_check(raw));
                self.apply_fast_check(fc, state)?;
            } else {
                self.check(raw, state)?;
            }
        } else {
            self.check(&rewritten, state)?;
        }
        if let Some(emit) = emit {
            emit.lines.push(rewritten.into_owned());
        }
        Ok(())
    }

    /// One statement plus the frame rule: a frame cell may hold a stack address only while no
    /// frame address has reached an unknown consumer, on any path into or out of the statement.
    fn checked_step(&self, index: usize, state: &mut State, emit: &mut Option<&mut Emit>) -> Result<(), &'static str> {
        self.step(index, state, emit)?;
        if state[self.escape] == Val::Conflict && self.frame_sroa.values().any(|id| symbolic(state[*id])) {
            // Summaries never rely on assumptions: only a rewrite of the listing itself may.
            let assumed = self.parameters.is_empty()
                && self.callees.is_some_and(|callees| callees.assumptions().scratch_cells)
                && !self.frame_sroa.values().any(|id| matches!(state[*id], Val::Ptr(p) if param_of(p).is_some()));
            if !assumed {
                return Err(SPILL);
            }
        }
        Ok(())
    }

    fn successors(&self) -> Result<Vec<Vec<usize>>, &'static str> {
        let labels: HashMap<&str, usize> = self
            .lines
            .iter()
            .enumerate()
            .filter_map(|(i, l)| {
                l.trim().strip_suffix(':').filter(|s| s.starts_with("L_") && identifier(s)).map(|s| (s, i))
            })
            .collect();
        let mut result = vec![Vec::new(); self.lines.len()];
        for (index, line) in self.lines.iter().enumerate() {
            let text = line.trim();
            let spans = tokens(line);
            for (at, span) in spans.iter().enumerate() {
                if &line[span.clone()] == "goto" && !member(line, span) {
                    let target = spans.get(at + 1).map(|r| &line[r.clone()]).ok_or("goto without a label")?;
                    result[index].push(*labels.get(target).ok_or("goto without a label")?);
                }
            }
            if index + 1 < self.lines.len()
                && !text.starts_with("goto ")
                && !super::stack_lift::begins_with_keyword(text, "return")
                && !text.starts_with("throw ")
            {
                result[index].push(index + 1);
            }
        }
        Ok(result)
    }

    /// Partition statements into maximal straight-line basic blocks and solve to a fixed point
    /// using dirty-block tracking, avoiding per-statement State clones and redundant re-evaluations.
    fn solve_blocks(&self) -> Result<(Vec<Range<usize>>, Vec<Option<State>>), &'static str> {
        let count = self.lines.len();
        if count.saturating_mul(self.ids.len() + 1) > MAX_STATE_CELLS {
            return Err("function too large for the stack cell proof");
        }
        let successors = self.successors()?;
        let mut entry = vec![Val::unknown(); self.ids.len() + 1];
        for id in self.cells.keys() {
            // A fresh array: every cell starts as zero.
            entry[*id] = Val::constant(0);
        }
        // Summary mode: each parameter, and its cell in the `parameters` array, holds the
        // pointer the caller passed.
        for (index, id) in self.parameters.iter().enumerate() {
            entry[*id] = Val::Ptr(param_center(index));
        }
        if let Some(base) = self.arrays.get("parameters").filter(|_| !self.parameters.is_empty()) {
            for (position, id) in &self.frame_sroa {
                let index = (position - base) / 8;
                if position / FRAME_BASE == base / FRAME_BASE && (index as usize) < self.parameters.len() {
                    entry[*id] = Val::Ptr(param_center(index as usize));
                }
            }
        }
        let survey = self.parameters.is_empty() && std::env::var_os("SC_CELL_SITES").is_some();
        if survey {
            let input = self.solve_survey(entry, &successors)?;
            let blocks = (0..count).map(|i| i..i + 1).collect();
            return Ok((blocks, input));
        }
        if count == 0 {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut in_degree = vec![0u32; count];
        for succs in &successors {
            for &next in succs {
                in_degree[next] += 1;
            }
        }
        let mut block_of = vec![0usize; count];
        let mut blocks: Vec<Range<usize>> = Vec::new();
        let mut start = 0;
        for i in 1..count {
            let is_leader = in_degree[i] != 1 || successors[i - 1].as_slice() != [i];
            if is_leader {
                let bid = blocks.len();
                blocks.push(start..i);
                for slot in &mut block_of[start..i] {
                    *slot = bid;
                }
                start = i;
            }
        }
        let last_bid = blocks.len();
        blocks.push(start..count);
        for slot in &mut block_of[start..count] {
            *slot = last_bid;
        }
        let nblocks = blocks.len();
        let block_succs: Vec<Vec<usize>> = blocks
            .iter()
            .map(|range| successors[range.end - 1].iter().map(|&next| block_of[next]).collect())
            .collect();
        let mut block_in: Vec<Option<State>> = vec![None; nblocks];
        block_in[0] = Some(entry);
        let mut dirty = vec![false; nblocks];
        dirty[0] = true;
        let mut rounds = 0;
        let switch = if self.frame { "SC_FRAME_CELL_STATS" } else { "SC_STACK_CELL_STATS" };
        let label = if self.frame { "frame-cells-site" } else { "stack-cells-site" };
        loop {
            let mut changed = false;
            for b in 0..nblocks {
                if !dirty[b] {
                    continue;
                }
                dirty[b] = false;
                let Some(mut state) = block_in[b].clone() else { continue };
                for index in blocks[b].clone() {
                    if let Err(reason) = self.checked_step(index, &mut state, &mut None) {
                        if self.parameters.is_empty() && std::env::var_os(switch).is_some() {
                            eprintln!("{label}\t{reason}\t{}", self.lines[index].trim());
                        }
                        return Err(reason);
                    }
                }
                for &next_b in &block_succs[b] {
                    match &mut block_in[next_b] {
                        Some(known) => {
                            let mut next_changed = false;
                            for (old, new) in known.iter_mut().zip(&state) {
                                let joined = old.join(*new);
                                next_changed |= joined != *old;
                                *old = joined;
                            }
                            if next_changed {
                                dirty[next_b] = true;
                                changed = true;
                            }
                        }
                        empty => {
                            *empty = Some(state.clone());
                            dirty[next_b] = true;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
            rounds += 1;
            if rounds > MAX_ROUNDS {
                return Err("stack cell proof did not converge");
            }
        }
        Ok((blocks, block_in))
    }

    /// Statement-level survey fallback used only when `SC_CELL_SITES` is set.
    fn solve_survey(&self, entry: State, successors: &[Vec<usize>]) -> Result<Vec<Option<State>>, &'static str> {
        let count = self.lines.len();
        let mut input: Vec<Option<State>> = vec![None; count];
        input[0] = Some(entry);
        let mut rounds = 0;
        let mut refusals: BTreeMap<usize, &'static str> = BTreeMap::new();
        let mut frame_escapes: BTreeSet<usize> = BTreeSet::new();
        loop {
            let mut changed = false;
            for index in 0..count {
                let Some(mut state) = input[index].clone() else { continue };
                let before = state.clone();
                // List every statement that lets a frame address reach an unknown consumer.
                let mut probe = state.clone();
                probe[self.escape] = Val::unknown();
                if self.step(index, &mut probe, &mut None).is_ok() && probe[self.escape] == Val::Conflict {
                    frame_escapes.insert(index);
                }
                if let Err(reason) = self.checked_step(index, &mut state, &mut None) {
                    refusals.insert(index, reason);
                    state = before;
                    if let Some(id) = assignment(self.lines[index].trim()).and_then(|(_, target, _)| self.id(target)) {
                        state[id] = Val::unknown();
                    }
                }
                for &next in &successors[index] {
                    match &mut input[next] {
                        Some(known) => {
                            for (old, new) in known.iter_mut().zip(&state) {
                                let joined = old.join(*new);
                                changed |= joined != *old;
                                *old = joined;
                            }
                        }
                        empty => {
                            *empty = Some(state.clone());
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
            rounds += 1;
            if rounds > MAX_ROUNDS {
                return Err("stack cell proof did not converge");
            }
        }
        self.report_survey(&refusals, &frame_escapes, count)?;
        Ok(input)
    }

    /// Diagnostic only (`SC_CELL_SITES`): print every refusing statement, then refuse.
    fn report_survey(
        &self,
        refusals: &BTreeMap<usize, &'static str>,
        frame_escapes: &BTreeSet<usize>,
        count: usize,
    ) -> Result<(), &'static str> {
        if let Some((_, reason)) = refusals.iter().next() {
            let label = if self.frame { "frame-cells-all" } else { "stack-cells-all" };
            let context = SURVEY_CONTEXT.with(|context| context.borrow().clone());
            let mut report = format!("{label}-begin\t{context}\t{count}\t{}\n", refusals.len());
            for (index, reason) in refusals {
                report.push_str(&format!("{label}\t{context}\t{reason}\t{}\n", self.lines[*index].trim()));
            }
            if refusals.values().any(|reason| *reason == SPILL) {
                for index in frame_escapes {
                    report.push_str(&format!("{label}\t{context}\tframe-escape\t{}\n", self.lines[*index].trim()));
                }
            }
            eprint!("{report}");
            return Err(reason);
        }
        Ok(())
    }

    /// Summary mode: what this function does through each parameter if it is a pointer.
    fn summary(self) -> Result<Vec<Use>, &'static str> {
        let (blocks, block_in) = self.solve_blocks()?;
        self.recording.set(true);
        for (range, state) in blocks.into_iter().zip(block_in) {
            if let Some(mut state) = state {
                for index in range {
                    self.checked_step(index, &mut state, &mut None)?;
                }
            }
        }
        Ok(self
            .record
            .borrow()
            .iter()
            .map(|entry| match (entry.escaped, entry.range) {
                (true, _) => Use::Unbounded,
                (false, None) => Use::Bounded { lo: 0, hi: 0, reads: false, writes: false },
                (false, Some((lo, hi))) => Use::Bounded { lo, hi, reads: entry.reads, writes: entry.writes },
            })
            .collect())
    }

    fn rewrite(self, definitions: &mut Definitions) -> Result<(Vec<String>, Outcome), &'static str> {
        let (blocks, block_in) = self.solve_blocks()?;
        let mut emit = Emit::default();
        for (range, state) in blocks.into_iter().zip(block_in) {
            match state {
                Some(mut state) => {
                    for index in range {
                        self.checked_step(index, &mut state, &mut Some(&mut emit))?;
                    }
                }
                None => {
                    for index in range {
                        let line = &self.lines[index];
                        // Unreachable statement: kept unless it names the array, which no longer exists.
                        if tokens(line).iter().any(|r| &line[r.clone()] == "stack" && !member(line, r)) {
                            if let Some((Some(kind), target, _)) = assignment(line.trim()) {
                                let indent = &line[..line.len() - line.trim_start().len()];
                                emit.lines.push(format!("{indent}{kind} {target} = default;"));
                            }
                        } else {
                            emit.lines.push(line.clone());
                        }
                    }
                }
            }
        }
        if emit.lines.iter().any(|line| tokens(line).iter().any(|r| &line[r.clone()] == "stack" && !member(line, r))) {
            return Err("unsupported use of the stack array");
        }
        definitions.loads.extend(emit.used_loads);
        definitions.stores.extend(emit.used_stores);
        definitions.clears |= emit.used_clear;
        let outcome = Outcome::Recovered {
            addresses: emit.addresses,
            stores: emit.stores,
            loads: emit.loads,
            blocks: emit.blocks,
        };
        Ok((emit.lines, outcome))
    }

    /// Discover which cells of the prepared frame array (`stack`) must stay array-backed so
    /// the remaining cells can be promoted to plain locals by `recover_prepared`.
    fn discover_kept(&self) -> Result<HashSet<i64>, &'static str> {
        let Some(&max_cell_i64) = self.aliases.keys().max() else {
            return Err("no frame aliases");
        };
        if max_cell_i64 < 0 || max_cell_i64 > 16383 {
            return Err("frame array too large for partial scalarization");
        }
        let max_cell = max_cell_i64 as usize;
        let count = self.lines.len();
        if count == 0 || count.saturating_mul(self.ids.len() + 1) > MAX_STATE_CELLS {
            return Err("function too large for partial frame analysis");
        }

        // Union-find linking cells accessed together by any bounded multi-cell operation.
        let mut parent: Vec<usize> = (0..=max_cell).collect();
        fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        let uf_union_range = |parent: &mut [usize], lo: i64, hi: i64| {
            let lo = lo.max(0) as usize;
            let hi = (hi.min(max_cell_i64)).max(0) as usize;
            if lo < hi && lo <= max_cell {
                let root = uf_find(parent, lo);
                for c in (lo + 1)..=hi {
                    let rc = uf_find(parent, c);
                    parent[rc] = root;
                }
            }
        };

        // Collect every literal `Vm.Address(stack, c)` start cell; reject dynamic stack indices.
        let mut addressed_starts: HashSet<i64> = HashSet::new();
        for line in self.lines {
            let mut from = 0;
            while let Some(found) = line[from..].find("Vm.Address(") {
                let open = from + found + "Vm.Address".len();
                from = open;
                let Some((_, args)) = arguments(line, open) else { continue };
                if args.len() == 2 && &line[args[0].clone()] == "stack" {
                    let Some(c) = integer(&line[args[1].clone()]) else {
                        return Err("dynamic frame address");
                    };
                    addressed_starts.insert(c);
                }
            }
        }

        let successors = self.successors()?;
        let mut in_degree = vec![0u32; count];
        for succs in &successors {
            for &next in succs {
                in_degree[next] += 1;
            }
        }
        let mut block_of = vec![0usize; count];
        let mut blocks: Vec<Range<usize>> = Vec::new();
        let mut start = 0;
        for i in 1..count {
            let is_leader = in_degree[i] != 1 || successors[i - 1].as_slice() != [i];
            if is_leader {
                let bid = blocks.len();
                blocks.push(start..i);
                for slot in &mut block_of[start..i] {
                    *slot = bid;
                }
                start = i;
            }
        }
        let last_bid = blocks.len();
        blocks.push(start..count);
        for slot in &mut block_of[start..count] {
            *slot = last_bid;
        }
        let nblocks = blocks.len();
        let block_succs: Vec<Vec<usize>> = blocks
            .iter()
            .map(|range| successors[range.end - 1].iter().map(|&next| block_of[next]).collect())
            .collect();

        let mut entry = vec![Val::unknown(); self.ids.len() + 1];
        for id in self.cells.keys() {
            entry[*id] = Val::constant(0);
        }
        let mut block_in: Vec<Option<State>> = vec![None; nblocks];
        block_in[0] = Some(entry);
        let mut dirty = vec![false; nblocks];
        dirty[0] = true;

        // Flow-insensitive stack-cell origins per variable id (sound superset for Val::Conflict).
        let mut var_origins: Vec<HashSet<i64>> = vec![HashSet::new(); self.ids.len() + 1];
        let mut escaped: HashSet<i64> = HashSet::new();
        let mut rounds = 0;

        loop {
            let mut changed = false;
            for b in 0..nblocks {
                if !dirty[b] {
                    continue;
                }
                dirty[b] = false;
                let Some(mut state) = block_in[b].clone() else { continue };
                for index in blocks[b].clone() {
                    let line = &self.lines[index];
                    let text = line.trim();
                    // Union cells covered together by bounded operations before stepping.
                    self.record_cell_unions(text, &state, &mut parent, &uf_union_range);
                    let before = state.clone();
                    match self.checked_step(index, &mut state, &mut None) {
                        Ok(()) => {
                            for (id, &val) in state.iter().enumerate() {
                                if let Val::Ptr(pos) = val {
                                    if stack_position(pos) {
                                        var_origins[id].insert(pos / 8);
                                    }
                                }
                            }
                            if let Some((_, target, value)) = assignment(text) {
                                if let Some(tid) = self.id(target) {
                                    if state[tid] == Val::Conflict {
                                        for span in tokens(value) {
                                            if !member(value, &span) {
                                                if let Some(sid) = self.id(&value[span]) {
                                                    if sid != tid {
                                                        let src: Vec<i64> =
                                                            var_origins[sid].iter().copied().collect();
                                                        var_origins[tid].extend(src);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Err(reason) => {
                            // Record every stack cell whose address participated in the refused line.
                            let mut any_found = false;
                            let mut from = 0;
                            while let Some(found) = line[from..].find("Vm.Address(") {
                                let open = from + found + "Vm.Address".len();
                                from = open;
                                if let Some((_, args)) = arguments(line, open) {
                                    if args.len() == 2 && &line[args[0].clone()] == "stack" {
                                        if let Some(c) = integer(&line[args[1].clone()]) {
                                            escaped.insert(c);
                                            any_found = true;
                                        }
                                    }
                                }
                            }
                            for span in tokens(line) {
                                if member(line, &span) {
                                    continue;
                                }
                                let tok = &line[span.clone()];
                                if tok == "stack" {
                                    let is_addr = line[..span.start].trim_end().ends_with("Vm.Address(");
                                    if !is_addr {
                                        return Err(reason);
                                    }
                                    continue;
                                }
                                if let Some(id) = self.id(tok) {
                                    match before[id] {
                                        Val::Ptr(pos) if stack_position(pos) => {
                                            escaped.insert(pos / 8);
                                            any_found = true;
                                        }
                                        Val::Conflict => {
                                            if !var_origins[id].is_empty() {
                                                escaped.extend(var_origins[id].iter().copied());
                                                any_found = true;
                                            }
                                        }
                                        _ => {}
                                    }
                                    if let Some(&cell) = self.cells.get(&id) {
                                        if matches!(
                                            reason,
                                            "stack cell passed by reference or mutated in place"
                                                | "partial overwrite of a stack address"
                                                | "reference store over a stack address"
                                                | "address: stack address copied to memory"
                                                | "address: stack address in a buffer passed to a call"
                                                | "address: stack address stored as a reference"
                                                | "native output over a stack address"
                                                | "call result assigned to a cell of its own argument buffer"
                                                | "native result assigned to its own output cell"
                                        ) {
                                            escaped.insert(cell);
                                            any_found = true;
                                        }
                                    }
                                }
                            }
                            if !any_found {
                                return Err(reason);
                            }
                            state = before;
                            if let Some((_, target, _)) = assignment(text) {
                                if let Some(tid) = self.id(target) {
                                    state[tid] = Val::unknown();
                                }
                            }
                        }
                    }
                }
                for &next_b in &block_succs[b] {
                    match &mut block_in[next_b] {
                        Some(known) => {
                            let mut next_changed = false;
                            for (id, (old, new)) in known.iter_mut().zip(&state).enumerate() {
                                let joined = old.join(*new);
                                if joined != *old {
                                    if let Val::Ptr(pos) = *old {
                                        if stack_position(pos) {
                                            var_origins[id].insert(pos / 8);
                                        }
                                    }
                                    if let Val::Ptr(pos) = *new {
                                        if stack_position(pos) {
                                            var_origins[id].insert(pos / 8);
                                        }
                                    }
                                    *old = joined;
                                    next_changed = true;
                                }
                            }
                            if next_changed {
                                dirty[next_b] = true;
                                changed = true;
                            }
                        }
                        empty => {
                            *empty = Some(state.clone());
                            dirty[next_b] = true;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
            rounds += 1;
            if rounds > MAX_ROUNDS {
                return Err("partial frame analysis did not converge");
            }
        }

        if escaped.is_empty() {
            return Err("no partial escape cells");
        }

        // Trailing multi-cell struct protection: detect cells with a dangling direct write
        // (never directly read afterwards -> likely an input field of a struct starting earlier)
        // or a direct read without any prior direct write (likely an output field written via pointer).
        let ncells = max_cell + 1;
        let words = ncells.div_ceil(64).max(1);
        let mut line_def: Vec<Option<usize>> = vec![None; count];
        let mut line_uses: Vec<Vec<usize>> = vec![Vec::new(); count];
        for (index, line) in self.lines.iter().enumerate() {
            if index == self.declaration || self.alias_line_cell.contains_key(&index) {
                continue;
            }
            let text = line.trim();
            let assign = assignment(text);
            let def_target = assign.and_then(|(_, target, _)| {
                let id = self.id(target)?;
                let &cell = self.cells.get(&id)?;
                Some((target, cell as usize))
            });
            if let Some((_, c)) = def_target {
                line_def[index] = Some(c);
            }
            let rhs_text = assign.map_or(text, |(_, _, v)| v);
            for span in tokens(rhs_text) {
                if member(rhs_text, &span) {
                    continue;
                }
                if let Some(id) = self.id(&rhs_text[span]) {
                    if let Some(&cell) = self.cells.get(&id) {
                        line_uses[index].push(cell as usize);
                    }
                }
            }
        }

        // 1. Backward liveness of direct alias reads -> dangling_write[c].
        let mut block_preds: Vec<Vec<usize>> = vec![Vec::new(); nblocks];
        for (b, succs) in block_succs.iter().enumerate() {
            for &next_b in succs {
                block_preds[next_b].push(b);
            }
        }
        let mut b_use = vec![0u64; nblocks * words];
        let mut b_def = vec![0u64; nblocks * words];
        for (b, range) in blocks.iter().enumerate() {
            let off = b * words;
            for i in range.clone() {
                for &c in &line_uses[i] {
                    if b_def[off + c / 64] & (1 << (c % 64)) == 0 {
                        b_use[off + c / 64] |= 1 << (c % 64);
                    }
                }
                if let Some(c) = line_def[i] {
                    b_def[off + c / 64] |= 1 << (c % 64);
                }
            }
        }
        let mut live_in = vec![0u64; nblocks * words];
        let mut live_out = vec![0u64; nblocks * words];
        let mut queue: std::collections::VecDeque<usize> = (0..nblocks).rev().collect();
        let mut queued = vec![true; nblocks];
        let mut out_buf = vec![0u64; words];
        let mut in_buf = vec![0u64; words];
        while let Some(b) = queue.pop_front() {
            queued[b] = false;
            out_buf.fill(0);
            for &next_b in &block_succs[b] {
                let n_off = next_b * words;
                for w in 0..words {
                    out_buf[w] |= live_in[n_off + w];
                }
            }
            let off = b * words;
            for w in 0..words {
                in_buf[w] = (out_buf[w] & !b_def[off + w]) | b_use[off + w];
            }
            live_out[off..off + words].copy_from_slice(&out_buf);
            if in_buf.as_slice() != &live_in[off..off + words] {
                live_in[off..off + words].copy_from_slice(&in_buf);
                for &pred in &block_preds[b] {
                    if !queued[pred] {
                        queued[pred] = true;
                        queue.push_back(pred);
                    }
                }
            }
        }
        let mut dangling_write = vec![false; ncells];
        let mut live = vec![0u64; words];
        for (b, range) in blocks.iter().enumerate() {
            let off = b * words;
            live.copy_from_slice(&live_out[off..off + words]);
            for i in range.clone().rev() {
                if let Some(c) = line_def[i] {
                    if live[c / 64] & (1 << (c % 64)) == 0 {
                        dangling_write[c] = true;
                    }
                    live[c / 64] &= !(1 << (c % 64));
                }
                for &c in &line_uses[i] {
                    live[c / 64] |= 1 << (c % 64);
                }
            }
        }

        // 2. Forward may-be-unwritten -> unwritten_read[c].
        let mut uninit_in = vec![0u64; nblocks * words];
        let mut uninit_out = vec![0u64; nblocks * words];
        for w in 0..words {
            uninit_in[w] = u64::MAX;
        }
        let mut fqueue: std::collections::VecDeque<usize> = std::collections::VecDeque::from([0]);
        let mut fqueued = vec![false; nblocks];
        fqueued[0] = true;
        let mut cur = vec![0u64; words];
        while let Some(b) = fqueue.pop_front() {
            fqueued[b] = false;
            let off = b * words;
            for w in 0..words {
                cur[w] = uninit_in[off + w] & !b_def[off + w];
            }
            if cur.as_slice() != &uninit_out[off..off + words] {
                uninit_out[off..off + words].copy_from_slice(&cur);
                for &next_b in &block_succs[b] {
                    let n_off = next_b * words;
                    let mut changed = false;
                    for w in 0..words {
                        let merged = uninit_in[n_off + w] | cur[w];
                        if merged != uninit_in[n_off + w] {
                            uninit_in[n_off + w] = merged;
                            changed = true;
                        }
                    }
                    if changed && !fqueued[next_b] {
                        fqueued[next_b] = true;
                        fqueue.push_back(next_b);
                    }
                }
            }
        }
        let mut unwritten_read = vec![false; ncells];
        for (b, range) in blocks.iter().enumerate() {
            let off = b * words;
            cur.copy_from_slice(&uninit_in[off..off + words]);
            for i in range.clone() {
                for &c in &line_uses[i] {
                    if cur[c / 64] & (1 << (c % 64)) != 0 {
                        unwritten_read[c] = true;
                    }
                }
                if let Some(c) = line_def[i] {
                    cur[c / 64] &= !(1 << (c % 64));
                }
            }
        }

        let mut kept: HashSet<i64> = escaped.clone();
        let mut sorted_escaped: Vec<i64> = escaped.into_iter().collect();
        sorted_escaped.sort_unstable();
        for c in sorted_escaped {
            for j in (c + 1)..=max_cell_i64 {
                if addressed_starts.contains(&j) {
                    break;
                }
                let ju = j as usize;
                if dangling_write[ju] || unwritten_read[ju] {
                    kept.insert(j);
                } else {
                    break;
                }
            }
        }
        let kept_roots: HashSet<usize> = kept
            .iter()
            .filter_map(|&c| (0..=max_cell_i64).contains(&c).then(|| uf_find(&mut parent, c as usize)))
            .collect();
        for c in 0..=max_cell {
            if kept_roots.contains(&uf_find(&mut parent, c)) {
                kept.insert(c as i64);
            }
        }
        Ok(kept)
    }

    fn record_cell_unions(
        &self,
        text: &str,
        state: &State,
        parent: &mut [usize],
        union_range: &impl Fn(&mut [usize], i64, i64),
    ) {
        if text.starts_with("Array.") {
            if let Some(args) = statement_call(text, "Array.Clear").filter(|a| a.len() == 3 && a[0] == "stack") {
                if let (Some(c), Some(n)) = (integer(args[1]), integer(args[2])) {
                    if n > 1 {
                        union_range(parent, c, c + n - 1);
                    }
                }
            } else if let Some(args) = statement_call(text, "Array.Copy").filter(|a| a.len() == 5) {
                if let Some(n) = integer(args[4]).filter(|&n| n > 1) {
                    if args[0] == "stack" {
                        if let Some(c) = integer(args[1]) {
                            union_range(parent, c, c + n - 1);
                        }
                    }
                    if args[2] == "stack" {
                        if let Some(c) = integer(args[3]) {
                            union_range(parent, c, c + n - 1);
                        }
                    }
                }
            }
            return;
        }
        if text.starts_with("Vm.Intrinsic(") {
            if let Some(args) = statement_call(text, "Vm.Intrinsic") {
                if args.len() == 4 && args[0] == "\"clear_bytes\"" && args[1] == "0" {
                    if let (Some(pos), Some(size)) =
                        (self.resolve(args[2], state).filter(|p| stack_position(*p)), integer(args[3]))
                    {
                        if size > 0 {
                            union_range(parent, pos / 8, (pos + size - 1) / 8);
                        }
                    }
                } else if args.len() == 5 && matches!(args[0], "\"copy_bytes\"" | "\"move_bytes\"") && args[1] == "0" {
                    if let Some(size) = integer(args[4]).filter(|&s| s > 0) {
                        for arg in [args[2], args[3]] {
                            if let Some(pos) = self.resolve(arg, state).filter(|p| stack_position(*p)) {
                                union_range(parent, pos / 8, (pos + size - 1) / 8);
                            }
                        }
                    }
                }
            }
        }
        if text.starts_with("store_") {
            if let Some(kind) = text.strip_prefix("store_").and_then(|r| r.split_once('(')).map(|(k, _)| k) {
                if let Some(args) = statement_call(text, &format!("store_{kind}")).filter(|a| a.len() == 3) {
                    if let (Some(base), Some(off)) =
                        (self.resolve(args[0], state).filter(|p| stack_position(*p)), integer(args[1]))
                    {
                        let bytes = width(kind).map_or(8, |(_, b)| b);
                        let end = base.saturating_add(off).saturating_add(bytes - 1);
                        union_range(parent, base / 8, end / 8);
                    }
                }
            }
        }
        if text.contains("load_") {
            for span in tokens(text) {
                if text[span.clone()].starts_with("load_") && text[span.end..].starts_with('(') && !member(text, &span) {
                    if let Some((_, args)) = arguments(text, span.end) {
                        if args.len() == 2 {
                            if let (Some(base), Some(off)) = (
                                self.resolve(&text[args[0].clone()], state).filter(|p| stack_position(*p)),
                                integer(&text[args[1].clone()]),
                            ) {
                                let bytes = width(&text[span.start + "load_".len()..span.end]).map_or(8, |(_, b)| b);
                                let end = base.saturating_add(off).saturating_add(bytes - 1);
                                union_range(parent, base / 8, end / 8);
                            }
                        }
                    }
                }
            }
        }
        if text.contains("Vm.Intrinsic(\"bytes_equal\", 1, ") {
            let mut from = 0;
            while let Some(found) = text[from..].find("Vm.Intrinsic(\"bytes_equal\", 1, ") {
                let open = from + found + "Vm.Intrinsic".len();
                from = open;
                if let Some((_, args)) = arguments(text, open) {
                    if args.len() == 5 {
                        if let Some(size) = integer(&text[args[4].clone()]).filter(|&s| s > 0) {
                            for idx in [2, 3] {
                                if let Some(pos) =
                                    self.resolve(&text[args[idx].clone()], state).filter(|p| stack_position(*p))
                                {
                                    union_range(parent, pos / 8, (pos + size - 1) / 8);
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(callees) = self.callees {
            if text.contains("Vm.Intrinsic(\"box_from_address<") {
                let mut from = 0;
                while let Some(found) = text[from..].find("Vm.Intrinsic(\"box_from_address<") {
                    let open = from + found + "Vm.Intrinsic".len();
                    from = open;
                    if let Some((_, args)) = arguments(text, open) {
                        if args.len() == 3 && &text[args[1].clone()] == "1" {
                            if let Some(size) = text[args[0].clone()]
                                .strip_prefix("\"box_from_address<")
                                .and_then(|s| s.strip_suffix(">\""))
                                .and_then(|n| callees.type_size(n))
                            {
                                if let Some(pos) =
                                    self.resolve(&text[args[2].clone()], state).filter(|p| stack_position(*p))
                                {
                                    union_range(parent, pos / 8, (pos + size - 1) / 8);
                                }
                            }
                        }
                    }
                }
            }
            if let Some(site) = CallSite::parse(text) {
                let uses = match site.callee {
                    Callee::Script(p, pc) => callees.script(p, pc, site.args.len()),
                    Callee::Local(n) => callees.local(n, site.args.len()),
                    Callee::Native(n) => callees.native(n, site.args.len()),
                    Callee::Builtin(ty, m) => callees.builtin(ty, m, site.args.len()),
                    Callee::Opaque => None,
                };
                if let Some(uses) = uses.filter(|u| u.len() == site.args.len()) {
                    for (arg, &u) in site.args.iter().zip(uses.iter()) {
                        if let Use::Bounded { lo, hi, .. } = u {
                            if 0 <= lo && lo <= hi && hi <= 1 << 16 {
                                if let Some(pos) = self.resolve(arg, state).filter(|p| stack_position(*p)) {
                                    let end = pos + if hi == lo { lo + 8 } else { hi } - 1;
                                    union_range(parent, pos / 8, end / 8);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// `locals[3]` and its alias `local_3` are one storage location. Use the alias everywhere, so
/// that a frame cell has a single name; declarations are left alone.
pub(super) fn normalize(lines: &[String]) -> Vec<String> {
    let mut aliases: HashMap<(String, i64), String> = HashMap::new();
    for line in lines {
        let Some(rest) = line.trim().strip_prefix("ref VmValue ") else { continue };
        let Some((name, target)) = rest.strip_suffix(';').and_then(|s| s.split_once(" = ref ")) else { continue };
        let Some((array, cell)) = target.strip_suffix(']').and_then(|s| s.split_once('[')) else { continue };
        if let (true, Some(cell)) = (identifier(array) && array != "stack", integer(cell)) {
            aliases.entry((array.to_owned(), cell)).or_insert_with(|| name.to_owned());
        }
    }
    let rename = |line: &String| {
        if aliases.is_empty() || line.trim_start().starts_with("ref ") {
            return line.clone();
        }
        let mut text = line.clone();
        for span in tokens(line).into_iter().rev() {
            if member(line, &span) || !line[span.end..].starts_with('[') {
                continue;
            }
            let Some(close) = line[span.end..].find(']') else { continue };
            let Some(cell) = integer(&line[span.end + 1..span.end + close]) else { continue };
            if let Some(name) = aliases.get(&(line[span.clone()].to_owned(), cell)) {
                text.replace_range(span.start..span.end + close + 1, name);
            }
        }
        text
    };
    lines.iter().map(rename).collect()
}

/// Rewrite one flat function's prepared frame array partially: discover which cells must stay
/// in the backing array because their address reaches an un-summarized consumer, crosses a cell
/// boundary, or shares a multi-cell aggregate with an escaping cell.
pub(super) fn discover_kept_cells(
    lines: &[String],
    effects: &[NativeOutputEffect],
    callees: Option<&dyn Callees>,
) -> Result<HashSet<i64>, &'static str> {
    let Some(model) = Model::new(lines, true, effects, callees, None)? else {
        return Err("no private array declaration");
    };
    model.discover_kept()
}

/// The same proof for a private frame array that `frame_sroa` has renamed to `stack`.
pub(super) fn recover_prepared(
    lines: &[String],
    effects: &[NativeOutputEffect],
    callees: Option<&dyn Callees>,
    definitions: &mut Definitions,
) -> Result<(Vec<String>, Outcome), &'static str> {
    match Model::new(lines, true, effects, callees, None)? {
        Some(model) => model.rewrite(definitions),
        None => Err("no private array declaration"),
    }
}

/// Rewrite one flat function. The input is returned unchanged unless the complete proof holds.
#[cfg(test)]
pub(super) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> (Vec<String>, Outcome) {
    recover_with_effects(lines, &[], None, definitions)
}

/// What the flat function `lines` does through each of its `parameters` when the caller passes
/// a pointer there. Any statement the proof refuses makes every parameter `Unbounded`.
pub(super) fn summarize(
    lines: &[String],
    parameters: &[String],
    effects: &[NativeOutputEffect],
    callees: Option<&dyn Callees>,
) -> Vec<Use> {
    let normalized = normalize(lines);
    let summary = match Model::new(&normalized, false, effects, callees, Some(parameters)) {
        Ok(Some(model)) => model.summary(),
        _ => Err("no model"),
    };
    if let (Err(reason), true) = (&summary, std::env::var_os("SC_MODREF_DEBUG").is_some()) {
        eprintln!("modref-refused\t{reason}\n{}", lines.join("\n"));
    }
    summary.unwrap_or_else(|_| vec![Use::Unbounded; parameters.len()])
}

/// `recover` with executable-proven native output contracts (see `Model::bounded_native`).
pub(super) fn recover_with_effects(
    lines: Vec<String>,
    effects: &[NativeOutputEffect],
    callees: Option<&dyn Callees>,
    definitions: &mut Definitions,
) -> (Vec<String>, Outcome) {
    if !lines.iter().any(|line| line.trim() == DECLARATION) {
        return (lines, Outcome::Skipped);
    }
    let normalized = normalize(&lines);
    let result = match Model::new(&normalized, false, effects, callees, None) {
        Ok(None) => return (lines, Outcome::Skipped),
        Ok(Some(model)) => model.rewrite(definitions),
        Err(reason) => Err(reason),
    };
    match result {
        Ok(result) => result,
        Err(reason) => (lines, Outcome::Refused(reason)),
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    fn transform(source: &str) -> (String, Outcome, Definitions) {
        let mut definitions = Definitions::default();
        let (lines, outcome) = recover(source.lines().map(str::to_owned).collect(), &mut definitions);
        (lines.join("\n"), outcome, definitions)
    }
    fn run(source: &str) -> (String, Outcome) {
        let (text, outcome, _) = transform(source);
        (text, outcome)
    }
    /// `cells` are array-backed aliases, `scalars` plain locals with the same naming.
    fn frame(cells: &[usize], scalars: &[usize], body: &str) -> String {
        let mut text = "VmValue[] stack = new VmValue[16384];\n".to_owned();
        for cell in cells {
            text.push_str(&format!("ref VmValue slot_{cell} = ref stack[{cell}];\n"));
        }
        for scalar in scalars {
            text.push_str(&format!("VmValue slot_{scalar} = default;\n"));
        }
        text + body
    }
    /// `INSERT 1,2` at `cell` followed by a narrow store through the pushed address.
    fn constructor(cell: usize, kind: &str, offset: usize) -> String {
        format!(
            "Array.Copy(stack, {0} - 1, stack, {0} - 1 + 2, 1);\nArray.Clear(stack, {0} - 1, 1);\nslot_{0} = Vm.Address(stack, {0} - 1);\nstore_{kind}(slot_{0}, 0x{offset:X}, slot_{1});\n",
            cell + 1,
            cell + 2
        )
    }
    fn recovered(source: &str) -> String {
        match run(source) {
            (text, Outcome::Recovered { .. }) => {
                assert!(!names_array(&text), "{text}");
                text
            }
            (text, outcome) => panic!("expected a rewrite, got {outcome:?}\n{text}"),
        }
    }
    fn names_array(text: &str) -> bool {
        text.lines().any(|line| tokens(line).iter().any(|r| &line[r.clone()] == "stack" && !member(line, r)))
    }
    fn refused(source: &str) -> &'static str {
        match run(source) {
            (text, Outcome::Refused(reason)) => {
                assert_eq!(text, source, "a refused function must be returned unchanged");
                reason
            }
            (text, outcome) => panic!("expected a refusal, got {outcome:?}\n{text}"),
        }
    }

    /// Audit X1: only the keyword `return` ends a block; a local whose name begins with it is
    /// an ordinary assignment and the statements after it stay reachable.
    #[test]
    fn a_local_whose_name_begins_with_return_does_not_end_its_block() {
        let source = frame(
            &[0, 1],
            &[],
            "VmValue returnAddress = default;\nslot_0 = arg0;\nreturnAddress = Vm.Address(stack, 0);\nstore_i32(returnAddress, 0x4, arg1);\nslot_1 = load_i32(Vm.Address(stack, 0), 0x4);\nreturn unchecked(as_u64(slot_1) + as_u64(slot_0));",
        );
        let output = recovered(&source);
        assert!(output.contains("slot_0 = ValueBytes.WithI32(slot_0, 0x4, arg1);"), "{output}");
        assert!(output.contains("slot_1 = ValueBytes.I32(slot_0, 0x4);"), "{output}");
    }

    /// Audit SC1: an alias declared after a label would be re-initialized on every pass.
    #[test]
    fn an_alias_declared_after_a_label_or_inside_a_loop_is_refused() {
        const REASON: &str = "cell alias declared after a label or inside a loop";
        let looped = "VmValue[] stack = new VmValue[16384];\nVmValue i = default;\ni = arg0;\nL_1:\nref VmValue slot_0 = ref stack[0];\nref VmValue slot_1 = ref stack[1];\nslot_0 = unchecked(as_u32(slot_0) + 5U);\ni = unchecked(as_u32(i) - 1U);\nslot_1 = Vm.Address(stack, 0);\nstore_i8(slot_1, 0x4, i);\nif (as_i32(i) > 0) goto L_1;\nreturn slot_0;";
        assert_eq!(refused(looped), REASON);
        let structured = "VmValue[] stack = new VmValue[16384];\nwhile (More())\n{\nref VmValue slot_0 = ref stack[0];\nslot_0 = Next();\n}\nreturn 0;";
        // A structured loop is refused as well, by whichever rule sees it first.
        refused(structured);
    }

    /// Audit SC2: every compound assignment, `>>>=` included, discards what is known about its
    /// target; the literal 5 must not be stored for `k`.
    #[test]
    fn every_compound_assignment_forgets_the_literal_of_its_target() {
        for operator in crate::lower::stack_lift::COMPOUND_ASSIGNMENTS {
            let body = format!(
                "VmValue slot_1 = default;\nint k = 0;\nk = 5;\nk {operator} 1;\nslot_1 = Vm.Address(stack, 0);\nstore_i8(slot_1, 0x0, k);\nreturn slot_0;"
            );
            let output = recovered(&frame(&[0], &[], &body));
            assert!(!output.contains("0x00000005U"), "{operator}: {output}");
        }
    }

    #[test]
    fn value_constructor_becomes_cell_assignments_and_the_array_disappears() {
        let source = frame(&[0, 2], &[1], &format!("slot_0 = Next();\n{}return slot_0;", constructor(0, "i32", 0)));
        let (output, outcome) = run(&source);
        assert_eq!(outcome, Outcome::Recovered { addresses: 1, stores: 1, loads: 0, blocks: 2 }, "{output}");
        assert!(
            output.ends_with(
                "slot_0 = Next();\nslot_2 = slot_0;\nslot_0 = 0;\nslot_0 = (ulong)as_u32(slot_2);\nreturn slot_0;"
            ),
            "{output}"
        );
        assert!(output.starts_with("VmValue slot_0 = default;\nVmValue slot_2 = default;\nVmValue slot_1 = default;"));
        // The address may also live in its own stack cell, or in a declared temporary.
        recovered(&frame(&[0, 1, 2], &[], &format!("slot_0 = Next();\n{}return slot_0;", constructor(0, "i32", 0))));
        let declared = constructor(0, "i32", 0).replace("slot_1", "pointer").replace("pointer =", "VmValue pointer =");
        let output =
            recovered(&frame(&[0, 2], &[], &format!("slot_0 = Next();\n{declared}pointer = 3;\nreturn pointer;")));
        assert!(
            output.contains("slot_0 = 0;\nVmValue pointer = default;\nslot_0 = (ulong)as_u32(slot_2);\npointer = 3;")
        );
    }

    #[test]
    fn narrow_stores_keep_width_position_and_known_zero_bytes() {
        for (kind, offset, expected) in [
            ("i8", 3, "slot_0 = unchecked((ulong)(byte)as_u32(slot_2) << 24);"),
            ("i16", 6, "slot_0 = unchecked((ulong)(ushort)as_u32(slot_2) << 48);"),
            ("i32", 4, "slot_0 = unchecked((ulong)as_u32(slot_2) << 32);"),
            ("u64", 0, "slot_0 = slot_2;"),
        ] {
            let source =
                frame(&[0, 2], &[1], &format!("slot_0 = Next();\n{}return slot_0;", constructor(0, kind, offset)));
            assert!(recovered(&source).contains(expected), "{kind}");
        }
        // Audit SC3: at offset 0 of a zero cell the narrowing cast stands alone and must carry
        // its own `unchecked`; a checked build would otherwise throw where the store truncates.
        for (kind, expected) in [
            ("i8", "slot_0 = unchecked((ulong)(byte)as_u32(slot_2));"),
            ("i16", "slot_0 = unchecked((ulong)(ushort)as_u32(slot_2));"),
            ("i32", "slot_0 = (ulong)as_u32(slot_2);"),
        ] {
            let source = frame(&[0, 2], &[1], &format!("slot_0 = Next();\n{}return slot_0;", constructor(0, kind, 0)));
            assert!(recovered(&source).contains(expected), "{kind}: {}", recovered(&source));
        }
        for (kind, offset, reason) in
            [("i32", 5, CROSSING), ("i16", 7, CROSSING), ("u64", 1, CROSSING), ("i8", 8, UNNAMED)]
        {
            let source =
                frame(&[0, 2], &[1], &format!("slot_0 = Next();\n{}return slot_0;", constructor(0, kind, offset)));
            assert_eq!(refused(&source), reason);
        }
        // Later stores through the same address: zero bytes are OR-ed in, other bytes use the
        // original store on a one-cell copy.
        let body = format!(
            "slot_0 = Next();\n{}store_i16(slot_1, 0x4, a);\nstore_i8(slot_1, 0x0, b);\nstore_i16(slot_1, 0x3, c);\nreturn slot_0;",
            constructor(0, "i32", 0)
        );
        let (output, _, definitions) = transform(&frame(&[0, 2], &[1], &body));
        assert!(output.contains("slot_0 = unchecked(as_u64(slot_0) | ((ulong)(ushort)as_u32(a) << 32));"), "{output}");
        assert!(output.contains("slot_0 = ValueBytes.WithI8(slot_0, 0x0, b);"), "{output}");
        assert!(output.contains("slot_0 = ValueBytes.WithI16(slot_0, 0x3, c);"), "{output}");
        let mut helper = Vec::new();
        definitions.write(&mut helper).unwrap();
        let helper = String::from_utf8(helper).unwrap();
        assert!(helper.contains("public static VmValue WithI16(VmValue cell, ulong byteOffset, VmValue value)"));
        assert!(helper.contains("store_i16(Vm.Address(copy, 0), byteOffset, value);\n            return copy[0];"));
        assert!(!helper.contains("WithI32"), "{helper}");
        // A store to a cell that is not known to be zero never uses the OR form.
        let unknown = "slot_0 = Next();\nslot_1 = Vm.Address(stack, 0);\nstore_i32(slot_1, 0x0, a);\nreturn slot_0;";
        assert!(recovered(&frame(&[0], &[1], unknown)).contains("slot_0 = ValueBytes.WithI32(slot_0, 0x0, a);"));
    }

    #[test]
    fn literal_inputs_fold_to_the_exact_constructed_bits() {
        for (input, kind, offset, expected) in [
            ("0xFFFFFFFFE4DF46D5UL", "i32", 0, "slot_0 = 0xE4DF46D5U;"),
            ("-1", "i32", 0, "slot_0 = 0xFFFFFFFFU;"),
            ("-2147483648", "i32", 4, "slot_0 = 0x8000000000000000UL;"),
            ("0x12345678U", "i16", 2, "slot_0 = 0x56780000U;"),
            ("511", "i8", 7, "slot_0 = 0xFF00000000000000UL;"),
            ("7", "i32", 0, "slot_0 = 0x00000007U;"),
        ] {
            let source =
                frame(&[0, 2], &[1], &format!("slot_0 = {input};\n{}return slot_0;", constructor(0, kind, offset)));
            assert!(recovered(&source).ends_with(&format!("slot_0 = 0;\n{expected}\nreturn slot_0;")), "{input}");
        }
        // Spellings whose C# type is not evident, and joins of different literals, stay symbolic.
        for input in ["0x7F", "5L", "-0x1U", "Hashes.name", "4294967296"] {
            let source =
                frame(&[0, 2], &[1], &format!("slot_0 = {input};\n{}return slot_0;", constructor(0, "i32", 0)));
            assert!(recovered(&source).contains("slot_0 = (ulong)as_u32(slot_2);"), "{input}");
        }
        let joined = format!(
            "slot_0 = 1;\nif (More()) goto L_1;\nslot_0 = 2;\nL_1:\n{}return slot_0;",
            constructor(0, "i32", 0)
        );
        assert!(recovered(&frame(&[0, 2], &[1], &joined)).contains("slot_0 = (ulong)as_u32(slot_2);"));
        // A second literal field lands in the already constructed bits.
        let two =
            format!("slot_0 = 3;\n{}store_i16(slot_1, 0x4, 0x00000102U);\nreturn slot_0;", constructor(0, "i32", 0));
        assert!(
            recovered(&frame(&[0, 2], &[1], &two)).contains("slot_0 = 0x00000003U;\nslot_0 = 0x0000010200000003UL;")
        );
        assert_eq!(literal("0xFFFFFFFFU"), Some(0xFFFF_FFFF));
        assert_eq!(literal("-1"), Some(u64::MAX));
        assert_eq!(literal("2147483648"), None);
    }

    #[test]
    fn addresses_flow_through_copies_temporaries_offsets_and_joins() {
        // The compiler's shuffles: value through a temporary, self copies, nested constructors.
        let shuffled = constructor(0, "i32", 0).replace(
            "store_i32(slot_1, 0x0, slot_2);",
            "VmValue t = slot_2;\nslot_2 = slot_2;\nVmValue p = slot_1;\nstore_i32(p, 0x0, t);",
        );
        let output = recovered(&frame(&[0, 2], &[1], &format!("slot_0 = Next();\n{shuffled}return slot_0;")));
        assert!(output.contains("VmValue t = slot_2;\nVmValue p = default;\nslot_0 = (ulong)as_u32(t);"), "{output}");
        let nested = format!(
            "slot_0 = a;\nArray.Copy(stack, 0, stack, 2, 1);\nArray.Clear(stack, 0, 1);\nslot_1 = Vm.Address(stack, 0);\n{}store_i32(slot_1, 0x0, slot_2);\nreturn slot_0;",
            constructor(2, "i16", 2)
        );
        let output = recovered(&frame(&[0, 1, 2, 3, 4], &[], &nested));
        assert!(output
            .contains("slot_2 = unchecked((ulong)(ushort)as_u32(slot_4) << 16);\nslot_0 = (ulong)as_u32(slot_2);"));
        // Constant offsets move the address; the store lands in the cell it reaches.
        let offset = "slot_0 = a;\nslot_1 = b;\nslot_2 = Vm.Address(stack, 0);\nVmValue q = byte_offset(slot_2, 0x8);\nstore_i32(byte_offset(q, 4), 0x0, c);\nreturn Sum(slot_0, slot_1);";
        assert!(recovered(&frame(&[0, 1], &[2], offset)).contains("slot_1 = ValueBytes.WithI32(slot_1, 0x4, c);"));
        // The same address on both paths is still that address; different addresses are not.
        let joined = "slot_0 = a;\nslot_1 = b;\nif (More()) goto L_1;\nslot_2 = Vm.Address(stack, 0);\ngoto L_2;\nL_1:\nslot_2 = Vm.Address(stack, 0);\nL_2:\nstore_u64(slot_2, 0x0, c);\nreturn slot_0;";
        assert!(recovered(&frame(&[0, 1], &[2], joined)).contains("L_2:\nslot_0 = c;\nreturn slot_0;"));
        let split = joined.replace("L_1:\nslot_2 = Vm.Address(stack, 0);", "L_1:\nslot_2 = Vm.Address(stack, 1);");
        assert_eq!(refused(&frame(&[0, 1], &[2], &split)), ESCAPE);
        let maybe = joined.replace("L_1:\nslot_2 = Vm.Address(stack, 0);", "L_1:\nslot_2 = heap;");
        assert_eq!(refused(&frame(&[0, 1], &[2], &maybe)), ESCAPE);
        // An address stored whole into a cell and loaded back stays symbolic.
        let stored = "slot_0 = a;\nslot_2 = Vm.Address(stack, 0);\nslot_3 = Vm.Address(stack, 1);\nstore_u64(slot_3, 0x0, slot_2);\nVmValue again = load_u64(Vm.Address(stack, 1), 0x0);\nstore_i8(again, 0x7, b);\nreturn slot_0;";
        assert!(recovered(&frame(&[0, 1], &[2, 3], stored)).contains("slot_0 = ValueBytes.WithI8(slot_0, 0x7, b);"));
        // A conflicting value that is never read does not matter; a stale copy is kept exact.
        let stale = format!("slot_0 = Next();\n{}return Sum(slot_0, slot_2);", constructor(0, "i32", 0));
        assert!(recovered(&frame(&[0, 2], &[1], &stale)).contains("slot_2 = slot_0;\nslot_0 = 0;"));
    }

    #[test]
    fn every_observable_use_of_an_address_keeps_the_function() {
        let fold = format!("slot_0 = Next();\n{}", constructor(0, "i32", 0));
        for (body, reason) in [
            ("slot_0 = a;\nNative(Vm.Address(stack, 0));\nreturn slot_0;".to_owned(), "address: stack address expression passed to a call, returned or stored"),
            (format!("{fold}Native(slot_1);\nreturn slot_0;"), ESCAPE),
            (format!("{fold}return slot_1;"), ESCAPE),
            (format!("{fold}VmValue x = Sum(slot_1, 1);\nreturn slot_0;"), ESCAPE),
            (format!("{fold}if (as_u64(slot_1) == 0) goto L_1;\nL_1:\nreturn slot_0;"), ESCAPE),
            (format!("{fold}store_u64(heap, 0x0, slot_1);\nreturn slot_0;"), ESCAPE),
            (format!("{fold}Vm.Intrinsic(\"copy_bytes\", 0, heap, Vm.Address(new VmValues(slot_1), 0), 8);\nreturn slot_0;"), ESCAPE),
            (format!("{fold}VmValue x = load_i32(Vm.Address(stack, 1), 0x0);\nreturn slot_0;"), "partial read of a stack address"),
            (format!("{fold}store_i32(slot_1, 0x8, a);\nreturn slot_0;"), "partial overwrite of a stack address"),
            (format!("{fold}store_i32(slot_1, 0x10, slot_1);\nreturn slot_0;"), "partial store of a stack address"),
            (format!("{fold}VmValue x = load_ref(slot_1, 0x0);\nreturn slot_0;"), "reference load through a stack address"),
            (format!("{fold}store_i32(slot_1, offset, a);\nreturn slot_0;"), "dynamic offset through a stack address"),
            (format!("{fold}VmValue x = load_i32(slot_1, offset);\nreturn slot_0;"), "dynamic offset through a stack address"),
            (format!("{fold}Vm.Intrinsic(\"copy_bytes\", 0, heap, slot_1, size);\nreturn slot_0;"), "unaligned or partial block operation on stack cells"),
            (format!("{fold}Native(stack);\nreturn slot_0;"), "address: stack address expression passed to a call, returned or stored"),
            (format!("{fold}VmValue x = stack[3];\nreturn slot_0;"), "address: stack address expression passed to a call, returned or stored"),
            (format!("{fold}Array.Clear(stack, index, 1);\nreturn slot_0;"), "unsupported use of the stack array"),
            (format!("{fold}Native(ref slot_0);\nreturn slot_0;"), "stack cell passed by reference or mutated in place"),
            (format!("{fold}slot_0++;\nreturn slot_0;"), "stack cell passed by reference or mutated in place"),
            (format!("{fold}slot_0 += 1;\nreturn slot_0;"), "stack cell passed by reference or mutated in place"),
            (format!("{fold}Native(out slot_2);\nreturn slot_0;"), "stack cell passed by reference or mutated in place"),
            (format!("{fold}Unresolved(1, 2, \"\", \"\");\nreturn slot_0;"), "unresolved site"),
            (format!("{fold}sp -= 1;\nreturn slot_0;"), "dynamic stack pointer"),
            (format!("{fold}if (More())\n{{\nreturn 1;\n}}\nreturn slot_0;"), "structured control flow"),
            (format!("{fold}Action later = () => Native(slot_2);\nreturn slot_0;"), "unsupported text"),
            (format!("{fold}(slot_0, slot_2) = Pair();\nreturn slot_0;"), "structured control flow"),
            (format!("{fold}goto L_missing;\nreturn slot_0;"), "goto without a label"),
            (format!("{fold}return load_i32(Vm.Address(stack, 9), 0x0);"), UNNAMED),
            (format!("{fold}return load_i32(Vm.Address(stack, 0), 0x6);"), CROSSING),
        ] {
            assert_eq!(refused(&frame(&[0, 1, 2], &[], &body)), reason, "{body}");
        }
        // Two names for one cell, or a dynamic alias, cannot be reasoned about.
        refused(&format!("{}ref VmValue other = ref stack[0];\n{fold}return slot_0;", frame(&[0, 2], &[1], "")));
        refused(&format!("{}ref VmValue other = ref stack[index];\n{fold}return slot_0;", frame(&[0, 2], &[1], "")));
        assert_eq!(run("VmValue x = a;\nreturn x;").1, Outcome::Skipped);
        // Member names, string contents and comments never count as cell or array uses.
        let quiet =
            format!("{fold}Observe(Hashes.slot_1, Hashes.stack, \"slot_1 stack\"); // slot_1 stack\nreturn slot_0;");
        recovered(&frame(&[0, 2], &[1], &quiet));
    }

    #[test]
    fn field_loads_become_cell_reads_at_the_original_site() {
        let source = frame(
            &[0, 1, 2],
            &[],
            "slot_0 = a;\nslot_1 = b;\nslot_2 = Next();\nVmValue x = load_i32(Vm.Address(stack, 0), 0x14);\nreturn Sum(load_u64(Vm.Address(stack, 3 - 2), 0x8), x, load_u8(Vm.Address(stack, 0), 0xF), load_u64(load_u64(Vm.Address(stack, 0), 0x0), 0x8));",
        );
        let (output, outcome, definitions) = transform(&source);
        assert_eq!(outcome, Outcome::Recovered { addresses: 0, stores: 0, loads: 4, blocks: 0 }, "{output}");
        assert!(output.contains("VmValue x = ValueBytes.I32(slot_2, 0x4);"), "{output}");
        assert!(
            output.contains("return Sum(slot_2, x, ValueBytes.U8(slot_1, 0x7), load_u64(slot_0, 0x8));"),
            "{output}"
        );
        let mut helper = Vec::new();
        definitions.write(&mut helper).unwrap();
        let helper = String::from_utf8(helper).unwrap();
        assert!(helper.contains("public static VmValue I32(VmValue cell, ulong byteOffset) =>\n            load_i32(Vm.Address(new VmValues(cell), 0), byteOffset);"), "{helper}");
        assert!(helper.contains("load_u8(") && !helper.contains("load_u64("), "{helper}");
        // Other receivers and nested address arithmetic are not stack loads.
        refused(&frame(&[0, 1], &[], "slot_0 = a;\nreturn Other.load_i32(Vm.Address(stack, 0), 0x0);"));
        recovered(&frame(
            &[0, 1],
            &[],
            "slot_0 = a;\nslot_1 = b;\nreturn load_i32(byte_offset(Vm.Address(stack, 0), 8), 0x4);",
        ));
    }

    #[test]
    fn block_operations_are_ordered_cell_assignments() {
        // memmove toward lower cells copies ascending; INSERT moves upward and copies descending.
        let body = "slot_0 = a;\nslot_1 = b;\nslot_2 = Next();\nVm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, 0), byte_offset(Vm.Address(stack, 0), 8), 16);\nreturn Sum(slot_0, slot_1);";
        let output = recovered(&frame(&[0, 1, 2], &[], body));
        assert!(
            output.contains("slot_2 = Next();\nslot_0 = slot_1;\nslot_1 = slot_2;\nreturn Sum(slot_0, slot_1);"),
            "{output}"
        );
        let same = body.replace("0), 8), 16);", "0), 0), 16);");
        assert!(recovered(&frame(&[0, 1, 2], &[], &same)).contains("slot_2 = Next();\nreturn Sum(slot_0, slot_1);"));
        // Unaligned source: the original move runs from a by-value image of the source cells
        // into fresh slots; a partial size keeps the other bytes of the last destination cell.
        let unaligned = recovered(&frame(&[0, 1, 2], &[], &body.replace("8), 16);", "4), 16);")));
        assert!(unaligned.contains("slot_2 = Next();
VmValues block_0 = zero_slots(2);
Vm.Intrinsic(\"move_bytes\", 0, Vm.Address(block_0, 0), byte_offset(Vm.Address(new VmValues(slot_0, slot_1, slot_2), 0), 0x4), 16);
slot_0 = block_0[0];
slot_1 = block_0[1];
return Sum(slot_0, slot_1);"), "{unaligned}");
        let partial = recovered(&frame(&[0, 1, 2], &[], &body.replace("8), 16);", "8), 12);")));
        assert!(
            partial.contains(
                "VmValues block_0 = new VmValues(slot_0, slot_1);
Vm.Intrinsic(\"move_bytes\", 0, Vm.Address(block_0, 0), Vm.Address(new VmValues(slot_1, slot_2), 0), 12);
slot_0 = block_0[0];
slot_1 = block_0[1];"
            ),
            "{partial}"
        );
        // A partially overwritten cell that holds an address has no by-value image.
        let pointer = body.replace("slot_1 = b;", "slot_1 = Vm.Address(stack, 2);").replace("8), 16);", "8), 12);");
        assert_eq!(refused(&frame(&[0, 1, 2], &[], &pointer)), "address: stack address copied to memory");
        assert_eq!(
            refused(&frame(&[0, 1, 2], &[], &body.replace("\"move_bytes\"", "\"copy_bytes\""))),
            "overlapping copy_bytes on stack cells"
        );
        assert_eq!(refused(&frame(&[0, 1], &[], body)), UNNAMED);
        let upward = "slot_0 = a;\nslot_1 = b;\nArray.Copy(stack, 0, stack, 1, 2);\nArray.Clear(stack, 0, 1);\nreturn Sum(slot_1, slot_2);";
        assert!(recovered(&frame(&[0, 1, 2], &[], upward)).contains("slot_2 = slot_1;\nslot_1 = slot_0;\nslot_0 = 0;"));
        // Whole-cell block store from a value list, through the address or a temporary list.
        let block = "slot_2 = First();\nslot_3 = Second();\nArray.Copy(stack, 4 - 2, stack, 4 - 2 + 3, 2);\nArray.Clear(stack, 4 - 2, 2);\nslot_4 = Vm.Address(stack, 4 - 2);\nVmValue stack_1 = slot_5;\nVmValue stack_2 = slot_6;\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(slot_4, 0x0), Vm.Address(new VmValues(stack_1, stack_2), 0), 16);\nUse(slot_2, slot_3);\nreturn 0;";
        let output = recovered(&frame(&[2, 3, 5, 6], &[4], block));
        assert!(
            output.contains("VmValue stack_2 = slot_6;\nslot_2 = stack_1;\nslot_3 = stack_2;\nUse(slot_2, slot_3);"),
            "{output}"
        );
        for (from, to, reason) in [
            // Bytes 4..20 of the block reach cell 4, which is not an array cell here.
            ("byte_offset(slot_4, 0x0)", "byte_offset(slot_4, 0x4)", UNNAMED),
            (
                "new VmValues(stack_1, stack_2)",
                "new VmValues(slot_3, slot_2)",
                "block store reading a cell it overwrites",
            ),
        ] {
            assert_eq!(refused(&frame(&[2, 3, 5, 6], &[4], &block.replace(from, to))), reason);
        }
        // A partial block, or bytes from memory: the original copy into an image of the cells.
        let short = recovered(&frame(&[2, 3, 5, 6], &[4], &block.replace(", 16);", ", 12);")));
        assert!(
            short.contains(
                "VmValues block_0 = new VmValues(slot_2, slot_3);
Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(block_0, 0), Vm.Address(new VmValues(stack_1, stack_2), 0), 12);
slot_2 = block_0[0];
slot_3 = block_0[1];
Use(slot_2, slot_3);"
            ),
            "{short}"
        );
        let memory = recovered(&frame(
            &[2, 3, 5, 6],
            &[4],
            &block.replace("Vm.Address(new VmValues(stack_1, stack_2), 0)", "byte_offset(heap, 0x8)"),
        ));
        assert!(
            memory.contains(
                "VmValues block_0 = zero_slots(2);
Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(block_0, 0), byte_offset(heap, 0x8), 16);
slot_2 = block_0[0];
slot_3 = block_0[1];"
            ),
            "{memory}"
        );
        // A name that is already taken is skipped, and an address may not arrive as a list item.
        let taken = block.replace("Vm.Address(new VmValues(stack_1, stack_2), 0)", "Source(block_0)");
        assert!(recovered(&frame(&[2, 3, 5, 6], &[4], &taken)).contains("VmValues block_1 = zero_slots(2);"));
        let listed = block
            .replace("new VmValues(stack_1, stack_2), 0), 16);", "new VmValues(stack_1, slot_4, stack_2), 0), 12);");
        assert_eq!(refused(&frame(&[2, 3, 5, 6], &[4], &listed)), ESCAPE);
        // Copying cells out to memory snapshots their values; an address may not leave this way.
        let out = "slot_0 = a;\nslot_1 = b;\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(heap, 0x8), Vm.Address(stack, 0), 12);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(stack, 0), 8);\nreturn Sum(slot_0, slot_1);";
        let output = recovered(&frame(&[0, 1], &[], out));
        assert!(output.contains("Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(heap, 0x8), Vm.Address(new VmValues(slot_0, slot_1), 0), 12);\nslot_0 = 0;"), "{output}");
        let leaking = out.replace("slot_1 = b;", "slot_1 = Vm.Address(stack, 0);");
        assert_eq!(refused(&frame(&[0, 1], &[], &leaking)), "address: stack address copied to memory");
        // Partial clears: whole cells are zero, a byte range is cleared in a one-cell copy, and
        // bytes already known to be zero need nothing but may be stated.
        let clear = "slot_0 = a;\nslot_1 = b;\nslot_2 = Next();\nVm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(stack, 0), 0x6), 12);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(stack, 2), 4);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(stack, 3), 4);\nreturn Sum(Sum(slot_0, slot_1), Sum(slot_2, slot_3));";
        let (output, _, definitions) = transform(&frame(&[0, 1, 2, 3], &[], clear));
        assert!(output.contains("slot_0 = ValueBytes.Cleared(slot_0, 0x6, 2);\nslot_1 = 0;\nslot_2 = ValueBytes.Cleared(slot_2, 0x0, 2);\nslot_2 = ValueBytes.Cleared(slot_2, 0x0, 4);\nslot_3 = 0;\nreturn"), "{output}");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        assert!(String::from_utf8(helpers)
            .unwrap()
            .contains("Vm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(copy, 0), byteOffset), count);"));
        let pointer = clear.replace("slot_0 = a;", "slot_0 = Vm.Address(stack, 1);");
        assert_eq!(refused(&frame(&[0, 1, 2, 3], &[], &pointer)), "partial overwrite of a stack address");
        // `bytes_equal` reads its operands by value; a dynamic size or an address inside refuses.
        let equal = "slot_0 = a;
slot_1 = b;
slot_2 = a;
return Vm.Intrinsic(\"bytes_equal\", 1, byte_offset(Vm.Address(stack, 0), 0x4), heap, 12)[0];";
        assert!(recovered(&frame(&[0, 1, 2], &[], equal)).contains("return Vm.Intrinsic(\"bytes_equal\", 1, byte_offset(Vm.Address(new VmValues(slot_0, slot_1), 0), 0x4), heap, 12)[0];"));
        let both = equal
            .replace("heap, 12", "Vm.Address(stack, 2), 8")
            .replace("byte_offset(Vm.Address(stack, 0), 0x4)", "Vm.Address(stack, 0)");
        assert!(recovered(&frame(&[0, 1, 2], &[], &both)).contains("Vm.Intrinsic(\"bytes_equal\", 1, Vm.Address(new VmValues(slot_0), 0), Vm.Address(new VmValues(slot_2), 0), 8)[0]"));
        assert_eq!(
            refused(&frame(&[0, 1, 2], &[], &equal.replace("heap, 12", "heap, n"))),
            "dynamic size through a stack address"
        );
        assert_eq!(
            refused(&frame(&[0, 1, 2], &[], &equal.replace("slot_1 = b;", "slot_1 = Vm.Address(stack, 2);"))),
            "address: stack address copied to memory"
        );
    }

    const LOCALS: &str = "VmValue[] locals = new VmValue[4];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nref VmValue local_2 = ref locals[2];\n";

    #[test]
    fn a_frame_cell_may_hold_a_stack_address_only_while_no_frame_address_is_observable() {
        // The compiler parks the constructor address in a scratch local and stores through it.
        let parked = "slot_0 = a;\nArray.Copy(stack, 0, stack, 2, 1);\nArray.Clear(stack, 0, 1);\nslot_1 = Vm.Address(stack, 0);\nlocals[2] = slot_2;\nlocals[1] = slot_1;\nVmValue v = locals[2];\nstore_i32(local_1, 0x0, v);\n";
        let source = |tail: &str| format!("{LOCALS}{}", frame(&[0, 1, 2], &[], &format!("{parked}{tail}")));
        let output = recovered(&source("return slot_0;"));
        assert!(
            output.contains("local_2 = slot_2;\nVmValue v = local_2;\nslot_0 = (ulong)as_u32(v);\nreturn slot_0;"),
            "{output}"
        );
        assert!(output.contains("ref VmValue local_1 = ref locals[1];"), "{output}");
        // Bounded frame accesses elsewhere are fine; any access covering the parked cell is not.
        recovered(&source("VmValue f = Vm.Address(locals, 0);\nVm.Intrinsic(\"clear_bytes\", 0, f, 4);\nstore_i32(f, 0x4, a);\nreturn Sum(slot_0, load_i32(f, 0x10));"));
        for tail in [
            "VmValue f = Vm.Address(locals, 0);\nreturn load_u64(f, 0x8);",
            "VmValue f = Vm.Address(locals, 0);\nstore_i32(f, 0x6, a);\nreturn slot_0;",
            "Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 0), 16);\nreturn slot_0;",
            "Vm.Intrinsic(\"copy_bytes\", 0, heap, Vm.Address(locals, 1), 8);\nreturn slot_0;",
        ] {
            assert_eq!(refused(&source(tail)), FRAME, "{tail}");
        }
        // A frame address that reaches a call can observe every frame cell, now and later.
        for tail in [
            "Native(Vm.Address(locals, 0));\nreturn slot_0;",
            "VmValue f = Vm.Address(locals, 2);\nNative(f);\nreturn slot_0;",
            "VmValue f = Vm.Address(locals, 2);\nreturn load_i32(f, offset);",
            "Native(locals);\nreturn slot_0;",
            "VmValue x = locals[index];\nreturn slot_0;",
        ] {
            assert_eq!(refused(&source(tail)), SPILL, "{tail}");
        }
        let earlier = format!(
            "{LOCALS}{}",
            frame(&[0, 1, 2], &[], &format!("Native(Vm.Address(locals, 0));\n{parked}return slot_0;"))
        );
        assert_eq!(refused(&earlier), SPILL);
        // Once the scratch cell is overwritten with a plain value the frame is observable again.
        let output = recovered(&source("locals[1] = 7;\nNative(Vm.Address(locals, 0));\nreturn slot_0;"));
        assert!(output.contains("local_1 = 7;\nNative(Vm.Address(locals, 0));"), "{output}");
        // The address itself must not be read out of the frame cell by anything else.
        assert_eq!(refused(&source("return local_1;")), ESCAPE);
        assert_eq!(refused(&source("locals = Other();\nreturn slot_0;")), "frame array reassigned");
        // A frame cell is memory a callee can change: its content is never folded as a literal.
        let changed = format!(
            "{LOCALS}{}",
            frame(&[0], &[1], "local_0 = 5;\nNative(Vm.Address(locals, 0));\nslot_0 = 0;\nslot_1 = Vm.Address(stack, 0);\nstore_i32(slot_1, 0x0, local_0);\nreturn slot_0;")
        );
        assert!(recovered(&changed).contains("slot_0 = (ulong)as_u32(local_0);"));
        // A frame address is an ordinary value: it may sit in a stack cell and be passed on.
        let frame_pointer = format!(
            "{LOCALS}{}",
            frame(
                &[0, 1],
                &[],
                "slot_0 = Vm.Address(locals, 1);\nslot_1 = slot_0;\nNative(slot_1);\nreturn load_i32(slot_0, 0x0);"
            )
        );
        let output = recovered(&frame_pointer);
        assert!(output.contains(
            "slot_0 = Vm.Address(locals, 1);\nslot_1 = slot_0;\nNative(slot_1);\nreturn load_i32(slot_0, 0x0);"
        ));
    }

    #[test]
    fn unreachable_statements_naming_the_array_are_dropped_and_declarations_kept() {
        let body = "slot_0 = a;\nreturn slot_0;\nVmValue dead = Vm.Address(stack, 0);\nNative(Vm.Address(stack, 0));\nthrow new InvalidOperationException(\"x\");";
        let output = recovered(&frame(&[0], &[], body));
        assert!(
            output.ends_with("return slot_0;\nVmValue dead = default;\nthrow new InvalidOperationException(\"x\");"),
            "{output}"
        );
    }

    /// Exported C# compares every accepted and refused case before and after the pass.
    #[test]
    fn export_compiled_stack_cell_cases() {
        let Ok(directory) = std::env::var("SC_STACK_CELLS_TEST_DIR") else {
            return;
        };
        let fold = |cell: usize, kind: &str, offset: usize| constructor(cell, kind, offset);
        let block = "slot_2 = Effect(a);\nslot_3 = Effect(b);\nArray.Copy(stack, 4 - 2, stack, 4 - 2 + 3, 2);\nArray.Clear(stack, 4 - 2, 2);\nslot_4 = Vm.Address(stack, 4 - 2);\nVmValue stack_1 = slot_5;\nVmValue stack_2 = slot_6;\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(slot_4, 0x0), Vm.Address(new VmValues(stack_1, stack_2), 0), 16);\nreturn Sum(slot_2, slot_3);";
        let parked = "slot_0 = Effect(a);\nArray.Copy(stack, 0, stack, 2, 1);\nArray.Clear(stack, 0, 1);\nslot_1 = Vm.Address(stack, 0);\nlocals[2] = slot_2;\nlocals[1] = slot_1;\nVmValue v = locals[2];\nstore_i32(local_1, 0x4, v);\n";
        let mut cases: Vec<(Vec<usize>, Vec<usize>, String)> = Vec::new();
        for (kind, offset) in [("i32", 0), ("i32", 4), ("i16", 6), ("i8", 3), ("u64", 0), ("i16", 0), ("i8", 7)] {
            cases.push((vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}return slot_0;", fold(0, kind, offset))));
            // The stale copy above the top and several stores through one address.
            cases.push((vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}store_i16(slot_1, 0x2, b);\nstore_i8(slot_1, 0x5, a);\nreturn Sum(slot_0, slot_2);", fold(0, kind, offset))));
        }
        cases.extend([
            (vec![0, 2], vec![1], format!("slot_0 = Vm.Address(heap, 1);\n{}return load_u64(slot_0, 0x0);", fold(0, "u64", 0))),
            (vec![0, 1, 2], vec![], format!("slot_0 = Effect(b);\n{}slot_1 = Effect(a);\nreturn Sum(slot_0, slot_1);", fold(0, "i32", 0))),
            (vec![0, 2], vec![1], format!("slot_0 = 0xFFFFFFFFE4DF46D5UL;\n{}return Sum(slot_0, a);", fold(0, "i32", 0))),
            (vec![0, 2], vec![1], format!("slot_0 = -2147483648;\n{}return Sum(slot_0, b);", fold(0, "i32", 4))),
            // Two constructors reuse the same cells; the loop repeats them.
            (vec![0, 1, 2, 3], vec![], format!("VmValue n = 0;\nslot_0 = a;\nL_1:\n{}slot_1 = Effect(b);\n{}slot_0 = Sum(slot_0, slot_1);\nn = Sum(n, 1);\nif (as_u32(n) != 3) goto L_1;\nreturn slot_0;", fold(0, "i32", 0), fold(1, "i16", 2))),
            // Stale cells read directly, through a field load, at a loop head, and after a join.
            (vec![0, 1, 2], vec![], format!("slot_0 = Effect(a);\n{}return Sum(slot_0, load_i32(Vm.Address(stack, 2), 0x4));", fold(0, "i32", 0))),
            (vec![0, 2], vec![1], format!("VmValue n = 0;\nslot_2 = b;\nL_1:\nEffect(slot_2);\nslot_0 = Effect(a);\n{}n = Sum(n, 1);\nif (as_u32(n) != 2) goto L_1;\nreturn slot_0;", fold(0, "i32", 0))),
            (vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}if (as_u32(b) != 0) goto L_1;\nslot_2 = 5;\nL_1:\nreturn Sum(slot_0, slot_2);", fold(0, "i8", 1))),
            // Shuffles: temporaries, copies of the address, nested constructors, offsets, joins.
            (vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}return slot_0;", fold(0, "i32", 0).replace("store_i32(slot_1, 0x0, slot_2);", "VmValue t = slot_2;\nslot_2 = slot_2;\nVmValue p = slot_1;\nstore_i32(p, 0x0, t);"))),
            (vec![0, 1, 2, 3, 4], vec![], format!("slot_0 = Effect(a);\nArray.Copy(stack, 0, stack, 2, 1);\nArray.Clear(stack, 0, 1);\nslot_1 = Vm.Address(stack, 0);\nslot_2 = Effect(b);\n{}store_i32(slot_1, 0x4, slot_2);\nreturn Sum(slot_0, slot_4);", fold(2, "i16", 2))),
            (vec![0, 1], vec![2], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = Vm.Address(stack, 0);\nVmValue q = byte_offset(slot_2, 0x8);\nstore_i32(byte_offset(q, 4), 0x0, a);\nstore_i8(q, 0x1, b);\nreturn Sum(slot_0, slot_1);".to_owned()),
            (vec![0, 1], vec![2], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nif (as_u32(a) != 0) goto L_1;\nslot_2 = Vm.Address(stack, 0);\ngoto L_2;\nL_1:\nslot_2 = Vm.Address(stack, 0);\nL_2:\nstore_u64(slot_2, 0x0, b);\nstore_i16(slot_2, 0xA, a);\nreturn Sum(slot_0, slot_1);".to_owned()),
            (vec![0, 1], vec![2], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nif (as_u32(a) != 0) goto L_1;\nslot_2 = Vm.Address(stack, 0);\ngoto L_2;\nL_1:\nslot_2 = Vm.Address(stack, 1);\nL_2:\nstore_u64(slot_2, 0x0, b);\nreturn Sum(slot_0, slot_1);".to_owned()),
            (vec![0, 1], vec![2, 3], "slot_0 = Effect(a);\nslot_2 = Vm.Address(stack, 0);\nslot_3 = Vm.Address(stack, 1);\nstore_u64(slot_3, 0x0, slot_2);\nVmValue again = load_u64(Vm.Address(stack, 1), 0x0);\nstore_i8(again, 0x7, b);\nslot_1 = 0;\nreturn Sum(slot_0, slot_1);".to_owned()),
            // Address read again in an observable way, escaping, or used for a reference store.
            (vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}Poke(slot_1, b);\nreturn slot_0;", fold(0, "i32", 0))),
            (vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}return Sum(slot_0, slot_1);", fold(0, "i32", 0))),
            (vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}return slot_0;", fold(0, "ref", 0))),
            (vec![0, 2], vec![1], format!("slot_0 = Effect(a);\n{}store_i32(slot_1, 0x6, b);\nreturn slot_0;", fold(0, "i32", 0))),
            // Whole-cell blocks, pointer-valued cells, partial sizes, cells copied to memory.
            (vec![2, 3, 5, 6], vec![4], block.to_owned()),
            (vec![2, 3, 4, 5, 6], vec![], block.replace("Effect(a)", "Vm.Address(heap, 0)").replace("return Sum(slot_2, slot_3);", "return Sum(load_u64(slot_2, 0x8), slot_3);")),
            (vec![2, 3, 5, 6], vec![4], block.replace("VmValue stack_1 = slot_5;\nVmValue stack_2 = slot_6;\n", "").replace("new VmValues(stack_1, stack_2)", "new VmValues(slot_5, slot_6)")),
            (vec![2, 3, 5, 6], vec![4], block.replace(", 16);", ", 12);")),
            (vec![2, 3, 5, 6], vec![4], block.replace("new VmValues(stack_1, stack_2)", "new VmValues(slot_3, slot_2)")),
            (vec![2, 3, 5, 6], vec![4], block.replace("return Sum(slot_2, slot_3);", "return Sum(Sum(slot_2, slot_6), slot_5);")),
            (vec![0, 1], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(Vm.Address(heap, 0), 0x8), Vm.Address(stack, 0), 12);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(stack, 0), 8);\nreturn Sum(Sum(slot_0, slot_1), Sum(load_u64(Vm.Address(heap, 1), 0x0), load_u64(Vm.Address(heap, 2), 0x0)));".to_owned()),
            (vec![0, 1], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(heap, 0), byte_offset(Vm.Address(stack, 0), 4), 8);\nreturn Sum(slot_0, load_u64(Vm.Address(heap, 0), 0x0));".to_owned()),
            // Field loads of every kind and position, around effects that change the cells.
            (vec![0, 1, 2], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = 0x1122334455667788UL;\nVmValue x = load_i32(Vm.Address(stack, 0), 0x14);\nslot_2 = Effect(x);\nreturn Sum(Sum(load_u64(Vm.Address(stack, 3 - 2), 0x8), x), Sum(load_u8(Vm.Address(stack, 0), 0xF), load_i8(Vm.Address(stack, 0), 0x7)));".to_owned()),
            (vec![0, 1], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nreturn Sum(Sum(load_i16(Vm.Address(stack, 0), 0x6), load_u16(Vm.Address(stack, 0), 0xA)), Sum(load_i32(Vm.Address(stack, 0), 0x0), load_i32(Vm.Address(stack, 1), 0x4)));".to_owned()),
            (vec![0, 1], vec![], "slot_0 = Vm.Address(heap, 2);\nslot_1 = Effect(b);\nreturn Sum(load_u64(load_u64(Vm.Address(stack, 0), 0x0), 0x0), load_i32(Vm.Address(stack, 0), 0xC));".to_owned()),
            (vec![0, 1], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nreturn load_i32(Vm.Address(stack, 0), 0x6);".to_owned()),
            // Sub-struct moves and INSERT shapes: overlapping both ways, identity, unaligned.
            (vec![0, 1, 2], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = Sum(a, b);\nVm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, 0), byte_offset(Vm.Address(stack, 0), 8), 16);\nreturn Sum(Sum(slot_0, slot_1), slot_2);".to_owned()),
            (vec![0, 1, 2], vec![], "slot_0 = Effect(a);\nslot_1 = Vm.Address(heap, 1);\nslot_2 = Effect(b);\nVm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, 0), byte_offset(Vm.Address(stack, 0), 8), 8);\nreturn Sum(load_u64(slot_0, 0x8), slot_2);".to_owned()),
            (vec![0, 1], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nVm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, 0), byte_offset(Vm.Address(stack, 0), 4), 8);\nreturn Sum(slot_0, slot_1);".to_owned()),
            (vec![0, 1, 2, 3], vec![], "slot_0 = Effect(a);\nslot_1 = Effect(b);\nArray.Copy(stack, 0, stack, 1, 2);\nArray.Clear(stack, 0, 1);\nslot_3 = Vm.Address(stack, 0);\nstore_i16(slot_3, 0x3, slot_2);\nstore_i8(slot_3, 0xA, slot_0);\nreturn Sum(Sum(slot_0, slot_1), slot_2);".to_owned()),
            // Everything together.
            (vec![0, 1, 2, 3, 4], vec![], format!("slot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = 0x80000001U;\nVmValue x = load_i32(Vm.Address(stack, 0), 0x10);\nVm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, 0), byte_offset(Vm.Address(stack, 0), 8), 16);\nslot_2 = Effect(x);\n{}return Sum(Sum(slot_0, slot_1), Sum(slot_2, load_u16(Vm.Address(stack, 1), 0xA)));", fold(2, "i16", 2))),
        ]);
        // Frame cells: parked addresses, bounded frame accesses, and frame addresses that escape.
        for tail in [
            "return slot_0;",
            "VmValue f = Vm.Address(locals, 0);\nVm.Intrinsic(\"clear_bytes\", 0, f, 4);\nstore_i32(f, 0x4, b);\nreturn Sum(slot_0, load_i32(f, 0x10));",
            "VmValue f = Vm.Address(locals, 0);\nreturn Sum(slot_0, Sum(load_u64(f, 0x10), 3));",
            "locals[1] = 7;\nPoke(Vm.Address(locals, 0), b);\nreturn Sum(slot_0, Sum(local_0, local_1));",
            "Poke(Vm.Address(locals, 0), b);\nreturn Sum(slot_0, local_0);",
            "store_i8(local_1, 0x1, b);\nlocal_1 = slot_0;\nreturn Sum(slot_0, local_1);",
        ] {
            cases.push((vec![0, 1, 2], vec![], format!("{LOCALS}{parked}{tail}")));
        }
        cases.push((vec![0], vec![1], format!("{LOCALS}local_0 = 5;\nPoke(Vm.Address(locals, 0), b);\nslot_0 = 0;\nslot_1 = Vm.Address(stack, 0);\nstore_i32(slot_1, 0x0, local_0);\nstore_i16(slot_1, 0x4, 0x00000102U);\nreturn slot_0;")));
        let mut methods = String::new();
        let mut calls = String::new();
        let mut helpers = Definitions::default();
        let mut rewritten = 0;
        for (index, (cells, scalars, body)) in cases.iter().enumerate() {
            let source = frame(cells, scalars, body);
            let mut definitions = Definitions::default();
            let (output, outcome) = recover(source.lines().map(str::to_owned).collect(), &mut definitions);
            let output = output.join("\n");
            match outcome {
                Outcome::Recovered { .. } => {
                    rewritten += 1;
                    assert!(!names_array(&output), "{output}");
                }
                Outcome::Refused(_) => assert_eq!(output, source),
                Outcome::Skipped => unreachable!(),
            }
            helpers.merge(definitions);
            for (name, text) in [("Before", &source), ("After", &output)] {
                methods.push_str(&format!(
                    "    static VmValue {name}{index}(VmValue a, VmValue b)\n    {{\n        VmValue[] heap = Heap();\n{text}\n    }}\n"
                ));
            }
            calls.push_str(&format!("        Compare({index}, Before{index}, After{index});\n"));
        }
        let mut helper = Vec::new();
        helpers.write(&mut helper).unwrap();
        let program = RUNTIME
            .replace("//METHODS", &(methods + std::str::from_utf8(&helper).unwrap()))
            .replace("//CALLS", &calls)
            .replace("//REWRITTEN", &rewritten.to_string());
        let directory = std::path::Path::new(&directory);
        std::fs::create_dir_all(directory).unwrap();
        std::fs::write(directory.join("Check.cs"), program).unwrap();
        std::fs::write(
            directory.join("Check.csproj"),
            "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>disable</Nullable><NoWarn>0162;0164;0168;0219;1717;8981</NoWarn></PropertyGroup></Project>",
        )
        .unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        eprintln!("{rewritten} of {} exported cases were rewritten", cases.len());
    }

    /// Byte-precise cells. A whole aligned cell moves as one value, so an address stays an address;
    /// any narrower write turns the cell into plain bits. Every loop in the exported cases has a
    /// constant trip count and the trace is bounded.
    pub(in crate::lower) const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using static Vm;
public struct VmValue {
    public ulong Bits; public VmValue[] Buffer; public long Offset;
    public static implicit operator VmValue(int v) => new VmValue { Bits = unchecked((ulong)(long)v) };
    public static implicit operator VmValue(uint v) => new VmValue { Bits = v };
    public static implicit operator VmValue(long v) => new VmValue { Bits = unchecked((ulong)v) };
    public static implicit operator VmValue(ulong v) => new VmValue { Bits = v };
}
public class VmValues { public VmValue[] Items; public VmValues(params VmValue[] items) { Items = items; } public VmValue this[int i] => Items[i]; }
public static class Vm {
    public static List<string> Trace = new List<string>();
    public static int FailAt;
    public static void Step(string text) { if (Trace.Count > 4096) throw new Exception("trace bound"); Trace.Add(text); if (Trace.Count == FailAt) throw new Exception("injected:" + text); }
    public static uint as_u32(VmValue v) => unchecked((uint)v.Bits);
    public static int as_i32(VmValue v) => unchecked((int)v.Bits);
    public static ulong as_u64(VmValue v) => v.Bits;
    public static VmValues zero_slots(int n) => new VmValues(new VmValue[n]);
    public static string Show(VmValue v) => v.Buffer == null ? v.Bits.ToString("X") : "&" + v.Offset;
    public static VmValue Address(object buffer, int index) => new VmValue { Buffer = buffer is VmValues values ? values.Items : (VmValue[])buffer, Offset = index * 8L, Bits = unchecked(0xADD0000000000000UL + (ulong)index) };
    public static VmValue byte_offset(VmValue address, ulong offset) { if (address.Buffer == null) throw new Exception("not an address"); address.Offset = unchecked(address.Offset + (long)offset); return address; }
    static byte Byte(VmValue address, long at) { long p = address.Offset + at; return unchecked((byte)(address.Buffer[p / 8].Bits >> (int)(p % 8 * 8))); }
    static VmValue Load(VmValue address, ulong offset, int bytes, bool signed) {
        if (address.Buffer == null) throw new Exception("not an address");
        long p = unchecked(address.Offset + (long)offset);
        if (bytes == 8 && p % 8 == 0) return address.Buffer[p / 8];
        ulong bits = 0;
        for (int i = 0; i < bytes; i++) bits |= (ulong)Byte(address, unchecked((long)offset) + i) << (8 * i);
        if (signed && bytes < 8 && (bits >> (bytes * 8 - 1)) != 0) bits |= ulong.MaxValue << (bytes * 8);
        return bits;
    }
    public static VmValue load_i8(VmValue a, ulong o) => Load(a, o, 1, true);
    public static VmValue load_u8(VmValue a, ulong o) => Load(a, o, 1, false);
    public static VmValue load_i16(VmValue a, ulong o) => Load(a, o, 2, true);
    public static VmValue load_u16(VmValue a, ulong o) => Load(a, o, 2, false);
    public static VmValue load_i32(VmValue a, ulong o) => Load(a, o, 4, true);
    public static VmValue load_u64(VmValue a, ulong o) => Load(a, o, 8, false);
    static void Write(VmValue address, long at, byte value) {
        long p = address.Offset + at; int shift = (int)(p % 8 * 8);
        ulong old = address.Buffer[p / 8].Bits;
        address.Buffer[p / 8] = new VmValue { Bits = (old & ~(255UL << shift)) | ((ulong)value << shift) };
    }
    static void Store(VmValue address, ulong offset, VmValue value, int bytes) {
        if (address.Buffer == null) throw new Exception("not an address");
        long p = unchecked(address.Offset + (long)offset);
        if (bytes == 8 && p % 8 == 0) { address.Buffer[p / 8] = value; return; }
        // The helpers truncate in every compilation context; only the listings under test may
        // differ between a default and an overflow-checked build.
        for (int i = 0; i < bytes; i++) Write(address, unchecked((long)offset) + i, unchecked((byte)(value.Bits >> (8 * i))));
    }
    public static void store_i8(VmValue a, ulong o, VmValue v) => Store(a, o, v, 1);
    public static void store_i16(VmValue a, ulong o, VmValue v) => Store(a, o, v, 2);
    public static void store_i32(VmValue a, ulong o, VmValue v) => Store(a, o, v, 4);
    public static void store_u64(VmValue a, ulong o, VmValue v) => Store(a, o, v, 8);
    public static void store_ref(VmValue a, ulong o, VmValue v) { Step("barrier:" + Show(Load(a, o, 8, false)) + ":" + Show(v)); Store(a, o, v, 8); }
    public static VmValues Intrinsic(string name, int returns, params VmValue[] args) {
        if (name == "clear_bytes") {
            if (args[0].Buffer == null) throw new Exception("not an address");
            for (long i = 0; i < unchecked((long)args[1].Bits); i++) Write(args[0], i, 0);
            return new VmValues();
        }
        if (name != "move_bytes" && name != "copy_bytes") throw new Exception(name);
        VmValue to = args[0], from = args[1]; long size = unchecked((long)args[2].Bits);
        if (to.Buffer == null || from.Buffer == null) throw new Exception("not an address");
        // memmove: read everything first, whole aligned cells as values.
        var cells = new List<(long, VmValue)>(); var bytes = new List<(long, byte)>();
        for (long i = 0; i < size; ) {
            if ((to.Offset + i) % 8 == 0 && (from.Offset + i) % 8 == 0 && size - i >= 8) { cells.Add((i, from.Buffer[(from.Offset + i) / 8])); i += 8; }
            else { bytes.Add((i, Byte(from, i))); i++; }
        }
        foreach (var (i, cell) in cells) to.Buffer[(to.Offset + i) / 8] = cell;
        foreach (var (i, value) in bytes) Write(to, i, value);
        return new VmValues();
    }
}
static class Program {
    static VmValue[] Heap() => new VmValue[] { 0x1111UL, 0x2222UL, 0x3333UL, 0x4444UL };
    static VmValue Effect(VmValue v) { Vm.Step("effect:" + v.Bits.ToString("X")); return v; }
    static VmValue Sum(VmValue a, VmValue b) { if (a.Buffer != null || b.Buffer != null) Vm.Step("sum-address:" + Vm.Show(a) + ":" + Vm.Show(b)); return unchecked(a.Bits * 31 + b.Bits); }
    // An unknown callee: it reads the cell before the one it was given, when there is one.
    static void Poke(VmValue address, VmValue v) {
        Vm.Step("poke:" + Vm.Show(address));
        store_i16(address, 2, v);
        long p = address.Offset + 8;
        if (address.Buffer != null && p / 8 < address.Buffer.Length) { var near = address.Buffer[p / 8]; Vm.Step("near:" + Vm.Show(near)); if (near.Buffer != null) store_i8(near, 0, v); }
    }
//METHODS
    static string Run(Func<VmValue, VmValue, VmValue> f, VmValue a, VmValue b, int failAt) {
        Vm.Trace.Clear(); Vm.FailAt = failAt; string result;
        try { var value = f(a, b); result = (value.Buffer == null ? "bits:" : "address:" + value.Offset + ":") + value.Bits.ToString("X"); }
        catch (Exception error) { result = "throw:" + error.Message; }
        return result + "|" + string.Join(";", Vm.Trace);
    }
    static int compared;
    static void Compare(int id, Func<VmValue, VmValue, VmValue> before, Func<VmValue, VmValue, VmValue> after) {
        ulong[] inputs = { 0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x123456789ABCDEF0, 0x8000000000000000, ulong.MaxValue };
        foreach (ulong a in inputs) foreach (ulong b in inputs) for (int failAt = 0; failAt <= 8; failAt++) {
            string expected = Run(before, a, b, failAt), actual = Run(after, a, b, failAt);
            if (expected != actual) throw new Exception($"case {id} a={a:X} b={b:X} fail={failAt}: {expected} != {actual}");
            compared++;
        }
    }
    static void Main() {
//CALLS
        Console.WriteLine($"{compared} before/after executions matched (results, effect order, injected faults); //REWRITTEN cases rewritten.");
    }
}
"#;
}
