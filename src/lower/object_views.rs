//! Typed views for immutable, directly observed VM allocations.
//!
//! A view holds the original VmValue identity. Properties delegate each access to precisely the
//! same load/store helper, including reference write barriers. No memory access is cached or
//! coalesced here. Offset labels describe observed layout; they are not authored field names.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct TypeKey {
    name_literal: String,
    size: u64,
    index: u32,
    flags: u32,
}

impl TypeKey {
    fn is_compound_settings(&self) -> bool {
        self.name_literal == "\"type_B56C0F4D49E959A8\""
    }
    fn is_control_flags(&self) -> bool {
        self.name_literal == "\"type_5236DDF1E4BA6ABC\"" && self.size == 12 && self.flags == 0x0008_0003
    }
}

fn control_field(offset: u64, bits: bool) -> Option<&'static str> {
    match (offset, bits) {
        (8, false) => Some("OverrideMask"),
        (12, false) => Some("ValueMask"),
        (16, false) => Some("ReleaseMask"),
        (8, true) => Some("OverrideBits"),
        (12, true) => Some("ValueBits"),
        (16, true) => Some("ReleaseBits"),
        _ => None,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Field {
    offset: u64,
    kind: String,
}

impl Field {
    fn name(&self) -> String {
        format!("{}_{:02X}", self.kind.to_ascii_uppercase(), self.offset)
    }
}

#[derive(Default)]
struct Accessors {
    read: bool,
    write: bool,
    bits32: bool,
}

struct Definition {
    name: String,
    metadata: String,
    fields: BTreeMap<Field, Accessors>,
    value_stores: BTreeSet<(u64, u64)>,
    /// Interior addresses formed with the exact `byte_offset(handle, offset)` helper.
    addresses: BTreeSet<u64>,
    /// The class also types a parameter whose object type is proven by whole-script evidence.
    parameter: bool,
}

/// One registry per listing. Sharing it between functions merges only identical type metadata,
/// and ensures even sanitized type-name collisions produce distinct C# class names.
#[derive(Default)]
pub(crate) struct Definitions {
    types: BTreeMap<TypeKey, Definition>,
    used_names: BTreeSet<String>,
    /// Byte count and literal destination offset of multi-slot stores through a plain address.
    slot_stores: BTreeSet<(u64, Option<u64>)>,
}

impl Definitions {
    /// Researched names for the exact three-word native control-mask input. Aliases still
    /// delegate each individual read/write to the same access helper; no flags are folded.
    pub(crate) fn label_control_masks(&self, mut lines: Vec<String>) -> Vec<String> {
        if !self.types.keys().any(|key| key.is_control_flags()) {
            return lines;
        }
        let mut receivers = HashSet::new();
        for (at, line) in lines.iter().enumerate() {
            let Some((name, factory)) = line.trim().strip_prefix("var ").and_then(|s| s.split_once(" = ")) else {
                continue;
            };
            let Some(class) = factory.strip_suffix(".Create();") else { continue };
            if self.types.iter().any(|(key, definition)| key.is_control_flags() && definition.name == class)
                && immutable_view(name, at, &lines)
            {
                receivers.insert(name.to_owned());
            }
        }
        if receivers.is_empty() {
            return lines;
        }
        for line in &mut lines {
            let original = line.clone();
            let spans = tokens(&original);
            for window in spans.windows(3).rev() {
                if receivers.contains(&original[window[0].clone()])
                    && !member(&original, &window[0])
                    && &original[window[1].clone()] == "."
                {
                    let property = &original[window[2].clone()];
                    let parsed = property
                        .strip_prefix("I32_")
                        .map(|s| (s, false))
                        .or_else(|| property.strip_prefix("Bits32_").map(|s| (s, true)));
                    if let Some((hex, bits)) = parsed {
                        if let Some(name) =
                            u64::from_str_radix(hex, 16).ok().and_then(|offset| control_field(offset, bits))
                        {
                            line.replace_range(window[2].clone(), name);
                        }
                    }
                }
            }
        }
        lines
    }

    /// These exact casts read a readonly handle from a non-null generated factory result.
    /// Consumers may snapshot them earlier only while the owning variable remains immutable.
    pub(crate) fn immutable_handles(&self, lines: &[String]) -> HashMap<String, usize> {
        let mut handles = HashMap::new();
        for (at, line) in lines.iter().enumerate() {
            let Some((name, factory)) = line.trim().strip_prefix("var ").and_then(|s| s.split_once(" = ")) else {
                continue;
            };
            let Some(class) = factory.strip_suffix(".Create();") else {
                continue;
            };
            if self.types.values().any(|definition| definition.name == class)
                && identifier(name)
                && immutable_view(name, at, lines)
            {
                handles.insert(format!("((VmValue){name})"), at);
            }
        }
        handles
    }

    /// Fold contiguous result snapshots into an exact value-store property. The setter still
    /// creates the original fresh source buffer; it never addresses the producer's return tuple.
    pub(crate) fn simplify_values(&mut self, lines: Vec<String>) -> Vec<String> {
        self.fold_value_stores(lines, false)
    }
    /// Late form: after the record, pair and callback passes have taken the shapes they match,
    /// any remaining whole multi-slot result copied to an address becomes one store call.
    pub(crate) fn simplify_slot_stores(&mut self, lines: Vec<String>) -> Vec<String> {
        self.fold_value_stores(lines, true)
    }
    fn fold_value_stores(&mut self, lines: Vec<String>, generic: bool) -> Vec<String> {
        if !lines.iter().any(|line| line.contains("VmValues ")) {
            return lines;
        }
        let mut known = HashMap::new();
        for (at, line) in lines.iter().enumerate() {
            let Some((name, factory)) = line.trim().strip_prefix("var ").and_then(|s| s.split_once(" = ")) else {
                continue;
            };
            let Some(class) = factory.strip_suffix(".Create();") else {
                continue;
            };
            let Some((key, _)) = self.types.iter().find(|(_, definition)| definition.name == class) else {
                continue;
            };
            if identifier(name) && immutable_view(name, at, &lines) {
                known.insert(name.to_owned(), (at, key.clone()));
            }
        }
        if !generic && known.is_empty() {
            return lines;
        }
        // The generic helper is a new unqualified name in the function: refuse it if the
        // function already spells that identifier anywhere (a local, a call or an escaped name).
        let generic = generic
            && !lines.iter().any(|line| {
                tokens(line).iter().any(|r| line[r.clone()].trim_start_matches('@') == SLOT_STORES && !member(line, r))
            });
        let mut output = Vec::new();
        let mut index = 0;
        while index < lines.len() {
            if let Some(fold) = value_store(&lines, index, &known, generic) {
                let indent = &lines[index][..lines[index].len() - lines[index].trim_start().len()];
                match &fold.target {
                    StoreTarget::View { receiver, key, offset } => {
                        self.types.get_mut(key).unwrap().value_stores.insert((*offset, fold.bytes));
                        output.push(format!(
                            "{indent}{receiver}.Value{}_{offset:02X} = {};{}",
                            fold.bytes, fold.expression, fold.comment
                        ));
                    }
                    StoreTarget::Address { base, offset } => {
                        self.slot_stores.insert((fold.bytes, *offset));
                        // ` // func_PC` only repeats the PC written in the raw script call. The
                        // call is no longer the end of the statement, so the note is dropped
                        // when it is exactly that repetition and kept otherwise.
                        let redundant = fold.comment.strip_prefix(" // func_").is_some_and(|pc| {
                            pc.len() == 6
                                && pc.bytes().all(|c| c.is_ascii_hexdigit())
                                && fold.expression.starts_with("Vm.Script(")
                                && fold.expression.contains(&format!(", 0x{pc}, "))
                        });
                        let comment = if redundant { "" } else { fold.comment.as_str() };
                        output.push(format!(
                            "{indent}{SLOT_STORES}.{}({}, {base});{}",
                            slot_store_name(fold.bytes, *offset),
                            fold.expression,
                            comment
                        ));
                    }
                }
                index = fold.end;
            } else {
                output.push(lines[index].clone());
                index += 1;
            }
        }
        output
    }
    /// Expression cleanup can expose a read/modify/write after the initial view pass.
    pub(crate) fn simplify_bits(&mut self, lines: Vec<String>) -> Vec<String> {
        let mut allocations = Vec::new();
        let mut views = HashMap::new();
        for (line, text) in lines.iter().enumerate() {
            let Some((name, factory)) = text.trim().strip_prefix("var ").and_then(|s| s.split_once(" = ")) else {
                continue;
            };
            let Some(type_name) = factory.strip_suffix(".Create();") else {
                continue;
            };
            if !identifier(name) {
                continue;
            }
            let Some((key, definition)) = self.types.iter().find(|(_, d)| d.name == type_name) else {
                continue;
            };
            allocations.push(Allocation {
                line,
                name: name.into(),
                metadata: definition.metadata.clone(),
                key: key.clone(),
            });
            views.insert(name.to_owned(), View { type_name: type_name.into(), local_name: name.into() });
        }
        if views.is_empty() {
            return lines;
        }
        compound_bits(lines, self, &views, &allocations)
    }
    /// The view class for exact `new VmType(...)` metadata, registering it when first needed.
    /// `identifiers` are names that a new class must not collide with.
    pub(crate) fn view_class(&mut self, metadata: &str, identifiers: &HashSet<String>) -> Option<String> {
        let key = type_key(metadata)?;
        if let Some(definition) = self.types.get(&key) {
            return Some(definition.name.clone());
        }
        self.register(&key, metadata, identifiers)
    }
    pub(crate) fn is_view_class(&self, name: &str) -> bool {
        self.types.values().any(|definition| definition.name == name)
    }
    fn definition_mut(&mut self, class: &str) -> Option<&mut Definition> {
        self.types.values_mut().find(|definition| definition.name == class)
    }
    /// Record one exact `load_kind`/`store_kind` member of a view class.
    pub(crate) fn note_access(&mut self, class: &str, kind: &str, offset: u64, write: bool) {
        if let Some(definition) = self.definition_mut(class) {
            let flags = definition.fields.entry(Field { offset, kind: kind.into() }).or_default();
            flags.read |= !write;
            flags.write |= write;
        }
    }
    pub(crate) fn note_address(&mut self, class: &str, offset: u64) {
        if let Some(definition) = self.definition_mut(class) {
            definition.addresses.insert(offset);
        }
    }
    pub(crate) fn note_parameter(&mut self, class: &str) {
        if let Some(definition) = self.definition_mut(class) {
            definition.parameter = true;
        }
    }
    fn register(&mut self, key: &TypeKey, metadata: &str, identifiers: &HashSet<String>) -> Option<String> {
        if let Some(definition) = self.types.get(key) {
            // A local may shadow a type in a factory call's expression context. Existing views
            // cannot be renamed retroactively after earlier functions have been emitted.
            return (!identifiers.contains(&definition.name)).then(|| definition.name.clone());
        }
        let raw =
            key.name_literal.trim_matches('"').strip_prefix("type_").unwrap_or(key.name_literal.trim_matches('"'));
        let safe: String = raw.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
        // This exact type hash is tied to the compound-settings factory and its consumers;
        // the role is inferred, and does not claim to recover the authored type name.
        let base = if key.is_compound_settings() {
            "Inferred_CompoundSettings".to_owned()
        } else if key.is_control_flags() {
            "Inferred_ControlFlagUpdate".to_owned()
        } else {
            format!("Object_{}", if safe.is_empty() { "Unknown" } else { &safe })
        };
        let mut name = base.clone();
        let mut suffix = 2;
        while self.used_names.contains(&name) || identifiers.contains(&name) {
            name = format!("{base}_{suffix}");
            suffix += 1;
        }
        self.used_names.insert(name.clone());
        self.types.insert(
            key.clone(),
            Definition {
                name: name.clone(),
                metadata: metadata.into(),
                fields: BTreeMap::new(),
                value_stores: BTreeSet::new(),
                addresses: BTreeSet::new(),
                parameter: false,
            },
        );
        Some(name)
    }

    /// Write nested helper types inside the emitted program class, after all functions.
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        for (key, definition) in &self.types {
            writeln!(out, "    // Allocation type: {}", definition.metadata)?;
            writeln!(out, "    // Member labels are observed byte offsets, not recovered source names.")?;
            if key.is_control_flags() {
                writeln!(out, "    // Inferred mask roles from native 395269F19E3F424E; native normalization and layer selection remain in the call.")?;
            }
            // A class that types a public VM function's parameter must be as accessible.
            let access = if definition.parameter { "public" } else { "private" };
            writeln!(out, "    {access} sealed class {}\n    {{", definition.name)?;
            writeln!(out, "        private readonly VmValue handle;")?;
            writeln!(out, "        private {}(VmValue handle) => this.handle = handle;", definition.name)?;
            writeln!(out, "        public static {} Create() =>", definition.name)?;
            writeln!(out, "            new {}(Vm.NewObject({}));", definition.name, definition.metadata)?;
            writeln!(out, "        public static implicit operator VmValue({} view) => view.handle;", definition.name)?;
            if definition.parameter {
                writeln!(out, "        // Parameter boundary: wraps the same VM handle without a type check or copy.")?;
                writeln!(
                    out,
                    "        public static implicit operator {}(VmValue handle) => new {}(handle);",
                    definition.name, definition.name
                )?;
            }
            for (field, access) in &definition.fields {
                writeln!(out, "        public VmValue {}\n        {{", field.name())?;
                if access.read {
                    writeln!(out, "            get => load_{}(handle, 0x{:X});", field.kind, field.offset)?;
                }
                if access.write {
                    writeln!(out, "            set => store_{}(handle, 0x{:X}, value);", field.kind, field.offset)?;
                }
                writeln!(out, "        }}")?;
                if access.bits32 {
                    writeln!(out, "        public uint Bits32_{:02X}\n        {{", field.offset)?;
                    writeln!(out, "            get => as_u32(load_i32(handle, 0x{:X}));", field.offset)?;
                    writeln!(out, "            set => store_i32(handle, 0x{:X}, value);", field.offset)?;
                    writeln!(out, "        }}")?;
                }
                if key.is_control_flags() && field.kind == "i32" {
                    if let Some(name) = control_field(field.offset, false) {
                        writeln!(out, "        public VmValue {name}\n        {{")?;
                        if access.read {
                            writeln!(out, "            get => {};", field.name())?;
                        }
                        if access.write {
                            writeln!(out, "            set => {} = value;", field.name())?;
                        }
                        writeln!(out, "        }}")?;
                    }
                    if access.bits32 {
                        if let Some(name) = control_field(field.offset, true) {
                            writeln!(out, "        public uint {name}\n        {{\n            get => Bits32_{:02X};\n            set => Bits32_{:02X} = value;\n        }}", field.offset, field.offset)?;
                        }
                    }
                }
            }
            for &offset in &definition.addresses {
                writeln!(out, "        public VmValue Address_{offset:02X} => byte_offset(handle, 0x{offset:X});")?;
            }
            for &(offset, bytes) in &definition.value_stores {
                writeln!(
                    out,
                    "        public VmValues Value{bytes}_{offset:02X}\n        {{\n            set\n            {{"
                )?;
                for index in 0..bytes.div_ceil(8) {
                    writeln!(out, "                VmValue cell{index} = value[{index}];")?;
                }
                let cells = (0..bytes.div_ceil(8)).map(|i| format!("cell{i}")).collect::<Vec<_>>().join(", ");
                writeln!(out, "                Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(handle, 0x{offset:X}), Vm.Address(new VmValues({cells}), 0), {bytes});")?;
                writeln!(out, "            }}\n        }}")?;
            }
            writeln!(out, "    }}\n")?;
        }
        if !self.slot_stores.is_empty() {
            writeln!(
                out,
                "    // Whole multi-slot results copied to an address. The result is produced first, then the"
            )?;
            writeln!(
                out,
                "    // destination local is read; each slot is read once, in order, into a fresh snapshot."
            )?;
            writeln!(out, "    private static class {SLOT_STORES}\n    {{")?;
            for &(bytes, offset) in &self.slot_stores {
                let name = slot_store_name(bytes, offset);
                writeln!(out, "        public static void {name}(VmValues value, VmValue destination)\n        {{")?;
                for index in 0..bytes.div_ceil(8) {
                    writeln!(out, "            VmValue cell{index} = value[{index}];")?;
                }
                let cells = (0..bytes.div_ceil(8)).map(|i| format!("cell{i}")).collect::<Vec<_>>().join(", ");
                let address = offset.map_or("destination".to_owned(), |o| format!("byte_offset(destination, 0x{o:X})"));
                writeln!(out, "            Vm.Intrinsic(\"copy_bytes\", 0, {address}, Vm.Address(new VmValues({cells}), 0), {bytes});")?;
                writeln!(out, "        }}")?;
            }
            writeln!(out, "    }}\n")?;
        }
        Ok(())
    }
}

struct Allocation {
    line: usize,
    name: String,
    metadata: String,
    key: TypeKey,
}

struct View {
    type_name: String,
    local_name: String,
}

struct Access {
    span: Range<usize>,
    receiver: String,
    field: Field,
    value: Option<Range<usize>>,
}

struct ValueStore {
    target: StoreTarget,
    bytes: u64,
    expression: String,
    /// A trailing `// callee` note on the producer statement, kept on the folded statement.
    comment: String,
    end: usize,
}

enum StoreTarget {
    /// `byte_offset` into a known immutable allocation view: an aggregate member setter.
    View { receiver: String, key: TypeKey, offset: u64 },
    /// A plain local (optionally cast to `VmValue`) used as the destination, or as the base of
    /// `byte_offset(base, literal)`. It is read after the producer, as in the original; the
    /// literal offset is applied inside the helper after the slots are read, also as originally.
    Address { base: String, offset: Option<u64> },
}

/// Name of the helper class for multi-slot stores to an arbitrary destination address.
const SLOT_STORES: &str = "Aggregates";

/// `Store16` copies to the destination itself; `Store16_At10` to `byte_offset(destination, 0x10)`.
fn slot_store_name(bytes: u64, offset: Option<u64>) -> String {
    offset.map_or(format!("Store{bytes}"), |offset| format!("Store{bytes}_At{offset:02X}"))
}

fn keyword(text: &str) -> bool {
    matches!(
        text,
        "this"
            | "base"
            | "null"
            | "true"
            | "false"
            | "default"
            | "new"
            | "ref"
            | "out"
            | "in"
            | "typeof"
            | "sizeof"
            | "checked"
            | "unchecked"
            | "stackalloc"
            | "await"
            | "value"
    )
}

/// Separate a trailing line comment from a statement that contains no character literal and
/// only complete string literals before it; anything else is not treated as having a comment.
fn trailing_comment(line: &str) -> (&str, &str) {
    match line.find("; //") {
        Some(at) if !line[..at].contains('\'') && line[..at].matches('"').count() % 2 == 0 => {
            (&line[..at + 1], &line[at + 1..])
        }
        _ => (line, ""),
    }
}

pub(super) fn immutable_view(name: &str, declaration: usize, lines: &[String]) -> bool {
    for (at, line) in lines.iter().enumerate() {
        if at == declaration {
            continue;
        }
        let spans = tokens(line);
        for (i, span) in spans
            .iter()
            .enumerate()
            .filter(|(_, span)| line[(*span).clone()].trim_start_matches('@') == name && !member(line, span))
        {
            if at < declaration {
                return false;
            }
            let before = line[..span.start].trim_end();
            let after = line[span.end..].trim_start();
            let mut preceding = i;
            while preceding > 0 && &line[spans[preceding - 1].clone()] == "(" {
                preceding -= 1;
            }
            let previous = preceding.checked_sub(1).map(|j| &line[spans[j].clone()]).unwrap_or("");
            if matches!(previous, "ref" | "out" | "in" | "__makeref" | "nameof")
                || before.ends_with('&')
                || before.ends_with("++")
                || before.ends_with("--")
                || super::stack_lift::begins_with_update(after)
                || after.starts_with('[')
            {
                return false;
            }
            for (j, equal) in spans.iter().enumerate().filter(|(_, s)| &line[(*s).clone()] == "=") {
                let previous = j.checked_sub(1).map(|k| &line[spans[k].clone()]).unwrap_or("");
                let next = spans.get(j + 1).map(|r| &line[r.clone()]).unwrap_or("");
                if matches!(previous, "=" | "!" | "<" | ">") || matches!(next, "=" | ">") {
                    continue;
                }
                if span.start < equal.start {
                    let property = line[span.end..equal.start]
                        .trim()
                        .trim_end_matches(['|', '&', '^'])
                        .trim_end()
                        .strip_prefix('.')
                        .unwrap_or("");
                    if !identifier(property) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn uses(name: &str, lines: &[String]) -> usize {
    lines
        .iter()
        .map(|line| tokens(line).into_iter().filter(|r| &line[r.clone()] == name && !member(line, r)).count())
        .sum()
}

/// `name` is introduced by a declaration or parameter (`Type name` before `=`, `;`, `,` or `)`).
/// The helper reads its destination before the copy it replaces did, which is unobservable
/// for a variable but not for some other bare name with an accessor.
fn declared_local(name: &str, lines: &[String]) -> bool {
    lines.iter().any(|line| {
        let spans = tokens(line);
        spans.iter().enumerate().any(|(index, span)| {
            &line[span.clone()] == name
                && index > 0
                && {
                    let kind = &line[spans[index - 1].clone()];
                    identifier(kind) && !keyword(kind) && !matches!(kind, "return" | "goto" | "case" | "else" | "in")
                }
                && spans.get(index + 1).is_some_and(|next| matches!(&line[next.clone()], "=" | ";" | "," | ")"))
        })
    })
}

fn complete_call<'a>(text: &'a str, name: &str) -> Option<Vec<&'a str>> {
    let text = text.trim();
    let spans = tokens(text);
    let open = spans.iter().position(|r| &text[r.clone()] == "(")?;
    if open == 0 || text[..spans[open].start].trim() != name {
        return None;
    }
    let (end, args) = call(text, &spans, open - 1)?;
    (end == text.len()).then(|| args.into_iter().map(|r| text[r].trim()).collect())
}

/// A multi-slot result whose every slot is read once, in order, immediately after the producer
/// and copied as one block. `generic` additionally accepts destinations that are not a member of
/// a known view. The byte count must end inside the last slot (`8 * slots` or a proper prefix of
/// the final slot), so every unpacked slot is exactly a cell of the copied snapshot.
fn value_store(
    lines: &[String],
    start: usize,
    known: &HashMap<String, (usize, TypeKey)>,
    generic: bool,
) -> Option<ValueStore> {
    let (statement, comment) = trailing_comment(lines[start].trim());
    let declaration = statement.strip_prefix("VmValues ")?.strip_suffix(';')?;
    let (result, expression) = declaration.split_once(" = ")?;
    if !(result.starts_with("result_") || result.starts_with("v_")) || !identifier(result) || expression.is_empty() {
        return None;
    }
    let mut cells = Vec::new();
    let mut next = start + 1;
    while let Some(line) = lines.get(next) {
        let Some(declaration) = line.trim().strip_prefix("VmValue ").and_then(|s| s.strip_suffix(';')) else {
            break;
        };
        let Some((cell, read)) = declaration.split_once(" = ") else {
            break;
        };
        if !cell.starts_with("v_") || !identifier(cell) || read != format!("{result}[{}]", cells.len()) {
            break;
        }
        cells.push(cell.to_owned());
        next += 1;
    }
    if !(2..=255).contains(&cells.len())
        || cells.iter().collect::<HashSet<_>>().len() != cells.len()
        || cells.contains(&result.to_owned())
        || uses(result, lines) != cells.len() + 1
        || cells.iter().any(|cell| uses(cell, lines) != 2)
    {
        return None;
    }
    let copy = complete_call(lines.get(next)?.trim().strip_suffix(';')?, "Vm.Intrinsic")?;
    if copy.len() != 5 || copy[0] != "\"copy_bytes\"" || copy[1] != "0" {
        return None;
    }
    let bytes = number(copy[4])?;
    if bytes.div_ceil(8) != cells.len() as u64 {
        return None;
    }
    let source = complete_call(copy[3], "Vm.Address")?;
    if source.len() != 2 || source[1] != "0" {
        return None;
    }
    let snapshot = complete_call(source[0].strip_prefix("new ")?, "VmValues")?;
    if snapshot != cells.iter().map(String::as_str).collect::<Vec<_>>() {
        return None;
    }
    let view =
        complete_call(copy[2], "byte_offset").filter(|destination| destination.len() == 2).and_then(|destination| {
            let receiver = destination[0].strip_prefix("((VmValue)")?.strip_suffix(')')?;
            let (declared, key) = known.get(receiver)?;
            let offset = number(destination[1])?;
            (*declared < start).then(|| StoreTarget::View { receiver: receiver.into(), key: key.clone(), offset })
        });
    let target = match view {
        Some(view) => view,
        None if generic => {
            let (base, offset) = match complete_call(copy[2], "byte_offset") {
                Some(destination) if destination.len() == 2 => (destination[0], Some(number(destination[1])?)),
                Some(_) => return None,
                None => (copy[2], None),
            };
            let name = base.strip_prefix("((VmValue)").and_then(|s| s.strip_suffix(')')).unwrap_or(base);
            if !identifier(name)
                || keyword(name)
                || name == result
                || name == SLOT_STORES
                || cells.iter().any(|cell| cell == name)
                || !declared_local(name, lines)
            {
                return None;
            }
            StoreTarget::Address { base: base.to_owned(), offset }
        }
        None => return None,
    };
    Some(ValueStore { target, bytes, expression: expression.into(), comment: comment.into(), end: next + 1 })
}

/// Apply after CFG copy propagation and before expression cleanup. Other uses of a wrapped
/// temporary explicitly convert back to VmValue: this preserves inferred `var` types, boxing,
/// generic inference, overloaded calls and identity-sensitive APIs, as well as ordinary aliases.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    let mut allocations: Vec<_> =
        lines.iter().enumerate().filter_map(|(index, line)| allocation(index, line)).collect();
    allocations.retain(|allocation| immutable(allocation, &lines));
    if allocations.is_empty() {
        return lines;
    }
    let names: HashSet<_> = allocations.iter().map(|a| a.name.as_str()).collect();
    let accesses: Vec<_> = lines.iter().map(|line| accesses(line, &names)).collect();
    let used: HashSet<_> = accesses.iter().flatten().map(|a| a.receiver.as_str()).collect();
    // Reserve future declarations and escaped spellings as well as names already in scope.
    // Reserving all identifiers also avoids shadowing unqualified method calls.
    let identifiers: HashSet<String> = lines
        .iter()
        .flat_map(|line| {
            tokens(line).into_iter().filter_map(|range| {
                let token = line[range].trim_start_matches('@');
                identifier(token).then(|| token.to_owned())
            })
        })
        .collect();
    let mut used_locals = identifiers.clone();
    let mut views = HashMap::new();
    for allocation in allocations.iter().filter(|a| used.contains(a.name.as_str())) {
        let Some(type_name) = definitions.register(&allocation.key, &allocation.metadata, &identifiers) else {
            continue;
        };
        used_locals.insert(type_name.clone());
        let local_name = if allocation.key.is_compound_settings() || allocation.key.is_control_flags() {
            let base = if allocation.key.is_compound_settings() { "settings" } else { "controlFlags" };
            let mut name = base.to_owned();
            let mut suffix = 2;
            while !used_locals.insert(name.clone()) {
                name = format!("{base}{suffix}");
                suffix += 1;
            }
            name
        } else {
            allocation.name.clone()
        };
        views.insert(allocation.name.clone(), View { type_name, local_name });
        let definition = definitions.types.get_mut(&allocation.key).unwrap();
        for access in accesses.iter().flatten().filter(|a| a.receiver == allocation.name) {
            let flags = definition.fields.entry(access.field.clone()).or_default();
            flags.read |= access.value.is_none();
            flags.write |= access.value.is_some();
        }
    }
    let lines = lines
        .iter()
        .enumerate()
        .map(|(index, line)| {
            if let Some(allocation) = allocations.iter().find(|a| a.line == index && views.contains_key(&a.name)) {
                let indent = &line[..line.len() - line.trim_start().len()];
                let view = &views[&allocation.name];
                format!("{indent}var {} = {}.Create();", view.local_name, view.type_name)
            } else {
                rewrite(line, 0..line.len(), &tokens(line), &accesses[index], &views)
            }
        })
        .collect();
    compound_bits(lines, definitions, &views, &allocations)
}

/// The unsigned projection is used only for exact read/modify/write bit operations. Other
/// accesses keep the original VmValue property, including its high-bit representation.
fn compound_bits(
    lines: Vec<String>,
    definitions: &mut Definitions,
    views: &HashMap<String, View>,
    allocations: &[Allocation],
) -> Vec<String> {
    lines
        .into_iter()
        .map(|line| {
            let text = line.trim();
            let Some((lhs, rhs)) = text.split_once(" = ") else {
                return line;
            };
            let Some((receiver, property)) = lhs.split_once('.') else {
                return line;
            };
            let Some((original, _)) = views.iter().find(|(_, view)| view.local_name == receiver) else {
                return line;
            };
            let Some(offset) = property.strip_prefix("I32_").and_then(|s| u64::from_str_radix(s, 16).ok()) else {
                return line;
            };
            let prefix = format!("unchecked(as_u32({lhs}) ");
            let Some(rest) = rhs.strip_prefix(&prefix).and_then(|s| s.strip_suffix(");")) else {
                return line;
            };
            let Some((operator, operand)) = rest.split_once(' ') else {
                return line;
            };
            if !matches!(operator, "|" | "&" | "^") {
                return line;
            }
            let Some(inner) = operand.strip_prefix("as_u32(").and_then(|s| s.strip_suffix(')')) else {
                return line;
            };
            let spans = tokens(operand);
            if call(operand, &spans, 0).is_none_or(|(end, args)| end != operand.len() || args.len() != 1) {
                return line;
            }
            let allocation = allocations.iter().find(|a| a.name == *original).unwrap();
            let field = Field { offset, kind: "i32".into() };
            let Some(access) = definitions.types.get_mut(&allocation.key).and_then(|d| d.fields.get_mut(&field)) else {
                return line;
            };
            access.bits32 = true;
            let operand =
                number(inner).map_or_else(|| format!("unchecked({operand})"), |bits| format!("0x{:X}U", bits as u32));
            let indent = &line[..line.len() - line.trim_start().len()];
            format!("{indent}{receiver}.Bits32_{offset:02X} {operator}= {operand};")
        })
        .collect()
}

pub(super) fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.starts_with('_') || text.as_bytes()[0].is_ascii_alphabetic())
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

pub(super) fn number(text: &str) -> Option<u64> {
    let text = text.trim().trim_end_matches(['u', 'U', 'l', 'L']);
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}

fn allocation(index: usize, line: &str) -> Option<Allocation> {
    let statement = line.trim().strip_prefix("VmValue ")?.strip_suffix(';')?;
    let (name, expression) = statement.split_once(" = ")?;
    if !name.starts_with("v_") || !identifier(name) {
        return None;
    }
    let metadata = expression.strip_prefix("Vm.NewObject(")?.strip_suffix(')')?;
    let key = type_key(metadata)?;
    Some(Allocation { line: index, name: name.into(), metadata: metadata.into(), key })
}

/// Parse exact `new VmType("name", size, indexU, flagsU)` metadata.
fn type_key(metadata: &str) -> Option<TypeKey> {
    let type_call = metadata.strip_prefix("new ")?;
    let spans = tokens(type_call);
    if spans.first().is_none_or(|span| &type_call[span.clone()] != "VmType") {
        return None;
    }
    let (end, args) = call(type_call, &spans, 0)?;
    if end != type_call.len() || args.len() != 4 {
        return None;
    }
    let name_literal = type_call[args[0].clone()].trim();
    let literal_tokens = tokens(name_literal);
    if literal_tokens.len() != 1 || !name_literal.starts_with('"') || !name_literal.ends_with('"') {
        return None;
    }
    Some(TypeKey {
        name_literal: name_literal.into(),
        size: number(&type_call[args[1].clone()])?,
        index: u32::try_from(number(&type_call[args[2].clone()])?).ok()?,
        flags: u32::try_from(number(&type_call[args[3].clone()])?).ok()?,
    })
}

pub(super) fn member(text: &str, span: &Range<usize>) -> bool {
    text[..span.start].trim_end().ends_with('.')
}

fn immutable(allocation: &Allocation, lines: &[String]) -> bool {
    for (line_index, line) in lines.iter().enumerate() {
        let spans = tokens(line);
        for (index, span) in spans
            .iter()
            .enumerate()
            .filter(|(_, span)| line[(*span).clone()].trim_start_matches('@') == allocation.name)
        {
            if member(line, span) {
                continue;
            }
            if line_index == allocation.line && index == 1 {
                continue;
            }
            if line_index < allocation.line {
                return false;
            }
            let before = line[..span.start].trim_end();
            let after = line[span.end..].trim_start();
            let previous = index.checked_sub(1).map(|i| &line[spans[i].clone()]).unwrap_or("");
            if matches!(previous, "ref" | "out" | "in")
                || before.ends_with('&')
                || before.ends_with("++")
                || before.ends_with("--")
                || super::stack_lift::begins_with_update(after)
                || after.starts_with('.')
                || after.starts_with('[')
                || before.ends_with("__makeref(")
                || before.ends_with("nameof(")
            {
                return false;
            }
            // Any assignment with this name on its left (including deconstruction), as well as
            // unfamiliar compound assignments, defeats the immutable-allocation proof.
            for (equal_index, equal) in spans.iter().enumerate().filter(|(_, r)| &line[(*r).clone()] == "=") {
                let adjacent_equal = equal_index.checked_sub(1).is_some_and(|i| &line[spans[i].clone()] == "=")
                    || spans.get(equal_index + 1).is_some_and(|r| &line[r.clone()] == "=");
                let comparison =
                    equal_index.checked_sub(1).is_some_and(|i| matches!(&line[spans[i].clone()], "!" | "<" | ">"));
                if !adjacent_equal && !comparison && span.start < equal.start {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn known_kind(kind: &str) -> bool {
    matches!(kind, "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" | "f32" | "f64" | "ref")
}

fn accesses(line: &str, names: &HashSet<&str>) -> Vec<Access> {
    let spans = tokens(line);
    let mut result = Vec::new();
    for (index, span) in spans.iter().enumerate() {
        if member(line, span) {
            continue;
        }
        let helper = &line[span.clone()];
        let (store, kind) = if let Some(kind) = helper.strip_prefix("load_") {
            (false, kind)
        } else if let Some(kind) = helper.strip_prefix("store_") {
            (true, kind)
        } else {
            continue;
        };
        if !known_kind(kind) {
            continue;
        }
        let Some((end, args)) = call(line, &spans, index) else {
            continue;
        };
        if args.len() != if store { 3 } else { 2 } {
            continue;
        }
        let receiver = line[args[0].clone()].trim();
        if !names.contains(receiver) {
            continue;
        }
        let Some(offset) = number(&line[args[1].clone()]) else {
            continue;
        };
        // Property assignments replace only whole statements, never nested expressions/lambdas.
        if store
            && (!line[..span.start].trim().is_empty()
                || tokens(&line[end..]).iter().map(|r| &line[end..][r.clone()]).collect::<Vec<_>>() != [";"])
        {
            continue;
        }
        result.push(Access {
            span: span.start..end,
            receiver: receiver.into(),
            field: Field { offset, kind: kind.into() },
            value: store.then(|| args[2].clone()),
        });
    }
    result
}

fn rewrite(
    line: &str,
    range: Range<usize>,
    spans: &[Range<usize>],
    accesses: &[Access],
    views: &HashMap<String, View>,
) -> String {
    let mut result = String::new();
    let mut copied = range.start;
    for span in spans.iter().filter(|span| span.start >= range.start && span.end <= range.end) {
        if span.start < copied {
            continue;
        }
        if let Some(access) = accesses
            .iter()
            .find(|a| a.span.start == span.start && a.span.end <= range.end && views.contains_key(&a.receiver))
        {
            result.push_str(&line[copied..span.start]);
            result.push_str(&format!("{}.{}", views[&access.receiver].local_name, access.field.name()));
            if let Some(value) = &access.value {
                result.push_str(" = ");
                result.push_str(rewrite(line, value.clone(), spans, accesses, views).trim());
            }
            copied = access.span.end;
        } else if views.contains_key(&line[span.clone()]) && !member(line, span) {
            result.push_str(&line[copied..span.start]);
            result.push_str(&format!("((VmValue){})", views[&line[span.clone()]].local_name));
            copied = span.end;
        }
    }
    result.push_str(&line[copied..range.end]);
    result
}

/// Token spans include punctuation but exclude comments; quoted literals remain opaque.
pub(super) fn tokens(text: &str) -> Vec<Range<usize>> {
    let bytes = text.as_bytes();
    let mut result = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"//") {
            break;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        let start = i;
        let verbatim = bytes[i..].starts_with(b"@\"");
        if verbatim {
            i += 1;
        }
        if matches!(bytes[i], b'"' | b'\'') {
            let quote = bytes[i];
            i += 1;
            while i < bytes.len() {
                if !verbatim && bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == quote {
                    i += 1;
                    if verbatim && bytes.get(i) == Some(&quote) {
                        i += 1;
                    } else {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'@') {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
        } else {
            // Advance a full UTF-8 character so slices always remain valid even in unknown text.
            i += text[i..].chars().next().unwrap().len_utf8();
        }
        result.push(start..i);
    }
    result
}

pub(super) fn call(text: &str, spans: &[Range<usize>], name: usize) -> Option<(usize, Vec<Range<usize>>)> {
    let open = spans.get(name + 1)?;
    if &text[open.clone()] != "(" {
        return None;
    }
    let mut closing = vec![")"];
    let mut begin = open.end;
    let mut args = Vec::new();
    for span in &spans[name + 2..] {
        let token = &text[span.clone()];
        match token {
            "(" => closing.push(")"),
            "[" => closing.push("]"),
            "{" => closing.push("}"),
            ")" | "]" | "}" => {
                if closing.pop()? != token {
                    return None;
                }
                if closing.is_empty() {
                    if !text[begin..span.start].trim().is_empty() {
                        args.push(begin..span.start);
                    }
                    return Some((span.end, args));
                }
            }
            "," if closing.len() == 1 => {
                args.push(begin..span.start);
                begin = span.end;
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(code: &str) -> (String, String) {
        let mut definitions = Definitions::default();
        let lines = recover(code.lines().map(str::to_owned).collect(), &mut definitions);
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        (lines.join("\n"), String::from_utf8(helpers).unwrap())
    }

    const ALLOC: &str =
        "VmValue v_000003_0 = Vm.NewObject(new VmType(\"type_B56C0F4D49E959A8\", 96, 30567U, 0x000C0002U));";

    #[test]
    fn labels_only_the_proven_control_mask_type() {
        let raw = "VmValue v_1 = Vm.NewObject(new VmType(\"type_5236DDF1E4BA6ABC\", 12, 32085U, 0x00080003U));\nstore_i32(v_1, 0x8, unchecked(as_u32(load_i32(v_1, 0x8)) | as_u32(4)));\nF(load_i32(v_1, 0x8), load_i32(v_1, 0xC), load_i32(v_1, 0x10));";
        let mut definitions = Definitions::default();
        let recovered = recover(raw.lines().map(str::to_owned).collect(), &mut definitions);
        let body = definitions.label_control_masks(recovered).join("\n");
        assert!(body.contains("var controlFlags = Inferred_ControlFlagUpdate.Create();"), "{body}");
        assert!(body.contains("controlFlags.OverrideBits |= 0x4U;"), "{body}");
        assert!(
            body.contains("F(controlFlags.OverrideMask, controlFlags.ValueMask, controlFlags.ReleaseMask)"),
            "{body}"
        );
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(helpers.contains("get => Bits32_08;"));
        assert!(helpers.contains("get => I32_10;"));
        let neutral = raw.replace("5236DDF1E4BA6ABC", "5236DDF1E4BA6ABD");
        assert!(!run(&neutral).0.contains("controlFlags"));
        let mismatched = raw.replace(", 12,", ", 16,");
        assert!(!run(&mismatched).0.contains("controlFlags"));
    }

    #[test]
    fn fields_are_grouped_by_proven_allocation_and_keep_the_exact_helpers() {
        let (body, definitions) = run(&format!("{ALLOC}\nstore_i32(v_000003_0, 0x8, 2);\nstore_ref(v_000003_0, 0x10, v_000003_0);\nreturn load_i32(v_000003_0, 0x8);"));
        assert!(body.contains("var settings = Inferred_CompoundSettings.Create();"));
        assert!(!body.contains("Vm.NewObject("));
        assert!(body.contains("settings.I32_08 = 2;"), "{body}");
        assert!(body.contains("settings.REF_10 = ((VmValue)settings);"));
        assert!(body.contains("return settings.I32_08;"));
        assert!(definitions.contains("get => load_i32(handle, 0x8);"));
        assert!(definitions.contains("set => store_i32(handle, 0x8, value);"));
        assert!(definitions.contains("set => store_ref(handle, 0x10, value);"));
        assert!(definitions.contains("96, 30567U, 0x000C0002U"));
        assert_eq!(definitions.matches("Vm.NewObject(").count(), 1);
        assert!(definitions.contains("new Inferred_CompoundSettings(Vm.NewObject(new VmType(\"type_B56C0F4D49E959A8\", 96, 30567U, 0x000C0002U)))"));
    }

    #[test]
    fn nested_values_duplicate_getters_and_redundant_stores_are_preserved() {
        let (body, definitions) = run(&format!("{ALLOC}\nstore_i32(v_000003_0, 8, Combine(load_i32(v_000003_0, 8), Source()));\nstore_i32(v_000003_0, 8, Combine(Source(), load_i32(v_000003_0, 8)));\nreturn Combine(load_i32(v_000003_0, 8), load_i32(v_000003_0, 8));"));
        assert_eq!(body.matches(".I32_08 = ").count(), 2);
        assert_eq!(body.matches(".I32_08").count(), 6);
        assert!(body.contains("Combine(settings.I32_08, Source())"));
        assert!(body.contains("Combine(Source(), settings.I32_08)"));
        assert!(body.contains("Combine(settings.I32_08, settings.I32_08)"));
        assert_eq!(definitions.matches("public VmValue I32_08").count(), 1);
    }

    #[test]
    fn width_sign_and_reference_accesses_do_not_share_properties() {
        let (body, definitions) = run(&format!("{ALLOC}\nstore_i8(v_000003_0, 8, 255);\nstore_ref(v_000003_0, 8, 0);\nreturn Combine(load_u8(v_000003_0, 8), Combine(load_i8(v_000003_0, 8), load_u64(v_000003_0, 8)));"));
        for property in ["I8_08", "REF_08", "U8_08", "U64_08"] {
            assert!(body.contains(property));
        }
        for helper in ["store_i8", "store_ref", "load_u8", "load_i8", "load_u64"] {
            assert!(definitions.contains(helper));
        }
        assert!(!definitions.contains("store_u64"));
    }

    #[test]
    fn reassignment_mutation_and_ref_exposure_defeat_the_view_proof() {
        for use_site in [
            "v_000003_0 = Other();",
            "v_000003_0 += 1;",
            "v_000003_0++;",
            "++v_000003_0;",
            "Mutate(ref v_000003_0);",
            "Mutate(out v_000003_0);",
            "Observe(in v_000003_0);",
            "ref VmValue alias = ref v_000003_0;",
            "(v_000003_0, other) = Pair();",
            "v_000003_0.Bits = 9;",
            "Observe(__makeref(v_000003_0));",
            "Observe(nameof(v_000003_0));",
        ] {
            let source = format!("{ALLOC}\n{use_site}\nreturn load_i32(v_000003_0, 8);");
            let (body, definitions) = run(&source);
            assert_eq!(body, source, "{use_site}");
            assert!(definitions.is_empty());
        }
    }

    #[test]
    fn aliases_boxing_generic_inference_and_call_overloads_keep_vmvalue_type() {
        let (body, _) = run(&format!("{ALLOC}\nVmValue alias = v_000003_0;\nvar inferred = v_000003_0;\nobject boxed = v_000003_0;\nGeneric(v_000003_0);\nreturn Combine(load_i32(v_000003_0, 8), load_i32(alias, 8));"));
        assert!(body.contains("VmValue alias = ((VmValue)settings);"));
        assert!(body.contains("var inferred = ((VmValue)settings);"));
        assert!(body.contains("object boxed = ((VmValue)settings);"));
        assert!(body.contains("Generic(((VmValue)settings));"));
        assert!(body.contains("load_i32(alias, 8)"));
    }

    #[test]
    fn strings_comments_unqualified_names_and_arbitrary_receivers_are_not_guessed() {
        let (body, _) = run(&format!("{ALLOC}\nSay(\"load_i32(v_000003_0, 8)\");\n// store_i32(v_000003_0, 8, 0);\nstore_i32(v_000003_0, 8, Value(\"comma, and )\")); // keep comment\nreturn Combine(load_i32(other, 8), Other.v_000003_0);"));
        assert!(body.contains("Say(\"load_i32(v_000003_0, 8)\")"));
        assert!(body.contains("// store_i32(v_000003_0, 8, 0);"));
        assert!(body.contains("settings.I32_08 = Value(\"comma, and )\"); // keep comment"));
        assert!(body.contains("load_i32(other, 8)"));
        assert!(body.contains("Other.v_000003_0"));
        let (body, defs) = run("VmValue v_1 = Factory();\nreturn load_i32(v_1, 8);");
        assert!(body.contains("load_i32(v_1, 8)"));
        assert!(defs.is_empty());
    }

    #[test]
    fn shared_registry_merges_metadata_exactly_and_disambiguates_class_names() {
        let mut definitions = Definitions::default();
        for (name, size, index) in [("Foo.Bar", 16, 1), ("Foo_Bar", 16, 2), ("Foo.Bar", 24, 1), ("Foo.Bar", 16, 1)] {
            let code = format!(
                "VmValue v_1 = Vm.NewObject(new VmType(\"{name}\", {size}, {index}U, 2U));\nreturn load_i32(v_1, 8);"
            );
            recover(code.lines().map(str::to_owned).collect(), &mut definitions);
        }
        let mut output = Vec::new();
        definitions.write(&mut output).unwrap();
        let output = String::from_utf8(output).unwrap();
        assert_eq!(output.matches("private sealed class").count(), 3);
        for name in ["Object_Foo_Bar", "Object_Foo_Bar_2", "Object_Foo_Bar_3"] {
            assert!(output.contains(&format!("class {name}\n")));
        }
    }

    #[test]
    fn settings_names_avoid_existing_escaped_and_future_identifiers() {
        let second = ALLOC.replace("v_000003_0", "v_000009_0");
        let (body, definitions) = run(&format!("VmValue settings = 1;\nVmValue @settings2 = 2;\n{ALLOC}\n{second}\nstore_i32(v_000003_0, 8, settings);\nstore_i32(v_000009_0, 8, @settings2);\nVmValue settings3 = 3;\nreturn Combine(load_i32(v_000003_0, 8), load_i32(v_000009_0, 8));"));
        assert!(body.contains("var settings4 = Inferred_CompoundSettings.Create();"), "{body}");
        assert!(body.contains("var settings5 = Inferred_CompoundSettings.Create();"));
        assert!(body.contains("settings4.I32_08 = settings;"));
        assert!(body.contains("settings5.I32_08 = @settings2;"));
        assert!(body.contains("VmValue settings3 = 3;"));
        assert_eq!(body.matches(".Create()").count(), 2);
        assert_eq!(definitions.matches("Vm.NewObject(").count(), 1);
        let (body, _) =
            run(&format!("{ALLOC}\n{second}\nstore_i32(v_000003_0, 8, 1);\nreturn load_i32(v_000009_0, 8);"));
        assert!(body.contains("var settings = Inferred_CompoundSettings.Create();"));
        assert!(body.contains("var settings2 = Inferred_CompoundSettings.Create();"));
    }

    #[test]
    fn factory_type_names_cannot_be_shadowed_by_existing_locals() {
        let source = "VmValue Object_Test = 7;\nVmValue v_1 = Vm.NewObject(new VmType(\"type_Test\", 64, 1U, 2U));\nstore_i32(v_1, 8, Object_Test);\nreturn load_i32(v_1, 8);";
        let (body, _) = run(source);
        assert!(body.contains("var v_1 = Object_Test_2.Create();"), "{body}");
        let mut definitions = Definitions::default();
        recover(
            "VmValue v_1 = Vm.NewObject(new VmType(\"type_Test\", 64, 1U, 2U));\nreturn load_i32(v_1, 8);"
                .lines()
                .map(str::to_owned)
                .collect(),
            &mut definitions,
        );
        // The registry may already have emitted Object_Test in an earlier function. A later
        // collision keeps this allocation unchanged instead of emitting an ambiguous factory.
        let actual = recover(source.lines().map(str::to_owned).collect(), &mut definitions).join("\n");
        assert_eq!(actual, source);
    }

    #[test]
    fn bit_updates_use_an_unsigned_projection_without_changing_other_accesses() {
        let (body, helpers) = run(&format!("{ALLOC}\nstore_i32(v_000003_0, 8, unchecked(as_u32(load_i32(v_000003_0, 8)) | as_u32(0x100000080UL)));\nreturn load_i32(v_000003_0, 8);"));
        assert!(body.contains("settings.Bits32_08 |= 0x80U;"), "{body}");
        assert!(body.contains("return settings.I32_08;"));
        assert!(helpers.contains("public uint Bits32_08"));
        let (body, _) = run(&format!(
            "{ALLOC}\nstore_i32(v_000003_0, 8, unchecked(as_u32(load_i32(v_000003_0, 12)) | as_u32(1)));"
        ));
        assert!(!body.contains("Bits32_"));
    }

    #[test]
    fn cleanup_exposes_bit_updates_after_temporary_reads_are_folded() {
        let code = format!("{ALLOC}\nVmValue v_4 = load_i32(v_000003_0, 8);\nstore_i32(v_000003_0, 8, unchecked(as_u32(v_4) | as_u32(1)));\nreturn v_000003_0;");
        let mut defs = Definitions::default();
        let lines = recover(code.lines().map(str::to_owned).collect(), &mut defs);
        let lines = super::super::expr_simplify::simplify(lines);
        let result = defs.simplify_bits(lines).join("\n");
        assert!(result.contains("settings.Bits32_08 |= 0x1U;"), "{result}");
    }

    fn aggregate_source(cells: usize) -> String {
        let mut code = "VmValue v_object = Vm.NewObject(new VmType(\"type_Test\", 96, 1U, 2U));\nstore_ref(v_object, 16, v_object);\nVmValues result_0 = Produce(v_object);\n".to_owned();
        for i in 0..cells {
            code.push_str(&format!("VmValue v_{i} = result_0[{i}];\n"));
        }
        let values = (0..cells).map(|i| format!("v_{i}")).collect::<Vec<_>>().join(", ");
        code.push_str(&format!("Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(v_object, 0x18), Vm.Address(new VmValues({values}), 0), {});\nreturn Checksum(v_object);", cells * 8));
        code
    }

    #[test]
    fn aggregate_store_retains_fresh_snapshots_and_exact_copy_order_in_setter() {
        let mut defs = Definitions::default();
        let lines = recover(aggregate_source(6).lines().map(str::to_owned).collect(), &mut defs);
        let lines = defs.simplify_values(lines).join("\n");
        assert!(lines.contains("v_object.Value48_18 = Produce(((VmValue)v_object));"), "{lines}");
        assert!(!lines.contains("result_0") && !lines.contains("VmValue v_0"));
        let mut helpers = Vec::new();
        defs.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(helpers.contains("VmValue cell5 = value[5];"));
        assert!(helpers.contains(
            "byte_offset(handle, 0x18), Vm.Address(new VmValues(cell0, cell1, cell2, cell3, cell4, cell5), 0), 48"
        ));
        assert!(!helpers.contains("Vm.Address(value,"));
    }

    #[test]
    fn aggregate_store_refuses_reuse_side_entries_effects_and_unstable_receivers() {
        let source = aggregate_source(6);
        let variants = [
            source.replace("return Checksum(v_object);", "Observe(v_0);\nreturn Checksum(v_object);"),
            source.replace("return Checksum(v_object);", "Observe(result_0);\nreturn Checksum(v_object);"),
            source.replace("VmValue v_2 =", "L_000123:\nVmValue v_2 ="),
            source.replace("VmValue v_2 =", "Effect();\nVmValue v_2 ="),
            source.replace("result_0[2]", "result_0[3]"),
            source.replace("v_0, v_1, v_2", "v_1, v_0, v_2"),
            source.replace(", 48);", ", 40);"),
            source.replace(", 48);", ", 49);"),
            source.replace("VmValue v_3 = result_0[3];", "VmValue v_3 = result_0[3]; // note"),
            source.replace("Produce(v_object);", "Produce(v_object); /* note */"),
        ];
        for code in variants {
            let mut defs = Definitions::default();
            let lines = recover(code.lines().map(str::to_owned).collect(), &mut defs);
            let original = lines.clone();
            assert_eq!(defs.simplify_values(lines), original, "{code}");
        }
        for mutation in [
            "v_object = Other();",
            "Change(ref v_object);",
            "Change(ref (v_object));",
            "Observe(__makeref(v_object));",
            "(v_object, other) = Pair();",
        ] {
            let mut defs = Definitions::default();
            let mut lines = recover(source.lines().map(str::to_owned).collect(), &mut defs);
            lines.insert(1, mutation.to_owned());
            let original = lines.clone();
            assert_eq!(defs.simplify_values(lines), original, "{mutation}");
        }
    }

    /// Wide results, `v_` tuples with a callee note, proper prefixes and plain-address
    /// destinations. `kind` 0: member of a view; 1: `byte_offset(local, literal)`; 2: a local.
    fn slot_source(cells: usize, bytes: usize, kind: usize) -> String {
        let mut code = "VmValue v_object = Vm.NewObject(new VmType(\"type_Test\", 96, 1U, 2U));\nstore_ref(v_object, 16, v_object);\n".to_owned();
        let destination = match kind {
            0 => "byte_offset(v_object, 0x18)",
            1 => {
                code.push_str("VmValue target = Keep(v_object);\n");
                "byte_offset(target, 0x18)"
            }
            _ => {
                code.push_str("VmValue target = byte_offset(Keep(v_object), 0x18);\n");
                "target"
            }
        };
        code.push_str("VmValues v_000010_0 = Produce(v_object); // func_000123\n");
        for i in 0..cells {
            code.push_str(&format!("VmValue v_000010_{} = v_000010_0[{i}];\n", i + 1));
        }
        let values = (1..=cells).map(|i| format!("v_000010_{i}")).collect::<Vec<_>>().join(", ");
        code.push_str(&format!("Vm.Intrinsic(\"copy_bytes\", 0, {destination}, Vm.Address(new VmValues({values}), 0), {bytes});\nreturn Checksum(v_object);"));
        code
    }
    fn fold_slots(source: &str, defs: &mut Definitions) -> String {
        let lines = recover(source.lines().map(str::to_owned).collect(), defs);
        let lines = defs.simplify_values(lines);
        defs.simplify_slot_stores(lines).join("\n")
    }

    #[test]
    fn wide_results_prefix_copies_and_callee_notes_fold_into_one_member_store() {
        let mut defs = Definitions::default();
        let lines = fold_slots(&slot_source(17, 136, 0), &mut defs);
        assert!(lines.contains("v_object.Value136_18 = Produce(((VmValue)v_object)); // func_000123"), "{lines}");
        assert!(!lines.contains("v_000010_") && !lines.contains("copy_bytes"), "{lines}");
        // A count that ends inside the last slot keeps every unpacked slot and the exact count.
        let lines = fold_slots(&slot_source(3, 20, 0), &mut defs);
        assert!(lines.contains("v_object.Value20_18 = Produce(((VmValue)v_object)); // func_000123"), "{lines}");
        let mut helpers = Vec::new();
        defs.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(helpers.contains("VmValue cell16 = value[16];") && helpers.contains("cell16), 0), 136);"));
        assert!(helpers.contains("byte_offset(handle, 0x18), Vm.Address(new VmValues(cell0, cell1, cell2), 0), 20);"));
        // The early pass never uses the generic helper; only the late pass does.
        let mut early = Definitions::default();
        let source = slot_source(2, 16, 1);
        let lines = recover(source.lines().map(str::to_owned).collect(), &mut early);
        let original = lines.clone();
        assert_eq!(early.simplify_values(lines), original);
    }

    #[test]
    fn plain_address_destinations_use_the_slot_store_helper_in_original_order() {
        let mut defs = Definitions::default();
        let lines = fold_slots(&slot_source(2, 16, 1), &mut defs);
        assert!(
            lines.contains("Aggregates.Store16_At18(Produce(((VmValue)v_object)), target); // func_000123"),
            "{lines}"
        );
        // A note that only repeats the raw script call's PC is dropped with the statement end.
        let script = slot_source(2, 16, 1)
            .replace("Produce(v_object); // func_000123", "Vm.Script(0x1234U, 0x000123, 2, v_object); // func_000123");
        let lines = fold_slots(&script, &mut defs);
        assert!(
            lines.contains("Aggregates.Store16_At18(Vm.Script(0x1234U, 0x000123, 2, ((VmValue)v_object)), target);\n"),
            "{lines}"
        );
        let lines = fold_slots(&script.replace("// func_000123", "// func_000124"), &mut defs);
        assert!(lines.contains("target); // func_000124\n"), "{lines}");
        let lines = fold_slots(&slot_source(9, 72, 2), &mut defs);
        assert!(lines.contains("Aggregates.Store72(Produce(((VmValue)v_object)), target); // func_000123"), "{lines}");
        let mut helpers = Vec::new();
        defs.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(helpers.contains("public static void Store16_At18(VmValues value, VmValue destination)"));
        assert!(helpers.contains(
            "VmValue cell1 = value[1];\n            Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(destination, 0x18), Vm.Address(new VmValues(cell0, cell1), 0), 16);"
        ));
        assert!(helpers.contains("Vm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues(cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8), 0), 72);"));
    }

    #[test]
    fn slot_store_helper_refuses_effectful_destinations_reuse_and_name_collisions() {
        let source = slot_source(2, 16, 1);
        for code in [
            source.replace("byte_offset(target, 0x18)", "byte_offset(Next(target), 0x18)"),
            source.replace("byte_offset(target, 0x18)", "byte_offset(target, Offset())"),
            source.replace("byte_offset(target, 0x18)", "Vm.Address(frame, 2)"),
            source.replace("byte_offset(target, 0x18)", "target.Address_18"),
            source.replace("byte_offset(target, 0x18)", "byte_offset(v_000010_0, 0x18)"),
            source.replace("byte_offset(target, 0x18)", "byte_offset(v_000010_1, 0x18)"),
            source.replace("byte_offset(target, 0x18)", "byte_offset(this, 0x18)"),
            // Audit round 23: a bare name that no declaration in the function introduces.
            source.replace("byte_offset(target, 0x18)", "byte_offset(Undeclared, 0x18)"),
            source.replace("return Checksum(v_object);", "return Checksum(v_000010_2);"),
            source.replace("VmValue v_000010_2 =", "Effect();\nVmValue v_000010_2 ="),
            source.replace("VmValue target = Keep(v_object);", "VmValue target = Aggregates(v_object);"),
            source.replace(
                "VmValue target = Keep(v_object);",
                "VmValue target = Keep(v_object);\nVmValue @Aggregates = 1;",
            ),
            source.replace(", 16);", ", 8);"),
            source.replace(", 16);", ", 17);"),
        ] {
            let mut defs = Definitions::default();
            let lines = recover(code.lines().map(str::to_owned).collect(), &mut defs);
            let original = lines.clone();
            assert_eq!(defs.simplify_slot_stores(lines), original, "{code}");
        }
    }

    /// The producer can alias destination memory or mutate its tuple during subsequent operations.
    #[test]
    fn export_compiled_aggregate_cases() {
        let Ok(directory) = std::env::var("SC_AGGREGATE_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut code = r#"using System;
using System.Collections.Generic;
using VmValue = System.Int64;
record VmType(string Name,ulong Size,uint Index,uint Flags);
class Check {
static List<string> trace = new();
static Dictionary<long,byte[]> memory = new();
static Dictionary<long,VmValues> addresses = new();
static long objectId, tupleId, pointerId;
static int mode;
static VmValues returned;
class VmValues {
 public readonly long[] cells; public readonly long id; public Func<int,long> getter;
 public VmValues(params long[] cells) { this.cells=cells; id=++tupleId; trace.Add("tuple:"+id+":"+string.Join(",",cells)); }
 public long this[int i] { get { trace.Add("get:"+id+":"+i); return getter==null ? cells[i] : getter(i); } }
}
static class Vm {
 public static long NewObject(VmType type) { long id=++objectId; memory[id]=new byte[128]; for(int i=0;i<128;i++) memory[id][i]=(byte)(i+1); trace.Add("alloc:"+id); return id; }
 public static long Address(VmValues tuple,int index) { trace.Add("address:"+tuple.id+":"+index); if(mode==4) Array.Fill(returned.cells,777L); long id=--pointerId; addresses[id]=tuple; return id; }
 public static void Intrinsic(string name,int count,long destination,long source,int bytes) {
  trace.Add($"copy:{destination}:{source}:{bytes}"); if(mode==5) Array.Fill(returned.cells,888L);
  var cells=addresses[source].cells; var target=memory[destination/256]; int at=(int)(destination%256);
  for(int i=0;i<bytes;i++) target[at+i]=unchecked((byte)(cells[i/8]>>((i%8)*8)));
 }
}
static long byte_offset(long handle,ulong offset) { trace.Add($"offset:{handle}:{offset}"); if(mode==3) Array.Fill(returned.cells,999L); return handle*256+(long)offset; }
static void store_ref(long handle,int offset,long value) { trace.Add($"barrier:{handle}:{offset}:{value}"); for(int i=0;i<8;i++) memory[handle][offset+i]=unchecked((byte)(value>>(i*8))); }
static long Read(long handle,int cell) { ulong bits=0; for(int i=0;i<8;i++) bits|=(ulong)memory[handle][24+cell*8+i]<<(i*8); return unchecked((long)bits); }
static long Keep(long handle) { trace.Add("keep:"+handle); return handle; }
static VmValues Produce(long handle) {
 trace.Add("produce:"+handle); returned=new VmValues(11,22,33,44,55,66,77,88,99,110,121,132,143);
 if(mode==1) returned.getter=i=>Read(handle,i);
 if(mode==2) returned.getter=i=> { long value=returned.cells[i]; if(i>0) returned.cells[i-1]=999; if(i<12) returned.cells[i+1]+=13; return value; };
 if(mode==6) return null;
 if(mode==7) returned.getter=i=> { if(i==1) throw new InvalidOperationException(); return returned.cells[i]; };
 if(mode==8) returned=new VmValues(11);
 return returned;
}
static long Checksum(long handle) { trace.Add("checksum:"+handle); long result=0; foreach(byte b in memory[handle]) result=unchecked(result*31+b); return result; }
static void Reset(int m) { trace.Clear(); memory.Clear(); addresses.Clear(); objectId=tupleId=pointerId=0; returned=null; mode=m; }
static string Execute(Func<long> body) { try { return "return:"+body(); } catch(Exception e) { return "throw:"+e.GetType().FullName; } }
"#.to_owned();
        let mut defs = Definitions::default();
        for cells in [2, 3, 5, 6, 8] {
            let body = aggregate_source(cells);
            let raw = format!("static long Raw{cells}() {{\n{body}\n}}\n");
            let lines = recover(raw.lines().map(str::to_owned).collect(), &mut defs);
            let transformed =
                defs.simplify_values(lines).join("\n").replace(&format!("Raw{cells}("), &format!("Clean{cells}("));
            assert!(transformed.contains(&format!(".Value{}_18 = ", cells * 8)), "{transformed}");
            code.push_str(&raw);
            code.push_str(&transformed);
            code.push('\n');
        }
        // Wide results, `v_` tuples with callee notes, prefix counts and plain-address stores.
        let slot_cases: [(usize, usize, usize, &str); 9] = [
            (12, 96, 0, ".Value96_18 = "),
            (13, 104, 0, ".Value104_18 = "),
            (3, 20, 0, ".Value20_18 = "),
            (2, 9, 0, ".Value9_18 = "),
            (2, 16, 1, "Aggregates.Store16_At18("),
            (13, 104, 1, "Aggregates.Store104_At18("),
            (4, 27, 1, "Aggregates.Store27_At18("),
            (2, 16, 2, "Aggregates.Store16("),
            (9, 72, 2, "Aggregates.Store72("),
        ];
        for (index, (cells, bytes, kind, expected)) in slot_cases.iter().enumerate() {
            let body = slot_source(*cells, *bytes, *kind);
            let raw = format!("static long RawS{index}() {{\n{body}\n}}\n");
            let transformed = fold_slots(&raw, &mut defs).replace(&format!("RawS{index}("), &format!("CleanS{index}("));
            assert!(transformed.contains(expected), "{transformed}");
            code.push_str(&raw);
            code.push_str(&transformed);
            code.push('\n');
        }
        let mut helpers = Vec::new();
        defs.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static void Main() { int count=0; for(int m=0;m<9;m++) {\n");
        let names =
            [2, 3, 5, 6, 8].iter().map(|cells| cells.to_string()).chain((0..slot_cases.len()).map(|i| format!("S{i}")));
        for name in names {
            code.push_str(&format!("Reset(m); var a{name}=Execute(Raw{name}); var t{name}=string.Join(\"|\",trace); Reset(m); var b{name}=Execute(Clean{name}); if(a{name}!=b{name} || t{name}!=string.Join(\"|\",trace)) throw new Exception(\"Aggregate case {name} mode \"+m+\" differed\\n\"+t{name}+\"\\n\"+string.Join(\"|\",trace)); count++;\n"));
        }
        code.push_str("} Console.WriteLine(count+\" aggregate raw/view executions matched, including snapshot identity, overlapping source memory, getter mutations, exceptions, call order and reference barriers.\"); } }\n");
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }

    const RUNTIME_CASES: &[&str] = &[
        "store_i32(v_1, 8, -1);\nstore_i32(v_1, 8, unchecked(as_u32(load_i32(v_1, 8)) & as_u32(0x80000000UL)));\nreturn load_i32(v_1, 8);",
        "store_i32(v_1, 8, 1);\nstore_i32(v_1, 8, unchecked(as_u32(load_i32(v_1, 8)) | as_u32(Mask(v_1))));\nreturn load_i32(v_1, 8);",
        "store_i32(v_1, 8, 42);\nstore_i32(v_1, 8, unchecked(as_u32(load_i32(v_1, 8)) ^ as_u32(0x1000000FFUL)));\nreturn load_i32(v_1, 8);",
        "store_i32(v_1, 8, 2);\nstore_i32(v_1, 8, 2);\nreturn Combine(load_i32(v_1, 8), load_i32(v_1, 8));",
        "store_i32(v_1, 8, Combine(Source(), load_i32(v_1, 8)));\nstore_i32(v_1, 8, Combine(load_i32(v_1, 8), Source()));\nreturn load_i32(v_1, 8);",
        "VmValue alias = v_1;\nstore_i32(v_1, 8, 2);\nMutate(alias);\nreturn load_i32(v_1, 8);",
        "var alias = v_1;\nobject boxed = v_1;\nInspect(boxed);\nGeneric(v_1);\nOverload(v_1);\nstore_i32(v_1, 8, 7);\nreturn Combine(load_i32(alias, 8), v_1);",
        "store_i8(v_1, 8, 255);\nreturn Combine(load_i8(v_1, 8), load_u8(v_1, 8));",
        "store_ref(v_1, 16, v_1);\nstore_i32(v_1, 8, 5);\nreturn load_i32(load_ref(v_1, 16), 8);",
        "VmValue v_2 = Vm.NewObject(new VmType(\"type_Test\", 64, 1U, 2U));\nstore_i32(v_1, 8, 3);\nstore_i32(v_2, 8, 9);\nstore_ref(v_1, 16, v_2);\nreturn Combine(load_i32(v_1, 8), load_i32(load_ref(v_1, 16), 8));",
        "store_u64(v_1, 8, -1);\nstore_i8(v_1, 9, 0);\nreturn Combine(load_u64(v_1, 8), load_i32(v_1, 8));",
        "VmValue settings = 11;\nVmValue @settings2 = 13;\nVmValue v_2 = Vm.NewObject(new VmType(\"type_B56C0F4D49E959A8\", 96, 30567U, 0x000C0002U));\nstore_i32(v_1, 8, settings);\nstore_i32(v_2, 8, @settings2);\nVmValue settings3 = 17;\nreturn Combine(load_i32(v_1, 8), Combine(load_i32(v_2, 8), settings3));",
        "VmValue Object_Test = 4;\nstore_i32(v_1, 8, Object_Test);\nreturn load_i32(v_1, 8);",
    ];

    /// Optional export for compiled, trace-based differential validation with a .NET 8 runtime.
    #[test]
    fn export_compiled_differential_cases() {
        let Ok(directory) = std::env::var("SC_OBJECT_VIEWS_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut code = r#"using System;
using System.Collections.Generic;
using VmValue = System.Int64;
record VmType(string Name, ulong Size, uint Index, uint Flags);
class Check {
static List<string> trace = new();
static Dictionary<long,byte[]> objects = new();
static long next;
static class Vm {
 public static VmValue NewObject(VmType type) { long id=++next; objects.Add(id,new byte[256]); trace.Add($"alloc:{id}:{type}"); return id; }
}
static long Read(long id, int offset, int width, string kind) {
 trace.Add($"load:{kind}:{id}:{offset}"); ulong bits=0;
 for(int i=0;i<width;i++) bits|=(ulong)objects[id][offset+i]<<(i*8);
 return unchecked((long)bits);
}
static void Store(long id, int offset, long value, int width, string kind) {
 trace.Add($"store:{kind}:{id}:{offset}:{value}");
 for(int i=0;i<width;i++) objects[id][offset+i]=unchecked((byte)(value>>(i*8)));
}
static VmValue load_i8(VmValue a,int o)=>unchecked((sbyte)Read(a,o,1,"i8"));
static VmValue load_u8(VmValue a,int o)=>Read(a,o,1,"u8");
static VmValue load_i32(VmValue a,int o)=>unchecked((int)Read(a,o,4,"i32"));
static VmValue load_u64(VmValue a,int o)=>Read(a,o,8,"u64");
static VmValue load_ref(VmValue a,int o)=>Read(a,o,8,"ref");
static uint as_u32(VmValue value)=>unchecked((uint)value);
static uint as_u32(ulong value)=>unchecked((uint)value);
static VmValue Mask(VmValue value) { Store(value,8,4,4,"i32"); return 8; }
static void store_i8(VmValue a,int o,VmValue v)=>Store(a,o,v,1,"i8");
static void store_i32(VmValue a,int o,VmValue v)=>Store(a,o,v,4,"i32");
static void store_u64(VmValue a,int o,VmValue v)=>Store(a,o,v,8,"u64");
static void store_ref(VmValue a,int o,VmValue v) { trace.Add($"barrier:{a}:{v}"); Store(a,o,v,8,"ref"); }
static VmValue Source() { trace.Add("source"); return trace.Count; }
static VmValue Combine(VmValue a,VmValue b)=>unchecked(a*31+b);
static void Mutate(VmValue a)=>store_i32(a,8,42);
static void Inspect(object a)=>trace.Add("boxed:"+a.GetType().FullName);
static void Generic<T>(T a)=>trace.Add("generic:"+typeof(T).FullName);
static void Overload(long a)=>trace.Add("overload:long");
static void Overload(object a)=>trace.Add("overload:object");
static void Reset() { trace.Clear(); objects.Clear(); next=0; }
"#.to_owned();
        let mut definitions = Definitions::default();
        let mut cases = Vec::new();
        for metadata in
            ["new VmType(\"type_Test\", 64, 1U, 2U)", "new VmType(\"type_B56C0F4D49E959A8\", 96, 30567U, 0x000C0002U)"]
        {
            for body in RUNTIME_CASES {
                cases.push(format!("VmValue v_1 = Vm.NewObject({metadata});\n{body}"));
            }
        }
        for (index, body) in cases.iter().enumerate() {
            let raw = format!("static VmValue Raw{index}() {{\n{body}\n}}\n");
            let clean = recover(raw.lines().map(str::to_owned).collect(), &mut definitions)
                .join("\n")
                .replace(&format!("Raw{index}("), &format!("Clean{index}("));
            assert!(clean.contains(".Create()") || body.contains("VmValue Object_Test ="));
            code.push_str(&raw);
            code.push_str(&clean);
            code.push('\n');
        }
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static void Main() {\n");
        for index in 0..cases.len() {
            code.push_str(&format!("Reset(); var a{index}=Raw{index}(); var t{index}=string.Join(\"|\",trace); Reset(); var b{index}=Clean{index}(); if(a{index}!=b{index} || t{index}!=string.Join(\"|\",trace)) throw new Exception(\"Object view case {index} differed\");\n"));
        }
        code.push_str(&format!("Console.WriteLine(\"{} raw/view executions matched, including allocation, loads, stores, aliases, overloads and reference barriers.\");\n}}\n}}", cases.len()));
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
}
