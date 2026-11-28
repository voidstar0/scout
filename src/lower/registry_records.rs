//! Fixed output/prefix views over the original arrays, preserving every memory operation.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone)]
pub(crate) struct NativeOutput {
    qualified_name: String,
    arity: usize,
    output_index: usize,
    byte_count: usize,
}
impl NativeOutput {
    /// The caller must independently verify the native signature and output extent.
    pub(crate) fn new(qualified_name: String, arity: usize, output_index: usize, byte_count: usize) -> Option<Self> {
        if !qualified_name.strip_prefix("Natives.").is_some_and(identifier)
            || output_index >= arity
            || byte_count == 0
            || byte_count % 8 != 0
            || byte_count > 256
        {
            return None;
        }
        Some(Self { qualified_name, arity, output_index, byte_count })
    }
    pub(crate) fn qualified_name(&self) -> &str {
        &self.qualified_name
    }
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Field {
    kind: String,
    offset: usize,
}
impl Field {
    fn name(&self) -> String {
        format!("{}_{:02X}", self.kind.to_ascii_uppercase(), self.offset)
    }
}
#[derive(Default)]
struct BufferDefinition {
    cells: BTreeSet<usize>,
    fields: BTreeSet<Field>,
    clear: bool,
    sources: BTreeSet<usize>,
}
#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    buffers: BTreeMap<usize, BufferDefinition>,
    scratch: BTreeMap<usize, BTreeSet<Field>>,
    compound_roles: bool,
}
impl Definitions {
    /// Names-only aliases for the separately researched compound setup body. These names
    /// denote successive uses of the same live scratch cell, not independent cached values.
    pub(crate) fn label_compound_roles(&mut self, mut lines: Vec<String>) -> Vec<String> {
        let Some(helper) = &self.name else { return lines };
        if lines.iter().any(|line| {
            !line.is_ascii()
                || line.contains("/*")
                || line.contains("@\"")
                || line.contains("\"\"\"")
                || line.contains("$\"")
        }) {
            return lines;
        }
        let validity = Field { kind: "i32".into(), offset: 0 };
        let factory_kind = Field { kind: "i32".into(), offset: 4 };
        if !self.buffers.get(&32).is_some_and(|d| d.fields.contains(&validity))
            || !self.scratch.get(&32).is_some_and(|fields| fields.contains(&factory_kind))
        {
            return lines;
        }
        let views = |class: &str| -> Vec<String> {
            lines
                .iter()
                .filter_map(|line| {
                    let (lhs, rhs) = assignment(line)?;
                    let name = lhs.strip_prefix("var ").filter(|name| identifier(name))?;
                    call(rhs, &format!("new {helper}.{class}"), false)?;
                    Some(name.to_owned())
                })
                .collect()
        };
        let prefixes = views("Buffer32");
        let workspaces = views("Scratch32");
        if prefixes.len() != 1 || workspaces.len() != 1 {
            return lines;
        }
        let (prefix, workspace) = (&prefixes[0], &workspaces[0]);
        for line in &mut lines {
            let original = line.clone();
            let value_role = if let Some((lhs, rhs)) = assignment(&original) {
                if lhs == format!("{workspace}.Value") {
                    if rhs == "0" || rhs == format!("(as_u32({prefix}.I32_00) > 0U ? 1U : 0U)") {
                        Some("SlotAsValidPrefix")
                    } else if rhs == format!("{prefix}.Cell0") {
                        Some("SlotAsHeader")
                    } else if rhs.starts_with("Vm.NewObject(") {
                        Some("SlotAsFactory")
                    } else {
                        None
                    }
                } else if lhs == "local_0" && rhs == format!("{workspace}.Value") {
                    Some("SlotAsFactory")
                } else if rhs.starts_with(&format!("Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 0, 1, {workspace}.Value, ")) {
                    Some("SlotAsFactory")
                } else {
                    None
                }
            } else if original.trim() == format!("if (as_u32({workspace}.Value) != 0)") {
                Some("SlotAsValidPrefix")
            } else {
                None
            };
            let spans = tokens(&original);
            for trio in spans.windows(3).rev() {
                if &original[trio[1].clone()] != "." {
                    continue;
                }
                if original[..trio[0].start].trim_end().ends_with('.') {
                    continue;
                }
                let receiver = &original[trio[0].clone()];
                let member = &original[trio[2].clone()];
                let replacement = match (receiver, member) {
                    (r, "I32_00") if r == prefix => Some("ValidityGate"),
                    (r, "I32_04") if r == workspace => Some("SlotAsHeaderFactoryKind"),
                    (r, "Value") if r == workspace => value_role,
                    _ => None,
                };
                if let Some(name) = replacement {
                    line.replace_range(trio[2].clone(), name);
                }
            }
        }
        self.compound_roles = true;
        lines
    }

    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else {
            return Ok(());
        };
        writeln!(out, "    // Fixed buffer views retain the original storage, live reads and exact prefix transfers.")?;
        writeln!(out, "    private static class {name}\n    {{")?;
        for (bytes, definition) in &self.buffers {
            writeln!(out,"        public readonly struct Buffer{bytes}\n        {{\n            private readonly VmValue[] storage;\n            private readonly int start;\n            public Buffer{bytes}(VmValue[] storage, int start) {{ this.storage = storage; this.start = start; }}\n            public VmValue Address => Vm.Address(storage, start);")?;
            for cell in &definition.cells {
                writeln!(out, "            public VmValue Cell{cell} => storage[start + {cell}];")?;
            }
            write_fields(out, &definition.fields, "start")?;
            if self.compound_roles && *bytes == 32 {
                writeln!(out, "            public VmValue ValidityGate => I32_00;")?;
            }
            if definition.clear {
                writeln!(out,"            public void Clear() => Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(storage, start), {bytes});")?;
            }
            for source in &definition.sources {
                writeln!(out,"            public void CopyFrom(Buffer{source} source, Scratch{bytes} workspace)\n            {{\n                VmValue destination = Vm.Address(storage, start);")?;
                for cell in 0..bytes / 8 {
                    writeln!(out, "                workspace.Cell{cell} = source.Cell{cell};")?;
                }
                writeln!(out, "                workspace.MoveToSelf();")?;
                let cells = (0..bytes / 8).map(|cell| format!("workspace.Cell{cell}")).collect::<Vec<_>>().join(", ");
                writeln!(out,"                Vm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues({cells}), 0), {bytes});\n            }}")?;
            }
            writeln!(out, "        }}")?;
        }
        for (bytes, fields) in &self.scratch {
            writeln!(out,"        public readonly struct Scratch{bytes}\n        {{\n            private readonly VmValue[] storage;\n            private readonly int start, valueIndex;\n            public Scratch{bytes}(VmValue[] storage, int start, int valueIndex) {{ this.storage = storage; this.start = start; this.valueIndex = valueIndex; }}\n            public VmValue Value {{ get => storage[valueIndex]; set => storage[valueIndex] = value; }}")?;
            for cell in 0..bytes / 8 {
                writeln!(out,"            public VmValue Cell{cell} {{ get => storage[start + {cell}]; set => storage[start + {cell}] = value; }}")?;
            }
            write_fields(out, fields, "valueIndex")?;
            if self.compound_roles && *bytes == 32 {
                writeln!(
                    out,
                    "            // One storage slot (Value) is reused in three phases; each SlotAs* member reads or"
                )?;
                writeln!(
                    out,
                    "            // writes that same slot and none is a cached snapshot or a separate field."
                )?;
                for alias in ["SlotAsValidPrefix", "SlotAsHeader", "SlotAsFactory"] {
                    writeln!(out, "            public VmValue {alias} {{ get => Value; set => Value = value; }}")?;
                }
                writeln!(out, "            // Bytes 4..7 of the same slot while it holds the copied header.")?;
                writeln!(out, "            public VmValue SlotAsHeaderFactoryKind => I32_04;")?;
            }
            writeln!(out,"            public void MoveToSelf() => Vm.Intrinsic(\"move_bytes\", 0, Vm.Address(storage, start), byte_offset(Vm.Address(storage, start), 0UL), {bytes});\n        }}")?;
        }
        writeln!(out, "    }}\n")
    }
}
fn write_fields(out: &mut dyn Write, fields: &BTreeSet<Field>, index: &str) -> io::Result<()> {
    for field in fields {
        writeln!(
            out,
            "            public VmValue {} => load_{}(Vm.Address(storage, {index}), 0x{:X}UL);",
            field.name(),
            field.kind,
            field.offset
        )?;
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Cell {
    stack: bool,
    index: usize,
}
struct Transaction {
    begin: usize,
    end: usize,
    pointer: String,
    destination: usize,
    source: usize,
    scratch: usize,
    count: usize,
}
struct Model {
    local_line: usize,
    local_size: usize,
    stack_line: usize,
    stack_size: usize,
    aliases: HashMap<String, Cell>,
    alias_lines: HashSet<usize>,
    transactions: Vec<Transaction>,
    source_bytes: usize,
    value_index: usize,
}

/// Late recovery; unknown output signatures or any unaccounted storage use preserve the input.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions, outputs: &[NativeOutput]) -> Vec<String> {
    if outputs.is_empty() {
        return lines;
    }
    recover_inner(&lines, definitions, outputs).unwrap_or(lines)
}
fn recover_inner(lines: &[String], definitions: &mut Definitions, outputs: &[NativeOutput]) -> Option<Vec<String>> {
    if lines.iter().any(|line| !line.is_ascii()) {
        return None;
    }
    let model = Model::new(lines, outputs)?;
    let identifiers: HashSet<_> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|r| line[r].trim_start_matches('@').to_string()))
        .collect();
    if definitions.name.as_ref().is_some_and(|name| identifiers.contains(name)) {
        return None;
    }
    let first = &model.transactions[0];
    let bytes = first.count * 8;
    let helper = definitions.name.clone().unwrap_or_else(|| available("FixedBuffers", &identifiers));
    let mut reserved = identifiers;
    reserved.insert(helper.clone());
    let storage = available("bufferStorage", &reserved);
    reserved.insert(storage.clone());
    let prefix = available("prefix", &reserved);
    reserved.insert(prefix.clone());
    let source = available("outputBuffer", &reserved);
    reserved.insert(source.clone());
    let workspace = available("workspace", &reserved);
    let mut controlled: HashSet<_> = model.aliases.keys().cloned().collect();
    controlled.extend(["locals".to_string(), "stack".to_string()]);
    controlled.extend(model.transactions.iter().map(|t| t.pointer.clone()));
    let mut buffer_fields = BTreeSet::new();
    let mut scratch_fields = BTreeSet::new();
    let mut prefix_cells = BTreeSet::new();
    let mut source_cells: BTreeSet<_> = (0..first.count).collect();
    let mut cleared = false;
    let mut output = Vec::new();
    let mut native_sites = 0;
    for (i, line) in lines.iter().enumerate() {
        if unsafe_tokens(line, &controlled) {
            return None;
        }
        let indent = &line[..line.len() - line.trim_start().len()];
        if i == model.local_line {
            output.push(format!("{indent}VmValue[] {storage} = new VmValue[{}];", model.local_size));
            output
                .push(format!("{indent}var {prefix} = new {helper}.Buffer{bytes}({storage}, {});", first.destination));
            output.push(format!(
                "{indent}var {source} = new {helper}.Buffer{}({storage}, {});",
                model.source_bytes, first.source
            ));
            continue;
        }
        if i == model.stack_line {
            output.push(format!(
                "{indent}var {workspace} = new {helper}.Scratch{bytes}(new VmValue[{}], {}, {});",
                model.stack_size, first.scratch, model.value_index
            ));
            continue;
        }
        if model.alias_lines.contains(&i) {
            continue;
        }
        if model.transactions.iter().any(|t| t.begin == i) {
            output.push(format!("{indent}{prefix}.CopyFrom({source}, {workspace});"));
            continue;
        }
        if model.transactions.iter().any(|t| (t.begin..t.end).contains(&i)) {
            continue;
        }
        if let Some(args) = call(line, "Vm.Intrinsic", true) {
            if args.len() == 4
                && args[0] == "\"clear_bytes\""
                && integer(args[1]) == Some(0)
                && address(args[2]) == Some(Cell { stack: false, index: first.destination })
                && integer(args[3]) == Some(bytes)
            {
                output.push(format!("{indent}{prefix}.Clear();"));
                cleared = true;
                continue;
            }
        }
        let spans = tokens(line);
        if uses(line, &controlled)
            && spans.iter().any(|r| matches!(&line[r.clone()], "ref" | "out" | "in" | "__makeref" | "nameof" | "&"))
        {
            return None;
        }
        let mut edits: Vec<(Range<usize>, String)> = Vec::new();
        for call in calls(line) {
            if let Some(meta) =
                outputs.iter().find(|m| m.qualified_name == call.name && m.arity == call.arguments.len())
            {
                let arg = call.arguments[meta.output_index].clone();
                if address(&line[arg.clone()]) == Some(Cell { stack: false, index: first.source }) {
                    if meta.byte_count != model.source_bytes {
                        return None;
                    }
                    let text = &line[arg.clone()];
                    let trimmed = arg.start + text.len() - text.trim_start().len()
                        ..arg.end - (text.len() - text.trim_end().len());
                    edits.push((trimmed, format!("{source}.Address")));
                    native_sites += 1;
                }
            }
            if let Some(kind) = call.name.strip_prefix("load_") {
                let Some(width) = width(kind) else {
                    continue;
                };
                if call.arguments.len() != 2 {
                    continue;
                }
                let Some(base) = address(&line[call.arguments[0].clone()]) else {
                    continue;
                };
                let Some(offset) = integer(&line[call.arguments[1].clone()]) else {
                    continue;
                };
                let field = Field { kind: kind.to_string(), offset };
                if base == (Cell { stack: false, index: first.destination }) && offset.checked_add(width)? <= bytes {
                    edits.push((call.range, format!("{prefix}.{}", field.name())));
                    buffer_fields.insert(field);
                } else if base == (Cell { stack: true, index: model.value_index }) && offset.checked_add(width)? <= 8 {
                    edits.push((call.range, format!("{workspace}.{}", field.name())));
                    scratch_fields.insert(field);
                }
            }
        }
        let assignment_lhs = assignment(line).map(|(lhs, _)| lhs);
        for (token_index, span) in spans.iter().enumerate() {
            if edits.iter().any(|(r, _)| r.start <= span.start && r.end >= span.end) {
                continue;
            }
            if member(line, span) {
                continue;
            }
            let text = &line[span.clone()];
            let mut range = span.clone();
            let value = if let Some(cell) = model.aliases.get(text) {
                Some(*cell)
            } else if matches!(text, "locals" | "stack")
                && spans.get(token_index + 1).is_some_and(|r| &line[r.clone()] == "[")
            {
                let close = spans.iter().skip(token_index + 2).find(|r| &line[(*r).clone()] == "]")?;
                range = span.start..close.end;
                indexed(&line[range.clone()])
            } else {
                None
            };
            let Some(cell) = value else {
                continue;
            };
            let after = line[range.end..].trim_start();
            let before = line[..range.start].trim_end();
            let after_tokens = tokens(after);
            let mut next = 0;
            while next < after_tokens.len() && matches!(&after[after_tokens[next].clone()], ")" | "!") {
                next += 1;
            }
            if after_tokens.get(next).is_some_and(|r| matches!(&after[r.clone()], "." | "[")) {
                return None;
            }
            if after.starts_with(['.', '['])
                || after.starts_with("++")
                || after.starts_with("--")
                || before.ends_with("++")
                || before.ends_with("--")
                || line.contains(").")
            {
                return None;
            }
            let lhs = assignment_lhs.is_some_and(|lhs| lhs == &line[range.clone()]);
            // A parenthesized/deconstructed lvalue is still a write. Only the exact
            // mutable workspace-value assignment is represented by a setter below.
            if assignment_lhs.is_some_and(|lhs| {
                let lhs_end = lhs.as_ptr() as usize - line.as_ptr() as usize + lhs.len();
                range.start < lhs_end && !lhs.eq(&line[range.clone()])
            }) || !super::stack_lift::compound_assignments(line).is_empty()
                || line.contains("++")
                || line.contains("--")
            {
                return None;
            }
            let assignments: Vec<_> = spans
                .iter()
                .enumerate()
                .filter_map(|(at, span)| {
                    let previous = at.checked_sub(1).map(|n| &line[spans[n].clone()]).unwrap_or("");
                    let next = spans.get(at + 1).map(|r| &line[r.clone()]).unwrap_or("");
                    (&line[span.clone()] == "="
                        && !matches!(previous, "=" | "!" | "<" | ">")
                        && !matches!(next, "=" | ">"))
                    .then_some(span.start)
                })
                .collect();
            if assignments.iter().any(|&at| range.start < at) && !(lhs && assignments.len() == 1) {
                return None;
            }
            if !lhs && tokens(after).first().is_some_and(|r| matches!(&after[r.clone()], "=" | "+=" | "-=")) {
                return None;
            }
            if tokens(after).windows(2).any(|pair| {
                pair[0].start == 0
                    && matches!(&after[pair[0].clone()], "+" | "-" | "*" | "/" | "%" | "|" | "^" | "&")
                    && &after[pair[1].clone()] == "="
            }) {
                return None;
            }
            let replacement = if cell.stack {
                if cell.index != model.value_index {
                    return None;
                }
                format!("{workspace}.Value")
            } else {
                if lhs {
                    return None;
                }
                if (first.destination..first.destination + first.count).contains(&cell.index) {
                    let relative = cell.index - first.destination;
                    prefix_cells.insert(relative);
                    format!("{prefix}.Cell{relative}")
                } else if (first.source..first.source + model.source_bytes / 8).contains(&cell.index) {
                    let relative = cell.index - first.source;
                    source_cells.insert(relative);
                    format!("{source}.Cell{relative}")
                } else {
                    return None;
                }
            };
            if lhs
                && assignment(line)
                    .is_some_and(|(_, rhs)| tokens(rhs).first().is_some_and(|r| &rhs[r.clone()] == "ref"))
            {
                return None;
            }
            edits.push((range, replacement));
        }
        edits.sort_by_key(|(range, _)| range.start);
        if edits.windows(2).any(|pair| pair[0].0.end > pair[1].0.start) {
            return None;
        }
        let mut rewritten = line.clone();
        for (range, value) in edits.into_iter().rev() {
            rewritten.replace_range(range, &value);
        }
        if uses(&rewritten, &controlled) {
            return None;
        }
        output.push(rewritten);
    }
    if native_sites == 0 {
        return None;
    }
    definitions.name = Some(helper);
    let destination = definitions.buffers.entry(bytes).or_default();
    destination.cells.extend(prefix_cells);
    destination.fields.extend(buffer_fields);
    destination.clear |= cleared;
    destination.sources.insert(model.source_bytes);
    definitions.buffers.entry(model.source_bytes).or_default().cells.extend(source_cells);
    definitions.scratch.entry(bytes).or_default().extend(scratch_fields);
    Some(output)
}
impl Model {
    fn new(lines: &[String], outputs: &[NativeOutput]) -> Option<Self> {
        let arrays = |name: &str| {
            lines.iter().enumerate().filter_map(|(i, line)| array(line, name).map(|size| (i, size))).collect::<Vec<_>>()
        };
        let locals = arrays("locals");
        let stack = arrays("stack");
        if locals.len() != 1 || stack.len() != 1 {
            return None;
        }
        let (local_line, local_size) = locals[0];
        let (stack_line, stack_size) = stack[0];
        if local_size > 1_048_576 || stack_size > 1_048_576 {
            return None;
        }
        let first_edge = lines
            .iter()
            .position(|line| {
                let t = line.trim();
                t.ends_with(':')
                    || t.starts_with("if (")
                    || t.starts_with("goto ")
                    || t.starts_with("switch (")
                    || t.starts_with("return ")
            })
            .unwrap_or(lines.len());
        if local_line >= first_edge || stack_line >= first_edge {
            return None;
        }
        let mut aliases = HashMap::new();
        let mut alias_lines = HashSet::new();
        let mut seen = HashSet::new();
        for (i, line) in lines.iter().enumerate() {
            if let Some((name, cell)) = alias(line) {
                let (declaration, size) = if cell.stack { (stack_line, stack_size) } else { (local_line, local_size) };
                if i <= declaration
                    || i >= first_edge
                    || cell.index >= size
                    || !seen.insert((cell.stack, cell.index))
                    || aliases.insert(name.to_string(), cell).is_some()
                {
                    return None;
                }
                alias_lines.insert(i);
            }
        }
        let transactions: Vec<_> = (0..lines.len()).filter_map(|i| transaction(lines, i, &aliases)).collect();
        let first = transactions.first()?;
        if first.count == 0
            || first.count > 32
            || first.destination.checked_add(first.count)? > local_size
            || first.source.checked_add(first.count)? > local_size
            || first.scratch.checked_add(first.count)? > stack_size
            || transactions.windows(2).any(|p| p[0].end > p[1].begin)
            || transactions.iter().any(|t| {
                (t.destination, t.source, t.scratch, t.count)
                    != (first.destination, first.source, first.scratch, first.count)
                    || aliases.contains_key(&t.pointer)
                    || matches!(t.pointer.as_str(), "locals" | "stack")
            })
        {
            return None;
        }
        let mut sizes = BTreeSet::new();
        for line in lines {
            for call in calls(line) {
                for meta in outputs {
                    if call.name == meta.qualified_name
                        && call.arguments.len() == meta.arity
                        && address(&line[call.arguments[meta.output_index].clone()])
                            == Some(Cell { stack: false, index: first.source })
                    {
                        sizes.insert(meta.byte_count);
                    }
                }
            }
        }
        if sizes.len() != 1 {
            return None;
        }
        let source_bytes = *sizes.first()?;
        if source_bytes < first.count * 8 || first.source.checked_add(source_bytes / 8)? > local_size {
            return None;
        }
        let extras: BTreeSet<_> = aliases
            .values()
            .filter(|c| c.stack && !(first.scratch..first.scratch + first.count).contains(&c.index))
            .map(|c| c.index)
            .collect();
        if extras.len() != 1 {
            return None;
        }
        let value_index = *extras.first()?;
        Some(Self {
            local_line,
            local_size,
            stack_line,
            stack_size,
            aliases,
            alias_lines,
            transactions,
            source_bytes,
            value_index,
        })
    }
}
fn transaction(lines: &[String], begin: usize, aliases: &HashMap<String, Cell>) -> Option<Transaction> {
    let (pointer, rhs) = assignment(lines.get(begin)?)?;
    let pointer = pointer.strip_prefix("VmValue ")?;
    if !identifier(pointer) {
        return None;
    }
    let destination = address(rhs)?;
    if destination.stack {
        return None;
    }
    let mut pairs = Vec::new();
    let mut end = begin + 1;
    while let Some((lhs, rhs)) = lines.get(end).and_then(|line| assignment(line)) {
        let (Some(a), Some(b)) = (cell(lhs, aliases), cell(rhs, aliases)) else {
            break;
        };
        if !a.stack || b.stack {
            return None;
        }
        pairs.push((a.index, b.index));
        end += 1;
        if pairs.len() > 32 {
            return None;
        }
    }
    let &(scratch, source) = pairs.first()?;
    let count = pairs.len();
    if pairs
        .iter()
        .enumerate()
        .any(|(i, &(a, b))| Some(a) != scratch.checked_add(i) || Some(b) != source.checked_add(i))
    {
        return None;
    }
    let moved = call(lines.get(end)?, "Vm.Intrinsic", true)?;
    if moved.len() != 5
        || moved[0] != "\"move_bytes\""
        || integer(moved[1]) != Some(0)
        || address(moved[2]) != Some(Cell { stack: true, index: scratch })
        || integer(moved[4]) != Some(count * 8)
    {
        return None;
    }
    let shifted = call(moved[3], "byte_offset", false)?;
    if shifted.len() != 2
        || address(shifted[0]) != Some(Cell { stack: true, index: scratch })
        || integer(shifted[1]) != Some(0)
    {
        return None;
    }
    let copied = call(lines.get(end + 1)?, "Vm.Intrinsic", true)?;
    if copied.len() != 5
        || copied[0] != "\"copy_bytes\""
        || integer(copied[1]) != Some(0)
        || copied[2] != pointer
        || integer(copied[4]) != Some(count * 8)
    {
        return None;
    }
    let addressed = call(copied[3], "Vm.Address", false)?;
    if addressed.len() != 2 || integer(addressed[1]) != Some(0) {
        return None;
    }
    let tuple = call(addressed[0], "new VmValues", false)?;
    if tuple.len() != count
        || tuple.iter().enumerate().any(|(i, value)| {
            scratch.checked_add(i).is_none_or(|index| cell(value, aliases) != Some(Cell { stack: true, index }))
        })
    {
        return None;
    }
    Some(Transaction {
        begin,
        end: end + 2,
        pointer: pointer.to_string(),
        destination: destination.index,
        source,
        scratch,
        count,
    })
}
fn width(kind: &str) -> Option<usize> {
    match kind {
        "i8" | "u8" => Some(1),
        "i16" | "u16" => Some(2),
        "i32" | "u32" | "f32" => Some(4),
        "i64" | "u64" | "f64" | "ref" => Some(8),
        _ => None,
    }
}
fn array(line: &str, name: &str) -> Option<usize> {
    integer(line.trim().strip_prefix(&format!("VmValue[] {name} = new VmValue["))?.strip_suffix("];")?)
}
fn assignment(text: &str) -> Option<(&str, &str)> {
    let (a, b) = text.trim().strip_suffix(';')?.split_once(" = ")?;
    Some((a.trim(), b.trim()))
}
fn alias(line: &str) -> Option<(&str, Cell)> {
    let (name, rhs) = line.trim().strip_prefix("ref VmValue ")?.strip_suffix(';')?.split_once(" = ref ")?;
    identifier(name).then_some(())?;
    Some((name, indexed(rhs)?))
}
fn indexed(text: &str) -> Option<Cell> {
    let (name, index) = text.trim().strip_suffix(']')?.split_once('[')?;
    Some(Cell {
        stack: match name {
            "locals" => false,
            "stack" => true,
            _ => return None,
        },
        index: integer(index)?,
    })
}
fn cell(text: &str, aliases: &HashMap<String, Cell>) -> Option<Cell> {
    aliases.get(text).copied().or_else(|| indexed(text))
}
fn address(text: &str) -> Option<Cell> {
    let args = call(text, "Vm.Address", false)?;
    if args.len() != 2 {
        return None;
    }
    Some(Cell {
        stack: match args[0] {
            "locals" => false,
            "stack" => true,
            _ => return None,
        },
        index: integer(args[1])?,
    })
}
fn identifier(text: &str) -> bool {
    text.as_bytes().first().is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn integer(text: &str) -> Option<usize> {
    let mut total = 0usize;
    let mut add = true;
    let mut value = true;
    for r in tokens(text) {
        let t = &text[r];
        if value {
            let n = if let Some(hex) = t.strip_prefix("0x") {
                usize::from_str_radix(hex, 16).ok()?
            } else {
                t.parse().ok()?
            };
            total = if add { total.checked_add(n)? } else { total.checked_sub(n)? };
        } else {
            add = match t {
                "+" => true,
                "-" => false,
                _ => return None,
            };
        }
        value = !value;
    }
    (!value).then_some(total)
}
fn available(base: &str, names: &HashSet<String>) -> String {
    let mut name = base.to_string();
    let mut i = 2;
    while names.contains(&name) {
        name = format!("{base}{i}");
        i += 1;
    }
    name
}
fn uses(text: &str, names: &HashSet<String>) -> bool {
    tokens(text).iter().any(|r| names.contains(text[r.clone()].trim_start_matches('@')))
}
fn member(text: &str, span: &Range<usize>) -> bool {
    text[..span.start].trim_end().ends_with('.')
}
fn unsafe_tokens(text: &str, names: &HashSet<String>) -> bool {
    text.contains("\"\"\"")
        || tokens(text).iter().any(|r| {
            let t = &text[r.clone()];
            matches!(t, "@" | "$" | "\\") || (t.starts_with('@') && names.contains(t.trim_start_matches('@')))
        })
}
struct Call {
    name: String,
    range: Range<usize>,
    arguments: Vec<Range<usize>>,
}
fn calls(text: &str) -> Vec<Call> {
    let t = tokens(text);
    let mut result = Vec::new();
    for i in 0..t.len().saturating_sub(1) {
        if !identifier(&text[t[i].clone()]) || &text[t[i + 1].clone()] != "(" {
            continue;
        }
        let mut start = i;
        while start >= 2 && &text[t[start - 1].clone()] == "." && identifier(&text[t[start - 2].clone()]) {
            start -= 2;
        }
        let name: String = t[start..=i].iter().map(|r| &text[r.clone()]).collect();
        let mut depth = vec![")"];
        let mut args = Vec::new();
        let mut begin = t[i + 1].end;
        for span in &t[i + 2..] {
            match &text[span.clone()] {
                "(" => depth.push(")"),
                "[" => depth.push("]"),
                "{" => depth.push("}"),
                ")" | "]" | "}" => {
                    if depth.pop() != Some(&text[span.clone()]) {
                        break;
                    }
                    if depth.is_empty() {
                        if !text[begin..span.start].trim().is_empty() {
                            args.push(begin..span.start);
                        }
                        result.push(Call { name, range: t[start].start..span.end, arguments: args });
                        break;
                    }
                }
                "," if depth.len() == 1 => {
                    args.push(begin..span.start);
                    begin = span.end;
                }
                _ => {}
            }
        }
    }
    result
}

fn call<'a>(text: &'a str, name: &str, statement: bool) -> Option<Vec<&'a str>> {
    let text = if statement { text.trim().strip_suffix(';')?.trim() } else { text.trim() };
    let body = text.strip_prefix(name)?.trim_start().strip_prefix('(')?;
    let begin = text.len() - body.len();
    let mut end = vec![")"];
    let mut start = begin;
    let mut args = Vec::new();
    for r in tokens(text).into_iter().filter(|r| r.start >= begin) {
        match &text[r.clone()] {
            "(" => end.push(")"),
            "[" => end.push("]"),
            "{" => end.push("}"),
            t @ (")" | "]" | "}") => {
                if end.pop()? != t {
                    return None;
                }
                if end.is_empty() {
                    if r.end != text.len() {
                        return None;
                    }
                    if !text[start..r.start].trim().is_empty() {
                        args.push(text[start..r.start].trim());
                    }
                    return Some(args);
                }
            }
            "," if end.len() == 1 => {
                args.push(text[start..r.start].trim());
                start = r.end;
            }
            _ => {}
        }
    }
    None
}
fn tokens(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b[i..].starts_with(b"//") {
            break;
        }
        if b[i..].starts_with(b"/*") {
            i += 2;
            while i < b.len() && !b[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(b.len());
            continue;
        }
        let start = i;
        if matches!(b[i], b'"' | b'\'') {
            let q = b[i];
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i] == q {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else if b[i].is_ascii_alphanumeric() || matches!(b[i], b'_' | b'@') {
            i += 1;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else {
            i += 1;
        }
        out.push(start..i);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn metadata() -> Vec<NativeOutput> {
        vec![NativeOutput::new("Natives.Fill".into(), 2, 1, 160).unwrap()]
    }
    fn body(count: usize, destination: usize, source: usize, scratch: usize, kind: &str, offset: usize) -> String {
        let mut text = "VmValue[] locals = new VmValue[80];\n".to_string();
        let cells: BTreeSet<_> = (destination..destination + count).chain(source..source + 20).collect();
        for cell in cells {
            text.push_str(&format!("ref VmValue local_{cell} = ref locals[{cell}];\n"));
        }
        text.push_str("VmValue[] stack = new VmValue[80];\nref VmValue slot_0 = ref stack[0];\n");
        for cell in scratch..scratch + count {
            text.push_str(&format!("ref VmValue slot_{cell} = ref stack[{cell}];\n"));
        }
        text.push_str(&format!("VmValue success = Natives.Fill(n, Vm.Address(locals, {source}));\nint repetitions = 0;\nL_again:\nif (as_u32(success) == 0U) goto L_clear;\nVmValue destination = Vm.Address(locals, {destination});\n"));
        for i in 0..count {
            text.push_str(&format!("slot_{} = local_{};\n", scratch + i, source + i));
        }
        let tuple = (scratch..scratch + count).map(|i| format!("slot_{i}")).collect::<Vec<_>>().join(", ");
        text.push_str(&format!("Vm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, {scratch}), byte_offset(Vm.Address(stack, {scratch}), 0), {});\nVm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues({tuple}), 0), {});\nslot_0 = load_i32(Vm.Address(locals, {destination}), 0);\ngoto L_join;\nL_clear:\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, {destination}), {});\nslot_0 = 0;\nL_join:\nif (++repetitions < 2) goto L_again;\n",count*8,count*8,count*8));
        text.push_str(&format!("Natives.Fill(n + 1, Vm.Address(locals, {source}));\nslot_0 = local_{destination};\nVmValue selected = load_{kind}(Vm.Address(stack, 0), {offset});\nreturn as_u64(selected) ^ as_u64(local_{source});\n"));
        text
    }
    fn run(text: &str) -> (String, String) {
        let mut definitions = Definitions::default();
        let output = recover(text.lines().map(str::to_string).collect(), &mut definitions, &metadata()).join("\n");
        let mut helper = Vec::new();
        definitions.write(&mut helper).unwrap();
        (output, String::from_utf8(helper).unwrap())
    }
    #[test]
    fn exact_live_prefix_preserves_transaction_order() {
        let input = body(4, 2, 6, 1, "i32", 4);
        let (output, helper) = run(&input);
        assert!(!output.contains("ref VmValue"), "{output}");
        assert!(output.contains("prefix.CopyFrom(outputBuffer, workspace)"));
        assert!(output.contains("Natives.Fill(n, outputBuffer.Address)"));
        assert!(output.contains("workspace.I32_04"));
        assert!(
            helper.find("VmValue destination = Vm.Address(storage, start)").unwrap()
                < helper.find("workspace.Cell0 = source.Cell0").unwrap()
        );
        assert!(helper.find("workspace.MoveToSelf()").unwrap() < helper.find("new VmValues(workspace.Cell0").unwrap());
        assert!(helper.contains("byte_offset(Vm.Address(storage, start), 0UL)"));
        assert!(helper.contains("load_i32(Vm.Address(storage, valueIndex), 0x4UL)"));
    }
    #[test]
    fn generic_layouts_include_overlapping_source_destination() {
        for &(count, destination, source, scratch) in
            &[(1, 2, 6, 3), (3, 6, 6, 2), (4, 7, 6, 1), (4, 4, 6, 7), (8, 1, 9, 1)]
        {
            let input = body(count, destination, source, scratch, "u64", 0);
            let (output, _) = run(&input);
            assert!(output.contains("CopyFrom(outputBuffer, workspace)"), "{output}");
        }
    }
    #[test]
    fn unknown_native_signature_and_extent_preserve_input() {
        let input = body(4, 2, 6, 1, "i32", 4);
        let lines: Vec<_> = input.lines().map(str::to_string).collect();
        for meta in [
            vec![],
            vec![NativeOutput::new("Natives.Other".into(), 2, 1, 160).unwrap()],
            vec![NativeOutput::new("Natives.Fill".into(), 3, 1, 160).unwrap()],
            vec![NativeOutput::new("Natives.Fill".into(), 2, 0, 160).unwrap()],
            vec![NativeOutput::new("Natives.Fill".into(), 2, 1, 16).unwrap()],
        ] {
            assert_eq!(recover(lines.clone(), &mut Definitions::default(), &meta), lines);
        }
        assert!(NativeOutput::new("Natives.Fill".into(), 2, 2, 160).is_none());
        assert!(NativeOutput::new("Natives.Fill".into(), 2, 1, 159).is_none());
    }
    #[test]
    fn incomplete_aliases_escapes_or_changed_operations_refuse() {
        let input = body(4, 2, 6, 1, "i32", 4);
        for (i, changed) in [
            input.replace("int repetitions = 0;", "Leak(Vm.Address(locals, 6));\nint repetitions = 0;"),
            input.replace("int repetitions = 0;", "VmValue[] duplicate = locals;\nint repetitions = 0;"),
            input.replace("slot_1 = local_6;", "slot_1 = local_6;\nEffect(n);"),
            input.replace("slot_2 = local_7;", "slot_2 = local_8;"),
            input.replace("byte_offset(Vm.Address(stack, 1), 0)", "byte_offset(Vm.Address(stack, 1), 1)"),
            input.replace(
                "new VmValues(slot_1, slot_2, slot_3, slot_4)",
                "new VmValues(slot_2, slot_1, slot_3, slot_4)",
            ),
            input.replace("slot_0 = 0;", "slot_0 = ref external[0];"),
            input.replace("slot_0 = 0;", "slot_0 += 1;"),
            input.replace("slot_0 = 0;", "(slot_0) = 1;"),
            input.replace("slot_0 = 0;", "(local_2) = n;"),
            input.replace("slot_0 = 0;", "(local_2) += n;"),
            input.replace("slot_0 = 0;", "(local_2)=n;"),
            input.replace("slot_0 = 0;", "(local_2) <<= 1;"),
            input.replace("slot_0 = 0;", "++(local_2);"),
            input.replace("slot_0 = 0;", "(local_2) . Increment();"),
            input.replace("slot_0 = 0;", "((local_2)) /* alias */ . Increment();"),
            input.replace("slot_0 = 0;", "(local_2) [0] = 1;"),
            input.replace("slot_0 = 0;", "slot_0.Bits = 1;"),
            input.replace("slot_0 = 0;", "Mutate(ref (slot_0));"),
            input.replace("int repetitions = 0;", "Consume(nameof(slot_0));\nint repetitions = 0;"),
            input.replace("int repetitions = 0;", "VmValue hidden = destination;\nint repetitions = 0;"),
            input.replace("slot_0 = 0;", "@slot_0 = 0;"),
            input.replace("int repetitions = 0;", "VmValue café = 1;\nint repetitions = 0;"),
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(run(changed).0, changed.trim_end(), "case{i}");
        }
    }
    #[test]
    fn escaped_generated_names_are_reserved() {
        let input=body(4,2,6,1,"i32",4).replace("int repetitions = 0;","VmValue @FixedBuffers = 1;\nVmValue @prefix = 2;\nVmValue @outputBuffer = 3;\nVmValue @workspace = 4;\nVmValue @bufferStorage = 5;\nint repetitions = 0;");
        let (output, _) = run(&input);
        assert!(output.contains("FixedBuffers2.Buffer32"));
        assert!(output.contains("prefix2.CopyFrom(outputBuffer2, workspace2)"));
        assert!(output.contains("VmValue[] bufferStorage2"));
    }
    #[test]
    fn compiled_regression_export() {
        let Ok(directory) = std::env::var("SC_REGISTRY_RECORDS_TEST_DIR") else {
            return;
        };
        let mut cases = Vec::new();
        for &(count, destination, source, scratch) in
            &[(1, 2, 6, 3), (3, 6, 6, 2), (4, 7, 6, 1), (4, 4, 6, 7), (8, 1, 9, 1)]
        {
            for &(kind, offset) in &[("i32", 4), ("u64", 0), ("i16", 1)] {
                cases.push(body(count, destination, source, scratch, kind, offset));
            }
        }
        cases.push(
            body(4, 2, 6, 1, "i32", 4)
                .replace("int repetitions = 0;", "VmValue @prefix = 1;\nVmValue @workspace = 2;\nint repetitions = 0;"),
        );
        cases.push(
            body(4, 2, 6, 1, "i32", 4)
                .replace("slot_0 = 0;", "slot_0 = ref external[0];")
                .replace("int repetitions = 0;", "VmValue[] external = new VmValue[80];\nint repetitions = 0;"),
        );
        cases.push(
            body(4, 2, 6, 1, "i32", 4).replace(
                "int repetitions = 0;",
                "VmValue[] duplicate = locals;\nduplicate[6] = n;\nint repetitions = 0;",
            ),
        );
        let mut definitions = Definitions::default();
        let mut code = String::from(RUNTIME);
        code.push_str("public static class Program {\n");
        for (i, original) in cases.iter().enumerate() {
            let clean =
                recover(original.lines().map(str::to_string).collect(), &mut definitions, &metadata()).join("\n");
            code.push_str(&format!(
                "static VmValue Raw{i}(int n){{\n{original}\n}}\nstatic VmValue Clean{i}(int n){{\n{clean}\n}}\n"
            ));
        }
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static string Run(Func<int,VmValue> f,int n,int mode,int fail){Reset(mode,fail);string result;try{result=\"return:\"+f(n).Bits;}catch(Exception e){result=e.GetType().Name+\":\"+e.Message;}return result+\"|\"+string.Join(\"|\",Trace)+\"|\"+Memory();}\npublic static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            code.push_str(&format!("foreach(int n in new[]{{0,1,-1,int.MinValue,int.MaxValue}})for(int mode=0;mode<13;mode++)for(int fail=-1;fail<32;fail++){{string a=Run(Raw{i},n,mode,fail),b=Run(Clean{i},n,mode,fail);if(a!=b)throw new Exception($\"case{i} n{{n}} mode{{mode}} fail{{fail}}: {{a}} != {{b}}\");count++;}}\n"));
        }
        code.push_str("Console.WriteLine(count+\" registry-buffer comparisons matched including full backing memory, live outputs, exact move/copy/tuple order, overlap and faults\");}}\n");
        let path = std::path::Path::new(&directory);
        std::fs::create_dir_all(path).unwrap();
        std::fs::write(path.join("Program.cs"), code).unwrap();
        std::fs::write(path.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><EnableDefaultCompileItems>false</EnableDefaultCompileItems><NoWarn>0162;0164;0219</NoWarn></PropertyGroup><ItemGroup><Compile Include=\"Program.cs\" /></ItemGroup></Project>").unwrap();
        std::fs::write(
            path.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
    const RUNTIME: &str = r#"using System;using System.Linq;using System.Collections.Generic;using static Vm;
public struct VmValue {public ulong Bits;public static implicit operator VmValue(ulong v)=>new(){Bits=v};public static implicit operator VmValue(uint v)=>new(){Bits=v};public static implicit operator VmValue(int v)=>new(){Bits=unchecked((ulong)(long)v)};}
public class VmValues {public VmValue[] Cells;public VmValues(params VmValue[] v){Cells=v;Step("tuple:"+string.Join(",",v.Select(x=>x.Bits)));if(Mode==12)MutateAll();}}
public static class Natives {public static VmValue Fill(VmValue key,VmValue output)=>NativeOutput(key,output);}
public static class Vm {
public static List<string> Trace=new();public static int Mode,FailAt,Steps;static Dictionary<VmValue[],ulong> addresses=new();
public static void Step(string s){Trace.Add(s);if(Steps++==FailAt)throw new InvalidOperationException("at:"+s);}
public static void Reset(int mode,int fail){Trace.Clear();addresses.Clear();Mode=mode;FailAt=fail;Steps=0;}
public static string Memory()=>string.Join(";",addresses.Select(pair=>pair.Value+":"+string.Join(",",pair.Key.Select(x=>x.Bits))));
public static uint as_u32(VmValue v)=>unchecked((uint)v.Bits);public static ulong as_u64(VmValue v)=>v.Bits;
public static void MutateAll(){foreach(var a in addresses.Keys)for(int i=0;i<a.Length;i++)a[i].Bits^=0x1122334455667788UL+(ulong)i;}
public static VmValue Address(VmValue[] a,int i){if(!addresses.TryGetValue(a,out ulong p)){p=(ulong)(addresses.Count+1)<<24;addresses.Add(a,p);}Step($"address:{p}:{i}:{a.Length}");if(Mode==9)a[i].Bits^=0xAABBCCDDEEFF0011UL;if(Mode==10)a[i+1].Bits^=0x9988776655443322UL;return p+(ulong)i*8;}
public static VmValue Address(VmValues a,int i)=>Address(a.Cells,i);
public static VmValue byte_offset(VmValue a,ulong off){Step($"offset:{a.Bits}:{off}");return a.Bits+off;}
static (VmValue[],int) Locate(ulong p){foreach(var kv in addresses)if(p>=kv.Value&&p<kv.Value+(ulong)kv.Key.Length*8)return(kv.Key,(int)(p-kv.Value));throw new InvalidOperationException("invalid:"+p);}
static byte Read(ulong p){var(a,b)=Locate(p);return(byte)(a[b/8].Bits>>((b%8)*8));}static void Write(ulong p,byte v){var(a,b)=Locate(p);int shift=b%8*8;a[b/8].Bits=(a[b/8].Bits&~(255UL<<shift))|((ulong)v<<shift);}
static void Put(ulong p,ulong v,int count){for(int i=0;i<count;i++)Write(p+(ulong)i,(byte)(v>>(i*8)));}
static ulong Get(ulong p,int count){ulong v=0;for(int i=0;i<count;i++)v|=(ulong)Read(p+(ulong)i)<<(i*8);return v;}
public static VmValue load_i32(VmValue a,ulong off){ulong bits=Get(a.Bits+off,4);Step($"i32:{a.Bits}:{off}:{bits}");return unchecked((int)(uint)bits);}
public static VmValue load_i16(VmValue a,ulong off){ulong bits=Get(a.Bits+off,2);Step($"i16:{a.Bits}:{off}:{bits}");return unchecked((int)(short)bits);}
public static VmValue load_u64(VmValue a,ulong off){ulong bits=Get(a.Bits+off,8);Step($"u64:{a.Bits}:{off}:{bits}");return bits;}
public static VmValue NativeOutput(VmValue key,VmValue output){Step($"native:{key.Bits}:{output.Bits}");if(Mode==4)throw new InvalidOperationException("native-before");if(Mode==0)return 0;if(Mode==6)return 1;for(int i=0;i<160;i+=8){Put(output.Bits+(ulong)i,0x1122334455667788UL+(ulong)i+key.Bits,8);if(Mode==5&&i==64)throw new InvalidOperationException("native-partial");}ulong first=(Mode==2?0UL:1UL)|((Mode==3?3UL:4UL)<<32);Put(output.Bits,first,8);return Mode==7?0:1;}
public static VmValue Intrinsic(string name,int returns,params VmValue[] args){int n=(int)args[^1].Bits;Step($"intrinsic:{name}:{returns}:"+string.Join(",",args.Select(x=>x.Bits)));byte[] buf=new byte[n];if(name!="clear_bytes")for(int i=0;i<n;i++)buf[i]=Read(args[1].Bits+(ulong)i);for(int i=0;i<n;i++){Write(args[0].Bits+(ulong)i,buf[i]);if(Mode==8&&i==3)throw new InvalidOperationException("partial-memory");}if(Mode==11&&name=="move_bytes")Put(args[0].Bits,0x9876543210FEDCBAUL,8);return default;}
}
"#;
}
