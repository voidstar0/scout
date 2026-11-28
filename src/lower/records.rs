//! Recover exact, frame-backed scratch record construction.
//!
//! A record is a value-type view over the original frame, not relocated storage. Store bindings
//! evaluate Vm.Address before the RHS. Snapshot value structs capture cells before evaluating the
//! copy destination, but allocate the original VmValues copy buffer only after that evaluation.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Field {
    kind: String,
    offset: usize,
}

impl Field {
    fn name(&self) -> String {
        format!(
            "{}_{:02X}",
            if self.kind == "ref" { "Ref".into() } else { self.kind.to_ascii_uppercase() },
            self.offset
        )
    }
    fn binding(&self) -> String {
        format!("{}Field", if self.kind == "ref" { "Ref".into() } else { self.kind.to_ascii_uppercase() })
    }
}

#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    fields: BTreeMap<usize, BTreeSet<Field>>,
    transfer16: bool,
}

impl Definitions {
    /// Emit nested helper types inside the program class after all recovered functions.
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else { return Ok(()) };
        writeln!(out, "    // Frame-backed records; field labels describe observed byte offsets.")?;
        writeln!(out, "    private static class {name}\n    {{")?;
        for (&bytes, fields) in &self.fields {
            write_record(out, bytes, fields)?;
        }
        let kinds: BTreeSet<_> = self.fields.values().flatten().map(|f| (&f.kind, f.binding())).collect();
        for (kind, binding) in kinds {
            writeln!(out, "        public readonly struct {binding}\n        {{")?;
            writeln!(out, "            private readonly VmValue address;\n            private readonly ulong offset;")?;
            writeln!(out, "            public {binding}(VmValue address, ulong offset) {{ this.address = address; this.offset = offset; }}")?;
            writeln!(
                out,
                "            public void Store(VmValue value) => store_{kind}(address, offset, value);\n        }}"
            )?;
        }
        if self.transfer16 {
            writeln!(out, "        public static ReadBuffer16 Buffer16()\n        {{")?;
            writeln!(out, "            VmValues value = zero_slots(2);")?;
            writeln!(out, "            VmValue address = Vm.Address(value, 0);")?;
            writeln!(out, "            return new ReadBuffer16(value, address);\n        }}")?;
            writeln!(out, "        public readonly struct ReadBuffer16\n        {{")?;
            writeln!(
                out,
                "            private readonly VmValues value;\n            private readonly VmValue address;"
            )?;
            writeln!(out, "            public ReadBuffer16(VmValues value, VmValue address) {{ this.value = value; this.address = address; }}")?;
            writeln!(out, "            public Snapshot16 ReadFrom(VmValue source)\n            {{")?;
            writeln!(out, "                Vm.Intrinsic(\"copy_bytes\", 0, address, source, 16);")?;
            writeln!(out, "                VmValues snapshot = value;\n                VmValue cell0 = snapshot[0];\n                VmValue cell1 = snapshot[1];")?;
            writeln!(out, "                return new Snapshot16(cell0, cell1);\n            }}\n        }}")?;
            writeln!(out, "        public readonly struct Snapshot16\n        {{")?;
            writeln!(out, "            private readonly VmValue cell0, cell1;")?;
            writeln!(out, "            public Snapshot16(VmValue cell0, VmValue cell1) {{ this.cell0 = cell0; this.cell1 = cell1; }}")?;
            writeln!(out, "            public void CopyTo(VmValue destination) =>")?;
            writeln!(out, "                Vm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues(cell0, cell1), 0), 16);")?;
            writeln!(out, "        }}")?;
        }
        writeln!(out, "    }}\n")?;
        Ok(())
    }
}

fn write_record(out: &mut dyn Write, bytes: usize, fields: &BTreeSet<Field>) -> io::Result<()> {
    let slots = bytes / 8;
    let cells = (0..slots).map(|i| format!("cell{i}")).collect::<Vec<_>>().join(", ");
    let parameters = (0..slots).map(|i| format!("VmValue cell{i}")).collect::<Vec<_>>().join(", ");
    let assignments = (0..slots).map(|i| format!("this.cell{i} = cell{i};")).collect::<Vec<_>>().join(" ");
    let reads = (0..slots)
        .map(|i| if i == 0 { "storage[start]".into() } else { format!("storage[start + {i}]") })
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(out, "        public readonly struct Record{bytes}\n        {{")?;
    writeln!(out, "            private readonly VmValue[] storage;\n            private readonly int start;")?;
    writeln!(out, "            private Record{bytes}(VmValue[] storage, int start) {{ this.storage = storage; this.start = start; }}")?;
    writeln!(out, "            public static Record{bytes} ClearAt(VmValue[] storage, int start)\n            {{")?;
    writeln!(out, "                Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(storage, start), {bytes});")?;
    writeln!(out, "                return new Record{bytes}(storage, start);\n            }}")?;
    for field in fields {
        writeln!(
            out,
            "            public {} {} => new {}(Vm.Address(storage, start), 0x{:X});",
            field.binding(),
            field.name(),
            field.binding(),
            field.offset
        )?;
    }
    writeln!(out, "            public Snapshot{bytes} Snapshot() => new Snapshot{bytes}({reads});\n        }}")?;
    writeln!(out, "        public readonly struct Snapshot{bytes}\n        {{")?;
    writeln!(out, "            private readonly VmValue {cells};")?;
    writeln!(out, "            public Snapshot{bytes}({parameters}) {{ {assignments} }}")?;
    writeln!(out, "            public void CopyTo(VmValue destination) =>")?;
    writeln!(
        out,
        "                Vm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues({cells}), 0), {bytes});"
    )?;
    writeln!(out, "        }}")?;
    Ok(())
}

struct Fold {
    begin: usize,
    end: usize,
    frame_line: usize,
    frame_size: usize,
    frame_name: String,
    bytes: usize,
    start: usize,
    aliases: Vec<usize>,
    stores: Vec<(Field, String)>,
    destination: String,
}

/// Run after expression cleanup and collection/object-view recovery. Only a private, fully
/// accounted-for 24-byte frame region with a contiguous clear/store/snapshot/copy is accepted.
/// Unknown escapes, extra alias uses, partial copies and interior control flow leave input intact.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    let has_clear = lines.iter().any(|s| s.contains("clear_bytes"));
    let has_transfer = lines.iter().any(|s| s.contains("zero_slots("));
    if !has_clear && !has_transfer {
        return lines;
    }
    let identifiers: HashSet<String> =
        lines.iter().flat_map(|s| tokens(s).into_iter().map(|r| s[r].trim_start_matches('@').to_owned())).collect();
    if definitions.name.as_ref().is_some_and(|name| identifiers.contains(name)) {
        return lines;
    }
    if !has_clear {
        return recover_transfers(lines, definitions, &identifiers);
    }
    let counts = identifier_counts(&lines);
    let mut folds: Vec<_> = (0..lines.len()).filter_map(|at| match_record(&lines, at)).collect();
    // The complete frame must be accounted for across disjoint transactions. An extra use
    // (including another unresolved transaction) refuses every fold sharing that frame.
    let valid_frames: HashSet<_> = folds
        .iter()
        .filter_map(|fold| {
            let related: Vec<_> = folds.iter().filter(|f| f.frame_name == fold.frame_name).collect();
            let expected = 1 + related.iter().map(|f| f.bytes / 8 + 1 + f.stores.len()).sum::<usize>();
            let disjoint = related.iter().enumerate().all(|(i, a)| {
                related[i + 1..].iter().all(|b| {
                    a.frame_line == b.frame_line
                        && a.frame_size == b.frame_size
                        && (a.start + a.bytes / 8 <= b.start || b.start + b.bytes / 8 <= a.start)
                        && (a.end <= b.begin || b.end <= a.begin)
                })
            });
            (disjoint && counts.get(&fold.frame_name) == Some(&expected)).then(|| fold.frame_name.clone())
        })
        .collect();
    folds.retain(|f| valid_frames.contains(&f.frame_name));
    if folds.is_empty() {
        if !has_transfer {
            return lines;
        }
        return recover_transfers(lines, definitions, &identifiers);
    }
    let helper = definitions.name.get_or_insert_with(|| available("Records", &identifiers)).clone();
    let mut reserved = identifiers.clone();
    reserved.insert(helper.clone());
    let mut storage = HashMap::new();
    let mut records = HashMap::new();
    for fold in &folds {
        storage.entry(fold.frame_name.clone()).or_insert_with(|| {
            let name = available("recordStorage", &reserved);
            reserved.insert(name.clone());
            name
        });
        let name = available("record", &reserved);
        reserved.insert(name.clone());
        records.insert(fold.begin, name);
    }
    let mut output = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        if let Some(fold) = folds.iter().find(|f| f.frame_line == index) {
            output.push(format!("{indent}VmValue[] {} = new VmValue[{}];", storage[&fold.frame_name], fold.frame_size));
        } else if folds.iter().any(|f| f.aliases.contains(&index)) {
            continue;
        } else if let Some(fold) = folds.iter().find(|f| f.begin == index) {
            let record = &records[&fold.begin];
            output.push(format!(
                "{indent}var {record} = {helper}.Record{}.ClearAt({}, {});",
                fold.bytes, storage[&fold.frame_name], fold.start
            ));
            for (field, value) in &fold.stores {
                output.push(format!("{indent}{record}.{}.Store({value});", field.name()));
                definitions.fields.entry(fold.bytes).or_default().insert(field.clone());
            }
            output.push(format!("{indent}{record}.Snapshot().CopyTo({});", fold.destination));
        } else if !folds.iter().any(|f| (f.begin..f.end).contains(&index)) {
            output.push(line.clone());
        }
    }
    recover_transfers(output, definitions, &identifiers)
}

fn recover_transfers(lines: Vec<String>, definitions: &mut Definitions, identifiers: &HashSet<String>) -> Vec<String> {
    let counts = identifier_counts(&lines);
    let mut output = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        if let Some((source, destination)) = match_transfer(&lines, at, &counts) {
            let helper = definitions.name.get_or_insert_with(|| available("Records", identifiers));
            definitions.transfer16 = true;
            let indent = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
            output.push(format!("{indent}{helper}.Buffer16().ReadFrom({source}).CopyTo({destination});"));
            at += 5;
        } else {
            output.push(lines[at].clone());
            at += 1;
        }
    }
    output
}

fn match_transfer<'a>(lines: &'a [String], at: usize, counts: &HashMap<String, usize>) -> Option<(&'a str, &'a str)> {
    let (value, init) = declaration(lines.get(at)?, "VmValues")?;
    if !identifier(value) || expression_call(init, "zero_slots")? != ["2"] || counts.get(value).copied()? != 4 {
        return None;
    }
    let read = statement_call(lines.get(at + 1)?, "Vm.Intrinsic")?;
    if read.len() != 5 || read[0] != "\"copy_bytes\"" || number(read[1])? != 0 || number(read[4])? != 16 {
        return None;
    }
    let address = expression_call(read[2], "Vm.Address")?;
    if address.len() != 2 || address[0] != value || number(address[1])? != 0 {
        return None;
    }
    let mut captures = Vec::new();
    for index in 0..2 {
        let (name, expression) = declaration(lines.get(at + 2 + index)?, "VmValue")?;
        if !identifier(name)
            || name == value
            || token_text(expression) != [value, "[", &index.to_string(), "]"]
            || counts.get(name).copied()? != 2
        {
            return None;
        }
        captures.push(name);
    }
    if captures[0] == captures[1] {
        return None;
    }
    let write = statement_call(lines.get(at + 4)?, "Vm.Intrinsic")?;
    if write.len() != 5 || write[0] != "\"copy_bytes\"" || number(write[1])? != 0 || number(write[4])? != 16 {
        return None;
    }
    let source = expression_call(write[3], "Vm.Address")?;
    if source.len() != 2 || number(source[1])? != 0 || expression_call(source[0], "new VmValues")? != captures {
        return None;
    }
    Some((read[3], write[2]))
}

fn match_record(lines: &[String], begin: usize) -> Option<Fold> {
    let clear = statement_call(&lines[begin], "Vm.Intrinsic")?;
    if clear.len() != 4
        || clear[0] != "\"clear_bytes\""
        || number(clear[1])? != 0
        || !matches!(number(clear[3])?, 24 | 40)
    {
        return None;
    }
    let bytes = number(clear[3])?;
    let slots = bytes / 8;
    let addr = expression_call(clear[2], "Vm.Address")?;
    if addr.len() != 2 || !identifier(addr[0]) {
        return None;
    }
    let frame_name = addr[0].to_owned();
    let start = number(addr[1])?;
    let (frame_line, frame_size) =
        lines[..begin].iter().enumerate().find_map(|(i, line)| frame(line, &frame_name).map(|size| (i, size)))?;
    if start.checked_add(slots)? > frame_size {
        return None;
    }
    let mut aliases = Vec::new();
    let mut alias_names = Vec::new();
    for slot in start..start + slots {
        let (line, name) = lines[frame_line + 1..begin]
            .iter()
            .enumerate()
            .find_map(|(i, line)| alias(line, &frame_name, slot).map(|name| (frame_line + 1 + i, name)))?;
        aliases.push(line);
        alias_names.push(name);
    }
    let mut at = begin + 1;
    let mut stores = Vec::new();
    while let Some(line) = lines.get(at) {
        let Some((field, expression)) = store(line, clear[2], bytes) else { break };
        stores.push((field, expression));
        at += 1;
    }
    if stores.is_empty() {
        return None;
    }
    let mut captures = Vec::new();
    for alias in &alias_names {
        let line = lines.get(at)?;
        let (name, value) = declaration(line, "VmValue")?;
        if value != alias || !identifier(name) {
            return None;
        }
        captures.push(name.to_owned());
        at += 1;
    }
    let copy = statement_call(lines.get(at)?, "Vm.Intrinsic")?;
    if copy.len() != 5 || copy[0] != "\"copy_bytes\"" || number(copy[1])? != 0 || number(copy[4])? != bytes {
        return None;
    }
    let source = expression_call(copy[3], "Vm.Address")?;
    if source.len() != 2 || number(source[1])? != 0 {
        return None;
    }
    let cells = expression_call(source[0], "new VmValues")?;
    if cells != captures.iter().map(String::as_str).collect::<Vec<_>>() {
        return None;
    }
    // Every identifier in the original frame must occur in one of these precise operations.
    // This rejects pointer exports, reassignment, alias rebinding, extra snapshots and branch joins.
    let counts = identifier_counts(lines);
    if alias_names.iter().chain(captures.iter()).any(|name| counts.get(name).copied() != Some(2)) {
        return None;
    }
    if alias_names.iter().collect::<HashSet<_>>().len() != slots
        || captures.iter().collect::<HashSet<_>>().len() != slots
    {
        return None;
    }
    // A lexical name may be shadowed outside its method; recover() receives one function. Captures
    // and aliases must have distinct identities so removing their declarations cannot affect scope.
    if alias_names.iter().any(|n| captures.contains(n) || *n == frame_name) || captures.contains(&frame_name) {
        return None;
    }
    Some(Fold {
        begin,
        end: at + 1,
        frame_line,
        frame_size,
        frame_name,
        bytes,
        start,
        aliases,
        stores,
        destination: copy[2].to_owned(),
    })
}

fn frame(line: &str, name: &str) -> Option<usize> {
    let t = token_text(line);
    if t.len() != 11
        || t[..3] != ["VmValue", "[", "]"]
        || t[3] != name
        || t[4..8] != ["=", "new", "VmValue", "["]
        || t[9..] != ["]", ";"]
    {
        return None;
    }
    number(t[8])
}

fn alias(line: &str, frame: &str, index: usize) -> Option<String> {
    let t = token_text(line);
    if t.len() != 10
        || t[..2] != ["ref", "VmValue"]
        || !identifier(t[2])
        || t[3..6] != ["=", "ref", frame]
        || t[6] != "["
        || number(t[7])? != index
        || t[8..] != ["]", ";"]
    {
        return None;
    }
    Some(t[2].to_owned())
}

fn store(line: &str, address: &str, bytes: usize) -> Option<(Field, String)> {
    let first = token_text(line).first().copied()?.to_owned();
    let kind = first.strip_prefix("store_")?;
    let width = match kind {
        "ref" | "u64" | "i64" => 8,
        "i32" | "u32" | "f32" => 4,
        "i16" | "u16" => 2,
        "i8" | "u8" => 1,
        _ => return None,
    };
    let args = statement_call(line, &first)?;
    if args.len() != 3 || token_text(args[0]) != token_text(address) {
        return None;
    }
    let offset = number(args[1])?;
    if offset.checked_add(width)? > bytes {
        return None;
    }
    Some((Field { kind: kind.into(), offset }, args[2].to_owned()))
}

fn declaration<'a>(line: &'a str, kind: &str) -> Option<(&'a str, &'a str)> {
    let line = line.trim();
    let spans = tokens(line);
    if spans.len() < 5
        || &line[spans[0].clone()] != kind
        || &line[spans[2].clone()] != "="
        || &line[spans.last()?.clone()] != ";"
    {
        return None;
    }
    Some((&line[spans[1].clone()], line[spans[2].end..spans.last()?.start].trim()))
}

fn statement_call<'a>(text: &'a str, name: &str) -> Option<Vec<&'a str>> {
    expression_call(text.trim().strip_suffix(';')?.trim(), name)
}

fn expression_call<'a>(text: &'a str, name: &str) -> Option<Vec<&'a str>> {
    let text = text.trim();
    let prefix = text.strip_prefix(name)?;
    let body = prefix.trim_start().strip_prefix('(')?;
    let begin = text.len() - body.len();
    let spans = tokens(text);
    let mut closing = vec![")"];
    let mut arg_start = begin;
    let mut args = Vec::new();
    for span in spans.iter().filter(|s| s.start >= begin) {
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
                    if span.end != text.len() {
                        return None;
                    }
                    if !text[arg_start..span.start].trim().is_empty() {
                        args.push(text[arg_start..span.start].trim());
                    }
                    return Some(args);
                }
            }
            "," if closing.len() == 1 => {
                args.push(text[arg_start..span.start].trim());
                arg_start = span.end;
            }
            _ => {}
        }
    }
    None
}

fn identifier(text: &str) -> bool {
    let mut b = text.bytes();
    b.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_') && b.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn number(text: &str) -> Option<usize> {
    let text = text.trim();
    if let Some(hex) = text.strip_prefix("0x") {
        usize::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}
fn available(base: &str, names: &HashSet<String>) -> String {
    let mut name = base.to_owned();
    let mut n = 2;
    while names.contains(&name) {
        name = format!("{base}{n}");
        n += 1;
    }
    name
}
fn identifier_counts(lines: &[String]) -> HashMap<String, usize> {
    let mut counts = HashMap::new();
    for line in lines {
        for token in token_text(line) {
            *counts.entry(token.trim_start_matches('@').to_owned()).or_default() += 1;
        }
    }
    counts
}
fn token_text(text: &str) -> Vec<&str> {
    tokens(text).into_iter().map(|r| &text[r]).collect()
}

// Quoted text remains opaque and UTF-8 boundaries remain intact. Unknown syntax is never rewritten.
fn tokens(text: &str) -> Vec<Range<usize>> {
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
            i += text[i..].chars().next().unwrap().len_utf8();
        }
        result.push(start..i);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source(stores: &str) -> String {
        format!("VmValue[] locals = new VmValue[6];\nref VmValue local_3 = ref locals[3];\nref VmValue local_4 = ref locals[4];\nref VmValue local_5 = ref locals[5];\nBefore();\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 3), 24);\n{stores}\nVmValue v_0 = local_3;\nVmValue v_1 = local_4;\nVmValue v_2 = local_5;\nVm.Intrinsic(\"copy_bytes\", 0, Destination(), Vm.Address(new VmValues(v_0, v_1, v_2), 0), 24);\nreturn Checksum();")
    }
    fn regions(layout: &[(usize, usize)], conditional: bool) -> String {
        let mut lines = vec!["VmValue[] locals = new VmValue[16];".to_string()];
        for &(start, bytes) in layout {
            for slot in start..start + bytes / 8 {
                lines.push(format!("ref VmValue local_{slot} = ref locals[{slot}];"));
            }
        }
        lines.push("Before();".into());
        for (region, &(start, bytes)) in layout.iter().enumerate() {
            if conditional && region == 1 {
                lines.push("if (mode % 2 == 0)\n{".into());
            }
            lines.push(format!("Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, {start}), {bytes});"));
            lines.push(format!("store_ref(Vm.Address(locals, {start}), 0, Value(1));"));
            lines.push(format!("store_i32(Vm.Address(locals, {start}), 8, Value(2));"));
            lines.push(format!("store_i8(Vm.Address(locals, {start}), {}, Value(3));", bytes - 1));
            for i in 0..bytes / 8 {
                lines.push(format!("VmValue captured_{region}_{i} = local_{};", start + i));
            }
            let captures = (0..bytes / 8).map(|i| format!("captured_{region}_{i}")).collect::<Vec<_>>().join(", ");
            lines.push(format!(
                "Vm.Intrinsic(\"copy_bytes\", 0, Destination(), Vm.Address(new VmValues({captures}), 0), {bytes});"
            ));
            if conditional && region == 1 {
                lines.push("}".into());
            }
        }
        lines.push("return Checksum();".into());
        lines.join("\n")
    }

    #[test]
    fn recovers_disjoint_records_in_the_same_original_frame() {
        let source = regions(&[(1, 40), (6, 40)], true);
        let (output, helpers) = run(&source);
        assert_eq!(output.matches("Record40.ClearAt").count(), 2, "{output}");
        assert!(output.contains("new VmValue[16]"));
        assert!(output.contains("record2.I8_27.Store(Value(3))"));
        assert!(output.contains("if (mode % 2 == 0)"));
        assert!(!output.contains("ref VmValue"));
        assert!(helpers.contains("new VmValues(cell0, cell1, cell2, cell3, cell4)"));
        let source = regions(&[(0, 24), (6, 40)], false);
        let (output, _) = run(&source);
        assert!(output.contains("Record24.ClearAt") && output.contains("Record40.ClearAt"));
        for invalid in [
            source.replace("Before();", "Before();\nEscape(locals);"),
            source.replace("Before();", "Before();\nObserve(@locals);"),
            source.replace("captured_1_4", "captured_1_3"),
            source.replace("6), 39, Value(3)", "6), 40, Value(3)"),
            regions(&[(1, 40), (4, 40)], false),
        ] {
            assert_eq!(run(&invalid).0, invalid);
        }
    }
    const STORES: &str = "store_ref(Vm.Address(locals, 3), 0x0, Value(1));\nstore_i32(Vm.Address(locals, 3), 0x8, Value(2));\nstore_i8(Vm.Address(locals, 3), 0x14, Value(3));";
    fn run(text: &str) -> (String, String) {
        let mut definitions = Definitions::default();
        let lines = recover(text.lines().map(str::to_owned).collect(), &mut definitions).join("\n");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        (lines, String::from_utf8(helpers).unwrap())
    }
    #[test]
    fn keeps_storage_identity_partial_widths_reference_barriers_and_snapshot_order() {
        let (body, helpers) = run(&source(STORES));
        assert!(body.contains("VmValue[] recordStorage = new VmValue[6];"), "{body}");
        assert!(body.contains("Records.Record24.ClearAt(recordStorage, 3)"));
        assert!(body.contains("record.Ref_00.Store(Value(1));"));
        assert!(body.contains("record.I32_08.Store(Value(2));"));
        assert!(body.contains("record.I8_14.Store(Value(3));"));
        assert!(body.contains("record.Snapshot().CopyTo(Destination());"));
        assert!(!body.contains("ref VmValue") && !body.contains("v_0") && !body.contains("Vm.Address"));
        assert!(helpers.contains("new RefField(Vm.Address(storage, start), 0x0)"));
        assert!(helpers.contains("store_ref(address, offset, value)"));
        assert!(helpers.contains("store_i32(address, offset, value)"));
        assert!(helpers.contains("store_i8(address, offset, value)"));
        assert!(helpers.contains("new Snapshot24(storage[start], storage[start + 1], storage[start + 2])"));
        assert!(helpers.contains("destination, Vm.Address(new VmValues(cell0, cell1, cell2), 0), 24"));
    }
    #[test]
    fn refuses_escapes_extra_uses_partial_copies_and_interior_control_flow() {
        let original = source(STORES);
        for code in [
            original.replace("Before();", "Before();\nEscape(locals);"),
            original.replace("Before();", "Before();\nEscape(Vm.Address(locals, 3));"),
            original.replace("Before();", "Before();\nlocals = Other();"),
            original.replace("Before();", "Before();\nChange(ref local_3);"),
            original.replace("Before();", "Before();\nref VmValue alias = ref local_4;"),
            original.replace("return Checksum();", "Observe(v_1);\nreturn Checksum();"),
            original.replace("VmValue v_1 = local_4;", "L_interior:\nVmValue v_1 = local_4;"),
            original.replace("VmValue v_1 = local_4;", "Effect();\nVmValue v_1 = local_4;"),
            original.replace("VmValue v_1 = local_4;", "VmValue v_1 = local_5;"),
            original.replace("0x14, Value(3)", "0x18, Value(3)"),
            original.replace("v_2), 0), 24);", "v_2), 0), 23);"),
            original.replace("v_0, v_1, v_2", "v_0, v_2, v_1"),
            original.replace("new VmValue[6]", "new VmValue[5]"),
            original.replace("VmValue v_0 = local_3;", "VmValue v_0 = load_u64(Vm.Address(locals, 3), 0);"),
        ] {
            let (body, helpers) = run(&code);
            assert_eq!(body, code, "{code}");
            assert!(helpers.is_empty());
        }
    }
    #[test]
    fn retains_duplicate_and_overlapping_stores_in_order() {
        let (body, helpers) = run(&source("store_ref(Vm.Address(locals, 3), 0, Value(1));\nstore_i8(Vm.Address(locals, 3), 3, Value(2));\nstore_ref(Vm.Address(locals, 3), 0, Value(3));"));
        assert!(body
            .contains("record.Ref_00.Store(Value(1));\nrecord.I8_03.Store(Value(2));\nrecord.Ref_00.Store(Value(3));"));
        assert_eq!(helpers.matches("public RefField Ref_00").count(), 1);
    }
    #[test]
    fn keeps_quoted_text_and_avoids_escaped_identifier_collisions() {
        let code = source(STORES).replace("Before();", "VmValue @record = 1;\nVmValue @recordStorage = 2;\nVmValue @Records = 3;\nObserve(\"café, local_3 \\\"quoted\\\"\", @\"local_4 \"\"quoted\"\"\");");
        let (body, helpers) = run(&code);
        assert!(body.contains("record2.Ref_00.Store"));
        assert!(body.contains("Records2.Record24.ClearAt(recordStorage2, 3)"));
        assert!(body.contains("café, local_3"));
        assert!(helpers.contains("class Records2"));
    }
    #[test]
    fn preserves_nested_destination_and_rhs_expressions() {
        let code = source(STORES)
            .replace("Value(1)", "Combine(Value(1), table[Index(2, 3)])")
            .replace("Destination()", "byte_offset(GetTarget(1, 2), Offset(3, 4))");
        let (body, _) = run(&code);
        assert!(body.contains("record.Ref_00.Store(Combine(Value(1), table[Index(2, 3)]));"));
        assert!(body.contains("record.Snapshot().CopyTo(byte_offset(GetTarget(1, 2), Offset(3, 4)));"));
    }
    #[test]
    fn refuses_later_type_name_shadowing() {
        let mut defs = Definitions::default();
        recover(source(STORES).lines().map(str::to_owned).collect(), &mut defs);
        let source = source(STORES).replace("Before();", "VmValue Records = 0;");
        assert_eq!(recover(source.lines().map(str::to_owned).collect(), &mut defs).join("\n"), source);
    }

    const TRANSFER: &str = "VmValues value_0 = zero_slots(2);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(value_0, 0), Source(), 16);\nVmValue captured0 = value_0[0];\nVmValue captured1 = value_0[1];\nVm.Intrinsic(\"copy_bytes\", 0, Destination(), Vm.Address(new VmValues(captured0, captured1), 0), 16);\nreturn Checksum();";
    #[test]
    fn recovers_two_stage_value_transfer_without_moving_buffer_allocation_or_captures() {
        let (body, helpers) = run(TRANSFER);
        assert_eq!(body, "Records.Buffer16().ReadFrom(Source()).CopyTo(Destination());\nreturn Checksum();");
        assert!(!helpers.contains("Record24"));
        assert!(
            helpers.contains("VmValues value = zero_slots(2);\n            VmValue address = Vm.Address(value, 0);")
        );
        assert!(helpers.contains("Vm.Intrinsic(\"copy_bytes\", 0, address, source, 16);\n                VmValues snapshot = value;\n                VmValue cell0 = snapshot[0];\n                VmValue cell1 = snapshot[1];"));
        assert!(helpers.contains("destination, Vm.Address(new VmValues(cell0, cell1), 0), 16"));
    }
    #[test]
    fn refuses_transfer_reuse_escapes_interior_entries_and_partial_widths() {
        for code in [
            TRANSFER.replace("return Checksum();", "Observe(value_0);\nreturn Checksum();"),
            TRANSFER.replace("return Checksum();", "Observe(captured0);\nreturn Checksum();"),
            TRANSFER.replace("VmValue captured1", "Effect();\nVmValue captured1"),
            TRANSFER.replace("VmValue captured1", "L_inside:\nVmValue captured1"),
            TRANSFER.replace("zero_slots(2)", "zero_slots(3)"),
            TRANSFER.replace("Source(), 16", "Source(), 15"),
            TRANSFER.replace("captured1), 0), 16", "captured1), 0), 15"),
            TRANSFER.replace("value_0[1]", "value_0[0]"),
            TRANSFER.replace("captured0, captured1", "captured1, captured0"),
            TRANSFER.replace("Source()", "Source(value_0)"),
        ] {
            let (body, helpers) = run(&code);
            assert_eq!(body, code);
            assert!(helpers.is_empty());
        }
    }

    /// Opt-in compiled comparisons, exported without depending on a .NET installation for Rust tests.
    #[test]
    fn export_compiled_record_cases() {
        let Ok(directory) = std::env::var("SC_RECORD_TEST_DIR") else { return };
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
class Check {
static List<string> trace = new();
static Dictionary<long[],int> arrays = new();
static Dictionary<long,(long[] data,int offset)> pointers = new();
static long nextPointer;
static int mode, addresses, values, stores, tuples, copies;
static long[] frame, target, source;
class VmValues {
 public readonly long[] data; public readonly int id;
 public VmValues(params long[] cells) { data=cells; id=++tuples; trace.Add($"tuple:{id}:"+string.Join(",",cells)); if(mode==17) throw new ArgumentException("tuple"); }
 public long this[int index] { get { trace.Add($"get:{id}:{index}"); if(mode==24+index) throw new InvalidOperationException("get"); long result=data[index]; if(mode==27 && index==0) data[1]=123456789; return result; } }
}
static long Register(long[] data,int offset) { long pointer=++nextPointer; pointers[pointer]=(data,offset); return pointer; }
static int ArrayId(long[] data) { if(!arrays.TryGetValue(data,out int id)) arrays[data]=id=arrays.Count+1; return id; }
static void AddressEffect() { addresses++; if(mode==1 && addresses==2) { trace.Add("mutate:address"); frame[4]=unchecked((long)0x123456789ABCDEF0UL); } if(mode>=7 && mode<=11 && addresses==mode-6) throw new InvalidOperationException("address"); }
static class Vm {
 public static long Address(long[] data,int index) { frame??=data; trace.Add($"address:frame:{ArrayId(data)}:{data.Length}:{index}"); AddressEffect(); return Register(data,index*8); }
 public static long Address(VmValues data,int index) { trace.Add($"address:tuple:{data.id}:{index}"); if(mode==21 && data.id==1) throw new InvalidOperationException("prepare-address"); AddressEffect(); if(mode==4) { trace.Add("mutate:source-address"); Array.Fill(frame,999L); } return Register(data.data,index*8); }
 public static void Intrinsic(string name,int count,long destination,int bytes) { trace.Add($"clear:{destination}:{bytes}"); if(mode==12) throw new InvalidOperationException("clear"); for(int i=0;i<bytes;i++) WriteByte(destination,i,0); }
 public static void Intrinsic(string name,int count,long destination,long source,int bytes) {
  trace.Add($"copy:{destination}:{source}:{bytes}"); copies++; if(mode==18 || (mode==23 && copies==1)) throw new InvalidOperationException("copy");
  // A forward copy deliberately observes overlapping source/destination identity.
  for(int i=0;i<bytes;i++) WriteByte(destination,i,ReadByte(source,i));
 }
}
static byte ReadByte(long pointer,int relative) { var p=pointers[pointer]; int at=p.offset+relative; return unchecked((byte)(p.data[at/8]>>((at%8)*8))); }
static void WriteByte(long pointer,int relative,byte value) { var p=pointers[pointer]; int at=p.offset+relative, shift=(at%8)*8; p.data[at/8]=(p.data[at/8]&~(255L<<shift))|((long)value<<shift); }
static void Store(long pointer,int offset,long value,int width,string kind) {
 trace.Add($"store:{kind}:{pointer}:{offset}:{value}"); stores++; if(mode==19 && stores==2) throw new ArgumentException("store");
 for(int i=0;i<width;i++) WriteByte(pointer,offset+i,unchecked((byte)(value>>(i*8))));
}
static void store_ref(long p,ulong o,long v) { trace.Add($"barrier:{p}:{o}:{v}"); if(mode==6) { trace.Add("mutate:barrier"); frame[5]=unchecked((long)0xF0E0D0C0B0A09080UL); } Store(p,(int)o,v,8,"ref"); }
static void store_i8(long p,ulong o,long v)=>Store(p,(int)o,v,1,"i8");
static void store_i16(long p,ulong o,long v)=>Store(p,(int)o,v,2,"i16");
static void store_i32(long p,ulong o,long v)=>Store(p,(int)o,v,4,"i32");
static void store_u64(long p,ulong o,long v)=>Store(p,(int)o,v,8,"u64");
static long Value(int n) { trace.Add("value:"+n); values++; if(mode>=13 && mode<=15 && values==mode-12) throw new InvalidOperationException("value"); if(mode==2) { trace.Add("mutate:value"); frame[3]=888; frame[5]=unchecked((long)0xFFEEDDCCBBAA9988UL); } return unchecked((long)(0xFEDCBA9876543210UL+(ulong)n)); }
static long Destination() { trace.Add("destination"); if(mode==16) throw new InvalidOperationException("destination"); if(mode==3) { trace.Add("mutate:destination"); Array.Fill(frame,777L); } if(mode==5) return Register(frame,frame.Length>3?3*8:0); return Vm.Address(target,1); }
static VmValues zero_slots(int count) { trace.Add("zero-slots:"+count); if(mode==20) throw new InvalidOperationException("zero"); var value=new VmValues(new long[count]); frame=value.data; return value; }
static long Source() { trace.Add("source"); if(mode==22) throw new InvalidOperationException("source"); if(mode==26) { trace.Add("mutate:source"); Array.Fill(frame,99887766L); } return mode==5 ? Register(frame,0) : Vm.Address(source,0); }
static void Before() { trace.Add("before"); }
static long Checksum() { trace.Add("checksum"); long result=0; foreach(long x in target) result=unchecked(result*31+x); foreach(long x in frame) result=unchecked(result*31+x); return result; }
static void Reset(int m) { trace.Clear(); arrays.Clear(); pointers.Clear(); nextPointer=0; addresses=values=stores=tuples=copies=0; mode=m; frame=null; target=new long[]{-1,-2,-3,-4,-5,-6,-7}; source=new long[]{unchecked((long)0xFFEEDDCCBBAA9988UL),unchecked((long)0x1020304050607080UL)}; }
static string Execute(Func<long> body) { try { return "return:"+body(); } catch(Exception e) { return "throw:"+e.GetType().FullName+":"+e.Message; } }
"#.to_owned();
        let cases = [
            STORES,
            "store_ref(Vm.Address(locals, 3), 0, Value(1));",
            "store_ref(Vm.Address(locals, 3), 0, Value(1));\nstore_i32(Vm.Address(locals, 3), 8, Value(2));",
            "store_ref(Vm.Address(locals, 3), 0, Value(1));\nstore_i8(Vm.Address(locals, 3), 3, Value(2));\nstore_ref(Vm.Address(locals, 3), 0, Value(3));",
            "store_u64(Vm.Address(locals, 3), 1, Value(1));\nstore_i16(Vm.Address(locals, 3), 7, Value(2));\nstore_i8(Vm.Address(locals, 3), 23, Value(3));",
        ];
        let mut definitions = Definitions::default();
        for (index, stores) in cases.iter().enumerate() {
            let raw = format!("static long Raw{index}() {{\n{}\n}}", source(stores));
            let clean = recover(raw.lines().map(str::to_owned).collect(), &mut definitions)
                .join("\n")
                .replace(&format!("Raw{index}("), &format!("Clean{index}("));
            assert!(clean.contains("Record24.ClearAt"));
            code.push_str(&raw);
            code.push('\n');
            code.push_str(&clean);
            code.push('\n');
        }
        let raw_transfer = format!("static long RawTransfer() {{\n{TRANSFER}\n}}");
        let clean_transfer = recover(raw_transfer.lines().map(str::to_owned).collect(), &mut definitions)
            .join("\n")
            .replace("RawTransfer(", "CleanTransfer(");
        assert!(clean_transfer.contains("Buffer16().ReadFrom"));
        code.push_str(&raw_transfer);
        code.push('\n');
        code.push_str(&clean_transfer);
        code.push('\n');
        let mut helpers = Vec::new();
        let region_cases = [
            regions(&[(3, 40)], false),
            regions(&[(1, 40), (6, 40)], false),
            regions(&[(0, 24), (6, 40)], false),
            regions(&[(1, 40), (6, 40)], true),
        ];
        for (index, body) in region_cases.iter().enumerate() {
            let raw = format!("static long RawRegion{index}() {{\n{body}\n}}");
            let clean = recover(raw.lines().map(str::to_owned).collect(), &mut definitions)
                .join("\n")
                .replace(&format!("RawRegion{index}("), &format!("CleanRegion{index}("));
            assert!(clean.contains("Record40.ClearAt"));
            code.push_str(&raw);
            code.push('\n');
            code.push_str(&clean);
            code.push('\n');
        }
        definitions.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static void Main() { for(int m=0;m<20;m++) {\n");
        for index in 0..region_cases.len() {
            code.push_str(&format!("Reset(m); var ra{index}=Execute(RawRegion{index}); var rt{index}=string.Join(\"|\",trace); Reset(m); var rb{index}=Execute(CleanRegion{index}); if(ra{index}!=rb{index} || rt{index}!=string.Join(\"|\",trace)) throw new Exception(\"Region case {index} mode \"+m+\" differed\\n\"+ra{index}+\"\\n\"+rb{index}+\"\\n\"+rt{index}+\"\\n\"+string.Join(\"|\",trace));\n"));
        }
        for index in 0..cases.len() {
            code.push_str(&format!("Reset(m); var a{index}=Execute(Raw{index}); var t{index}=string.Join(\"|\",trace); Reset(m); var b{index}=Execute(Clean{index}); if(a{index}!=b{index} || t{index}!=string.Join(\"|\",trace)) throw new Exception(\"Record case {index} mode \"+m+\" differed\\n\"+a{index}+\"\\n\"+b{index}+\"\\n\"+t{index}+\"\\n\"+string.Join(\"|\",trace));\n"));
        }
        code.push_str("} for(int m=0;m<28;m++) { Reset(m); var a=Execute(RawTransfer); var t=string.Join(\"|\",trace); Reset(m); var b=Execute(CleanTransfer); if(a!=b || t!=string.Join(\"|\",trace)) throw new Exception(\"Transfer mode \"+m+\" differed\\n\"+a+\"\\n\"+b+\"\\n\"+t+\"\\n\"+string.Join(\"|\",trace)); } Console.WriteLine(\"208 raw/recovered executions matched: original storage, overlap, reference barriers, widths, mutations, snapshot timing and exceptions.\"); } }\n");
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
}
