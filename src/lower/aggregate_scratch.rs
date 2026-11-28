//! Recover a two-block/tag record while retaining its original scratch array and every write.
use std::collections::{HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

const FIELDS: [&str; 6] = ["Block0Low", "Block0High", "Block16Low", "Block16High", "TagBits", "TailBits"];

#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    buffer_views: bool,
}
impl Definitions {
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else {
            return Ok(());
        };
        writeln!(out, "    // Observed layout: two 16-byte blocks, a 32-bit tag, and a six-cell result.")?;
        writeln!(out, "    private static class {name}\n    {{\n        public readonly struct Record48\n        {{")?;
        writeln!(out, "            private readonly VmValue[] storage;\n            private readonly int start;")?;
        writeln!(out,"            public Record48(VmValue[] storage, int start) {{ this.storage = storage; this.start = start; }}")?;
        for (i, field) in FIELDS.iter().enumerate() {
            writeln!(out,"            public VmValue {field} {{ get => storage[start + {i}]; set => storage[start + {i}] = value; }}")?;
        }
        writeln!(out, "            public void Construct()\n            {{")?;
        writeln!(out,"                Array.Copy(storage, start, storage, start + 7, 5);\n                Array.Clear(storage, start, 6);")?;
        writeln!(out, "                VmValue address = Vm.Address(storage, start);")?;
        writeln!(out,"                VmValue tag = storage[start + 11];\n                VmValue second0 = storage[start + 9];\n                VmValue second1 = storage[start + 10];\n                VmValue first0 = storage[start + 7];\n                VmValue first1 = storage[start + 8];")?;
        writeln!(out,"                Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(address, 0x0UL), Vm.Address(new VmValues(first0, first1), 0), 16);")?;
        writeln!(out,"                Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(address, 0x10UL), Vm.Address(new VmValues(second0, second1), 0), 16);")?;
        writeln!(out, "                store_i32(address, 0x20UL, tag);\n            }}")?;
        writeln!(out,"            public VmValues ToValues() => new VmValues(storage[start], storage[start + 1], storage[start + 2], storage[start + 3], storage[start + 4], storage[start + 5]);")?;
        if self.buffer_views {
            writeln!(out, "            public VmValue Address => Vm.Address(storage, start);")?;
            writeln!(
                out,
                "            public void Clear() => Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(storage, start), 48);"
            )?;
            writeln!(out, "            public void CopyFrom(Record48 source)\n            {{")?;
            for i in 0..6 {
                writeln!(out, "                storage[start + {i}] = source.storage[source.start + {i}];")?;
            }
            writeln!(out,"            }}\n            public void SetBlocks(Block16 first, Block16 second)\n            {{\n                storage[start] = first.Low;\n                storage[start + 1] = first.High;\n                storage[start + 2] = second.Low;\n                storage[start + 3] = second.High;\n            }}")?;
        }
        writeln!(out, "        }}")?;
        if self.buffer_views {
            writeln!(out,"        public readonly struct Block16\n        {{\n            private readonly VmValue[] storage;\n            private readonly int start;\n            public Block16(VmValue[] storage, int start) {{ this.storage = storage; this.start = start; }}\n            public VmValue Address => Vm.Address(storage, start);\n            public VmValue Low => storage[start];\n            public VmValue High => storage[start + 1];\n        }}")?;
        }
        writeln!(out, "    }}\n")
    }
}

struct Construction {
    begin: usize,
    start: usize,
    pointer: String,
    snapshots: Vec<String>,
}
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    recover_inner(&lines, definitions).unwrap_or(lines)
}
fn recover_inner(lines: &[String], definitions: &mut Definitions) -> Option<Vec<String>> {
    if !lines.iter().any(|l| l.contains("Array.Copy(stack,") && l.trim_end().ends_with(", 5);")) {
        return None;
    }
    let frames: Vec<_> = lines.iter().enumerate().filter_map(|(i, l)| frame(l).map(|size| (i, size))).collect();
    let &(frame_line, size) = frames.first()?;
    if frames.len() != 1 || size > 1_048_576 {
        return None;
    }
    let identifiers: HashSet<_> =
        lines.iter().flat_map(|l| tokens(l).into_iter().map(|r| l[r].trim_start_matches('@').to_string())).collect();
    if definitions.name.as_ref().is_some_and(|name| identifiers.contains(name)) {
        return None;
    }
    let mut aliases = HashMap::new();
    let mut alias_lines = HashSet::new();
    let mut indices = HashSet::new();
    for (i, line) in lines.iter().enumerate() {
        if let Some((name, index)) = alias(line) {
            if index >= size
                || i <= frame_line
                || !indices.insert(index)
                || aliases.insert(name.to_string(), index).is_some()
            {
                return None;
            }
            alias_lines.insert(i);
        }
    }
    let constructions: Vec<_> =
        (frame_line + 1..lines.len()).filter_map(|i| construction(lines, i, size, &aliases)).collect();
    let first = constructions.first()?;
    let start = first.start;
    if alias_lines.iter().any(|&i| i >= first.begin)
        || constructions.iter().any(|c| c.start != start)
        || constructions.windows(2).any(|pair| pair[0].begin + 11 > pair[1].begin)
        || aliases.values().any(|&i| i < start || i > start + 11 || i == start + 6)
    {
        return None;
    }
    let mut pointer_lines = HashSet::new();
    let mut controlled: HashSet<_> = aliases.keys().cloned().collect();
    controlled.insert("stack".to_string());
    for c in &constructions {
        if aliases.contains_key(&c.pointer) {
            return None;
        }
        let declarations: Vec<_> = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| line.trim() == format!("VmValue {} = default;", c.pointer))
            .map(|(i, _)| i)
            .collect();
        if declarations.len() != 1 || declarations[0] <= frame_line || declarations[0] >= first.begin {
            return None;
        }
        pointer_lines.insert(declarations[0]);
        controlled.insert(c.pointer.clone());
        controlled.extend(c.snapshots.iter().cloned());
    }
    let mut writes = HashMap::new();
    let mut returns = HashSet::new();
    for (i, line) in lines.iter().enumerate() {
        if unsafe_tokens(line, &controlled) {
            return None;
        }
        if i == frame_line || alias_lines.contains(&i) || pointer_lines.contains(&i) {
            continue;
        }
        if constructions.iter().any(|c| (c.begin..c.begin + 11).contains(&i)) {
            continue;
        }
        if let Some((lhs, rhs)) = assignment(line) {
            if let Some(index) = cell(lhs, &aliases) {
                if index < start
                    || index >= start + 6
                    || uses(rhs, &controlled)
                    || tokens(rhs).first().is_some_and(|r| &rhs[r.clone()] == "ref")
                {
                    return None;
                }
                writes.insert(i, (index - start, rhs.to_string()));
                continue;
            }
        }
        if let Some(expr) = line.trim().strip_prefix("return ").and_then(|s| s.strip_suffix(';')) {
            if let Some(args) = call(expr, "new VmValues", false) {
                if args.len() == 6 && args.iter().enumerate().all(|(n, s)| cell(s, &aliases) == Some(start + n)) {
                    returns.insert(i);
                    continue;
                }
            }
        }
        if uses(line, &controlled) {
            return None;
        }
    }
    if returns.is_empty() {
        return None;
    }
    let helper = definitions.name.get_or_insert_with(|| available("AggregateValues", &identifiers)).clone();
    let mut names = identifiers;
    names.insert(helper.clone());
    let value = available("recordValue", &names);
    let mut output = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        if i == frame_line {
            output.push(format!("{indent}var {value} = new {helper}.Record48(new VmValue[{size}], {start});"));
        } else if alias_lines.contains(&i) || pointer_lines.contains(&i) {
            continue;
        } else if constructions.iter().any(|c| c.begin == i) {
            output.push(format!("{indent}{value}.Construct();"));
        } else if constructions.iter().any(|c| (c.begin..c.begin + 11).contains(&i)) {
            continue;
        } else if let Some((field, expr)) = writes.get(&i) {
            output.push(format!("{indent}{value}.{} = {expr};", FIELDS[*field]));
        } else if returns.contains(&i) {
            output.push(format!("{indent}return {value}.ToValues();"));
        } else {
            output.push(line.clone());
        }
    }
    Some(recover_buffers(&output, definitions, &value).unwrap_or(output))
}

#[derive(Clone)]
struct BufferRegion {
    start: usize,
    cells: usize,
    name: String,
}
fn recover_buffers(lines: &[String], definitions: &mut Definitions, result: &str) -> Option<Vec<String>> {
    let helper = definitions.name.as_ref()?;
    let frames: Vec<_> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, line)| {
            Some((i, literal(line.trim().strip_prefix("VmValue[] locals = new VmValue[")?.strip_suffix("];")?)?))
        })
        .collect();
    let &(frame_line, size) = frames.first()?;
    if frames.len() != 1 || size > 1_048_576 {
        return None;
    }
    let mut alias_names = HashMap::new();
    let mut alias_lines = HashSet::new();
    let mut seen = HashSet::new();
    for (i, line) in lines.iter().enumerate() {
        if let Some((name, expr)) = line
            .trim()
            .strip_prefix("ref VmValue ")
            .and_then(|s| s.strip_suffix(';'))
            .and_then(|s| s.split_once(" = ref "))
        {
            if let Some(index) = expr.strip_prefix("locals[").and_then(|s| s.strip_suffix(']')).and_then(literal) {
                if !identifier(name)
                    || index >= size
                    || i <= frame_line
                    || !seen.insert(index)
                    || alias_names.insert(name.to_string(), index).is_some()
                {
                    return None;
                }
                alias_lines.insert(i);
            }
        }
    }
    let addresses: Vec<_> = lines
        .iter()
        .enumerate()
        .flat_map(|(i, line)| local_addresses(line).into_iter().map(move |(range, start)| (i, range, start)))
        .collect();
    let first_address = addresses.first()?.0;
    if first_address <= frame_line || alias_lines.iter().any(|&i| i >= first_address) {
        return None;
    }
    let mut clear_lines = HashMap::new();
    let mut record_starts = HashSet::new();
    for (i, line) in lines.iter().enumerate() {
        if let Some(args) = call(line, "Vm.Intrinsic", true) {
            if args.len() == 4
                && args[0] == "\"clear_bytes\""
                && literal(args[1]) == Some(0)
                && literal(args[3]) == Some(48)
            {
                if let Some(address) = call(args[2], "Vm.Address", false) {
                    if address.len() == 2 && address[0] == "locals" {
                        let start = literal(address[1])?;
                        if start.checked_add(6)? > size {
                            return None;
                        }
                        clear_lines.insert(i, start);
                        record_starts.insert(start);
                    }
                }
            }
        }
    }
    let mut starts: Vec<_> = record_starts.iter().map(|&start| (start, 6usize)).collect();
    for &(_, _, start) in &addresses {
        if !record_starts.contains(&start) && !starts.contains(&(start, 2)) {
            if start.checked_add(2)? > size {
                return None;
            }
            starts.push((start, 2));
        }
    }
    starts.sort_unstable();
    let mut reserved: HashSet<_> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|r| line[r].trim_start_matches('@').to_string()))
        .collect();
    let storage = available("valueStorage", &reserved);
    reserved.insert(storage.clone());
    let regions: Vec<_> = starts
        .into_iter()
        .map(|(start, cells)| {
            let name = available(if cells == 2 { "blockValue" } else { "recordBuffer" }, &reserved);
            reserved.insert(name.clone());
            BufferRegion { start, cells, name }
        })
        .collect();
    let mut controlled: HashSet<_> = alias_names.keys().cloned().collect();
    controlled.insert("locals".to_string());
    let mut replacements = HashMap::new();
    for (i, line) in lines.iter().enumerate() {
        if unsafe_tokens(line, &controlled) {
            return None;
        }
        if i == frame_line || alias_lines.contains(&i) {
            continue;
        }
        if let Some(start) = clear_lines.get(&i) {
            let region = regions.iter().find(|r| r.start == *start && r.cells == 6)?;
            replacements.insert(i, format!("{}.Clear();", region.name));
            continue;
        }
        let mut rewritten = line.clone();
        if let Some((lhs, rhs)) = assignment(line) {
            let index = alias_names
                .get(rhs)
                .copied()
                .or_else(|| rhs.strip_prefix("locals[").and_then(|s| s.strip_suffix(']')).and_then(literal));
            if let Some(index) = index {
                if uses(lhs, &controlled) {
                    return None;
                }
                let region =
                    regions.iter().filter(|r| r.start <= index && index < r.start + r.cells).max_by_key(|r| r.cells)?;
                let field = if region.cells == 6 {
                    FIELDS[index - region.start]
                } else {
                    ["Low", "High"][index - region.start]
                };
                let at = rhs.as_ptr() as usize - line.as_ptr() as usize;
                rewritten.replace_range(at..at + rhs.len(), &format!("{}.{field}", region.name));
            }
        }
        // Alias replacements cannot share a line with an Address replacement under the
        // exact-RHS rule, so original source ranges remain valid here.
        let matched: Vec<_> = addresses.iter().filter(|(at, _, _)| *at == i).collect();
        for (_, range, start) in matched.into_iter().rev() {
            let region = regions.iter().find(|r| r.start == *start)?;
            rewritten.replace_range(range.clone(), &format!("{}.Address", region.name));
        }
        if uses(&rewritten, &controlled) {
            return None;
        }
        if rewritten != *line {
            replacements.insert(i, rewritten.trim_start().to_string());
        }
    }
    // Every declared alias must describe an actual view, even if it has no later read.
    if alias_names.values().any(|&index| !regions.iter().any(|r| r.start <= index && index < r.start + r.cells)) {
        return None;
    }
    let mut output = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        if i == frame_line {
            output.push(format!("{indent}VmValue[] {storage} = new VmValue[{size}];"));
            for region in &regions {
                output.push(format!(
                    "{indent}var {} = new {helper}.{}({storage}, {});",
                    region.name,
                    if region.cells == 2 { "Block16" } else { "Record48" },
                    region.start
                ));
            }
        } else if alias_lines.contains(&i) {
            continue;
        } else if let Some(text) = replacements.get(&i) {
            output.push(format!("{indent}{text}"));
        } else {
            output.push(line.clone());
        }
    }
    definitions.buffer_views = true;
    Some(group_live_copies(output, result, &regions))
}
fn local_addresses(line: &str) -> Vec<(Range<usize>, usize)> {
    let t = tokens(line);
    let mut out = Vec::new();
    for slice in t.windows(8) {
        let s: Vec<_> = slice.iter().map(|r| &line[r.clone()]).collect();
        if s[0..6] == ["Vm", ".", "Address", "(", "locals", ","] && s[7] == ")" {
            if let Some(start) = literal(s[6]) {
                out.push((slice[0].start..slice[7].end, start));
            }
        }
    }
    out
}
fn group_live_copies(lines: Vec<String>, result: &str, regions: &[BufferRegion]) -> Vec<String> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        let indent = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
        let record = regions.iter().filter(|r| r.cells == 6).find(|r| {
            (0..6).all(|i| {
                lines.get(at + i).is_some_and(|line| {
                    assignment(line)
                        == Some((
                            format!("{result}.{}", FIELDS[i]).as_str(),
                            format!("{}.{}", r.name, FIELDS[i]).as_str(),
                        ))
                })
            })
        });
        if let Some(record) = record {
            out.push(format!("{indent}{result}.CopyFrom({});", record.name));
            at += 6;
            continue;
        }
        let first = regions.iter().filter(|r| r.cells == 2).find(|r| {
            (0..2).all(|i| {
                lines.get(at + i).is_some_and(|line| {
                    assignment(line)
                        == Some((
                            format!("{result}.{}", FIELDS[i]).as_str(),
                            format!("{}.{}", r.name, ["Low", "High"][i]).as_str(),
                        ))
                })
            })
        });
        let second = regions.iter().filter(|r| r.cells == 2).find(|r| {
            (0..2).all(|i| {
                lines.get(at + 2 + i).is_some_and(|line| {
                    assignment(line)
                        == Some((
                            format!("{result}.{}", FIELDS[i + 2]).as_str(),
                            format!("{}.{}", r.name, ["Low", "High"][i]).as_str(),
                        ))
                })
            })
        });
        if let (Some(first), Some(second)) = (first, second) {
            out.push(format!("{indent}{result}.SetBlocks({}, {});", first.name, second.name));
            at += 4;
            continue;
        }
        out.push(lines[at].clone());
        at += 1;
    }
    out
}
fn construction(lines: &[String], begin: usize, size: usize, aliases: &HashMap<String, usize>) -> Option<Construction> {
    let copy = call(lines.get(begin)?, "Array.Copy", true)?;
    if copy.len() != 5 || copy[0] != "stack" || copy[2] != "stack" || integer(copy[4])? != 5 {
        return None;
    }
    let start = integer(copy[1])?;
    if start.checked_add(11)? >= size || integer(copy[3])? != start + 7 {
        return None;
    }
    let clear = call(lines.get(begin + 1)?, "Array.Clear", true)?;
    if clear.len() != 3 || clear[0] != "stack" || integer(clear[1])? != start || integer(clear[2])? != 6 {
        return None;
    }
    let (pointer, address) = assignment(lines.get(begin + 2)?)?;
    if !identifier(pointer) {
        return None;
    }
    let address = call(address, "Vm.Address", false)?;
    if address.len() != 2 || address[0] != "stack" || integer(address[1])? != start {
        return None;
    }
    let mut snapshots = Vec::new();
    for (n, offset) in [11, 9, 10, 7, 8].iter().enumerate() {
        let (name, rhs) = assignment(lines.get(begin + 3 + n)?)?;
        let name = name.strip_prefix("VmValue ")?;
        if !identifier(name)
            || cell(rhs, aliases)? != start + offset
            || name == pointer
            || aliases.contains_key(name)
            || snapshots.iter().any(|s| s == name)
        {
            return None;
        }
        snapshots.push(name.to_string());
    }
    for (line, offset, captures) in [(begin + 8, 0usize, [3usize, 4usize]), (begin + 9, 16usize, [1usize, 2usize])] {
        let args = call(lines.get(line)?, "Vm.Intrinsic", true)?;
        if args.len() != 5 || args[0] != "\"copy_bytes\"" || literal(args[1])? != 0 || literal(args[4])? != 16 {
            return None;
        }
        let dest = call(args[2], "byte_offset", false)?;
        if dest.len() != 2 || dest[0] != pointer || literal(dest[1])? != offset {
            return None;
        }
        let src = call(args[3], "Vm.Address", false)?;
        if src.len() != 2 || literal(src[1])? != 0 {
            return None;
        }
        let input = call(src[0], "new VmValues", false)?;
        if input.len() != 2 || input[0] != snapshots[captures[0]] || input[1] != snapshots[captures[1]] {
            return None;
        }
    }
    let tag = call(lines.get(begin + 10)?, "store_i32", true)?;
    if tag.len() != 3 || tag[0] != pointer || literal(tag[1])? != 32 || tag[2] != snapshots[0] {
        return None;
    }
    Some(Construction { begin, start, pointer: pointer.to_string(), snapshots })
}
fn assignment(text: &str) -> Option<(&str, &str)> {
    let (a, b) = text.trim().strip_suffix(';')?.split_once(" = ")?;
    Some((a.trim(), b.trim()))
}
fn frame(text: &str) -> Option<usize> {
    literal(text.trim().strip_prefix("VmValue[] stack = new VmValue[")?.strip_suffix("];")?)
}
fn alias(text: &str) -> Option<(&str, usize)> {
    let (name, index) = text.trim().strip_prefix("ref VmValue ")?.strip_suffix(';')?.split_once(" = ref ")?;
    identifier(name).then_some(())?;
    Some((name, indexed(index)?))
}
fn indexed(text: &str) -> Option<usize> {
    integer(text.trim().strip_prefix("stack[")?.strip_suffix(']')?)
}
fn cell(text: &str, aliases: &HashMap<String, usize>) -> Option<usize> {
    aliases.get(text.trim()).copied().or_else(|| indexed(text))
}
fn identifier(text: &str) -> bool {
    text.as_bytes().first().is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn uses(text: &str, names: &HashSet<String>) -> bool {
    tokens(text).iter().any(|r| names.contains(text[r.clone()].trim_start_matches('@')))
}
fn unsafe_tokens(text: &str, names: &HashSet<String>) -> bool {
    text.contains("\"\"\"")
        || tokens(text).iter().any(|r| {
            let t = &text[r.clone()];
            matches!(t, "@" | "$" | "\\") || (t.starts_with('@') && names.contains(t.trim_start_matches('@')))
        })
}
fn literal(text: &str) -> Option<usize> {
    let text = text.trim();
    if let Some(hex) = text.strip_prefix("0x") {
        usize::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}
fn available(base: &str, names: &HashSet<String>) -> String {
    let mut name = base.to_string();
    let mut n = 2;
    while names.contains(&name) {
        name = format!("{base}{n}");
        n += 1;
    }
    name
}
fn integer(text: &str) -> Option<usize> {
    let mut value = 0i128;
    let mut sign = 1i128;
    let mut want = true;
    for span in tokens(text) {
        match &text[span] {
            "+" if !want => {
                want = true;
                sign = 1
            }
            "-" if !want => {
                want = true;
                sign = -1
            }
            t if want => {
                let n = literal(t)?;
                if n > i32::MAX as usize {
                    return None;
                }
                value = value.checked_add(sign.checked_mul(n as i128)?)?;
                want = false;
            }
            _ => return None,
        }
    }
    if want {
        None
    } else {
        usize::try_from(value).ok()
    }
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
    fn source(start: usize, body: &str) -> String {
        let mut s = "VmValue[] stack = new VmValue[32];\nVmValue pointer = default;\n".to_string();
        for n in (0..12).filter(|&n| n != 6) {
            s.push_str(&format!("ref VmValue slot_{n} = ref stack[{}];\n", start + n));
        }
        s.push_str(body);
        s
    }
    fn construct(start: usize, id: usize) -> String {
        format!("Array.Copy(stack, {start}, stack, {start} + 7, 5);\nArray.Clear(stack, {start}, 6);\npointer = Vm.Address(stack, {start});\nVmValue tag_{id} = slot_11;\nVmValue second0_{id} = slot_9;\nVmValue second1_{id} = slot_10;\nVmValue first0_{id} = slot_7;\nVmValue first1_{id} = slot_8;\nVm.Intrinsic(\"copy_bytes\",0,byte_offset(pointer,0x0),Vm.Address(new VmValues(first0_{id},first1_{id}),0),16);\nVm.Intrinsic(\"copy_bytes\",0,byte_offset(pointer,0x10),Vm.Address(new VmValues(second0_{id},second1_{id}),0),16);\nstore_i32(pointer,0x20,tag_{id});")
    }
    fn initialize() -> String {
        (0..5).map(|i| format!("slot_{i} = Effect(n, {i});")).collect::<Vec<_>>().join("\n")
    }
    const RETURN: &str = "return new VmValues(slot_0, slot_1, slot_2, slot_3, slot_4, slot_5);";
    fn run(code: &str) -> (String, String) {
        let mut d = Definitions::default();
        let out = recover(code.lines().map(str::to_owned).collect(), &mut d).join("\n");
        let mut h = Vec::new();
        d.write(&mut h).unwrap();
        (out, String::from_utf8(h).unwrap())
    }
    #[test]
    fn recovers_a_record_without_reordering_input_writes_or_snapshots() {
        let code = source(0, &format!("{}\n{}\n{RETURN}", initialize(), construct(0, 0)));
        let (out, helper) = run(&code);
        assert!(out.contains("new AggregateValues.Record48(new VmValue[32], 0)"));
        assert!(out.contains("recordValue.Block0Low = Effect(n, 0);"));
        assert!(out.contains("recordValue.TagBits = Effect(n, 4);"));
        assert!(out.contains("recordValue.Construct();"));
        assert!(out.contains("return recordValue.ToValues();"));
        assert!(!out.contains("slot_"));
        let positions = [
            "Array.Copy",
            "Array.Clear",
            "Vm.Address(storage",
            "VmValue tag",
            "VmValue second0",
            "VmValue second1",
            "VmValue first0",
            "VmValue first1",
            "byte_offset(address, 0x0UL)",
            "byte_offset(address, 0x10UL)",
            "store_i32",
        ]
        .map(|s| helper.find(s).unwrap());
        assert!(positions.windows(2).all(|p| p[0] < p[1]));
    }
    #[test]
    fn refuses_unaccounted_uses_rebinding_escapes_and_noncanonical_construction() {
        let base = source(0, &format!("{}\n{}", initialize(), construct(0, 0)));
        for extra in [
            "Native(pointer);",
            "Native(stack);",
            "Native(slot_1);",
            "Native(tag_0);",
            "ref VmValue alias = ref stack[0];",
            "slot_0 = ref outside[0];",
            "Native(@slot_0);",
            "Native($\"{slot_0}\");",
            "string x = @\"\\\"; Native(slot_0);",
            "Native(st\\u0061ck);",
            "slot_12 = stack[12];",
        ] {
            let code = format!("{base}\n{extra}\n{RETURN}");
            assert_eq!(run(&code).0, code, "{extra}");
        }
        for (before, after) in [
            ("stack, 0 + 7, 5", "stack, 0 + 8, 5"),
            ("stack, 0, 6", "stack, 0, 5"),
            ("VmValue first0_0 = slot_7;", "L_inside:\nVmValue first0_0 = slot_7;"),
            ("store_i32(pointer,0x20", "store_i16(pointer,0x20"),
            ("second0_0,second1_0", "second1_0,second0_0"),
        ] {
            let code = format!("{base}\n{RETURN}").replace(before, after);
            assert_eq!(run(&code).0, code);
        }
    }
    #[test]
    fn preserves_nonzero_base_failure_writes_and_shared_backing_across_backedges() {
        let code = source(
            3,
            &format!(
                "int step = 0;\nL_loop:\n{}\n{}\nstep++;\nif (step < 3) goto L_loop;\nslot_5 = Effect(n, 5);\n{RETURN}",
                initialize(),
                construct(3, 0)
            ),
        );
        let (out, _) = run(&code);
        assert!(out.contains("new VmValue[32], 3"));
        assert!(out.contains("recordValue.TailBits = Effect(n, 5);"));
        assert_eq!(out.matches("new VmValue[32]").count(), 1);
    }
    #[test]
    fn reserves_escaped_csharp_names() {
        let code = source(
            0,
            &format!(
                "VmValue @AggregateValues = 1;\nVmValue @recordValue = 2;\n{}\n{}\n{RETURN}",
                initialize(),
                construct(0, 0)
            ),
        );
        let (out, helper) = run(&code);
        assert!(out.contains("recordValue2.Construct"));
        assert!(helper.contains("class AggregateValues2"));
    }
    fn buffers_case(looping: bool, escape: bool) -> String {
        let mut body = "VmValue[] locals = new VmValue[10];\n".to_string();
        for i in 0..10 {
            body.push_str(&format!("ref VmValue local_{i} = ref locals[{i}];\n"));
        }
        body.push_str("int count = 0;\nL_again:\n");
        if escape {
            body.push_str("VmValue retained = Vm.Address(locals,0);\n");
        }
        body.push_str("VmValue success = Mysterious(Vm.Address(locals,0), Vm.Address(locals,2));\nif (as_u64(success) == 0UL)\n{\nVm.Intrinsic(\"clear_bytes\",0,Vm.Address(locals,4),48);\n");
        if escape {
            body.push_str("NativeNeighbor(retained);\n");
        }
        for i in 0..6 {
            body.push_str(&format!("slot_{i} = local_{};\n", i + 4));
        }
        body.push_str("}\nelse\n{\n");
        for i in 0..4 {
            body.push_str(&format!("slot_{i} = local_{i};\n"));
        }
        body.push_str("slot_4 = 2;\n");
        body.push_str(&construct(0, 0));
        body.push_str("\n}\n");
        if looping {
            body.push_str("count++;\nif (count < 3) goto L_again;\n");
        }
        body.push_str(RETURN);
        source(0, &body)
    }
    #[test]
    fn keeps_native_buffers_live_without_name_modref_or_initialization_assumptions() {
        let code = buffers_case(true, true);
        let (out, helper) = run(&code);
        assert!(!out.contains("ref VmValue local_"), "{out}");
        assert!(out.contains("Mysterious(blockValue.Address, blockValue2.Address)"));
        assert!(out.contains("recordValue.SetBlocks(blockValue, blockValue2);"));
        assert!(out.contains("recordBuffer.Clear();"));
        assert!(out.contains("recordValue.CopyFrom(recordBuffer);"));
        assert!(out.contains("VmValue retained = blockValue.Address;"));
        assert!(out.contains("NativeNeighbor(retained);"));
        assert!(helper.contains("public VmValue Low => storage[start]"));
        let extra = code.replace("int count = 0;", "NativeArray(locals);\nint count = 0;");
        let (out, _) = run(&extra);
        assert!(out.contains("ref VmValue local_0"));
        assert!(out.contains("recordValue.Construct();"));
    }
    fn cases() -> Vec<String> {
        let mut cases = vec![
            source(0, &format!("{}\n{}\n{RETURN}", initialize(), construct(0, 0))),
            source(3, &format!("{}\n{}\n{RETURN}", initialize(), construct(3, 0))),
        ];
        cases.push(source(
            0,
            &format!("{}\n{}\n{}\n{}\n{RETURN}", initialize(), construct(0, 0), initialize(), construct(0, 1)),
        ));
        cases.push(source(
            0,
            &format!(
                "int step = 0;\nL_loop:\n{}\n{}\nstep++;\nif(step < 3) goto L_loop;\n{RETURN}",
                initialize(),
                construct(0, 0)
            ),
        ));
        cases.push(source(
            0,
            &format!(
                "if(n < 0) goto L_empty;\n{}\n{}\ngoto L_done;\nL_empty:\n{}\nL_done:\n{RETURN}",
                initialize(),
                construct(0, 0),
                (0..6).map(|i| format!("slot_{i} = Effect(n, {i});")).collect::<Vec<_>>().join("\n")
            ),
        ));
        cases.push(source(0,&format!("VmValue[] output = new VmValue[4];\nVmValue success = NativeOutputs(Vm.Address(output,0),Vm.Address(output,2));\nslot_0 = output[0];\nslot_1 = output[1];\nslot_2 = output[2];\nslot_3 = output[3];\nslot_4 = success;\n{}\n{RETURN}",construct(0,0))));
        cases.push(source(0,&format!("slot_0 = Effect(n,0);\nslot_1 = Effect(n,1);\nVmValues second = ReadPair(n);\nslot_2 = second[0];\nslot_3 = second[1];\nslot_4 = Effect(n,4);\n{}\n{RETURN}",construct(0,0))));
        cases.push(source(0, &format!("{}\n{}\nNativeNeighbor(pointer);\n{RETURN}", initialize(), construct(0, 0))));
        cases.push(source(
            0,
            &format!(
                "VmValue[] outside = new VmValue[1];\noutside[0] = n;\nslot_0 = ref outside[0];\n{}\n{}\n{RETURN}",
                initialize(),
                construct(0, 0)
            ),
        ));
        cases.push(source(0, &format!("VmValue @recordValue = 4;\n{}\n{}\n{RETURN}", initialize(), construct(0, 0))));
        cases.push(buffers_case(false, false));
        cases.push(buffers_case(true, false));
        cases.push(buffers_case(false, true));
        cases.push(buffers_case(true, true));
        cases.push(
            buffers_case(false, false)
                .replace("int count = 0;", "VmValue @blockValue = 4;\nVmValue @recordBuffer = 5;\nint count = 0;"),
        );
        cases
    }
    #[test]
    fn compiled_regression_export() {
        let Ok(path) = std::env::var("SC_AGGREGATE_SCRATCH_TEST_DIR") else {
            return;
        };
        let cases = cases();
        let mut defs = Definitions::default();
        let mut code = String::from(RUNTIME);
        code.push_str("public static class Program {\n");
        for (i, raw) in cases.iter().enumerate() {
            let clean = recover(raw.lines().map(str::to_owned).collect(), &mut defs).join("\n");
            code.push_str(&format!(
                "static VmValues Raw{i}(int n){{\n{raw}\n}}\nstatic VmValues Clean{i}(int n){{\n{clean}\n}}\n"
            ));
        }
        let mut helpers = Vec::new();
        defs.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static string Outcome(Func<int,VmValues> f,int n){try{return \"value:\"+string.Join(\",\",f(n).Cells.Select(x=>x.Bits));}catch(Exception e){return \"exception:\"+e.GetType().FullName+\":\"+e.Message;}}\npublic static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            code.push_str(&format!("foreach(int n in new[]{{0,1,-1,int.MinValue,int.MaxValue}})for(int mode=0;mode<30;mode++){{Reset(mode);string a=Outcome(Raw{i},n),ta=string.Join(\"|\",Trace),ma=Memory();Reset(mode);string b=Outcome(Clean{i},n),tb=string.Join(\"|\",Trace),mb=Memory();if(a!=b||ta!=tb||ma!=mb)throw new Exception($\"case{i} mode{{mode}} n{{n}}: {{a}} vs {{b}}; {{ta}} vs {{tb}}; {{ma}} vs {{mb}}\");count++;}}\n"));
        }
        code.push_str("Console.WriteLine($\"{count} aggregate-scratch comparisons matched: full memory, identities, snapshots, partial native outputs, effects and exceptions.\");}}\n");
        let dir = std::path::Path::new(&path);
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("Check.cs"), code).unwrap();
        std::fs::write(dir.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>enable</Nullable><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            dir.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
    const RUNTIME: &str = r#"using System;
using System.Linq;
using System.Collections.Generic;
using static Vm;
public struct VmValue{public ulong Bits;public static implicit operator VmValue(int n)=>new(){Bits=unchecked((ulong)(long)n)};public static implicit operator VmValue(ulong n)=>new(){Bits=n};}
public class VmValues{public readonly VmValue[] Cells;public VmValues(params VmValue[] cells){Cells=cells;ValueAllocation(cells);}public VmValue this[int index]=>Cells[index];}
public static class Array{
public static void Copy(VmValue[] from,int at,VmValue[] to,int target,int count){Trace.Add($"array-copy:{Id(from)}:{at}:{Id(to)}:{target}:{count}");Fail(1);if(Mode==2)from[at+4]=0xAABBCCDDEEFF0011UL;System.Array.Copy(from,at,to,target,count);Fail(3);}
public static void Clear(VmValue[] array,int at,int count){Trace.Add($"array-clear:{Id(array)}:{at}:{count}");Fail(4);if(Mode==5)array[at+7]=0xCDEF;System.Array.Clear(array,at,count);Fail(6);}}
public static class Vm{
public static List<string> Trace=new();public static int Mode;static int buffers,offsets,copies,natives;static Dictionary<VmValue[],int> ids=new();
public static void Reset(int mode){Trace.Clear();ids.Clear();Mode=mode;buffers=offsets=copies=natives=0;}
public static ulong as_u64(VmValue value)=>value.Bits;
public static void Fail(int phase){if(Mode==phase){Trace.Add($"throw:{phase}");throw new InvalidOperationException($"phase:{phase}");}}
public static int Id(VmValue[] cells){if(!ids.TryGetValue(cells,out int id)){id=ids.Count+1;ids.Add(cells,id);Trace.Add($"allocation:{id}:{cells.Length}");}return id;}
public static string Memory()=>string.Join(";",ids.OrderBy(p=>p.Value).Select(p=>$"{p.Value}:"+string.Join(",",p.Key.Select(x=>x.Bits))));
public static void ValueAllocation(VmValue[] cells){buffers++;Trace.Add($"values:{Id(cells)}:{buffers}");if(Mode==10&&buffers==1)throw new InvalidOperationException("first buffer");if(Mode==11&&buffers==2)throw new InvalidOperationException("second buffer");if(Mode==12&&cells.Length==6)throw new InvalidOperationException("return buffer");if(Mode==13)foreach(var p in ids)if(p.Key.Length==32)p.Key[7]=0xDEADBEEFUL;}
public static VmValue Address(VmValue[] cells,int at){Trace.Add($"address:{Id(cells)}:{at}");Fail(7);if(Mode==8&&cells.Length==32){cells[at+7]=0x1234;cells[at+9]=0x5678;cells[at+11]=0xFEDCBA9876543210UL;cells[at+5]=0xCAFE;}return((ulong)Id(cells)<<24)+(ulong)at*8;}
public static VmValue Address(VmValues cells,int at)=>Address(cells.Cells,at);
public static VmValue byte_offset(VmValue address,ulong offset){offsets++;Trace.Add($"offset:{address.Bits}:{offset}");if(Mode==9&&offsets==1)throw new InvalidOperationException("offset");if(Mode==14)foreach(var p in ids)if(p.Key.Length==32){p.Key[9]=0x1111111111111111UL;p.Key[10]=0x2222222222222222UL;}return address.Bits+offset;}
static(VmValue[],int)Locate(ulong p){foreach(var pair in ids){ulong start=(ulong)pair.Value<<24;if(p>=start&&p<start+(ulong)pair.Key.Length*8)return(pair.Key,(int)(p-start));}throw new InvalidOperationException("bad pointer");}
static byte Read(ulong p){var(a,i)=Locate(p);return(byte)(a[i/8].Bits>>((i%8)*8));}
static void Write(ulong p,byte b){var(a,i)=Locate(p);int shift=(i%8)*8;a[i/8].Bits=(a[i/8].Bits&~(255UL<<shift))|((ulong)b<<shift);}
public static VmValue Intrinsic(string name,int returns,params VmValue[] args){int size=(int)args[^1].Bits;copies++;Trace.Add($"{name}:{args[0].Bits}:{args[1].Bits}:{size}");if(Mode==15&&copies==1)throw new InvalidOperationException("first copy");if(Mode==16&&copies==2)throw new InvalidOperationException("second copy");byte[] bytes=new byte[size];if(name!="clear_bytes")for(int i=0;i<size;i++)bytes[i]=Read(args[1].Bits+(ulong)i);for(int i=0;i<size;i++){Write(args[0].Bits+(ulong)i,bytes[i]);if(Mode==17&&i==7)throw new InvalidOperationException("partial copy");}if(Mode==18)foreach(var pair in ids)if(pair.Key.Length==32)pair.Key[10]=0xBEEFUL;return default;}
public static void store_i32(VmValue address,ulong offset,VmValue value){Trace.Add($"i32:{address.Bits}:{offset}:{value.Bits}");Fail(19);for(int i=0;i<4;i++){Write(address.Bits+offset+(ulong)i,(byte)(value.Bits>>(8*i)));if(Mode==20&&i==0)throw new InvalidOperationException("partial tag");}if(Mode==21)Write(address.Bits+40,0xFE);Fail(22);}
public static VmValue Effect(int n,int at){Trace.Add($"effect:{n}:{at}");if(Mode==23&&at==2)throw new InvalidOperationException("input");if(Mode==24)foreach(var p in ids)if(p.Key.Length==32)p.Key[0]=0xCAFE;return unchecked((ulong)(long)n)^((ulong)(at+1)*0x1122334455667788UL);}
public static VmValues ReadPair(int n){Trace.Add("read-pair");Fail(25);return new VmValues(Effect(n,2),Effect(n,3));}
public static VmValue NativeOutputs(VmValue first,VmValue second){natives++;Trace.Add($"native:{first.Bits}:{second.Bits}");if(Mode%4==0||(Mode==29&&natives>1))return 1;for(int i=0;i<(Mode%4==1?4:16);i++)Write(first.Bits+(ulong)i,(byte)(i+Mode));if(Mode%4==3)for(int i=0;i<16;i++)Write(second.Bits+(ulong)i,(byte)(i+47));Fail(26);return Mode==27?0:1;}
public static VmValue Mysterious(VmValue first,VmValue second)=>NativeOutputs(first,second);
public static void NativeNeighbor(VmValue pointer){Trace.Add("native-neighbor");Write(pointer.Bits+40,0x88);}
}
"#;
}
