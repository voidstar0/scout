//! Recover bounded array traversal and exact, named adapters for VM array operations.
//!
//! Adapters retain the original intrinsic, return count, access kind and argument order. No host
//! arrays or element-type assumptions are introduced. Loop length remains an effectful per-test
//! operation; its evaluation precedes the counter read just as in the original flat prefix.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Operation {
    Length,
    GetI32,
    GetU64,
    GetU8,
    SetRef,
    SetU32,
    SetU16,
    SetU8,
}
impl Operation {
    fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "array_length" => Self::Length,
            "array_get_i32" => Self::GetI32,
            "array_get_u64" => Self::GetU64,
            "array_get_u8" => Self::GetU8,
            "array_set_ref" => Self::SetRef,
            "array_set_u32" => Self::SetU32,
            "array_set_u16" => Self::SetU16,
            "array_set_u8" => Self::SetU8,
            _ => return None,
        })
    }
    fn intrinsic(self) -> &'static str {
        match self {
            Self::Length => "array_length",
            Self::GetI32 => "array_get_i32",
            Self::GetU64 => "array_get_u64",
            Self::GetU8 => "array_get_u8",
            Self::SetRef => "array_set_ref",
            Self::SetU32 => "array_set_u32",
            Self::SetU16 => "array_set_u16",
            Self::SetU8 => "array_set_u8",
        }
    }
    fn name(self) -> &'static str {
        match self {
            Self::Length => "Length",
            Self::GetI32 => "GetInt32",
            Self::GetU64 => "GetUInt64",
            Self::GetU8 => "GetByte",
            Self::SetRef => "SetReference",
            Self::SetU32 => "SetUInt32",
            Self::SetU16 => "SetUInt16",
            Self::SetU8 => "SetByte",
        }
    }
    fn store(self) -> bool {
        matches!(self, Self::SetRef | Self::SetU32 | Self::SetU16 | Self::SetU8)
    }
    fn arity(self) -> usize {
        if self == Self::Length {
            1
        } else if self.store() {
            3
        } else {
            2
        }
    }
}

#[derive(Default)]
pub(crate) struct Definitions {
    classes: BTreeMap<String, BTreeSet<Operation>>,
}
impl Definitions {
    fn name(&self, reserved: &HashSet<String>) -> String {
        if let Some(name) = self.classes.keys().find(|name| !reserved.contains(*name)) {
            return name.clone();
        }
        let mut name = "Arrays".to_owned();
        let mut suffix = 2;
        while reserved.contains(&name) || self.classes.contains_key(&name) {
            name = format!("Arrays{suffix}");
            suffix += 1;
        }
        name
    }
    /// Generated adapter classes; every parameter of their methods is a `VmValue`.
    pub(crate) fn class_names(&self) -> impl Iterator<Item = &str> {
        self.classes.keys().map(String::as_str)
    }
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        for (name, operations) in &self.classes {
            writeln!(out, "    // Array access adapters preserve each VM intrinsic and its access width.")?;
            writeln!(out, "    private static class {name}\n    {{")?;
            for &op in operations {
                let args = match op.arity() {
                    1 => "VmValue array",
                    2 => "VmValue array, VmValue index",
                    _ => "VmValue array, VmValue index, VmValue value",
                };
                let passed = match op.arity() {
                    1 => "array",
                    2 => "array, index",
                    _ => "array, index, value",
                };
                let (kind, count, tail) = if op.store() { ("void", 0, "") } else { ("VmValue", 1, "[0]") };
                writeln!(
                    out,
                    "        public static {kind} {}({args}) => Vm.Intrinsic(\"{}\", {count}, {passed}){tail};",
                    op.name(),
                    op.intrinsic()
                )?;
            }
            writeln!(out, "    }}\n")?;
        }
        Ok(())
    }
}

struct Access {
    span: Range<usize>,
    args: Vec<Range<usize>>,
    op: Operation,
}
fn accesses(line: &str) -> Vec<Access> {
    let spans = tokens(line);
    let mut found = Vec::new();
    for (index, token) in spans.iter().enumerate() {
        if &line[token.clone()] != "Vm" || (index > 0 && matches!(&line[spans[index - 1].clone()], "." | ":" | "new")) {
            continue;
        }
        if spans.get(index + 1).is_none_or(|r| &line[r.clone()] != ".")
            || spans.get(index + 2).is_none_or(|r| &line[r.clone()] != "Intrinsic")
        {
            continue;
        }
        let Some((mut end, args)) = call(line, &spans, index + 2) else { continue };
        let Some(name) =
            args.first().and_then(|r| line[r.clone()].trim().strip_prefix('"')).and_then(|s| s.strip_suffix('"'))
        else {
            continue;
        };
        let Some(op) = Operation::parse(name) else { continue };
        if args.len() != op.arity() + 2 || line[args[1].clone()].trim() != if op.store() { "0" } else { "1" } {
            continue;
        }
        if op.store() {
            if !line[..token.start].trim().is_empty()
                || tokens(&line[end..]).iter().map(|r| &line[end..][r.clone()]).collect::<Vec<_>>() != [";"]
            {
                continue;
            }
        } else {
            let following: Vec<_> = spans.iter().filter(|s| s.start >= end).take(3).collect();
            if following.len() != 3
                || following.iter().map(|r| &line[(*r).clone()]).collect::<Vec<_>>() != ["[", "0", "]"]
            {
                continue;
            }
            end = following[2].end;
        }
        found.push(Access { span: token.start..end, args: args[2..].to_vec(), op });
    }
    found
}
fn adapt(line: &str, range: Range<usize>, found: &[Access], name: &str, used: &mut BTreeSet<Operation>) -> String {
    let mut result = String::new();
    let mut copied = range.start;
    for access in found.iter().filter(|a| a.span.start >= range.start && a.span.end <= range.end) {
        if access.span.start < copied {
            continue;
        }
        result.push_str(&line[copied..access.span.start]);
        used.insert(access.op);
        let args: Vec<_> =
            access.args.iter().map(|arg| adapt(line, arg.clone(), found, name, used).trim().to_owned()).collect();
        result.push_str(&format!("{name}.{}({})", access.op.name(), args.join(", ")));
        copied = access.span.end;
    }
    result.push_str(&line[copied..range.end]);
    result
}
fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.starts_with('_') || text.as_bytes()[0].is_ascii_alphabetic())
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
fn generated(text: &str) -> bool {
    identifier(text) && (text.starts_with("v_") || text.starts_with("local_"))
}
fn declaration(line: &str) -> Option<(&str, &str, &str)> {
    let text = line.trim().strip_suffix(';')?;
    let (left, value) = text.split_once(" = ")?;
    let (kind, name) = left.split_once(' ')?;
    (matches!(kind, "VmValue" | "var" | "int" | "uint") && identifier(name)).then_some((kind, name, value))
}
fn variable_count(lines: &[String], name: &str) -> usize {
    lines
        .iter()
        .map(|line| {
            tokens(line)
                .iter()
                .filter(|r| &line[(*r).clone()] == name && !line[..r.start].trim_end().ends_with('.'))
                .count()
        })
        .sum()
}
fn length_source(expression: &str) -> Option<&str> {
    let found = accesses(expression);
    let access = found.first()?;
    (access.op == Operation::Length && access.span == (0..expression.len()))
        .then_some(expression[access.args[0].clone()].trim())
        .filter(|s| identifier(s))
}
fn loop_end(lines: &[String], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (index, line) in lines.iter().enumerate().skip(open) {
        for token in tokens(line) {
            match &line[token] {
                "{" => depth += 1,
                "}" => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(index);
                    }
                }
                _ => {}
            }
        }
        if depth < 0 {
            return None;
        }
    }
    None
}
fn break_guard(line: &str, length: &str) -> Option<String> {
    let text = line.trim().strip_prefix("if (as_i32(")?;
    let (index, rest) = text.split_once(") >= as_i32(")?;
    (identifier(index) && rest == format!("{length})) break;")).then(|| index.to_owned())
}
fn outside_label_entry(lines: &[String], start: usize, end: usize) -> bool {
    let labels: HashSet<_> = lines[start..=end]
        .iter()
        .filter_map(|line| {
            let spans = tokens(line);
            let first = spans.first()?;
            (line[first.clone()].starts_with("L_") && spans.get(1).is_some_and(|s| &line[s.clone()] == ":"))
                .then_some(&line[first.clone()])
        })
        .collect();
    lines.iter().enumerate().filter(|(i, _)| *i < start || *i > end).any(|(_, line)| {
        let spans = tokens(line);
        spans.windows(2).any(|pair| &line[pair[0].clone()] == "goto" && labels.contains(&line[pair[1].clone()]))
    })
}
fn rename(line: &str, names: &HashMap<String, String>) -> String {
    let mut out = line.to_owned();
    for span in tokens(line).into_iter().rev() {
        if line[..span.start].trim_end().ends_with('.') {
            continue;
        }
        if let Some(name) = names.get(&line[span.clone()]) {
            out.replace_range(span, name)
        }
    }
    out
}
fn role(
    names: &mut HashMap<String, String>,
    reserved: &mut HashSet<String>,
    declarations: &HashMap<String, usize>,
    old: &str,
    base: &str,
) {
    if !generated(old) || declarations.get(old) != Some(&1) || names.contains_key(old) {
        return;
    }
    let mut name = base.to_owned();
    let mut suffix = 2;
    while !reserved.insert(name.clone()) {
        name = format!("{base}{suffix}");
        suffix += 1;
    }
    names.insert(old.to_owned(), name);
}

/// Apply once to an already structured, per-function listing, after expr_simplify::simplify.
pub(crate) fn recover(mut lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    if !lines.iter().any(|line| line.contains("\"array_")) {
        return lines;
    }
    let mut reserved: HashSet<String> = lines
        .iter()
        .flat_map(|line| {
            tokens(line).into_iter().filter_map(|r| {
                let token = line[r].trim_start_matches('@');
                identifier(token).then(|| token.to_owned())
            })
        })
        .collect();
    let class_name = definitions.name(&reserved);
    reserved.insert(class_name.clone());
    let mut declarations = HashMap::<String, usize>::new();
    let mut values = HashMap::<String, String>::new();
    for line in &lines {
        if let Some((_, name, value)) = declaration(line) {
            *declarations.entry(name.to_owned()).or_default() += 1;
            values.insert(name.to_owned(), value.to_owned());
        }
    }
    let mut names = HashMap::new();
    let mut remove = HashSet::new();
    let mut replace = HashMap::new();
    for index in 0..lines.len().saturating_sub(4) {
        if lines[index].trim() != "while (true)" || lines[index + 1].trim() != "{" {
            continue;
        }
        let Some(("VmValue", length, expression)) = declaration(&lines[index + 2]) else { continue };
        let Some(source) = length_source(expression) else { continue };
        let Some(counter) = break_guard(&lines[index + 3], length) else { continue };
        if variable_count(&lines, length) != 2 {
            continue;
        }
        let Some(end) = loop_end(&lines, index + 1) else { continue };
        if outside_label_entry(&lines, index + 1, end) {
            continue;
        }
        let indent = &lines[index][..lines[index].len() - lines[index].trim_start().len()];
        replace.insert(index, format!("{indent}while (as_i32({expression}) > as_i32({counter}))"));
        remove.extend([index + 2, index + 3]);
        role(&mut names, &mut reserved, &declarations, &counter, "index");
        // Move a never-read default declaration to the explicit zero initialization only through
        // a straight-line region. Any goto in the function conservatively defeats this scope proof.
        if declarations.get(&counter) == Some(&1)
            && !lines.iter().any(|line| tokens(line).iter().any(|r| &line[r.clone()] == "goto"))
        {
            let initial = lines[..index].iter().rposition(|line| line.trim() == format!("{counter} = 0;"));
            let declared = lines[..index]
                .iter()
                .position(|line| declaration(line) == Some(("VmValue", counter.as_str(), "default")));
            if let (Some(initial), Some(declared)) = (initial, declared) {
                if declared < initial
                    && variable_count(&lines[declared..initial], &counter) == 1
                    && !lines[declared..initial].iter().any(|line| {
                        tokens(line).iter().any(|r| {
                            matches!(&line[r.clone()], "{" | "}" | ":" | "if" | "while" | "for" | "return" | "throw")
                        })
                    })
                {
                    remove.insert(declared);
                    let indent = &lines[initial][..lines[initial].len() - lines[initial].trim_start().len()];
                    replace.insert(initial, format!("{indent}VmValue {counter} = 0;"));
                }
            }
        }
        let indexed: Vec<_> = lines[index + 4..end]
            .iter()
            .flat_map(|line| {
                accesses(line).into_iter().filter_map(|a| {
                    if a.op == Operation::Length || line[a.args[1].clone()].trim() != counter {
                        return None;
                    }
                    Some((
                        a.op,
                        line[a.args[0].clone()].trim().to_owned(),
                        a.op.store().then(|| line[a.args[2].clone()].trim().to_owned()),
                    ))
                })
            })
            .collect();
        if indexed.iter().any(|(op, array, _)| !op.store() && array == source) {
            role(&mut names, &mut reserved, &declarations, source, "source");
        }
        for (op, array, value) in indexed {
            if !op.store() {
                role(&mut names, &mut reserved, &declarations, &array, "source");
            } else if values.get(&array).is_some_and(|s| s.starts_with("Vm.NewArray(")) {
                let returned = lines.iter().any(|line| line.trim() == format!("return {array};"));
                if returned {
                    role(&mut names, &mut reserved, &declarations, &array, "result");
                    if let Some(value) = values.get(&array) {
                        let spans = tokens(value);
                        if let Some((end, arguments)) = call(value, &spans, 2) {
                            if end == value.len() && arguments.len() == 2 {
                                let count = value[arguments[1].clone()].trim();
                                if values.get(count).and_then(|expression| length_source(expression)) == Some(source) {
                                    role(&mut names, &mut reserved, &declarations, count, "sourceCount");
                                }
                            }
                        }
                    }
                    if let Some(item) =
                        value.as_deref().and_then(|s| s.strip_prefix("((VmValue)")).and_then(|s| s.strip_suffix(')'))
                    {
                        if values.get(item).is_some_and(|s| s.ends_with(".Create()")) {
                            role(&mut names, &mut reserved, &declarations, item, "item");
                        }
                    }
                }
            }
        }
    }
    // Generated code currently has no nameof, but do not change a name observable as a string
    // if this pass is reused on a listing that does contain one.
    names.retain(|old, _| {
        !lines.iter().any(|line| {
            let spans = tokens(line);
            spans.iter().any(|r| &line[r.clone()] == "nameof") && spans.iter().any(|r| &line[r.clone()] == old)
        })
    });
    for (index, text) in replace {
        lines[index] = text;
    }
    let mut operations = BTreeSet::new();
    let result = lines
        .into_iter()
        .enumerate()
        .filter(|(i, _)| !remove.contains(i))
        .map(|(_, line)| {
            let line = rename(&line, &names);
            let found = accesses(&line);
            adapt(&line, 0..line.len(), &found, &class_name, &mut operations)
        })
        .collect();
    if !operations.is_empty() {
        definitions.classes.entry(class_name).or_default().extend(operations);
    }
    result
}

/// Token spans include punctuation but exclude comments; quoted literals remain opaque.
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
            // Advance a full UTF-8 character so slices always remain valid even in unknown text.
            i += text[i..].chars().next().unwrap().len_utf8();
        }
        result.push(start..i);
    }
    result
}

fn call(text: &str, spans: &[Range<usize>], name: usize) -> Option<(usize, Vec<Range<usize>>)> {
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
        let result = recover(code.lines().map(str::to_owned).collect(), &mut definitions).join("\n");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        (result, String::from_utf8(helpers).unwrap())
    }
    const MAPPING: &str = r#"VmValue local_2 = default;
VmValue v_source = Input(size);
VmValue v_size = Vm.Intrinsic("array_length", 1, v_source)[0];
VmValue v_result = Vm.NewArray(new VmType("Item", 8, 1U, 2U), v_size);
local_2 = 0;
while (true)
{
    VmValue v_length = Vm.Intrinsic("array_length", 1, v_source)[0];
    if (as_i32(local_2) >= as_i32(v_length)) break;
    var v_item = Object_Item.Create();
    v_item.Value = Vm.Intrinsic("array_get_i32", 1, v_source, local_2)[0];
    Vm.Intrinsic("array_set_ref", 0, v_result, local_2, ((VmValue)v_item));
    local_2 = unchecked(as_u32(local_2) + 1U);
}
return v_result;"#;
    #[test]
    fn mapping_loop_exposes_dataflow_roles_and_dynamic_bound() {
        let (body, helpers) = run(MAPPING);
        assert!(body.contains("VmValue source = Input(size);"), "{body}");
        assert!(body.contains("VmValue result = Vm.NewArray("));
        assert!(body.contains("VmValue sourceCount = Arrays.Length(source);"));
        assert!(body.contains("VmValue index = 0;"));
        assert!(!body.contains("VmValue index = default;"));
        assert!(body.contains("while (as_i32(Arrays.Length(source)) > as_i32(index))"));
        assert!(body.contains("var item = Object_Item.Create();"));
        assert!(body.contains("item.Value = Arrays.GetInt32(source, index);"));
        assert!(body.contains("Arrays.SetReference(result, index, ((VmValue)item));"));
        assert!(!body.contains("v_length"));
        assert!(helpers.contains("Vm.Intrinsic(\"array_set_ref\", 0, array, index, value);"));
        assert!(!helpers.contains("NewArray"));
    }
    #[test]
    fn other_uses_cross_entries_and_noncanonical_guards_refuse_loop_folding() {
        for code in [
            MAPPING.replace("var v_item", "Observe(v_length);\n    var v_item"),
            MAPPING
                .replace("var v_item", "L_inside: ;\n    var v_item")
                .replace("local_2 = 0;", "goto L_inside;\nlocal_2 = 0;"),
            MAPPING.replace("if (as_i32(local_2) >=", "if (as_u32(local_2) >="),
            MAPPING.replace("1, v_source)[0];\n    if", "1, NextArray())[0];\n    if"),
        ] {
            let (body, _) = run(&code);
            assert!(body.contains("while (true)"), "{body}");
        }
    }
    #[test]
    fn default_counter_declarations_move_only_without_prior_uses_or_gotos() {
        let used = MAPPING.replace("VmValue v_source", "Observe(local_2);\nVmValue v_source");
        let body = run(&used).0;
        assert!(body.contains("VmValue index = default;"));
        assert!(body.contains("Observe(index);"));
        let jumped = MAPPING.replace("return v_result;", "goto L_done;\nL_done: ;\nreturn v_result;");
        assert!(run(&jumped).0.contains("VmValue index = default;"));
        let referenced = MAPPING.replace("VmValue local_2 = default;", "ref VmValue local_2 = ref counter;");
        assert!(run(&referenced).0.contains("ref VmValue local_2 = ref counter;"));
    }

    #[test]
    fn adapters_preserve_access_kinds_nested_order_and_opaque_text() {
        let code = r#"Say("Vm.Intrinsic(\"array_length\", 1, array)[0]");
// Vm.Intrinsic("array_get_i32", 1, a, i)[0]
Vm.Intrinsic("array_set_u16", 0, First(), Second(), Vm.Intrinsic("array_get_u64", 1, Third(), Fourth())[0]);
return Vm.Intrinsic("array_get_u8", 1, a, i)[0];"#;
        let (body, helpers) = run(code);
        assert!(body.contains("Arrays.SetUInt16(First(), Second(), Arrays.GetUInt64(Third(), Fourth()));"));
        assert!(body.contains("return Arrays.GetByte(a, i);"));
        assert!(body.contains("// Vm.Intrinsic(\"array_get_i32\""));
        assert!(body.contains("Say(\"Vm.Intrinsic"));
        assert!(helpers.contains("\"array_set_u16\", 0, array, index, value"));
        for code in [
            "Other.Vm.Intrinsic(\"array_length\", 1, a)[0];",
            "global::Vm.Intrinsic(\"array_length\", 1, a)[0];",
            "Vm.Intrinsic(\"array_length\", 2, a)[0];",
            "Vm.Intrinsic(\"array_length\", 1, a)[1];",
            "F(Vm.Intrinsic(\"array_set_ref\", 0, a, i, x));",
        ] {
            assert_eq!(run(code).0, code);
        }
    }
    #[test]
    fn role_names_do_not_capture_members_strings_or_existing_names() {
        let code=format!("VmValue source = 9;\nVmValue @result = 7;\nVmValue index = 6;\nVmValue item = 5;\nVmValue Arrays = 4;\n{MAPPING}");
        let (body, _) = run(&code);
        assert!(body.contains("VmValue source2 = Input(size);"), "{body}");
        assert!(body.contains("VmValue result2 = Vm.NewArray("));
        assert!(body.contains("var item2 = Object_Item.Create();"));
        assert!(body.contains("Arrays2.GetInt32(source2, index2)"));
        let code = MAPPING.replace("v_item.Value =", "Observe(Other.v_source, \"v_source\");\n    v_item.Value =");
        let body = run(&code).0;
        assert!(body.contains("Observe(Other.v_source, \"v_source\")"));
    }
    #[test]
    fn observable_identifier_strings_are_not_renamed() {
        let code = MAPPING.replace("return v_result;", "ObserveName(nameof(v_source));\nreturn v_result;");
        let body = run(&code).0;
        assert!(body.contains("VmValue v_source = Input(size);"));
        assert!(body.contains("nameof(v_source)"));
        assert!(body.contains("Arrays.GetInt32(v_source, index)"));
    }

    #[test]
    fn aliases_keep_their_vmvalue_type_and_secondary_inputs_get_distinct_roles() {
        let code=MAPPING.replace("VmValue v_size", "VmValue v_other = Input(size);\nvar alias = v_source;\nobject boxed = v_source;\nGeneric(v_source);\nVmValue v_size")
            .replace("v_item.Value =", "Observe(Vm.Intrinsic(\"array_get_i32\", 1, v_other, local_2)[0]);\n    v_item.Value =");
        let (body, _) = run(&code);
        assert!(body.contains("VmValue source2 = Input(size);"), "{body}");
        assert!(body.contains("var alias = source;"));
        assert!(body.contains("object boxed = source;"));
        assert!(body.contains("Generic(source);"));
        assert!(body.contains("Arrays.GetInt32(source2, index)"));
    }

    #[test]
    fn export_compiled_differential_cases() {
        let Ok(directory) = std::env::var("SC_COLLECTIONS_TEST_DIR") else { return };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut code=r#"using System;
using System.Collections.Generic;
using VmValue = System.Int64;
record VmType(string Name, ulong Size, uint Index, uint Flags);
class Check {
static List<string> trace = new();
static Dictionary<long,List<long>> arrays = new();
static Dictionary<long,long> values = new();
static long next, counter;
static int mode, lengths;
static int as_i32(long value)=>unchecked((int)value);
static uint as_u32(long value)=>unchecked((uint)value);
static void Observe(long value)=>trace.Add("observe:"+value);
static void Generic<T>(T value)=>trace.Add("generic:"+typeof(T).FullName);
static long Input(int size) {
 long id=++next; var list=new List<long>(); for(int i=0;i<size;i++)list.Add(i*31+100); arrays.Add(id,list);trace.Add($"input:{id}:{size}");return id;
}
static class Vm {
 public static long NewArray(VmType type,long length) {long id=++next;arrays.Add(id,new List<long>(new long[(int)length]));trace.Add($"alloc:{id}:{length}:{type}");return id;}
 public static long[] Intrinsic(string name,int returns,params long[] args) {
  trace.Add(name+":"+returns+":"+string.Join(",",args));
  var array=arrays[args[0]];
  if(name=="array_length") {lengths++; if(mode==2&&lengths==3)counter++; return new[]{(long)array.Count};}
  int index=unchecked((int)args[1]);
  if(name.StartsWith("array_get_"))return new[]{array[index]};
  if(name=="array_set_ref")trace.Add("barrier:"+args[2]);
  array[index]=args[2];return Array.Empty<long>();
 }
}
sealed class Object_Item {
 long handle;
 Object_Item(long value){handle=value;}
 public static Object_Item Create(){long id=++next;values[id]=0;trace.Add("item:"+id);return new Object_Item(id);}
 public long Value {set{trace.Add($"field:{handle}:{value}");values[handle]=value;}}
 public static implicit operator long(Object_Item item)=>item.handle;
}
static void Mutate(long array,long index) {
 trace.Add($"mutate:{array}:{index}");if(mode==1&&index==0&&arrays[array].Count>1) arrays[array].RemoveAt(arrays[array].Count-1);
}
static long Arg(long value){trace.Add("arg:"+value);return value;}
static void Reset(int selected){trace.Clear();arrays.Clear();values.Clear();next=counter=0;mode=selected;lengths=0;}
static string Run(Func<long> body){try{return "value:"+body();}catch(Exception error){return "error:"+error.GetType().FullName;}}
"#.to_owned();
        let mut cases=vec![MAPPING.to_owned(),
            MAPPING.replace("local_2 = unchecked", "Mutate(v_source, local_2);\n    local_2 = unchecked"),
            MAPPING.replace("VmValue local_2 = default;", "ref VmValue local_2 = ref counter;"),
            MAPPING.replace("VmValue v_size", "var alias = v_source;\nobject boxed = v_source;\nGeneric(v_source);\nVmValue v_size").replace("local_2 = unchecked", "Mutate(alias, local_2);\n    local_2 = unchecked"),
            MAPPING.replace("var v_item", "Observe(v_length);\n    var v_item"),
            MAPPING.replace("VmValue v_size", "VmValue v_other = Input(size);\nVmValue v_size").replace("v_item.Value =", "Observe(Vm.Intrinsic(\"array_get_i32\", 1, v_other, local_2)[0]);\n    v_item.Value ="),
            format!("VmValue source = 1;\nVmValue @result = 2;\nVmValue index = 3;\nVmValue item = 4;\nVmValue Arrays = 5;\n{MAPPING}"),
        ];
        cases.push(
            r#"VmValue v_source = Input(size);
VmValue v_result = Input(size);
Vm.Intrinsic("array_set_u16", 0, Arg(v_result), Arg(0), Vm.Intrinsic("array_get_u64", 1, Arg(v_source), Arg(0))[0]);
return Vm.Intrinsic("array_get_u8", 1, v_result, 0)[0];"#
                .to_owned(),
        );
        let mut definitions = Definitions::default();
        for (index, body) in cases.iter().enumerate() {
            let raw = format!("static long Raw{index}(int size) {{\n{body}\n}}\n");
            let clean = recover(raw.lines().map(str::to_owned).collect(), &mut definitions)
                .join("\n")
                .replace(&format!("Raw{index}("), &format!("Clean{index}("));
            code.push_str(&raw);
            code.push_str(&clean);
            code.push('\n');
        }
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static void Main() {\n");
        for index in 0..cases.len() {
            code.push_str(&format!("for(int size=0;size<7;size++) for(int mode=0;mode<3;mode++) {{ Reset(mode);var a=Run(()=>Raw{index}(size));var t=string.Join(\"|\",trace);Reset(mode);var b=Run(()=>Clean{index}(size));if(a!=b||t!=string.Join(\"|\",trace))throw new Exception($\"Case{index} size{{size}} mode{{mode}} mismatch: {{a}} vs {{b}}; {{t}} vs {{string.Join(\"|\",trace)}}\"); }}\n"));
        }
        code.push_str(&format!("Console.WriteLine(\"{} raw/array-recovered executions matched including effect traces and exceptions.\");\n}}\n}}",cases.len()*7*3));
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
}
