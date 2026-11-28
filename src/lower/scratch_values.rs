//! Exact scalar INSERT transactions represented as values over the original private workspace.
//! No byte operation, address creation, reference barrier, or backing allocation is discarded.
use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Method {
    kind: String,
    offset: usize,
}
impl Method {
    fn name(&self) -> String {
        let kind = match self.kind.as_str() {
            "i8" => "Int8",
            "u8" => "UInt8",
            "i16" => "Int16",
            "u16" => "UInt16",
            "i32" => "Int32",
            "u32" => "UInt32",
            "f32" => "Float32",
            "i64" => "Int64",
            "u64" => "UInt64",
            "f64" => "Float64",
            "ref" => "Reference",
            _ => unreachable!(),
        };
        if self.offset == 0 {
            format!("{kind}At")
        } else {
            format!("{kind}AtByte{}", self.offset)
        }
    }
}

#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    methods: BTreeSet<Method>,
}
impl Definitions {
    /// Write the value-type adapter inside the generated program class.
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else {
            return Ok(());
        };
        writeln!(
            out,
            "    // Scalar construction over the original workspace; copy, clear, address and store order is retained."
        )?;
        writeln!(out, "    private readonly struct {name}\n    {{")?;
        writeln!(out, "        private readonly VmValue[] storage;")?;
        writeln!(out, "        public {name}(VmValue[] storage) {{ this.storage = storage; }}")?;
        for method in &self.methods {
            writeln!(out, "        public VmValue {}(int cell, VmValue value)\n        {{", method.name())?;
            writeln!(out, "            storage[cell] = value;")?;
            writeln!(out, "            Array.Copy(storage, cell, storage, cell + 2, 1);")?;
            writeln!(out, "            Array.Clear(storage, cell, 1);")?;
            writeln!(out, "            VmValue address = Vm.Address(storage, cell);")?;
            writeln!(out, "            store_{}(address, 0x{:X}UL, storage[cell + 2]);", method.kind, method.offset)?;
            writeln!(out, "            return storage[cell];\n        }}")?;
        }
        writeln!(out, "    }}\n")
    }
}

struct Fold {
    begin: usize,
    cell: usize,
    pointer: String,
    value: String,
    method: Method,
    consumer: Range<usize>,
}

/// Run after expression, object-view and record cleanup. A function is transformed only if
/// every use of its physical stack and its aliases belongs to complete scalar transactions.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    let Some(output) = recover_inner(&lines, definitions) else {
        return lines;
    };
    output
}

fn recover_inner(lines: &[String], definitions: &mut Definitions) -> Option<Vec<String>> {
    if !lines.iter().any(|line| line.contains("Array.Copy(")) {
        return None;
    }
    let frames: Vec<_> = lines.iter().enumerate().filter_map(|(i, line)| frame(line).map(|size| (i, size))).collect();
    let &(frame_line, length) = frames.first()?;
    if frames.len() != 1 || length > 1_048_576 {
        return None;
    }
    let identifiers: HashSet<_> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|r| line[r].trim_start_matches('@').to_owned()))
        .collect();
    if definitions.name.as_ref().is_some_and(|name| identifiers.contains(name)) {
        return None;
    }
    let mut aliases = HashMap::new();
    let mut alias_lines = HashSet::new();
    let mut cells = HashSet::new();
    for (i, line) in lines.iter().enumerate() {
        if let Some(text) = line.trim().strip_prefix("ref VmValue ") {
            if let Some((name, value)) = text.strip_suffix(';').and_then(|s| s.split_once(" = ref ")) {
                if let Some(index) = indexed(value) {
                    if !identifier(name)
                        || index >= length
                        || i <= frame_line
                        || !cells.insert(index)
                        || aliases.insert(name.to_string(), index).is_some()
                    {
                        return None;
                    }
                    alias_lines.insert(i);
                }
            }
        }
    }
    let folds: Vec<_> = (frame_line + 1..lines.len()).filter_map(|i| match_fold(lines, i, length, &aliases)).collect();
    if folds.is_empty() || folds.windows(2).any(|pair| pair[0].begin + 6 > pair[1].begin) {
        return None;
    }
    if alias_lines.iter().any(|&i| i >= folds[0].begin) {
        return None;
    }
    let mut pointer_lines = HashSet::new();
    let pointers: HashSet<_> = folds.iter().map(|f| f.pointer.clone()).collect();
    for pointer in &pointers {
        if aliases.contains_key(pointer) {
            return None;
        }
        let declarations: Vec<_> = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| line.trim() == format!("VmValue {pointer} = default;"))
            .map(|(i, _)| i)
            .collect();
        if declarations.len() != 1 || declarations[0] >= folds[0].begin || declarations[0] <= frame_line {
            return None;
        }
        pointer_lines.insert(declarations[0]);
    }
    let mut controlled: HashSet<_> = aliases.keys().cloned().collect();
    controlled.extend(pointers);
    controlled.insert("stack".to_string());
    // Reject hidden or alternate names, interior side entries, and every unaccounted use.
    for (i, line) in lines.iter().enumerate() {
        // This lexer handles ordinary quoted strings only. Other string syntaxes must
        // not hide a workspace use behind different quote/escape rules.
        if line.contains("\"\"\"") {
            return None;
        }
        let spans = tokens(line);
        if spans.iter().any(|r| {
            let text = &line[r.clone()];
            matches!(text, "$" | "@" | "\\")
                || (text.starts_with('@') && controlled.contains(text.trim_start_matches('@')))
        }) {
            return None;
        }
        if i == frame_line || alias_lines.contains(&i) || pointer_lines.contains(&i) {
            continue;
        }
        if let Some(fold) = folds.iter().find(|f| (f.begin..f.begin + 6).contains(&i)) {
            // Inputs and result consumers cannot smuggle a second workspace reference.
            if i == fold.begin && uses(&fold.value, &controlled) {
                return None;
            }
            if i == fold.begin + 5 {
                let rest = format!("{}{}", &line[..fold.consumer.start], &line[fold.consumer.end..]);
                if uses(&rest, &controlled) {
                    return None;
                }
            }
        } else if uses(line, &controlled) {
            return None;
        }
    }
    let helper = definitions.name.get_or_insert_with(|| available("ScalarValueWorkspace", &identifiers)).clone();
    let mut reserved = identifiers;
    reserved.insert(helper.clone());
    let workspace = available("scalarValues", &reserved);
    reserved.insert(workspace.clone());
    let mut names = HashMap::new();
    for fold in &folds {
        let value = available("scalarValue", &reserved);
        reserved.insert(value.clone());
        names.insert(fold.begin, value);
    }
    let mut output = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        if index == frame_line {
            output.push(format!("{indent}var {workspace} = new {helper}(new VmValue[{length}]);"));
        } else if alias_lines.contains(&index) || pointer_lines.contains(&index) {
            continue;
        } else if let Some(fold) = folds.iter().find(|f| f.begin == index) {
            let name = &names[&index];
            output.push(format!(
                "{indent}VmValue {name} = {workspace}.{}({}, {});",
                fold.method.name(),
                fold.cell,
                fold.value
            ));
            let mut consumer = lines[index + 5].clone();
            consumer.replace_range(fold.consumer.clone(), name);
            output.push(consumer);
            definitions.methods.insert(fold.method.clone());
        } else if !folds.iter().any(|f| (f.begin..f.begin + 6).contains(&index)) {
            output.push(line.clone());
        }
    }
    Some(output)
}

fn match_fold(lines: &[String], begin: usize, length: usize, aliases: &HashMap<String, usize>) -> Option<Fold> {
    let cell = |text: &str| aliases.get(text.trim()).copied().or_else(|| indexed(text));
    let (destination, value) = assignment(lines.get(begin)?)?;
    if tokens(value).first().is_some_and(|r| &value[r.clone()] == "ref") {
        return None;
    }
    let start = cell(destination)?;
    if start.checked_add(2)? >= length {
        return None;
    }
    let copy = call(lines.get(begin + 1)?, "Array.Copy", true)?;
    if copy.len() != 5
        || copy[0] != "stack"
        || integer(copy[1])? != start
        || copy[2] != "stack"
        || integer(copy[3])? != start + 2
        || integer(copy[4])? != 1
    {
        return None;
    }
    let clear = call(lines.get(begin + 2)?, "Array.Clear", true)?;
    if clear.len() != 3 || clear[0] != "stack" || integer(clear[1])? != start || integer(clear[2])? != 1 {
        return None;
    }
    let (pointer, address) = assignment(lines.get(begin + 3)?)?;
    if !identifier(pointer) {
        return None;
    }
    let address = call(address, "Vm.Address", false)?;
    if address.len() != 2 || address[0] != "stack" || integer(address[1])? != start {
        return None;
    }
    let store = lines.get(begin + 4)?.trim();
    let spans = tokens(store);
    let kind = store[spans.first()?.clone()].strip_prefix("store_")?;
    let width = match kind {
        "i8" | "u8" => 1,
        "i16" | "u16" => 2,
        "i32" | "u32" | "f32" => 4,
        "i64" | "u64" | "f64" | "ref" => 8,
        _ => return None,
    };
    let args = call(store, &format!("store_{kind}"), true)?;
    if args.len() != 3 || args[0] != pointer || cell(args[2])? != start + 2 {
        return None;
    }
    let offset = literal(args[1])?;
    if offset.checked_add(width)? > 8 {
        return None;
    }
    let consumer_line = lines.get(begin + 5)?;
    let result = if let Some((lhs, rhs)) = assignment(consumer_line) {
        let lhs = lhs.strip_prefix("VmValue ").unwrap_or(lhs);
        if !identifier(lhs) && !plain_member(lhs) {
            return None;
        }
        rhs
    } else if let Some(rhs) = consumer_line.trim().strip_prefix("return ").and_then(|s| s.strip_suffix(';')) {
        rhs
    } else {
        let text = consumer_line.trim();
        let name = &text[tokens(text).first()?.clone()];
        if !name.starts_with("store_") {
            return None;
        }
        let args = call(text, name, true)?;
        if args.len() != 3 || !identifier(args[0]) || literal(args[1]).is_none() {
            return None;
        }
        args[2]
    };
    if cell(result)? != start {
        return None;
    }
    let result_start = result.as_ptr() as usize - consumer_line.as_ptr() as usize;
    Some(Fold {
        begin,
        cell: start,
        pointer: pointer.to_string(),
        value: value.to_string(),
        method: Method { kind: kind.to_string(), offset },
        consumer: result_start..result_start + result.len(),
    })
}

fn assignment(text: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = text.trim().strip_suffix(';')?.split_once(" = ")?;
    Some((lhs.trim(), rhs.trim()))
}
fn frame(line: &str) -> Option<usize> {
    literal(line.trim().strip_prefix("VmValue[] stack = new VmValue[")?.strip_suffix("];")?)
}
fn indexed(text: &str) -> Option<usize> {
    integer(text.trim().strip_prefix("stack[")?.strip_suffix(']')?)
}
fn identifier(text: &str) -> bool {
    text.as_bytes().first().is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn plain_member(text: &str) -> bool {
    let Some((left, right)) = text.split_once('.') else {
        return false;
    };
    identifier(left) && identifier(right)
}
fn uses(text: &str, names: &HashSet<String>) -> bool {
    tokens(text).iter().any(|r| names.contains(text[r.clone()].trim_start_matches('@')))
}
fn available(base: &str, names: &HashSet<String>) -> String {
    let mut value = base.to_string();
    let mut n = 2;
    while names.contains(&value) {
        value = format!("{base}{n}");
        n += 1;
    }
    value
}
fn literal(text: &str) -> Option<usize> {
    if let Some(hex) = text.trim().strip_prefix("0x") {
        usize::from_str_radix(hex, 16).ok()
    } else {
        text.trim().parse().ok()
    }
}
fn integer(text: &str) -> Option<usize> {
    let spans = tokens(text);
    let mut value = 0i128;
    let mut sign = 1i128;
    let mut want_value = true;
    for span in spans {
        match &text[span] {
            "+" if !want_value => {
                want_value = true;
                sign = 1;
            }
            "-" if !want_value => {
                want_value = true;
                sign = -1;
            }
            token if want_value => {
                let literal = literal(token)?;
                if literal > i32::MAX as usize {
                    return None;
                }
                value = value.checked_add(sign.checked_mul(literal as i128)?)?;
                want_value = false;
            }
            _ => return None,
        }
    }
    if want_value {
        None
    } else {
        usize::try_from(value).ok()
    }
}
fn call<'a>(text: &'a str, name: &str, statement: bool) -> Option<Vec<&'a str>> {
    let text = if statement { text.trim().strip_suffix(';')?.trim() } else { text.trim() };
    let body = text.strip_prefix(name)?.trim_start().strip_prefix('(')?;
    let begin = text.len() - body.len();
    let mut closing = vec![")"];
    let mut start = begin;
    let mut args = Vec::new();
    for span in tokens(text).into_iter().filter(|r| r.start >= begin) {
        match &text[span.clone()] {
            "(" => closing.push(")"),
            "[" => closing.push("]"),
            "{" => closing.push("}"),
            token @ (")" | "]" | "}") => {
                if closing.pop()? != token {
                    return None;
                }
                if closing.is_empty() {
                    if span.end != text.len() {
                        return None;
                    }
                    if !text[start..span.start].trim().is_empty() {
                        args.push(text[start..span.start].trim());
                    }
                    return Some(args);
                }
            }
            "," if closing.len() == 1 => {
                args.push(text[start..span.start].trim());
                start = span.end;
            }
            _ => {}
        }
    }
    None
}
fn tokens(text: &str) -> Vec<Range<usize>> {
    let bytes = text.as_bytes();
    let mut result = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at].is_ascii_whitespace() {
            at += 1;
            continue;
        }
        if bytes[at..].starts_with(b"//") {
            break;
        }
        if bytes[at..].starts_with(b"/*") {
            at += 2;
            while at < bytes.len() && !bytes[at..].starts_with(b"*/") {
                at += 1;
            }
            at = (at + 2).min(bytes.len());
            continue;
        }
        let start = at;
        if matches!(bytes[at], b'"' | b'\'') {
            let quote = bytes[at];
            at += 1;
            while at < bytes.len() {
                if bytes[at] == b'\\' {
                    at = (at + 2).min(bytes.len());
                } else if bytes[at] == quote {
                    at += 1;
                    break;
                } else {
                    at += 1;
                }
            }
        } else if bytes[at].is_ascii_alphanumeric() || matches!(bytes[at], b'_' | b'@') {
            at += 1;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
        } else {
            at += 1;
        }
        result.push(start..at);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(body: &str) -> String {
        format!("VmValue[] stack = new VmValue[8];\nref VmValue slot_2 = ref stack[2];\nVmValue slot_3 = default;\nref VmValue slot_4 = ref stack[4];\n{body}")
    }
    fn transaction(kind: &str, offset: usize, input: &str, consumer: &str) -> String {
        format!("slot_2 = {input};\nArray.Copy(stack,3 - 1,stack,3 - 1 + 2,1);\nArray.Clear(stack,3 - 1,1);\nslot_3 = Vm.Address(stack,3 - 1);\nstore_{kind}(slot_3,0x{offset:X},slot_4);\n{consumer}")
    }
    fn run(source: &str) -> (String, String) {
        let mut definitions = Definitions::default();
        let output = recover(source.lines().map(str::to_owned).collect(), &mut definitions).join("\n");
        let mut helper = Vec::new();
        definitions.write(&mut helper).unwrap();
        (output, String::from_utf8(helper).unwrap())
    }
    #[test]
    fn represents_the_value_and_preserves_the_original_workspace_operations() {
        let original = source(&transaction("i32", 0, "Effect(n)", "return slot_2;"));
        let (body, helpers) = run(&original);
        assert!(body.contains("new ScalarValueWorkspace(new VmValue[8])"));
        assert!(body.contains("scalarValues.Int32At(2, Effect(n))"));
        assert!(body.contains("return scalarValue;"));
        assert!(!body.contains("slot_"));
        let order = [
            "storage[cell] = value;",
            "Array.Copy(storage, cell, storage, cell + 2, 1);",
            "Array.Clear(storage, cell, 1);",
            "Vm.Address(storage, cell)",
            "store_i32(address, 0x0UL, storage[cell + 2]);",
            "return storage[cell];",
        ];
        let indices: Vec<_> = order.iter().map(|text| helpers.find(text).unwrap()).collect();
        assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
    }
    #[test]
    fn private_workspace_and_pointer_uses_must_be_fully_accounted_for() {
        let base = source(&transaction("i32", 0, "Effect(n)", "VmValue result = slot_2;"));
        for extra in [
            "NativeValue(stack);",
            "NativeValue(slot_2);",
            "NativeValue(slot_3);",
            "ref VmValue alias = ref stack[2];",
            "VmValue alias = slot_3;",
            "VmValue result2 = @slot_2;",
            "NativeValue($\"{slot_2}\");",
            "NativeValue(st\\u0061ck);",
            "string text = @\"\\\"; NativeValue(slot_2);",
            "string text = \"\"\"raw\"\"\"; NativeValue(slot_2);",
            "L_extra:\nstore_i32(slot_3,0,5);",
            "stack[7] = 12;",
        ] {
            let code = format!("{base}\n{extra}\nreturn result;");
            assert_eq!(run(&code).0, code, "{extra}");
        }
        let alias_source = source(&transaction("i32", 0, "slot_2", "return slot_2;"));
        assert_eq!(run(&alias_source).0, alias_source);
        let rebound = source(&format!(
            "VmValue[] external = new VmValue[1];\nexternal[0] = n;\n{}",
            transaction("i32", 0, "ref external[0]", "return slot_2;")
        ));
        assert_eq!(run(&rebound).0, rebound);
        let entry =
            source(&transaction("i32", 0, "1", "return slot_2;")).replace("Array.Clear", "L_inside:\nArray.Clear");
        assert_eq!(run(&entry).0, entry);
    }
    #[test]
    fn preserves_reference_stores_and_only_accepts_bounded_scalar_widths() {
        for (kind, offset, method) in [
            ("i8", 7, "Int8AtByte7"),
            ("i16", 6, "Int16AtByte6"),
            ("i32", 4, "Int32AtByte4"),
            ("ref", 0, "ReferenceAt"),
        ] {
            let (body, helpers) = run(&source(&transaction(kind, offset, "n", "return slot_2;")));
            assert!(body.contains(&format!(".{method}(2, n)")));
            assert!(helpers.contains(&format!("store_{kind}(address, 0x{offset:X}UL, storage[cell + 2]);")));
        }
        for (kind, offset) in [("i8", 8), ("i16", 7), ("i32", 5), ("ref", 1), ("unknown", 0)] {
            let code = source(&transaction(kind, offset, "n", "return slot_2;"));
            assert_eq!(run(&code).0, code);
        }
    }
    #[test]
    fn reused_cells_backedges_and_names_keep_one_workspace() {
        let first = transaction("i8", 0, "Effect(n)", "VmValue first = slot_2;");
        let second = transaction("i32", 0, "first", "VmValue second = slot_2;");
        let code=source(&format!("VmValue scalarValues = 4;\nint count = 0;\nL_loop:\n{first}\n{second}\ncount++;\nif (count < 3) goto L_loop;\nreturn second;"));
        let (body, helpers) = run(&code);
        assert_eq!(body.matches("new VmValue[8]").count(), 1);
        assert!(body.contains("scalarValues2.Int8At"));
        assert!(body.contains("scalarValues2.Int32At"));
        assert!(helpers.contains("private readonly struct ScalarValueWorkspace"));
        let code = source(&format!(
            "VmValue @scalarValues = 4;\nVmValue @scalarValue = 5;\nVmValue @ScalarValueWorkspace = 6;\n{}",
            transaction("i32", 0, "n", "return slot_2;")
        ));
        let (body, helpers) = run(&code);
        assert!(body.contains("scalarValues2.Int32At"));
        assert!(body.contains("return scalarValue2;"));
        assert!(helpers.contains("private readonly struct ScalarValueWorkspace2"));
    }
    #[test]
    fn compiled_regression_export() {
        let Ok(dir) = std::env::var("SC_SCRATCH_VALUES_TEST_DIR") else {
            return;
        };
        let mut cases = Vec::new();
        for (kind, offset) in [
            ("i8", 0),
            ("i8", 7),
            ("u8", 3),
            ("i16", 0),
            ("i16", 6),
            ("u16", 2),
            ("i32", 0),
            ("i32", 4),
            ("u32", 2),
            ("f32", 4),
            ("u64", 0),
            ("i64", 0),
            ("f64", 0),
            ("ref", 0),
        ] {
            cases.push(source(&transaction(kind, offset, "Effect(n)", "return slot_2;")));
        }
        let first = transaction("i32", 0, "Effect(n)", "VmValue first = slot_2;");
        let second = transaction("ref", 0, "Effect(first)", "VmValue second = slot_2;");
        cases.push(source(&format!("{first}\n{second}\nreturn Consume(second);")));
        cases.push(source(&format!(
            "int count = 0;\nL_loop:\n{first}\n{second}\ncount++;\nif(count < 3) goto L_loop;\nreturn Consume(second);"
        )));
        cases.push(source(&format!(
            "if(n < 0) goto L_other;\n{}\nL_other:\n{}",
            transaction("i16", 6, "Effect(n)", "return slot_2;"),
            transaction("ref", 0, "Effect(n)", "return slot_2;")
        )));
        cases.push(source(&format!(
            "var sink = new Sink();\n{}\nreturn sink.Value;",
            transaction("i32", 0, "Effect(n)", "sink.Value = slot_2;")
        )));
        cases.push(source(&transaction("i16", 7, "Effect(n)", "return slot_2;")));
        cases.push(source(&format!(
            "{}\nNativeNeighbor(slot_3);\nreturn slot_2;",
            transaction("i32", 0, "Effect(n)", "VmValue snapshot = slot_2;")
        )));
        cases.push(source(&format!(
            "VmValue @scalarValues = 4;\nVmValue @scalarValue = 5;\n{}",
            transaction("i32", 0, "Effect(n)", "return slot_2;")
        )));
        cases.push(source(&format!(
            "VmValue @ScalarValueWorkspace = 6;\n{}",
            transaction("i32", 0, "Effect(n)", "return slot_2;")
        )));
        cases.push(source(&format!(
            "VmValue[] external = new VmValue[1];\nexternal[0] = n;\n{}",
            transaction("i32", 0, "ref external[0]", "return slot_2;")
        )));
        let mut definitions = Definitions::default();
        let mut methods = String::new();
        for (i, original) in cases.iter().enumerate() {
            let transformed = recover(original.lines().map(str::to_owned).collect(), &mut definitions).join("\n");
            methods.push_str(&format!("static VmValue Raw{i}(int n) {{\n{original}\n}}\nstatic VmValue Clean{i}(int n) {{\n{transformed}\n}}\n"));
        }
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let mut code = String::from(RUNTIME);
        code.push_str("public static class Program {\n");
        code.push_str(&methods);
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static string Outcome(Func<int,VmValue> f,int n){try{return \"value:\"+f(n).Bits;}catch(Exception e){return \"exception:\"+e.GetType().FullName+\":\"+e.Message;}}\npublic static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            code.push_str(&format!("foreach(int n in new[]{{0,7,-1,int.MinValue,int.MaxValue}})for(int mode=0;mode<22;mode++){{Reset(mode);string a=Outcome(Raw{i},n),ta=string.Join(\"|\",Trace),ma=Memory();Reset(mode);string b=Outcome(Clean{i},n),tb=string.Join(\"|\",Trace),mb=Memory();if(a!=b||ta!=tb||ma!=mb)throw new Exception($\"case{i} mode{{mode}} n{{n}} differs: {{a}}/{{b}}; {{ta}}/{{tb}}; {{ma}}/{{mb}}\");count++;}}\n"));
        }
        code.push_str("Console.WriteLine($\"{count} scratch-value comparisons matched: identity, complete memory, effects, partial widths, barriers, backedges and exceptions.\");}}\n");
        let directory = std::path::Path::new(&dir);
        std::fs::create_dir_all(directory).unwrap();
        std::fs::write(directory.join("Check.cs"), code).unwrap();
        std::fs::write(directory.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>enable</Nullable><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
    const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using System.Linq;
using static Vm;
public struct VmValue {
 public ulong Bits;
 public static implicit operator VmValue(int n)=>new(){Bits=unchecked((ulong)(long)n)};
 public static implicit operator VmValue(uint n)=>new(){Bits=n};
 public static implicit operator VmValue(ulong n)=>new(){Bits=n};
}
public static class Array {
 public static void Copy(VmValue[] from,int source,VmValue[] to,int target,int count){Trace.Add($"copy:{Id(from)}:{source}:{Id(to)}:{target}:{count}");Fail(2);if(Mode==3)from[source]=0xFEDCBA9876543210UL;System.Array.Copy(from,source,to,target,count);Fail(4);}
 public static void Clear(VmValue[] array,int at,int count){Trace.Add($"clear:{Id(array)}:{at}:{count}");Fail(5);if(Mode==6)array[at+2]=0x1122334455667788UL;System.Array.Clear(array,at,count);Fail(7);}
}
public class Sink {VmValue value;public VmValue Value{get{Trace.Add("get");return value;}set{Trace.Add($"set:{value.Bits}");Fail(18);this.value=value;Fail(19);}}}
public static class Vm {
 public static List<string> Trace=new();public static int Mode;
 static Dictionary<VmValue[],int> ids=new();
 public static void Reset(int mode){Trace.Clear();ids.Clear();Mode=mode;}
 public static void Fail(int mode){if(Mode==mode){Trace.Add($"throw:{mode}");throw new InvalidOperationException($"phase:{mode}");}}
 public static int Id(VmValue[] array){if(!ids.TryGetValue(array,out int id)){id=ids.Count+1;ids.Add(array,id);Trace.Add($"array:{id}:{array.Length}");}return id;}
 public static string Memory()=>string.Join(";",ids.OrderBy(p=>p.Value).Select(p=>$"{p.Value}:"+string.Join(",",p.Key.Select(x=>x.Bits))));
 public static VmValue Address(VmValue[] array,int at){Trace.Add($"address:{Id(array)}:{at}");Fail(8);if(Mode==9){array[at]=0xABABABABABABABABUL;array[at+2]=0x123456789ABCDEF0UL;}Fail(10);return((ulong)Id(array)<<24)+(ulong)at*8;}
 static (VmValue[],int) Locate(ulong p){foreach(var pair in ids){ulong start=(ulong)pair.Value<<24;if(p>=start&&p<start+(ulong)pair.Key.Length*8)return(pair.Key,(int)(p-start));}throw new InvalidOperationException("invalid pointer");}
 static byte Read(ulong p){var(a,i)=Locate(p);return(byte)(a[i/8].Bits>>((i%8)*8));}
 static void Write(ulong p,byte v){var(a,i)=Locate(p);int shift=(i%8)*8;a[i/8].Bits=(a[i/8].Bits&~(255UL<<shift))|((ulong)v<<shift);}
 static void Store(string kind,VmValue address,ulong offset,VmValue value,int count){Trace.Add($"store:{kind}:{address.Bits}:{offset}:{value.Bits}");Fail(11);for(int i=0;i<count;i++){Write(address.Bits+offset+(ulong)i,(byte)(value.Bits>>(8*i)));if(i==0)Fail(12);}if(Mode==13)Write(address.Bits+offset,0x77);Fail(14);}
 public static void store_i8(VmValue a,ulong o,VmValue v)=>Store("i8",a,o,v,1);
 public static void store_u8(VmValue a,ulong o,VmValue v)=>Store("u8",a,o,v,1);
 public static void store_i16(VmValue a,ulong o,VmValue v)=>Store("i16",a,o,v,2);
 public static void store_u16(VmValue a,ulong o,VmValue v)=>Store("u16",a,o,v,2);
 public static void store_i32(VmValue a,ulong o,VmValue v)=>Store("i32",a,o,v,4);
 public static void store_u32(VmValue a,ulong o,VmValue v)=>Store("u32",a,o,v,4);
 public static void store_f32(VmValue a,ulong o,VmValue v)=>Store("f32",a,o,v,4);
 public static void store_i64(VmValue a,ulong o,VmValue v)=>Store("i64",a,o,v,8);
 public static void store_u64(VmValue a,ulong o,VmValue v)=>Store("u64",a,o,v,8);
 public static void store_f64(VmValue a,ulong o,VmValue v)=>Store("f64",a,o,v,8);
 public static void store_ref(VmValue a,ulong o,VmValue v){ulong old=0;for(int i=0;i<8;i++)old|=(ulong)Read(a.Bits+o+(ulong)i)<<(8*i);Trace.Add($"barrier:{a.Bits}:{o}:{old}");Fail(15);Store("ref",a,o,v,8);Fail(16);}
 public static VmValue Effect(VmValue value){Trace.Add($"effect:{value.Bits}");Fail(1);if(Mode==20)foreach(var pair in ids)pair.Key[7]=0xCAFE;return value.Bits^0xFEDCBA9876543210UL;}
 public static VmValue Consume(VmValue value){Trace.Add($"consume:{value.Bits}");Fail(17);return value;}
 public static void NativeNeighbor(VmValue address){Trace.Add("neighbor");store_u64(address,8,0xCAFE);}
}
"#;
}
