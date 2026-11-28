//! Recover fixed evaluation-stack slots from control-flow-consistent stack heights.
//!
//! This pass runs on the emitter's flat statements before expression/control-flow reconstruction.
//! It does not guess an unknown instruction's stack effect. Addressed slots remain references into
//! the original backing array, so native writes, overlapping copies and pointer identity survive.
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::ops::Range;

pub(super) fn tokens(text: &str) -> Vec<Range<usize>> {
    let mut result = Vec::new();
    tokens_into(text, &mut result);
    result
}

pub(super) fn tokens_into(text: &str, result: &mut Vec<Range<usize>>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            break;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else if bytes[i] == b'"' || bytes[i] == b'\'' {
            let quote = bytes[i];
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == quote {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            result.push(start..i);
        } else {
            i += 1;
        }
    }
}

/// Every C# compound assignment operator, longest first so a prefix test finds the whole
/// operator. This is the one list the passes share (audit SC2/VF2: `>>>=`, `<<=`, `>>=` and
/// `??=` were missing from several private copies).
pub(super) const COMPOUND_ASSIGNMENTS: [&str; 12] =
    [">>>=", "<<=", ">>=", "??=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="];

/// The text that follows an operand begins with an operator that writes that operand: a
/// compound assignment, `++` or `--`. Plain `=` is left to the caller, which knows whether
/// it sits in an assignment the pass models.
pub(super) fn begins_with_update(after: &str) -> bool {
    let Some(&first) = after.as_bytes().first() else {
        return false;
    };
    if !matches!(first, b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'<' | b'>' | b'?') {
        return false;
    }
    after.starts_with("++") || after.starts_with("--") || COMPOUND_ASSIGNMENTS.iter().any(|op| after.starts_with(op))
}

/// The compound assignment operators that occur in the code of `line`, outside string and
/// character literals and comments. Token-level passes use this to refuse a function that
/// contains an operator their tokenizer does not model as a write.
pub(super) fn compound_assignments(line: &str) -> Vec<&'static str> {
    let bytes = line.as_bytes();
    let mut found = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            break;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else if bytes[i] == b'"' || bytes[i] == b'\'' {
            let quote = bytes[i];
            i += 1;
            while i < bytes.len() && bytes[i] != quote {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(bytes.len());
        } else if let Some(op) = COMPOUND_ASSIGNMENTS.iter().find(|op| bytes[i..].starts_with(op.as_bytes())) {
            found.push(*op);
            i += op.len();
        } else if [&b"=="[..], b"!=", b"<=", b">=", b"=>", b"&&", b"||"].iter().any(|op| bytes[i..].starts_with(op)) {
            // Two-character operators that end or begin with a character of an assignment.
            i += 2;
        } else {
            i += 1;
        }
    }
    found
}

/// A deconstructing assignment `(a, b) = ...` or `var (a, b) = ...`: several targets written
/// by one statement, which no pass models.
pub(super) fn tuple_assignment(text: &str) -> bool {
    let text = text.trim_start();
    (text.starts_with('(') || text.starts_with("var (")) && text.contains(") =") && !text.contains(") ==")
}

/// `text` begins with the keyword `word` as a whole word: `return;`, `return x;` and
/// `return(x);` begin with `return`, the assignment `returnSlot = x;` does not (audit X1).
pub(super) fn begins_with_keyword(text: &str, word: &str) -> bool {
    text.strip_prefix(word)
        .is_some_and(|rest| !rest.bytes().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == b'_'))
}

pub(super) fn local_token(text: &str, range: &Range<usize>) -> bool {
    !text[..range.start].trim_end().trim_end_matches('@').trim_end().ends_with('.')
}

/// Evaluate the tiny additive integer grammar used by generated stack offsets.
fn integer(text: &str) -> Option<i64> {
    fn expression(bytes: &[u8], pos: &mut usize) -> Option<i64> {
        let mut sum = 0i64;
        let mut sign = 1i64;
        let mut expect_value = true;
        while *pos < bytes.len() {
            match bytes[*pos] {
                b' ' | b'\t' => *pos += 1,
                b'+' | b'-' => {
                    if bytes[*pos] == b'-' {
                        sign = -sign;
                    }
                    expect_value = true;
                    *pos += 1;
                }
                b')' => break,
                b'(' if expect_value => {
                    *pos += 1;
                    let value = expression(bytes, pos)?;
                    if bytes.get(*pos) != Some(&b')') {
                        return None;
                    }
                    *pos += 1;
                    sum = sum.checked_add(sign.checked_mul(value)?)?;
                    sign = 1;
                    expect_value = false;
                }
                b'0'..=b'9' if expect_value => {
                    let start = *pos;
                    while *pos < bytes.len() && bytes[*pos].is_ascii_digit() {
                        *pos += 1;
                    }
                    let value: i64 = std::str::from_utf8(&bytes[start..*pos]).ok()?.parse().ok()?;
                    sum = sum.checked_add(sign.checked_mul(value)?)?;
                    sign = 1;
                    expect_value = false;
                }
                _ => return None,
            }
        }
        (!expect_value).then_some(sum)
    }
    let mut pos = 0;
    let value = expression(text.as_bytes(), &mut pos)?;
    (pos == text.len()).then_some(value)
}

pub(super) fn delta(line: &str) -> Option<i64> {
    let line = line.trim();
    if let Some(value) = line.strip_prefix("sp += ").and_then(|s| s.strip_suffix(';')) {
        return integer(value);
    }
    if let Some(value) = line.strip_prefix("sp -= ").and_then(|s| s.strip_suffix(';')) {
        return integer(value)?.checked_neg();
    }
    if line.starts_with("stack[sp++] = ") {
        return Some(1);
    }
    Some(0)
}

fn heights(lines: &[String]) -> Option<Vec<Option<i64>>> {
    let labels: HashMap<_, _> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, s)| s.trim().strip_suffix(':').filter(|s| s.starts_with("L_")).map(|s| (s.to_owned(), i)))
        .collect();
    let mut heights = vec![None; lines.len()];
    if lines.is_empty() {
        return Some(heights);
    }
    heights[0] = Some(0);
    let mut queue = VecDeque::from([0]);
    while let Some(index) = queue.pop_front() {
        let line = lines[index].trim();
        if line.starts_with("Unresolved(") {
            return None;
        }
        let after = heights[index]?.checked_add(delta(line)?)?;
        if !(0..=16384).contains(&after) {
            return None;
        }
        let mut successors = Vec::with_capacity(2);
        let branch = tokens(line).into_iter().find(|r| &line[r.clone()] == "goto" && local_token(line, r));
        if let Some(range) = branch {
            let target = line[range.end..].trim().strip_suffix(';')?;
            successors.push(*labels.get(target)?);
        }
        if index + 1 < lines.len()
            && !line.starts_with("goto ")
            && !begins_with_keyword(line, "return")
            && !line.starts_with("throw ")
        {
            successors.push(index + 1);
        }
        for next in successors {
            match heights[next] {
                Some(known) if known != after => return None,
                Some(_) => {}
                None => {
                    heights[next] = Some(after);
                    queue.push_back(next);
                }
            }
        }
    }
    Some(heights)
}

fn recover(lines: &[String]) -> Option<Vec<String>> {
    // An unresolved site can change stack shape and make a syntactically unreachable region live
    // in the real VM. Keep its complete transcript instead of treating the placeholder as analysis.
    if lines.iter().any(|s| s.trim().starts_with("Unresolved(")) {
        return None;
    }
    let heights = heights(lines)?;
    let mut fixed = Vec::new();
    let mut slots = BTreeSet::new();
    let mut backing = false;
    let mut declaration = None;
    for (index, original) in lines.iter().enumerate() {
        let text = original.trim();
        if text == "VmValue[] stack = new VmValue[16384];" {
            declaration = Some(fixed.len());
            fixed.push(original.clone());
            continue;
        }
        if text == "int sp = 0;" {
            continue;
        }
        let Some(height) = heights[index] else {
            // Preserve syntactic closing braces/attributes, but refuse unanalysed stack accesses.
            if tokens(original)
                .iter()
                .any(|r| matches!(&original[r.clone()], "stack" | "sp") && local_token(original, r))
            {
                return None;
            }
            fixed.push(original.clone());
            continue;
        };
        if text.starts_with("sp += ") || text.starts_with("sp -= ") {
            continue;
        }
        let mut line = original.clone();
        for range in
            tokens(original).into_iter().rev().filter(|r| &original[r.clone()] == "sp" && local_token(original, r))
        {
            let end = if original[range.end..].starts_with("++") {
                if !text.starts_with("stack[sp++] = ") {
                    return None;
                }
                range.end + 2
            } else {
                range.end
            };
            line.replace_range(range.start..end, &height.to_string());
        }
        let original = line.clone();
        for range in
            tokens(&original).into_iter().rev().filter(|r| &original[r.clone()] == "stack" && local_token(&original, r))
        {
            let tail = &original[range.end..];
            if let Some(tail) = tail.strip_prefix('[') {
                let close = tail.find(']')?;
                let slot = integer(&tail[..close])?;
                if !(0..16384).contains(&slot) {
                    return None;
                }
                slots.insert(slot);
                line.replace_range(range.start..range.end + close + 2, &format!("slot_{slot}"));
            } else {
                backing = true;
            }
        }
        fixed.push(line);
    }
    let Some(declaration) = declaration else {
        return Some(fixed);
    };
    let mut declarations = Vec::new();
    if backing {
        declarations.push("        VmValue[] stack = new VmValue[16384];".into());
    }
    for slot in slots {
        declarations.push(if backing {
            format!("        ref VmValue slot_{slot} = ref stack[{slot}];")
        } else {
            format!("        VmValue slot_{slot} = default;")
        });
    }
    fixed.splice(declaration..=declaration, declarations);
    Some(fixed)
}

pub(super) fn simplify(lines: Vec<String>) -> Vec<String> {
    recover(&lines).unwrap_or(lines)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keywords_are_whole_words() {
        for text in ["return;", "return x;", "return(x);", "return"] {
            assert!(begins_with_keyword(text, "return"), "{text}");
        }
        for text in ["returnSlot = x;", "return_value = 1;", "returned = arg1;", "return2 = 0;", "xreturn;"] {
            assert!(!begins_with_keyword(text, "return"), "{text}");
        }
        assert!(begins_with_keyword("break;", "break") && !begins_with_keyword("breaker = 1;", "break"));
    }

    #[test]
    fn compound_assignments_are_found_outside_literals_and_comments() {
        assert_eq!(compound_assignments("k >>>= 1;"), [">>>="]);
        assert_eq!(compound_assignments("a <<= 2; b >>= 3; c ??= d; e %= 5;"), ["<<=", ">>=", "??=", "%="]);
        assert_eq!(compound_assignments("x += y; x |= z;"), ["+=", "|="]);
        for text in [
            "if (a <= b && c >= d || e != f) x = y == z;",
            "Observe(\"a += b\", '=', k); // k <<= 1",
            "Func<int, int> f = v => v; /* q -= 1 */",
            "VmValue v = unchecked(a >> 3 << 2);",
        ] {
            assert!(compound_assignments(text).is_empty(), "{text}");
        }
        for after in ["++;", "-- ", ">>>= 1", "??= x", "^= 1"] {
            assert!(begins_with_update(after), "{after}");
        }
        for after in ["= 1", "== 1", "=> x", "<= 2", ">> 1", "+ 1"] {
            assert!(!begins_with_update(after), "{after}");
        }
        assert!(tuple_assignment("(a, b) = Pair();") && tuple_assignment("var (a, b) = Pair();"));
        assert!(!tuple_assignment("(a).Run();") && !tuple_assignment("if ((a) == b) goto L;"));
    }

    fn run(s: &str) -> String {
        simplify(s.lines().map(str::to_owned).collect()).join("\n")
    }
    const HEADER: &str = "VmValue[] stack = new VmValue[16384];\nint sp = 0;\n";
    #[test]
    fn resolves_join_and_backward_edge_with_consistent_depth() {
        let code = format!("{HEADER}stack[sp++] = 7;\nL_1:\nsp -= 1;\nVmValue v_1 = stack[sp];\nstack[sp++] = v_1;\nif (flag) goto L_1;\nsp -= 1;\nreturn stack[sp];");
        let result = run(&code);
        assert!(!result.contains("sp"), "{result}");
        assert!(!result.contains("stack["), "{result}");
        assert!(result.contains("VmValue slot_0 = default;"));
    }
    #[test]
    fn refuses_inconsistent_join_or_unknown_semantics() {
        let code = format!("{HEADER}if (flag) goto L_1;\nstack[sp++] = 7;\nL_1:\nreturn;");
        assert_eq!(run(&code), code);
        let code = format!("{HEADER}Unresolved(1);\nreturn;");
        assert_eq!(run(&code), code);
    }
    #[test]
    fn pointers_retain_actual_backing_storage() {
        let code = format!("{HEADER}stack[sp++] = 7;\nF(Vm.Address(stack, sp - 1));\nsp -= 1;\nreturn stack[sp];");
        let result = run(&code);
        assert!(result.contains("ref VmValue slot_0 = ref stack[0];"), "{result}");
        assert!(result.contains("F(Vm.Address(stack, 1 - 1))"));
        assert!(result.contains("return slot_0;"));
    }
    #[test]
    fn strings_and_comments_are_opaque() {
        let code = format!("{HEADER}stack[sp++] = Vm.StringLiteral(\"sp stack[sp]\");\nsp -= 1;\nreturn stack[sp];");
        assert!(run(&code).contains("Vm.StringLiteral(\"sp stack[sp]\")"));
    }
    #[test]
    fn member_names_are_not_stack_pointer_variables() {
        let code = format!("{HEADER}stack[sp++] = Hashes.sp;\nsp -= 1;\nreturn Natives.@sp(stack[sp], Hashes.stack);");
        let result = run(&code);
        assert!(result.contains("slot_0 = Hashes.sp"), "{result}");
        assert!(result.contains("Natives.@sp(slot_0, Hashes.stack)"), "{result}");
    }
    #[test]
    fn additive_offsets_are_checked() {
        assert_eq!(integer("8 - (2) + 1"), Some(7));
        assert_eq!(integer("0 - 1"), Some(-1));
        assert_eq!(integer("1 * 2"), None);
        assert_eq!(integer("1)"), None);
    }
}
