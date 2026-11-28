//! Integer-typed locals and range-proven counted loops.
//!
//! Runs after `expr_prop`. Both rewrites are exact for all 64 bits of every value that leaves
//! the local; nothing depends on how a consumer treats the upper half of a slot.
//! See `docs/late-values.md`.
use std::collections::HashMap;
use std::ops::Range;

use super::expr_prop::{
    assignment, code_tokens, indentation, literal_type, numeric_type, scope, unwrap_conversion, value_operand,
    variable_counts, Kind, Numeric, Scope, Token,
};

pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    let lines = counted_loops(lines);
    typed_scalars(lines)
}

fn word<'a>(line: &'a str, tokens: &[Token], index: usize) -> &'a str {
    tokens.get(index).map_or("", |token| &line[token.range.clone()])
}

/// Non-member occurrences of `name` in one tokenized line.
fn occurrences(line: &str, tokens: &[Token], name: &str) -> Vec<usize> {
    (0..tokens.len())
        .filter(|&index| {
            tokens[index].kind == Kind::Ident
                && word(line, tokens, index) == name
                && (index == 0 || word(line, tokens, index - 1) != ".")
        })
        .collect()
}

/// `as_i32(name)` / `as_u32(name)` around the token at `at`: the wrapper's range and signedness.
fn narrow_read(line: &str, tokens: &[Token], at: usize) -> Option<(Range<usize>, Numeric)> {
    if at < 2 || word(line, tokens, at - 1) != "(" || word(line, tokens, at + 1) != ")" {
        return None;
    }
    if at >= 3 && word(line, tokens, at - 3) == "." {
        return None;
    }
    let kind = match word(line, tokens, at - 2) {
        "as_i32" => Numeric::Int,
        "as_u32" => Numeric::UInt,
        _ => return None,
    };
    Some((tokens[at - 2].range.start..tokens[at + 1].range.end, kind))
}

fn apply(line: &str, mut edits: Vec<(Range<usize>, String)>) -> String {
    edits.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
    let mut text = line.to_owned();
    for (range, replacement) in edits {
        text.replace_range(range, &replacement);
    }
    text
}

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// One `init; while (...) { ...; step; }` group of a counter.
struct Loop {
    /// The initialization line, directly before the `while` header.
    start: usize,
    close: usize,
    header: String,
    edits: Vec<(usize, Vec<(Range<usize>, String)>)>,
    /// Occurrences of the counter inside the group.
    seen: usize,
}

/// ```text
/// VmValue i = C;                          for (int i = C; i < as_i32(BOUND); i++)
/// while (as_i32(BOUND) > as_i32(i))       {
/// {                                 =>        BODY
///     BODY                                }
///     i = unchecked(as_u32(i) + 1U);
/// }
/// ```
/// With `0 <= C <= int.MaxValue`, no other write, no `continue` and no label in the body, the
/// increment only runs after the signed test `i < bound <= int.MaxValue` held, so `i` stays in
/// `[0, int.MaxValue]`. In that range `int` and the original zero-extended slot convert to the
/// same `VmValue`, `(uint)i` cannot overflow, and `i++` cannot overflow in a checked project.
///
/// The initialization may also be a plain `i = C;` after a separate `VmValue i = default;`
/// declaration, and one counter may drive several disjoint loops. The rewrite then requires that
/// every occurrence of the counter belongs to that declaration or to one of the loops, so each
/// `for` owns a fresh variable that nothing reads between or after them.
fn counted_loops(mut lines: Vec<String>) -> Vec<String> {
    if !lines.iter().any(|line| line.trim_start().starts_with("while (")) {
        return lines;
    }
    let mut refused: Vec<String> = Vec::new();
    loop {
        let Some(scope) = scope(&lines) else { return lines };
        let Some(counts) = variable_counts(&lines) else { return lines };
        let mut plan = None;
        for index in scope.body.clone() {
            let Some((name, _)) = declared_value(&lines[index]) else { continue };
            if refused.iter().any(|known| known == name) {
                continue;
            }
            match counter_plan(&lines, index, name, &scope, &counts) {
                Some(found) => {
                    plan = Some(found);
                    break;
                }
                None => refused.push(name.to_owned()),
            }
        }
        let Some((declaration, mut loops)) = plan else { return lines };
        // Apply from the bottom so earlier line numbers stay valid.
        loops.sort_by_key(|found| std::cmp::Reverse(found.start));
        for found in loops {
            for (index, edits) in found.edits {
                lines[index] = apply(&lines[index], edits);
            }
            lines[found.start + 1] = found.header;
            lines.remove(found.close - 1);
            lines.remove(found.start);
        }
        if let Some(line) = declaration {
            lines.remove(line);
        }
    }
}

/// `VmValue name = initializer;`
fn declared_value(line: &str) -> Option<(&str, &str)> {
    let (name, initial) = line.trim().strip_prefix("VmValue ")?.strip_suffix(';')?.split_once(" = ")?;
    identifier(name).then_some((name, initial))
}

/// All loops of one counter, plus its separate declaration line when it has one.
fn counter_plan(
    lines: &[String],
    declaration: usize,
    name: &str,
    scope: &Scope,
    counts: &HashMap<String, usize>,
) -> Option<(Option<usize>, Vec<Loop>)> {
    if !scope.declared.contains(name) || scope.unstable.contains(name) {
        return None;
    }
    let mut loops = Vec::new();
    let mut separate = None;
    match counted_loop(lines, declaration, name, scope) {
        Some(found) => loops.push(found),
        None => {
            // A dead placeholder: it has no effect and no loop reads it.
            let (_, initial) = declared_value(&lines[declaration])?;
            if initial != "default" && !matches!(literal_type(initial), Some((Numeric::Int | Numeric::UInt, _))) {
                return None;
            }
            separate = Some(declaration);
        }
    }
    let assignment = format!("{name} = ");
    for index in scope.body.clone() {
        if index != declaration && lines[index].trim_start().starts_with(&assignment) {
            if let Some(found) = counted_loop(lines, index, name, scope) {
                loops.push(found);
            }
        }
    }
    loops.sort_by_key(|found| found.start);
    if loops.is_empty() || loops.windows(2).any(|pair| pair[1].start <= pair[0].close) {
        return None;
    }
    if separate.is_some_and(|line| line > loops[0].start) {
        return None;
    }
    let seen: usize = loops.iter().map(|found| found.seen).sum::<usize>() + usize::from(separate.is_some());
    (counts.get(name) == Some(&seen)).then_some((separate, loops))
}

fn counted_loop(lines: &[String], at: usize, name: &str, scope: &Scope) -> Option<Loop> {
    let indent = indentation(&lines[at]);
    let text = lines[at].trim();
    let initial =
        text.strip_prefix("VmValue ").unwrap_or(text).strip_prefix(name)?.strip_prefix(" = ")?.strip_suffix(';')?;
    let start = match literal_type(initial)? {
        (Numeric::Int | Numeric::UInt, value) if value <= i32::MAX as u64 => value,
        _ => return None,
    };
    let header = lines.get(at + 1)?;
    if indentation(header) != indent || lines.get(at + 2)?.as_str() != format!("{indent}{{") {
        return None;
    }
    // Exactly `while (as_i32(BOUND) > as_i32(name))` or `while (as_i32(name) < BOUND)`, where the
    // bound is one whole `as_i32(...)` call or an `int` literal and does not mention the counter.
    let tokens = code_tokens(header)?;
    let w = |index: usize| word(header, &tokens, index);
    let len = tokens.len();
    if len < 9 || w(0) != "while" || w(1) != "(" || w(len - 1) != ")" {
        return None;
    }
    let counter =
        |first: usize| w(first) == "as_i32" && w(first + 1) == "(" && w(first + 2) == name && w(first + 3) == ")";
    let bound = if counter(2) && w(6) == "<" {
        7..len - 1
    } else if counter(len - 5) && w(len - 6) == ">" {
        2..len - 6
    } else {
        return None;
    };
    let bound_text = &header[tokens[bound.start].range.start..tokens[bound.end - 1].range.end];
    let whole_call = {
        let mut depth = 0usize;
        w(bound.start) == "as_i32"
            && w(bound.start + 1) == "("
            && bound.clone().skip(1).all(|index| {
                match w(index) {
                    "(" => depth += 1,
                    ")" => depth = depth.saturating_sub(1),
                    _ => {}
                }
                depth > 0 || index == bound.end - 1
            })
            && depth == 0
    };
    let literal = bound.len() == 1 && matches!(literal_type(bound_text), Some((Numeric::Int, _)));
    if !(whole_call || literal) || bound.clone().any(|index| w(index) == name) {
        return None;
    }

    let close = (at + 3..lines.len()).find(|&index| lines[index] == format!("{indent}}}"))?;
    let increment = close.checked_sub(1).filter(|&index| index > at + 2)?;
    let step = lines[increment].trim();
    if step != format!("{name} = unchecked(as_u32({name}) + 1U);")
        && step != format!("{name} = unchecked(as_i32({name}) + 1);")
    {
        return None;
    }
    if indentation(&lines[increment]).len() != indent.len() + 4 {
        return None;
    }

    let mut seen = 1 + 1 + 2;
    let mut edits = Vec::new();
    for index in at + 3..increment {
        let line = &lines[index];
        let tokens = code_tokens(line)?;
        let w = |i: usize| word(line, &tokens, i);
        if tokens.iter().enumerate().any(|(i, token)| token.kind == Kind::Ident && matches!(w(i), "continue")) {
            return None;
        }
        // A label could admit a jump that skips the loop test.
        if tokens.len() == 2 && tokens[0].kind == Kind::Ident && w(1) == ":" && w(0) != "default" {
            return None;
        }
        let mut line_edits = Vec::new();
        for use_at in occurrences(line, &tokens, name) {
            seen += 1;
            let next = w(use_at + 1);
            let previous = if use_at > 0 { w(use_at - 1) } else { "" };
            if matches!(next, "=" | "++" | "--" | "+=" | "-=" | "*=" | "/=" | "|=" | "&=" | "^=" | "." | "[" | "!")
                || matches!(previous, "++" | "--")
            {
                return None;
            }
            match narrow_read(line, &tokens, use_at) {
                Some((range, Numeric::Int)) => line_edits.push((range, name.to_owned())),
                Some((range, _)) => line_edits.push((range, format!("(uint){name}"))),
                None => {
                    let var = w(0) == "var" && assignment(line, &tokens, scope) == Some(use_at - 1);
                    if var || !value_operand(line, &tokens, use_at, scope) {
                        return None;
                    }
                }
            }
        }
        if !line_edits.is_empty() {
            edits.push((index, line_edits));
        }
    }
    let header = format!("{indent}for (int {name} = {start}; {name} < {bound_text}; {name}++)");
    Some(Loop { start: at, close, header, edits, seen })
}

enum Use {
    Declaration,
    Write,
    Narrow(Range<usize>, Numeric),
    Whole,
}

/// Declares a `VmValue` local as `int`/`uint` in two exact cases:
///
/// * every write is an expression of that static type (or a fitting literal): converting at each
///   whole-value use yields the same `VmValue` as converting at the write did;
/// * every read is `as_i32(x)`/`as_u32(x)`: only the low 32 bits are ever observed, so each
///   write keeps exactly those bits.
fn typed_scalars(mut lines: Vec<String>) -> Vec<String> {
    let Some(scope) = scope(&lines) else { return lines };
    let mut names: Vec<String> = Vec::new();
    let mut seen_names: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for line in &lines[scope.body.clone()] {
        if let Some((name, _)) = line
            .trim()
            .strip_prefix("VmValue ")
            .and_then(|rest| rest.strip_suffix(';'))
            .and_then(|rest| rest.split_once(" = "))
        {
            if identifier(name) && seen_names.insert(name) {
                names.push(name.to_owned());
            }
        }
    }
    if names.is_empty() {
        return lines;
    }
    let Some(counts) = variable_counts(&lines) else { return lines };
    // Pre-tokenize scope.body once and index which lines mention each candidate identifier.
    let body_start = scope.body.start;
    let body_len = scope.body.len();
    let mut cached_tokens: Vec<Option<Vec<Token>>> = Vec::with_capacity(body_len);
    let mut candidate_lines: HashMap<String, Vec<usize>> = HashMap::new();
    let candidate_set: std::collections::HashSet<&str> = names.iter().map(String::as_str).collect();
    for offset in 0..body_len {
        let index = body_start + offset;
        let line = &lines[index];
        let toks = code_tokens(line);
        if let Some(ref toks) = toks {
            let mut added_on_line: Vec<&str> = Vec::new();
            for (i, tok) in toks.iter().enumerate() {
                if tok.kind == Kind::Ident && (i == 0 || word(line, toks, i - 1) != ".") {
                    let w = &line[tok.range.clone()];
                    if candidate_set.contains(w) && !added_on_line.contains(&w) {
                        added_on_line.push(w);
                        candidate_lines.entry(w.to_owned()).or_default().push(index);
                    }
                }
            }
        }
        cached_tokens.push(toks);
    }
    for name in names {
        let Some(occ_lines) = candidate_lines.get(&name) else { continue };
        if let Some(rewritten) = typed_scalar(&lines, &name, &scope, &counts, occ_lines, &cached_tokens, body_start) {
            for (index, line) in rewritten {
                lines[index] = line;
                cached_tokens[index - body_start] = code_tokens(&lines[index]);
            }
        }
    }
    lines
}

fn typed_scalar(
    lines: &[String],
    name: &str,
    scope: &Scope,
    counts: &HashMap<String, usize>,
    occ_lines: &[usize],
    cached_tokens: &[Option<Vec<Token>>],
    body_start: usize,
) -> Option<Vec<(usize, String)>> {
    if !scope.declared.contains(name) || scope.unstable.contains(name) {
        return None;
    }
    // (line, token, use, right-hand side for declarations and writes)
    let mut uses: Vec<(usize, usize, Use, Option<Range<usize>>)> = Vec::new();
    for &index in occ_lines {
        let line = &lines[index];
        let tokens = cached_tokens[index - body_start].as_ref()?;
        let w = |i: usize| word(line, tokens, i);
        for at in occurrences(line, tokens, name) {
            let rhs = || {
                let last = tokens.len().checked_sub(1).filter(|&last| w(last) == ";")?;
                let first = tokens.get(at + 2)?;
                Some(first.range.start..tokens[last].range.start)
            };
            if at == 1 && w(0) == "VmValue" && w(2) == "=" {
                uses.push((index, at, Use::Declaration, Some(rhs()?)));
            } else if at == 0 && w(1) == "=" {
                uses.push((index, at, Use::Write, Some(rhs()?)));
            } else if let Some((range, kind)) = narrow_read(line, tokens, at) {
                uses.push((index, at, Use::Narrow(range, kind), None));
            } else {
                let var = w(0) == "var" && at > 0 && assignment(line, tokens, scope) == Some(at - 1);
                if var || !value_operand(line, tokens, at, scope) {
                    return None;
                }
                uses.push((index, at, Use::Whole, None));
            }
        }
    }
    if counts.get(name) != Some(&uses.len())
        || uses.iter().filter(|entry| matches!(entry.2, Use::Declaration)).count() != 1
    {
        return None;
    }
    let narrow =
        |kind: Numeric| uses.iter().filter(|entry| matches!(&entry.2, Use::Narrow(_, k) if *k == kind)).count();
    let (signed, unsigned) = (narrow(Numeric::Int), narrow(Numeric::UInt));
    let whole = uses.iter().filter(|entry| matches!(entry.2, Use::Whole)).count();

    // Static type of every written expression. `default` is zero in every candidate type.
    let mut all_int = true;
    let mut all_uint = true;
    let mut written = false;
    for (index, _, _, rhs) in uses.iter().filter(|entry| entry.3.is_some()) {
        let text = lines[*index][rhs.clone()?].trim();
        if text == "default" {
            continue;
        }
        written = true;
        let small_literal = matches!(literal_type(text), Some((Numeric::Int, _)));
        match numeric_type(text) {
            Some(Numeric::Int) => all_uint &= small_literal,
            Some(Numeric::UInt) => all_int = false,
            _ => {
                all_int = false;
                all_uint = false;
            }
        }
    }
    // A read of the other signedness needs a longer explicit `unchecked` cast, and a converted
    // write needs a wrapper, so a type is chosen only when it clearly removes more than it adds.
    let prefer_signed = signed >= unsigned;
    let (kind, convert) = if written && (all_int || all_uint) {
        // A whole use wrapped in a wider reading (`as_u64(x)`) keeps its untyped declaration.
        let wide = uses.iter().any(|(index, at, entry, _)| {
            matches!(entry, Use::Whole) && {
                let line = &lines[*index];
                code_tokens(line).is_some_and(|tokens| {
                    *at >= 2 && word(line, &tokens, at - 1) == "(" && word(line, &tokens, at - 2).starts_with("as_")
                })
            }
        });
        if wide || signed + unsigned + whole == 0 {
            return None;
        }
        let kind = if all_int && (prefer_signed || !all_uint) { Numeric::Int } else { Numeric::UInt };
        let (matching, other) = if kind == Numeric::Int { (signed, unsigned) } else { (unsigned, signed) };
        if matching < 2 * other {
            return None;
        }
        (kind, false)
    } else if whole == 0 {
        let kind = if prefer_signed { Numeric::Int } else { Numeric::UInt };
        let (matching, other) = if prefer_signed { (signed, unsigned) } else { (unsigned, signed) };
        let converted = uses
            .iter()
            .filter(|(index, _, _, rhs)| {
                rhs.clone().is_some_and(|range| {
                    let text = lines[*index][range].trim();
                    text != "default" && numeric_type(text) != Some(kind)
                })
            })
            .count();
        if matching < 2 * other + converted + 1 {
            return None;
        }
        (kind, true)
    } else {
        return None;
    };
    let (keyword, wrapper, other) = match kind {
        Numeric::Int => ("int", "as_i32", "uint"),
        _ => ("uint", "as_u32", "int"),
    };

    // Reads and the declared type first; a converted right-hand side is rebuilt afterwards from
    // the already rewritten line so nested reads of the same local stay consistent.
    let mut edits: HashMap<usize, Vec<(Range<usize>, String)>> = HashMap::new();
    let mut conversions = Vec::new();
    for (index, _, entry, rhs) in uses {
        let line = &lines[index];
        let list = edits.entry(index).or_default();
        if let Some(range) = rhs {
            let text = line[range].trim();
            if convert && text != "default" && numeric_type(text) != Some(kind) {
                conversions.push(index);
            }
        }
        match entry {
            Use::Declaration => {
                let at = line.find("VmValue ")?;
                list.push((at..at + "VmValue".len(), keyword.to_owned()));
            }
            Use::Narrow(range, read) if read == kind => list.push((range, name.to_owned())),
            Use::Narrow(range, _) => list.push((range, format!("unchecked(({other}){name})"))),
            Use::Write | Use::Whole => {}
        }
    }
    let mut result = Vec::new();
    for (index, list) in edits {
        let mut line = apply(&lines[index], list);
        if conversions.contains(&index) {
            let (head, rhs) = line.strip_suffix(';')?.split_once(" = ")?;
            let converted = unwrap_conversion(wrapper, rhs).unwrap_or_else(|| format!("{wrapper}({rhs})"));
            line = format!("{head} = {converted};");
        }
        result.push((index, line));
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::super::expr_prop::tests::{body, frame};
    use super::*;

    fn run(source: &str) -> String {
        body(&recover(frame(source, "VmValue")))
    }
    fn unchanged(source: &str) {
        assert_eq!(run(source), source, "must be refused");
    }
    const LOOP: &str = "VmValue source = Natives.Copy(arg0);\nVmValue index = 0;\nwhile (as_i32(Arrays.Length(source)) > as_i32(index))\n{\n    var item = Object_A.Create();\n    item.I32_08 = Arrays.GetInt32(source, index);\n    if (as_u32(index) == 3U)\n    {\n        break;\n    }\n    Natives.Touch(unchecked(as_u32(index) * 2U), as_i32(index));\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn source;";

    #[test]
    fn counted_loop_becomes_for_with_an_int_counter() {
        assert_eq!(
            run(LOOP),
            "VmValue source = Natives.Copy(arg0);\nfor (int index = 0; index < as_i32(Arrays.Length(source)); index++)\n{\n    var item = Object_A.Create();\n    item.I32_08 = Arrays.GetInt32(source, index);\n    if ((uint)index == 3U)\n    {\n        break;\n    }\n    Natives.Touch(unchecked((uint)index * 2U), index);\n}\nreturn source;"
        );
        // The counter stays in [0, int.MaxValue], so even a 64-bit reading sees the same slot.
        let wide = run(&LOOP.replace("    var item", "    Natives.Touch(as_u64(index) + 1UL);\n    var item"));
        assert!(wide.contains("for (int index = 0;") && wide.contains("Natives.Touch(as_u64(index) + 1UL);"), "{wide}");
        // A separate placeholder declaration and one counter reused by two disjoint loops.
        assert_eq!(
            run("VmValue index = default;\nVmValue source = Natives.Copy(arg0);\nif (as_u32(arg1) != 0)\n{\n    index = 0;\n    while (as_i32(Arrays.Length(source)) > as_i32(index))\n    {\n        Natives.Touch(index);\n        index = unchecked(as_u32(index) + 1U);\n    }\n}\nindex = 1;\nwhile (as_i32(index) < 4)\n{\n    Natives.Touch(as_i32(index));\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn source;"),
            "VmValue source = Natives.Copy(arg0);\nif (as_u32(arg1) != 0)\n{\n    for (int index = 0; index < as_i32(Arrays.Length(source)); index++)\n    {\n        Natives.Touch(index);\n    }\n}\nfor (int index = 1; index < 4; index++)\n{\n    Natives.Touch(index);\n}\nreturn source;"
        );
        // Counter-first test, literal bound, signed increment spelling, nonzero start.
        assert_eq!(
            run("VmValue i = 2;\nwhile (as_i32(i) < 5)\n{\n    Natives.Touch(i);\n    i = unchecked(as_i32(i) + 1);\n}\nVmValue j = 2147483645U;\nwhile (as_i32(j) < as_i32(arg1))\n{\n    Natives.Touch(j);\n    j = unchecked(as_u32(j) + 1U);\n}\nreturn 0;"),
            "for (int i = 2; i < 5; i++)\n{\n    Natives.Touch(i);\n}\nfor (int j = 2147483645; j < as_i32(arg1); j++)\n{\n    Natives.Touch(j);\n}\nreturn 0;"
        );
    }

    #[test]
    fn counted_loop_refuses_every_shape_outside_the_range_proof() {
        for source in [
            // A `continue` would skip the increment in the original loop.
            LOOP.replace("        break;", "        continue;"),
            // A label admits entry without the test.
            LOOP.replace("    var item", "    L_000010:\n    var item"),
            // The counter is observed after the loop, written in the body, or escapes.
            LOOP.replace("return source;", "return index;"),
            LOOP.replace("    var item", "    index = Natives.Next();\n    var item"),
            LOOP.replace("    var item", "    Natives.Fill(ref index);\n    var item"),
            LOOP.replace("    var item", "    Natives.Fill(Vm.Address(index, 0));\n    var item"),
            LOOP.replace("    var item", "    var copy = index;\n    var item"),
            // Start outside [0, int.MaxValue], or not a literal.
            LOOP.replace("VmValue index = 0;", "VmValue index = 2147483648U;"),
            LOOP.replace("VmValue index = 0;", "VmValue index = 0xFFFFFFFFFFFFFFFFUL;"),
            LOOP.replace("VmValue index = 0;", "VmValue index = arg1;"),
            LOOP.replace("VmValue index = 0;", "VmValue index = default;"),
            // The initialization is not the statement directly before the loop.
            LOOP.replace("VmValue index = 0;", "VmValue index = 0;\nL_000008:"),
            LOOP.replace("VmValue index = 0;", "VmValue index = 0;\nNatives.Touch(arg1);"),
            // Other tests: inclusive, unsigned, compound, reversed, or mentioning the counter.
            LOOP.replace(") > as_i32(index))", ") >= as_i32(index))"),
            LOOP.replace(
                "while (as_i32(Arrays.Length(source)) > as_i32(index))",
                "while (as_i32(index) <= as_i32(arg1))",
            ),
            LOOP.replace(
                "while (as_i32(Arrays.Length(source)) > as_i32(index))",
                "while (as_u32(index) < as_u32(arg1))",
            ),
            LOOP.replace(
                "while (as_i32(Arrays.Length(source)) > as_i32(index))",
                "while (as_i32(index) < as_i32(arg1) + as_i32(arg0))",
            ),
            LOOP.replace(
                "while (as_i32(Arrays.Length(source)) > as_i32(index))",
                "while (as_i32(index) < as_i32(arg1) && as_u32(arg0) != 0)",
            ),
            LOOP.replace(
                "while (as_i32(Arrays.Length(source)) > as_i32(index))",
                "while (as_i32(index) < as_i32(Natives.Limit(index)))",
            ),
            LOOP.replace("while (as_i32(Arrays.Length(source)) > as_i32(index))", "while (as_i32(index) < 2147483648)"),
            LOOP.replace(
                "while (as_i32(Arrays.Length(source)) > as_i32(index))",
                "while (as_i32(index) > as_i32(arg1))",
            ),
            // Other steps.
            LOOP.replace("+ 1U);", "+ 2U);"),
            LOOP.replace(
                "    index = unchecked(as_u32(index) + 1U);",
                "    index = unchecked(as_u32(index) + 1U);\n    Natives.Touch(arg1);",
            ),
            LOOP.replace(
                "    index = unchecked(as_u32(index) + 1U);",
                "    if (as_u32(arg1) != 0)\n    {\n        index = unchecked(as_u32(index) + 1U);\n    }",
            ),
        ] {
            let output = run(&source);
            assert!(!output.contains("for ("), "{source}\n=>\n{output}");
        }
        // With a shared counter every loop must qualify, none may nest, and nothing may read
        // the counter between or after them; an effectful placeholder cannot be removed.
        let shared = "VmValue index = default;\nindex = 0;\nwhile (as_i32(index) < 3)\n{\n    Natives.Touch(index);\n    index = unchecked(as_u32(index) + 1U);\n}\nindex = 1;\nwhile (as_i32(index) < 4)\n{\n    Natives.Touch(index);\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn 0;";
        assert_eq!(run(shared).matches("for (int index").count(), 2);
        for source in [
            shared.replace("index = 1;\nwhile", "index = 1;\nNatives.Touch(arg0);\nwhile"),
            shared.replace("return 0;", "return index;"),
            shared.replace("index = 1;\n", "index = arg1;\n"),
            shared.replace("VmValue index = default;", "VmValue index = Natives.Next();"),
            shared.replace("    Natives.Touch(index);\n    index = unchecked(as_u32(index) + 1U);\n}\nindex = 1;", "    Natives.Touch(index);\n    index = unchecked(as_u32(index) + 2U);\n}\nindex = 1;"),
            "VmValue index = default;\nindex = 0;\nwhile (as_i32(index) < 3)\n{\n    index = 0;\n    while (as_i32(index) < 2)\n    {\n        Natives.Touch(index);\n        index = unchecked(as_u32(index) + 1U);\n    }\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn 0;".to_owned(),
        ] {
            let output = run(&source);
            assert!(!output.contains("for ("), "{source}\n=>\n{output}");
        }
        let reference = "VmValue[] locals = new VmValue[2];\nref VmValue index = ref locals[0];\nindex = 0;\nwhile (as_i32(index) < 5)\n{\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn 0;";
        unchanged(reference);
    }

    #[test]
    fn locals_written_with_one_integer_type_take_that_type() {
        // Literal writes and a whole-value store: the int converts exactly as each literal did.
        assert_eq!(
            run("VmValue slot_4 = default;\nswitch (as_u32(arg0))\n{\n    case 1U:\n    {\n        slot_4 = 2;\n        break;\n    }\n    default:\n    {\n        slot_4 = 3;\n        break;\n    }\n}\nvar item = Object_A.Create();\nitem.I32_10 = slot_4;\nreturn slot_4;"),
            "int slot_4 = default;\nswitch (as_u32(arg0))\n{\n    case 1U:\n    {\n        slot_4 = 2;\n        break;\n    }\n    default:\n    {\n        slot_4 = 3;\n        break;\n    }\n}\nvar item = Object_A.Create();\nitem.I32_10 = slot_4;\nreturn slot_4;"
        );
        // Unsigned writes keep zero extension at whole uses; signed reads are explicit.
        assert_eq!(
            run("VmValue count = 0;\nL_000004:\ncount = unchecked(as_u32(count) + 1U);\nNatives.Touch(count);\nif (as_u32(count) < 5U) goto L_000004;\nreturn as_i32(count) < as_i32(arg1) ? 1U : 0U;"),
            "uint count = 0;\nL_000004:\ncount = unchecked(count + 1U);\nNatives.Touch(count);\nif (count < 5U) goto L_000004;\nreturn unchecked((int)count) < as_i32(arg1) ? 1U : 0U;"
        );
        assert_eq!(
            run("VmValue total = 1;\ntotal = unchecked(as_i32(total) * 3);\nreturn Natives.Get(total, as_i32(total), as_u32(total));"),
            "int total = 1;\ntotal = unchecked(total * 3);\nreturn Natives.Get(total, total, unchecked((uint)total));"
        );
    }

    #[test]
    fn locals_only_read_as_32_bits_keep_exactly_those_bits() {
        assert_eq!(
            run("VmValue kind = load_i32(arg0, 0x10);\nif (as_i32(kind) == 1) return 1;\nif (as_i32(kind) == 2) return 2;\nif (as_i32(kind) == 3) return 3;\nkind = (ulong)as_u32(arg1);\nif (as_i32(kind) < 0) return 4;\nif (as_i32(kind) > 9) return 5;\nkind = default;\nreturn as_u32(kind) == 7U ? 1U : 0U;"),
            "int kind = as_i32(load_i32(arg0, 0x10));\nif (kind == 1) return 1;\nif (kind == 2) return 2;\nif (kind == 3) return 3;\nkind = as_i32(arg1);\nif (kind < 0) return 4;\nif (kind > 9) return 5;\nkind = default;\nreturn unchecked((uint)kind) == 7U ? 1U : 0U;"
        );
        assert_eq!(
            run("VmValue key = Natives.Get(arg0, arg1);\nswitch (as_u32(key))\n{\n    default:\n    {\n        break;\n    }\n}\nreturn as_u32(key) == as_u32(arg1) ? 1U : 0U;"),
            "uint key = as_u32(Natives.Get(arg0, arg1));\nswitch (key)\n{\n    default:\n    {\n        break;\n    }\n}\nreturn key == as_u32(arg1) ? 1U : 0U;"
        );
    }

    #[test]
    fn typed_locals_refuse_untyped_writes_wide_reads_and_escapes() {
        for source in [
            // One narrow read gains nothing; a whole read observes all 64 bits of an untyped write.
            "VmValue kind = load_i32(arg0, 0x10);\nreturn as_i32(kind) == 1 ? 1U : 0U;",
            "VmValue kind = load_i32(arg0, 0x10);\nNatives.Touch(as_i32(kind), as_i32(kind));\nreturn kind;",
            "VmValue kind = load_i32(arg0, 0x10);\nNatives.Touch(as_i32(kind), as_i32(kind), as_u64(kind));\nreturn 0;",
            // Mixed or unknown write types.
            "VmValue kind = 1;\nkind = unchecked(as_u32(kind) + 1U);\nkind = unchecked(as_i32(kind) - 1);\nreturn kind;",
            "VmValue kind = 1;\nkind = 0x80000000;\nkind = -1;\nreturn kind;",
            "VmValue kind = 1;\nkind = arg1;\nreturn kind;",
            // A 64-bit reading of an int local stays untyped.
            "VmValue bit = 0;\nbit = 2;\nreturn unchecked(as_u64(arg0) | as_u64(bit));",
            // By-reference, member, indexer, inference and operator contexts.
            "VmValue kind = 1;\nNatives.Fill(ref kind);\nreturn as_i32(kind) + as_i32(kind);",
            "VmValue kind = 1;\nNatives.Fill(Vm.Address(kind, 0));\nreturn as_i32(kind) + as_i32(kind);",
            "VmValue kind = 1;\nvar copy = kind;\nreturn as_i32(kind) + as_i32(kind);",
            "VmValue kind = 1;\nNatives.Touch(kind.Bits);\nreturn as_i32(kind) + as_i32(kind);",
            "VmValue kind = 1;\nNatives.Touch(nameof(kind));\nreturn as_i32(kind) + as_i32(kind);",
            "VmValue kind = 1;\nif (as_u32(arg0) != 0) kind = 2;\nreturn as_i32(kind) + as_i32(kind);",
            "VmValue kind = 1;\nkind += 2;\nreturn as_i32(kind) + as_i32(kind);",
            // No net gain: the other signedness or the converted writes would cost as much.
            "VmValue total = 1;\ntotal = unchecked(as_i32(total) * 3);\nreturn Natives.Get(total, as_u32(total));",
            "VmValue index = 0;\nL_000004:\nNatives.Touch(index);\nindex = unchecked(as_u32(index) + 1U);\nif (as_i32(index) < as_i32(arg1)) goto L_000004;\nreturn 0;",
            "VmValue kind = load_i32(arg0, 0x10);\nkind = (ulong)as_u32(arg1);\nreturn as_i32(kind) == as_i32(arg0) ? as_i32(kind) : 0;",
            "VmValue kind = load_i32(arg0, 0x10);\nreturn as_i32(kind) == 1 ? as_u32(kind) : 0U;",
            // Never read.
            "VmValue kind = 1;\nkind = 2;\nreturn 0;",
        ] {
            unchanged(source);
        }
        // Sibling declarations of one name are not analyzed.
        unchanged("if (as_u32(arg0) != 0)\n{\n    VmValue kind = 1;\n    return as_i32(kind) + as_i32(kind);\n}\nelse\n{\n    VmValue kind = 2;\n    return as_i32(kind) + as_i32(kind);\n}");
    }

    const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using static Api;
public struct VmValue {
    public long Bits;
    public static implicit operator VmValue(int v) => new() { Bits = v };
    public static implicit operator VmValue(uint v) => new() { Bits = v };
    public static implicit operator VmValue(long v) => new() { Bits = v };
    public static implicit operator VmValue(ulong v) => new() { Bits = unchecked((long)v) };
    public VmValue Advance() { Bits = unchecked(Bits + 1); Rt.Effect("advance:" + Bits); return unchecked(Bits * 7); }
}
public class VmValues {
    private readonly VmValue[] values;
    public VmValues(params VmValue[] values) { this.values = values; Rt.Effect("values:" + values.Length); }
    public VmValue this[int index] { get { Rt.Effect("index:" + index); return values[index]; } }
}
public static class Rt {
    public static List<string> Trace = new();
    public static long[] Memory = new long[32];
    public static int FailAt, Next, Length;
    public static void Reset(int failAt, long arg1) {
        Trace.Clear(); FailAt = failAt; Next = 0;
        for (int i = 0; i < Memory.Length; i++) Memory[i] = unchecked(i * 0x100000007L - 3);
        Length = arg1 == 0x80000000L ? -5 : (int)(arg1 & 7);
    }
    // Every observable step is recorded; step FailAt throws, so each fault position is exercised.
    // The trace is bounded so that no generated loop can run or allocate without limit.
    public static void Effect(string what) { Trace.Add(what); if (Trace.Count == FailAt) throw new Exception("fault@" + what); if (Trace.Count > 2000) throw new Exception("fuel"); }
    public static int Cell(VmValue address, ulong offset) {
        long cell = unchecked(address.Bits + (long)offset) / 8;
        if (address.Bits == 0 || cell < 0 || cell >= Memory.Length) throw new Exception("badptr:" + address.Bits);
        return (int)cell;
    }
}
public static class Api {
    public static int as_i32(VmValue v) => unchecked((int)v.Bits);
    public static uint as_u32(VmValue v) => unchecked((uint)v.Bits);
    public static long as_i64(VmValue v) => v.Bits;
    public static ulong as_u64(VmValue v) => unchecked((ulong)v.Bits);
    public static VmValue load_i32(VmValue a, ulong o) { Rt.Effect("load32:" + a.Bits + ":" + o); return unchecked((int)Rt.Memory[Rt.Cell(a, o)]); }
    public static VmValue load_u64(VmValue a, ulong o) { Rt.Effect("load64:" + a.Bits + ":" + o); return Rt.Memory[Rt.Cell(a, o)]; }
    public static void store_i32(VmValue a, ulong o, VmValue v) { Rt.Effect("store32:" + a.Bits + ":" + o + ":" + v.Bits); Rt.Memory[Rt.Cell(a, o)] = unchecked((int)v.Bits); }
    public static void store_u64(VmValue a, ulong o, VmValue v) { Rt.Effect("store64:" + a.Bits + ":" + o + ":" + v.Bits); Rt.Memory[Rt.Cell(a, o)] = v.Bits; }
    public static VmValue byte_offset(VmValue a, ulong o) { Rt.Effect("offset:" + a.Bits); return unchecked(a.Bits + (long)o); }
}
public static class Vm {
    public static VmValues Script(uint program, int pc, int returns, params VmValue[] args) {
        long sum = pc; foreach (var arg in args) sum = unchecked(sum * 31 + arg.Bits);
        Rt.Effect("script:" + sum); Rt.Memory[1] = sum;
        return new VmValues(sum, unchecked(sum + 1));
    }
}
public static class Natives {
    private static long Mix(string name, VmValue[] args) {
        long sum = Rt.Memory[1]; foreach (var arg in args) sum = unchecked(sum * 131 + arg.Bits);
        Rt.Effect(name + ":" + sum); return sum;
    }
    public static VmValue Get(params VmValue[] args) => Mix("get", args);
    public static VmValue Set(params VmValue[] args) { long sum = Mix("set", args); Rt.Memory[2] = sum; Rt.Memory[1] = unchecked(sum ^ 5); return sum; }
    public static void Touch(params VmValue[] args) { long sum = Mix("touch", args); Rt.Memory[1] = unchecked(Rt.Memory[1] + 1); Rt.Memory[2] = sum; }
    public static VmValue Next() { Rt.Effect("next"); return ++Rt.Next; }
    public static VmValue Copy(VmValue value) { Rt.Effect("copy:" + value.Bits); return value; }
}
public static class Arrays {
    public static VmValue Length(VmValue array) { Rt.Effect("length"); return Rt.Length; }
    // Records all 64 bits of the index it receives; one element shortens the array mid-loop.
    public static VmValue GetInt32(VmValue array, VmValue index) {
        Rt.Effect("element:" + index.Bits);
        if (index.Bits == 4) Rt.Length = 5;
        return unchecked(index.Bits * 3 + array.Bits);
    }
}
public static class Hashes { public const ulong Key = 0xFFFFFFFF9CD60FD8UL; public const ulong Small = 0x12345678UL; }
// A ref-returning member: evaluated before the assigned expression, unlike a set accessor.
public sealed class TracedSlot {
    private VmValue value;
    public ref VmValue Word0 { get { Rt.Effect("slotref"); return ref value; } }
}
public sealed class Object_A {
    private long kind = 0x1F0000002L;
    public static Object_A Create() { Rt.Effect("create"); return new Object_A(); }
    public static implicit operator VmValue(Object_A view) => 99;
    public VmValue KindHash { get { Rt.Effect("kind:" + kind); return kind; } }
    public VmValue I32_08 { set { Rt.Effect("set08:" + value.Bits); kind = unchecked(kind + (int)value.Bits); } }
    public VmValue REF_10 { set { Rt.Effect("set10:" + value.Bits); kind = unchecked(kind ^ value.Bits); } }
    public VmValue Read(params VmValue[] args) { long sum = kind; foreach (var arg in args) sum = unchecked(sum * 17 + arg.Bits); Rt.Effect("read:" + sum); return sum; }
}
"#;

    /// Statements that exercise each rewrite at sign boundaries, faults and memory changes.
    const CASES: &[&str] = &[
        "VmValue v_000001_0 = load_i32(arg0, 0x8);\nVmValue v_000002_0 = load_u64(arg1, 0x10);\nreturn Natives.Get(v_000001_0, v_000002_0);",
        "VmValue v_000001_0 = load_i32(arg0, 0x8);\nVmValue v_000002_0 = load_u64(arg1, 0x10);\nreturn Natives.Get(v_000002_0, v_000001_0);",
        "VmValue v_000001_0 = load_i32(arg0, 0x8);\nNatives.Touch(arg1);\nVmValue v_000002_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(v_000001_0, v_000002_0);",
        "VmValue v_000001_0 = load_u64(arg0, 0x10);\nVmValue v_000002_0 = load_i32(arg0, 0x8);\nVmValue v_000003_1 = byte_offset(arg0, 0x18);\nVmValue v_000004_0 = Vm.Script(0x36E7F7BDU, 0x02AFE0, 1, v_000001_0, arg1, v_000002_0, arg0, v_000003_1)[1] /* func_02AFE0 */;\nreturn v_000004_0;",
        "var view = Object_A.Create();\nVmValue v_000001_0 = view.KindHash;\nVmValue v_000002_0 = load_u64(arg0, 0x8);\nview.REF_10 = v_000002_0;\nVmValue v_000003_0 = view.KindHash;\nswitch (as_u32(v_000003_0))\n{\n    case 2U:\n    {\n        return v_000001_0;\n    }\n    default:\n    {\n        break;\n    }\n}\nVmValue v_000004_0 = view.Read(arg1);\nVmValue v_000005_0 = Natives.Get(arg0, v_000004_0);\nview.I32_08 = v_000005_0;\nreturn view.KindHash;",
        "VmValue v_000001_0 = unchecked((long)as_i32(Natives.Get(arg0, arg1)));\nVmValue v_000002_0 = (ulong)as_u32(Hashes.Key);\n_ = Natives.Set(arg0, v_000002_0, v_000001_0);\nVmValue v_000003_0 = Natives.Get(arg1);\nVmValue v_000004_0 = (ulong)as_u32(Hashes.Key);\nif (as_i32(v_000003_0) == as_i32(v_000004_0)) return 1;\nVmValue v_000005_0 = unchecked((long)as_i32(arg1));\nVmValue v_000006_0 = unchecked((ulong)as_i32(arg0));\nreturn Natives.Get(as_u32(v_000005_0), as_i32(v_000006_0), as_u32(v_000006_0) == as_u32(arg0) ? 1U : 0U);",
        "VmValue mask = arg0;\nVmValue v_000001_0 = unchecked(~as_u64(arg1));\nmask = unchecked(as_u64(mask) & as_u64(v_000001_0));\nVmValue v_000002_0 = unchecked(as_u32(load_i32(arg0, 0x20)) | as_u32(2));\nstore_i32(arg0, 0x20, v_000002_0);\nVmValue v_000003_0 = unchecked(as_u32(arg1) + 4294967295U);\nVmValue v_000004_0 = unchecked(as_i32(arg1) * 65537);\nreturn Natives.Get(mask, unchecked(as_u32(v_000003_0) * 2U), as_i32(v_000004_0), load_i32(arg0, 0x20));",
        "VmValue cell = arg1;\nVmValue v_000001_0 = cell.Advance();\nVmValue v_000002_0 = cell;\nVmValue v_000003_0 = Natives.Get(v_000002_0, v_000001_0);\nVmValue v_000004_0 = cell.Advance();\nreturn Natives.Get(cell, v_000004_0, v_000003_0);",
        "VmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_u32(arg1) != 0 && as_u32(v_000001_0) != 0) return 1;\nVmValue v_000002_0 = load_i32(arg0, 0x10);\nif (as_i32(v_000002_0) < 0) goto L_000009;\nVmValue v_000003_0 = Natives.Next();\nreturn v_000003_0;\nL_000009:\nVmValue v_000004_0 = Natives.Next();\nVmValue v_000005_0 = Natives.Next();\nreturn Natives.Get(v_000005_0, v_000004_0);",
        // Counted loops: dynamic bound, early exit, whole and narrowed counter uses.
        "VmValue source = Natives.Copy(arg0);\nVmValue index = 0;\nwhile (as_i32(Arrays.Length(source)) > as_i32(index))\n{\n    var item = Object_A.Create();\n    item.I32_08 = Arrays.GetInt32(source, index);\n    if (as_u32(index) == 6U)\n    {\n        break;\n    }\n    Natives.Touch(unchecked(as_u32(index) * 2147483649U), as_i32(index), as_u64(index));\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn Natives.Get(source);",
        "VmValue i = 2;\nwhile (as_i32(i) < 5)\n{\n    Natives.Touch(i);\n    i = unchecked(as_i32(i) + 1);\n}\nVmValue j = 2147483645U;\nwhile (as_i32(j) < as_i32(arg1))\n{\n    Natives.Touch(j, unchecked(as_u32(j) + 3U));\n    j = unchecked(as_u32(j) + 1U);\n}\nVmValue k = 2147483646;\nwhile (as_i32(k) < 2147483647)\n{\n    Natives.Touch(k);\n    k = unchecked(as_u32(k) + 1U);\n}\nreturn Natives.Next();",
        // Refused loop shapes still have to match.
        "VmValue index = 0;\nwhile (as_i32(Arrays.Length(arg0)) > as_i32(index))\n{\n    if (as_u32(index) == 1U)\n    {\n        index = unchecked(as_u32(index) + 2U);\n        continue;\n    }\n    Natives.Touch(index);\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn index;",
        // Typed scalars: wrapping counters, sign boundaries and whole-value uses.
        "VmValue count = 4294967293U;\nL_000004:\ncount = unchecked(as_u32(count) + 1U);\nNatives.Touch(count, as_i32(count));\nif (as_u32(count) != 2U) goto L_000004;\nreturn as_i32(count) < as_i32(arg1) ? 1U : 0U;",
        "VmValue total = 2147483647;\ntotal = unchecked(as_i32(total) + as_i32(arg1));\ntotal = unchecked(as_i32(total) * 3);\nreturn Natives.Get(total, as_u32(total), as_i32(total));",
        "VmValue index = default;\nVmValue source = Natives.Copy(arg0);\nif (as_u32(arg1) != 0)\n{\n    index = 0;\n    while (as_i32(Arrays.Length(source)) > as_i32(index))\n    {\n        Natives.Touch(index, Arrays.GetInt32(source, index));\n        index = unchecked(as_u32(index) + 1U);\n    }\n}\nindex = 1;\nwhile (as_i32(index) < 4)\n{\n    Natives.Touch(as_i32(index), as_u64(index));\n    index = unchecked(as_u32(index) + 1U);\n}\nreturn Natives.Get(source);",
        "VmValue kind = load_u64(arg0, 0x10);\nif (as_i32(kind) < 0) return 1;\nif (as_i32(kind) == 7) return 7;\nif (as_i32(kind) > 2147483646) return 2;\nkind = arg1;\nif (as_i32(kind) == -2147483648) return 3;\nif (as_i32(kind) < -1) return 4;\nreturn as_u32(kind) > 2147483647U ? Natives.Get(as_i32(kind)) : Natives.Get(as_i32(kind), 1);",
        "VmValue slot_4 = default;\nswitch (as_u32(arg1))\n{\n    case 1U:\n    {\n        slot_4 = 2;\n        break;\n    }\n    case 3U:\n    {\n        slot_4 = 2147483647;\n        break;\n    }\n    default:\n    {\n        break;\n    }\n}\nvar item = Object_A.Create();\nitem.I32_08 = slot_4;\nreturn slot_4;",
        "VmValue kind = load_u64(arg0, 0x10);\nif (as_i32(kind) < 0) return 1;\nif (as_u32(kind) > 2147483647U) return 2;\nkind = (ulong)as_u32(arg1);\nkind = unchecked(as_u32(kind) + 1U);\nif (as_i32(kind) == -2147483648) return 3;\nkind = arg1;\nreturn as_u32(kind) == 0U ? Natives.Get(as_i32(kind)) : Natives.Get(as_u32(kind), as_i32(kind));",
        "VmValue key = Natives.Get(arg0, arg1);\nswitch (as_u32(key))\n{\n    case 0U:\n    {\n        return 4;\n    }\n    default:\n    {\n        break;\n    }\n}\nreturn as_u32(key) == as_u32(arg1) ? 1U : unchecked(as_u32(key) >> 31);",
        "VmValue bit = 0;\nif (as_u32(arg1) == 1U)\n{\n    bit = 2;\n}\nreturn unchecked(as_u64(arg0) | as_u64(bit));",
        // Audit round 23, finding L1: operations that throw in a checked project.
        "VmValue v_000001_0 = (ulong)as_i32(arg0);\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Set(v_000002_0, v_000001_0);",
        "VmValue v_000001_0 = (ulong)as_i32(arg0);\nreturn unchecked(as_u64(v_000001_0) + 1UL);",
        "VmValue v_000001_0 = as_i32(arg0) + as_i32(arg1);\nreturn unchecked(as_i32(v_000001_0) * 2);",
        "VmValue v_000001_0 = as_i32(arg0) + 2147483647;\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Get(v_000002_0, v_000001_0);",
        "VmValue v_000001_0 = (ulong)as_i32(arg0);\nreturn unchecked(as_u32(Natives.Get(v_000001_0)) + 1U);",
        "VmValue v_000001_0 = (int)as_u32(arg0);\nVmValue v_000002_0 = load_i32(arg1, 0x8);\nreturn Natives.Get(v_000002_0, v_000001_0);",
        "VmValue v_000001_0 = as_u32(arg0) * 65537U;\nVmValue v_000002_0 = Natives.Set(arg1);\nstore_u64(arg0, 0x8, Natives.Get(v_000002_0, v_000001_0));\nreturn 0;",
        "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(as_i32(arg1) + 2147483647, v_000001_0);",
        "VmValue v_000001_0 = load_i32(arg0, 0x8);\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Get((int)as_u32(arg1), v_000001_0, unchecked(as_u32(arg1) * 3U), v_000002_0);",
        // L6: a removed round trip keeps the unchecked context of its argument.
        "VmValue v_000001_0 = unchecked(as_u32(arg0) - 1U);\nVmValue v_000002_0 = unchecked((long)as_i32(v_000001_0));\nreturn as_u32(v_000002_0);",
        "VmValue v_000001_0 = unchecked(as_u32(arg0) - 1U);\nVmValue kind = unchecked((long)as_i32(v_000001_0));\nif (as_i32(kind) == 1) return 1;\nif (as_i32(kind) == 2) return 2;\nreturn as_i32(kind);",
        "VmValue v_000001_0 = unchecked(as_i32(arg0) * as_i32(arg1));\nVmValue v_000002_0 = unchecked(as_u32(v_000001_0) + 1U);\nVmValue v_000003_0 = unchecked((ulong)as_i32(v_000002_0));\nif (as_i32(v_000003_0) == as_i32(arg1))\n{\n    return 1;\n}\nreturn 0;",
        "VmValue v_000001_0 = unchecked((long)as_i32(as_u32(arg0) - 1U));\nreturn as_u32(v_000001_0);",
        // L2: writes nested in the consumer.
        "VmValue x = arg0;\nVmValue v_000001_0 = unchecked(as_u32(x) + 1U);\nreturn Natives.Get(x = arg1, v_000001_0);",
        "int sp = 0;\nVmValue v_000001_0 = unchecked((long)sp);\nreturn Natives.Get(sp++, v_000001_0, sp);",
        "VmValue x = arg0;\nVmValue v_000001_0 = x;\nreturn Natives.Get(x = Natives.Next(), v_000001_0);",
        "int n = 3;\nVmValue v_000001_0 = unchecked((long)n);\nreturn Natives.Get(n += as_i32(arg1), v_000001_0);",
        "VmValue x = arg0;\nVmValue v_000001_0 = unchecked(as_u32(x) + 1U);\nx = Natives.Get(v_000001_0, x);\nreturn x;",
        // L3: ref-returning member targets against set accessors.
        "var slot = new TracedSlot();\nVmValue v_000001_0 = Natives.Next();\nslot.Word0 = v_000001_0;\nVmValue v_000002_0 = (ulong)as_u32(arg0);\nslot.Word0 = v_000002_0;\nreturn slot.Word0;",
        "var view = Object_A.Create();\nVmValue v_000001_0 = Natives.Next();\nview.REF_10 = v_000001_0;\nVmValue v_000002_0 = load_i32(arg0, 0x8);\nview.I32_08 = v_000002_0;\nreturn view.KindHash;",
        // L4: parenthesized receivers.
        "VmValue cell = arg1;\nVmValue v_000001_0 = (cell).Advance();\nreturn Natives.Get(cell, v_000001_0);",
        "VmValue cell = arg1;\nVmValue v_000001_0 = unchecked(as_u64(cell) + 1UL);\nVmValue v_000002_0 = (cell).Advance();\nreturn Natives.Get(v_000002_0, v_000001_0);",
        "VmValue cell = arg1;\nVmValue v_000001_0 = unchecked(as_u64(cell) + 1UL);\nVmValue v_000002_0 = ((VmValue)cell).Advance();\nreturn Natives.Get(v_000002_0, v_000001_0, cell);",
        // L5: a labelled consumer runs more often than its declaration.
        "VmValue x = arg0;\nVmValue n = 0;\nVmValue v_000001_0 = unchecked(as_u32(x) + 1U);\nL_1: Natives.Touch(v_000001_0);\nx = unchecked(as_u32(x) * 3U);\nn = unchecked(as_u32(n) + 1U);\nif (as_u32(n) < 3U) goto L_1;\nreturn x;",
    ];

    fn generated(seed: u64) -> String {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xD1B5_4A32_D192_ED03);
        let mut next = |bound: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((state >> 33) as usize) % bound
        };
        let sources = [
            "load_i32(arg0, 0x8)",
            "load_u64(arg1, 0x10)",
            "Natives.Next()",
            "Natives.Get(arg0, arg1)",
            "(ulong)as_u32(Hashes.Key)",
            "unchecked(as_u32(arg1) + 1U)",
            "unchecked((long)as_i32(arg1))",
            "view.KindHash",
            "cell.Advance()",
            "cell",
            "byte_offset(arg0, 0x8)",
            "view.Read(cell)",
            "Vm.Script(7U, 0x000010, 1, arg1, cell)[0] /* func_000010 */",
        ];
        let consumers = [
            "return Natives.Get({0}, {1}, {2});",
            "return Natives.Get({2}, cell, {1}, total, {0});",
            "_ = Natives.Set({0}, cell, {1});\nreturn Natives.Get(cell, {2});",
            "if (as_i32({0}) == as_i32({1})) return {2};\nreturn 0;",
            "view.REF_10 = {0};\nreturn view.Read({1}, {2});",
            "store_i32(arg0, 0x20, {0});\nreturn Natives.Get(load_i32(arg0, 0x20), {1}, {2});",
            "return Natives.Get(Natives.Next(), {0}, {1}, {2});",
            "return Natives.Get(view.KindHash, {0}, {1}, {2});",
            "total = {0};\nreturn Natives.Get(total, {1}, {2});",
            "VmValue v_000090_0 = Natives.Get({0}, {1});\nreturn view.Read(as_u32(v_000090_0), {2});",
            "switch (as_u32({0}))\n{\n    case 2U:\n    {\n        return {1};\n    }\n    default:\n    {\n        return {2};\n    }\n}",
            "return Natives.Get(as_u32(arg1) != 0 ? 1U : 0U, {0}, as_u64({1}), unchecked(as_u32({2}) * 3U));",
            "cell = {0};\nNatives.Touch({1});\nreturn Natives.Get({2}, cell);",
        ];
        let mut text = String::from("var view = Object_A.Create();\nVmValue cell = arg1;\nVmValue total = arg0;\n");
        let mut names = Vec::new();
        for index in 0..3 {
            let mut source = sources[next(sources.len())].to_owned();
            if index > 0 && next(4) == 0 {
                source = format!("Natives.Get({}, {source})", names[index - 1]);
                names[index - 1] = "arg0".to_owned();
            }
            let name = format!("v_{:06X}_0", index + 1);
            text.push_str(&format!("VmValue {name} = {source};\n"));
            names.push(name);
        }
        for _ in 0..next(4) {
            let (a, b) = (next(3), next(3));
            names.swap(a, b);
        }
        // Occasionally reuse or drop a temporary so multi-use and unused shapes appear too.
        if next(6) == 0 {
            names[2] = names[0].clone();
        }
        let consumer = consumers[next(consumers.len())];
        text.push_str(&consumer.replace("{0}", &names[0]).replace("{1}", &names[1]).replace("{2}", &names[2]));
        text
    }

    /// One scalar with random typed and untyped writes, narrow, whole and wide reads.
    fn generated_scalar(seed: u64) -> String {
        let mut state = seed.wrapping_mul(0xA24B_AED4_963E_E407).wrapping_add(0x9FB2_1C65_1E98_DF25);
        let mut next = |bound: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((state >> 33) as usize) % bound
        };
        let typed = [
            [
                "0",
                "1",
                "2147483647",
                "default",
                "unchecked(as_i32(x) - 1)",
                "unchecked(as_i32(x) * 65537)",
                "unchecked(as_i32(arg1) + 2147483647)",
            ],
            [
                "0",
                "7",
                "4294967295U",
                "default",
                "unchecked(as_u32(x) + 1U)",
                "unchecked(as_u32(x) * 2147483649U)",
                "unchecked(as_u32(arg1) + 4294967295U)",
            ],
            [
                "load_i32(arg0, 0x8)",
                "arg1",
                "(ulong)as_u32(arg1)",
                "default",
                "unchecked(as_u32(x) + 1U)",
                "unchecked((long)as_i32(x))",
                "Natives.Get(arg0, x)",
            ],
        ];
        let reads = [
            "Natives.Touch(as_i32(x));",
            "Natives.Touch(as_u32(x));",
            "Natives.Touch(as_i32(x), as_u32(x));",
            "if (as_i32(x) < 0) Natives.Touch(1);",
            "if (as_u32(x) > 2147483647U) Natives.Touch(2);",
            "if (as_i32(x) == as_i32(arg1)) return as_u32(x);",
            "Natives.Touch(x);",
            "view.I32_08 = x;",
            "Natives.Touch(as_u64(x));",
            "Natives.Touch(unchecked(as_i32(x) * 3), unchecked(as_u32(x) >> 31));",
        ];
        // Mostly one write family; narrow reads dominate so both typing rules trigger often.
        let family = next(3);
        let pick = |index: usize, slot: usize| typed[if index % 7 == 6 { (family + 1) % 3 } else { family }][slot];
        let mut text = String::from("var view = Object_A.Create();\n");
        let initial = pick(next(40), next(4));
        text.push_str(&format!("VmValue x = {initial};\n"));
        for _ in 0..2 + next(5) {
            if next(3) == 0 {
                text.push_str(&format!("x = {};\n", pick(next(40), next(7))));
            } else {
                let limit = if next(4) == 0 { reads.len() } else { 6 };
                text.push_str(reads[next(limit)]);
                text.push('\n');
            }
        }
        text.push_str(
            ["return Natives.Get(as_i32(x), as_u32(x));", "return x;", "return as_i32(x);", "return as_u32(x);"]
                [next(4)],
        );
        text
    }

    /// Counted-loop shapes, including the ones the range proof must refuse.
    fn generated_loop(seed: u64) -> String {
        let mut state = seed.wrapping_mul(0xC2B2_AE3D_27D4_EB4F).wrapping_add(0x1656_67B1_9E37_79F9);
        let mut next = |bound: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((state >> 33) as usize) % bound
        };
        let (start, test) = match next(6) {
            0 => ("2147483645", "as_i32(index) < as_i32(arg1)"),
            1 => ("2147483645U", "as_i32(index) < 2147483647"),
            2 => ("1", "as_i32(index) < 7"),
            3 => ("0", "as_i32(index) <= 6"),
            4 => ("0", "as_u32(index) < 7U"),
            _ => ("0", "as_i32(Arrays.Length(source)) > as_i32(index)"),
        };
        let body = [
            "Natives.Touch(index);",
            "Natives.Touch(as_i32(index), as_u32(index), as_u64(index));",
            "view.I32_08 = Arrays.GetInt32(source, index);",
            "Natives.Touch(unchecked(as_u32(index) * 2147483649U));",
            "if (as_u32(index) == 5U)\n    {\n        break;\n    }",
            "if (as_i32(Natives.Next()) == 3) return index;",
            "if (as_u32(index) == 2U)\n    {\n        index = unchecked(as_u32(index) + 1U);\n        continue;\n    }",
            "if (as_u32(arg1) == 3U)\n    {\n        index = 6;\n    }",
        ];
        let mut text = String::from("var view = Object_A.Create();\nVmValue source = Natives.Copy(arg0);\n");
        let separate = next(3) == 0;
        if separate {
            text.push_str("VmValue index = default;\nNatives.Touch(arg1);\n");
        }
        for round in 0..1 + next(2) {
            text.push_str(&format!(
                "{}index = {start};\nwhile ({test})\n{{\n",
                if separate || round > 0 { "" } else { "VmValue " }
            ));
            for _ in 0..1 + next(3) {
                let limit = if next(5) == 0 { body.len() } else { 6 };
                text.push_str(&format!("    {}\n", body[next(limit)]));
            }
            text.push_str(if next(9) == 0 {
                "    index = unchecked(as_u32(index) + 2U);\n}\n"
            } else {
                "    index = unchecked(as_u32(index) + 1U);\n}\n"
            });
        }
        text.push_str(if next(6) == 0 { "return index;" } else { "return Natives.Get(source);" });
        text
    }

    #[test]
    fn export_compiled_late_value_cases() {
        let Ok(directory) = std::env::var("SC_LATE_VALUES_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>disable</Nullable><NoWarn>0162;0164;0168;0219;1717;8981</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut cases: Vec<String> = CASES.iter().map(|case| (*case).to_owned()).collect();
        let seeds = std::env::var("SC_LATE_VALUES_SEEDS").ok().and_then(|text| text.parse().ok()).unwrap_or(400);
        cases.extend((0..seeds).map(generated));
        cases.extend((0..seeds).map(generated_scalar));
        cases.extend((0..seeds / 2).map(generated_loop));
        let mut code = format!("{RUNTIME}\nstatic class Cases {{\n");
        let mut changed = 0;
        for (index, case) in cases.iter().enumerate() {
            let raw = frame(case, "VmValue");
            let late = recover(super::super::expr_prop::recover(raw.clone()));
            changed += usize::from(late != raw);
            for (name, lines) in [("Raw", &raw), ("Late", &late)] {
                code.push_str(&lines[1].replace("func_000000", &format!("{name}_{index}")));
                code.push('\n');
                code.push_str(&lines[2..].join("\n"));
            }
        }
        assert!(changed * 3 > cases.len(), "only {changed} of {} cases were rewritten", cases.len());
        code.push_str("}\nstatic class Program {\n    static string Run(Func<VmValue, VmValue, VmValue> body, long a, long b, int failAt) {\n        Rt.Reset(failAt, b);\n        string result;\n        try { result = \"ok:\" + body(a, b).Bits; } catch (Exception e) { result = \"throw:\" + e.Message; }\n        return result + \"|\" + string.Join(\",\", Rt.Trace) + \"|\" + string.Join(\",\", Rt.Memory) + \"|\" + Rt.Length;\n    }\n    static void Main() {\n        var bodies = new (Func<VmValue, VmValue, VmValue>, Func<VmValue, VmValue, VmValue>)[] {\n");
        for index in 0..cases.len() {
            code.push_str(&format!("            (Cases.Raw_{index}, Cases.Late_{index}),\n"));
        }
        code.push_str("        };\n        long[] first = { 0, 8, 16, 0x100000008L, -1, 0x7FFFFFFFL };\n        long[] second = { 0, 1, 3, 16, 6, -1, 0x7FFFFFFFL, 0x80000000L, 0x100000002L };\n        long count = 0;\n        for (int index = 0; index < bodies.Length; index++)\n            foreach (long a in first) foreach (long b in second)\n                for (int failAt = 0; failAt <= 14; failAt++) {\n                    string expected = Run(bodies[index].Item1, a, b, failAt), actual = Run(bodies[index].Item2, a, b, failAt);\n                    if (expected != actual) throw new Exception($\"case {index}, args {a}/{b}, fault {failAt}:\\n{expected}\\n{actual}\");\n                    count++;\n                }\n        Console.WriteLine($\"{count} raw/late executions matched (results, effect order, faults, memory) across {bodies.Length} cases.\");\n    }\n}\n");
        std::fs::write(directory.join("Check.cs"), code).unwrap();
        eprintln!("{changed} of {} exported cases were rewritten", cases.len());
    }
}
