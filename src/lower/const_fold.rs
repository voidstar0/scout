//! Literal-only integer normalization and constant edges in the flat listing.
//!
//! The four as_i32/as_u32/as_i64/as_u64 helpers interpret VmValue bits. Numeric C# literals
//! entering VmValue are sign-extended if signed and zero-extended if unsigned. This pass models
//! those conversions explicitly; it never evaluates floats, calls, field reads or named hashes.
use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::Range;

use super::stack_lift::tokens;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    I32,
    U32,
    I64,
    U64,
}

#[derive(Clone, Copy, Debug)]
struct Integer {
    bits: u64,
    kind: Kind,
}

impl Integer {
    fn value(self) -> i128 {
        match self.kind {
            Kind::I32 => (self.bits as u32 as i32) as i128,
            Kind::U32 => (self.bits as u32) as i128,
            Kind::I64 => (self.bits as i64) as i128,
            Kind::U64 => self.bits as i128,
        }
    }

    fn cast(self, kind: Kind) -> Self {
        let bits = match kind {
            Kind::I32 => (self.bits as u32 as i32 as i64) as u64,
            Kind::U32 => self.bits as u32 as u64,
            Kind::I64 | Kind::U64 => self.bits,
        };
        Self { bits, kind }
    }

    fn literal(self) -> String {
        match self.kind {
            Kind::I32 => (self.bits as u32 as i32).to_string(),
            Kind::I64 => format!("{}L", self.bits as i64),
            Kind::U32 if self.bits <= 0xffff => format!("{}U", self.bits),
            Kind::U32 => format!("0x{:X}U", self.bits),
            Kind::U64 if self.bits <= 0xffff => format!("{}UL", self.bits),
            Kind::U64 => format!("0x{:X}UL", self.bits),
        }
    }
}

fn outer_parentheses(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0;
    for c in inner.bytes() {
        match c {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    (depth == 0).then_some(inner.trim())
}

fn parse_integer(text: &str) -> Option<Integer> {
    let mut text = text.trim();
    for _ in 0..16 {
        if let Some(inner) = outer_parentheses(text) {
            text = inner;
        } else {
            break;
        }
    }
    let (negative, magnitude) =
        text.strip_prefix('-').map_or((false, text.strip_prefix('+').unwrap_or(text)), |s| (true, s));
    let magnitude = magnitude.trim_start();
    let lower = magnitude.to_ascii_lowercase();
    let (suffix, digits) = if lower.ends_with("ul") || lower.ends_with("lu") {
        ("ul", &magnitude[..magnitude.len() - 2])
    } else if lower.ends_with('u') {
        ("u", &magnitude[..magnitude.len() - 1])
    } else if lower.ends_with('l') {
        ("l", &magnitude[..magnitude.len() - 1])
    } else {
        ("", magnitude)
    };
    let (hex, digits) =
        digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")).map_or((false, digits), |s| (true, s));
    if digits.is_empty() || !digits.bytes().all(|b| if hex { b.is_ascii_hexdigit() } else { b.is_ascii_digit() }) {
        return None;
    }
    let value = u64::from_str_radix(digits, if hex { 16 } else { 10 }).ok()?;
    if negative {
        // Unary minus on ulong is invalid. C# admits the decimal signed-minimum literal as a
        // special case, but not the equivalent negative hex/unsigned-long spelling.
        if suffix == "ul"
            || (suffix == "u" && value > u32::MAX as u64)
            || value > 1u64 << 63
            || (value == 1u64 << 63 && (hex || suffix == "u"))
        {
            return None;
        }
        let kind = if suffix.is_empty() && value <= i32::MAX as u64 + u64::from(!hex) { Kind::I32 } else { Kind::I64 };
        return Some(Integer { bits: value.wrapping_neg(), kind });
    }
    let kind = match suffix {
        "ul" => Kind::U64,
        "u" if value <= u32::MAX as u64 => Kind::U32,
        "u" => Kind::U64,
        "l" if value <= i64::MAX as u64 => Kind::I64,
        "l" => Kind::U64,
        _ if value <= i32::MAX as u64 => Kind::I32,
        _ if value <= u32::MAX as u64 => Kind::U32,
        _ if value <= i64::MAX as u64 => Kind::I64,
        _ => Kind::U64,
    };
    Some(Integer { bits: value, kind })
}

fn member(line: &str, range: &Range<usize>) -> bool {
    line[..range.start].trim_end().ends_with(['.', '@', ':'])
}

fn code_mask(text: &str) -> Vec<u8> {
    let bytes = text.as_bytes();
    let mut mask = bytes.to_vec();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        if bytes[i..].starts_with(b"//") {
            mask[i..].fill(b' ');
            break;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            mask[start..i].fill(b' ');
        } else if matches!(bytes[i], b'"' | b'\'') {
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
            mask[start..i].fill(b' ');
        } else {
            i += 1;
        }
    }
    mask
}

fn matching_close(mask: &[u8], open: usize) -> Option<usize> {
    let mut depth = 1;
    for (offset, &c) in mask[open + 1..].iter().enumerate() {
        match c {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(open + 1 + offset);
        }
    }
    None
}

/// Replacing runtime operands with constants can change C# numeric promotion as well as cause
/// compile-time division/overflow errors. Leave binary arithmetic dynamic; permit unary/cast
/// contexts only inside their explicit unchecked region. Comparisons keep their Boolean type.
fn safe_constant_context(line: &str, mask: &[u8], candidate: Range<usize>) -> bool {
    let mut operations = Vec::new();
    for (i, &c) in mask.iter().enumerate() {
        if matches!(c, b'/' | b'%' | b'*' | b'^') {
            return false;
        }
        if matches!(c, b'&' | b'|') && mask.get(i.wrapping_sub(1)) != Some(&c) && mask.get(i + 1) != Some(&c) {
            return false;
        }
        if matches!(c, b'<' | b'>') && mask.get(i + 1) == Some(&c) {
            return false;
        }
        if matches!(c, b'+' | b'-') {
            let next = mask[i + 1..].iter().find(|b| !b.is_ascii_whitespace());
            let previous = mask[..i].iter().rev().find(|b| !b.is_ascii_whitespace());
            let unary = previous.is_none_or(|&b| {
                matches!(
                    b,
                    b'(' | b'['
                        | b','
                        | b'='
                        | b'<'
                        | b'>'
                        | b'!'
                        | b'?'
                        | b':'
                        | b'+'
                        | b'-'
                        | b'*'
                        | b'/'
                        | b'%'
                        | b'&'
                        | b'|'
                        | b'^'
                )
            });
            if !unary {
                return false;
            }
            if !next.is_some_and(|b| b.is_ascii_digit()) {
                operations.push(i);
            }
        }
        if [b"(int)".as_slice(), b"(uint)", b"(long)", b"(ulong)", b"(short)", b"(ushort)", b"(byte)", b"(sbyte)"]
            .iter()
            .any(|cast| mask[i..].starts_with(cast))
        {
            operations.push(i);
        }
    }
    if operations.is_empty() {
        return true;
    }
    for token in tokens(line) {
        if &line[token.clone()] != "unchecked" || member(line, &token) {
            continue;
        }
        let gap = line[token.end..].len() - line[token.end..].trim_start().len();
        let open = token.end + gap;
        if mask.get(open) != Some(&b'(') {
            continue;
        }
        if let Some(close) = matching_close(mask, open) {
            if open < candidate.start
                && close >= candidate.end
                && operations.iter().all(|&position| open < position && position < close)
            {
                return true;
            }
        }
    }
    false
}

fn integer_helper(name: &str) -> Option<Kind> {
    match name {
        "as_i32" => Some(Kind::I32),
        "as_u32" => Some(Kind::U32),
        "as_i64" => Some(Kind::I64),
        "as_u64" => Some(Kind::U64),
        _ => None,
    }
}

fn significant_hex(text: &str, value: Integer) -> bool {
    let mut text = text.trim();
    while let Some(inner) = outer_parentheses(text) {
        text = inner;
    }
    let negative = text.starts_with('-');
    let digits = text.strip_prefix('-').or_else(|| text.strip_prefix('+')).unwrap_or(text).trim_start();
    (digits.starts_with("0x") || digits.starts_with("0X"))
        && (if negative { value.bits.wrapping_neg() } else { value.bits }) >= 0x10000
}

/// Keep a searchable source bit pattern when a helper is an operand of a comparison. Expand
/// only redundant parentheses and known integer-helper chains; arbitrary calls are opaque.
fn comparison_operand(mask: &[u8], mut span: Range<usize>) -> bool {
    loop {
        let left = mask[..span.start].iter().rposition(|b| !b.is_ascii_whitespace());
        let right = mask[span.end..].iter().position(|b| !b.is_ascii_whitespace()).map(|i| span.end + i);
        if left.is_some_and(|i| matches!(mask[i], b'=' | b'<' | b'>'))
            || right.is_some_and(|i| {
                matches!(mask[i], b'<' | b'>') || mask[i..].starts_with(b"==") || mask[i..].starts_with(b"!=")
            })
        {
            // A single assignment '=' is not a comparison operator.
            if left.is_some_and(|i| mask[i] == b'=' && (i == 0 || !matches!(mask[i - 1], b'=' | b'!' | b'<' | b'>')))
                && !right.is_some_and(|i| {
                    matches!(mask[i], b'<' | b'>') || mask[i..].starts_with(b"==") || mask[i..].starts_with(b"!=")
                })
            {
                return false;
            }
            return true;
        }
        let (Some(open), Some(close)) = (left, right) else {
            return false;
        };
        if mask[open] != b'(' || mask[close] != b')' {
            return false;
        }
        let name_end = mask[..open].iter().rposition(|b| !b.is_ascii_whitespace()).map_or(0, |i| i + 1);
        let mut name_start = name_end;
        while name_start > 0 && (mask[name_start - 1].is_ascii_alphanumeric() || mask[name_start - 1] == b'_') {
            name_start -= 1;
        }
        if name_start < name_end {
            let name = std::str::from_utf8(&mask[name_start..name_end]).unwrap_or("");
            if integer_helper(name).is_none()
                || mask[..name_start]
                    .iter()
                    .rfind(|b| !b.is_ascii_whitespace())
                    .is_some_and(|&b| matches!(b, b'.' | b'@' | b':'))
            {
                return false;
            }
            span = name_start..close + 1;
        } else {
            span = open..close + 1;
        }
    }
}

/// Evaluate a known literal helper chain without changing its displayed spelling. This keeps
/// constant branch folding independent from the presentation guard for large hexadecimal keys.
fn constant_integer(text: &str, depth: usize) -> Option<Integer> {
    if depth > 16 {
        return None;
    }
    let mut text = text.trim();
    while let Some(inner) = outer_parentheses(text) {
        text = inner;
    }
    if let Some(value) = parse_integer(text) {
        return Some(value);
    }
    let (name, arguments) = text.split_once('(')?;
    let kind = integer_helper(name.trim())?;
    let argument = arguments.strip_suffix(')')?;
    Some(constant_integer(argument, depth + 1)?.cast(kind))
}

fn normalize_line(line: &str) -> String {
    let mut output = line.to_owned();
    // Inner conversions become literal inputs to the next iteration. Each successful iteration
    // removes at least one helper call, so deeply nested/unfamiliar input remains bounded.
    for _ in 0..16 {
        let before = output.clone();
        let parts = tokens(&before);
        let mask = code_mask(&before);
        for (index, range) in parts.iter().enumerate().rev() {
            if member(&before, range) || (index > 0 && &before[parts[index - 1].clone()] == "new") {
                continue;
            }
            let Some(kind) = integer_helper(&before[range.clone()]) else {
                continue;
            };
            let tail = &before[range.end..];
            let gap = tail.len() - tail.trim_start().len();
            if !tail[gap..].starts_with('(') {
                continue;
            }
            let open = range.end + gap;
            let Some(close) = matching_close(&mask, open) else {
                continue;
            };
            if !safe_constant_context(&before, &mask, range.start..close) {
                continue;
            }
            let Some(value) = parse_integer(&before[open + 1..close]) else {
                continue;
            };
            if significant_hex(&before[open + 1..close], value) && comparison_operand(&mask, range.start..close + 1) {
                continue;
            }
            let mut literal = value.cast(kind).literal();
            if (literal.starts_with('-') && before[..range.start].ends_with('-'))
                || before[close + 1..].trim_start().starts_with('.')
            {
                literal = format!("({literal})");
            }
            output.replace_range(range.start..close + 1, &literal);
        }
        if output == before {
            break;
        }
    }
    output
}

fn constant_condition(text: &str) -> Option<bool> {
    let mut text = text.trim();
    while let Some(inner) = outer_parentheses(text) {
        text = inner;
    }
    match text {
        "true" => return Some(true),
        "false" => return Some(false),
        _ => {}
    }
    let mut depth = 0;
    let mut comparison = None;
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            if matches!(bytes[i], b'&' | b'|' | b'?') {
                return None;
            }
            if let Some(operator) = ["==", "!=", "<=", ">=", "<", ">"]
                .into_iter()
                .find(|operator| bytes[i..].starts_with(operator.as_bytes()))
            {
                if comparison.is_some() {
                    return None;
                }
                comparison = Some((i, operator));
                i += operator.len();
                continue;
            }
        }
        i += 1;
    }
    let (at, operator) = comparison?;
    let lhs = constant_integer(&text[..at], 0)?;
    let rhs = constant_integer(&text[at + operator.len()..], 0)?;
    // C# has no binary promotion between ulong and a negative signed value. Leave invalid or
    // ambiguous mixed-sign spellings untouched rather than making them appear valid.
    if (lhs.kind == Kind::U64 && rhs.value() < 0) || (rhs.kind == Kind::U64 && lhs.value() < 0) {
        return None;
    }
    Some(match operator {
        "==" => lhs.value() == rhs.value(),
        "!=" => lhs.value() != rhs.value(),
        "<" => lhs.value() < rhs.value(),
        ">" => lhs.value() > rhs.value(),
        "<=" => lhs.value() <= rhs.value(),
        ">=" => lhs.value() >= rhs.value(),
        _ => unreachable!(),
    })
}

fn fold_branch(line: String) -> String {
    let text = line.trim();
    let Some((condition, target)) = text.strip_prefix("if (").and_then(|s| s.rsplit_once(") goto ")) else {
        return line;
    };
    let Some(target) = target
        .strip_suffix(';')
        .filter(|t| t.starts_with("L_") && t.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
    else {
        return line;
    };
    match constant_condition(condition) {
        Some(false) => String::new(),
        Some(true) => format!("{}goto {target};", &line[..line.len() - line.trim_start().len()]),
        None => line,
    }
}

fn declaration(line: &str) -> Option<&str> {
    let text = line.trim().strip_prefix("ref ").unwrap_or(line.trim());
    let left = text.split_once(" = ").map_or_else(|| text.strip_suffix(';'), |(lhs, _)| Some(lhs))?;
    let (kind, name) = left.rsplit_once(' ')?;
    (matches!(kind, "VmValue" | "VmValues" | "int" | "uint" | "long" | "ulong" | "float" | "double" | "bool" | "var")
        || kind.ends_with("[]"))
    .then_some(name)
}

fn reachable(lines: &[String]) -> Option<Vec<bool>> {
    if lines.iter().any(|line| {
        let text = line.trim_start();
        text.starts_with("Unresolved(") || text.starts_with("switch (")
    }) {
        return None;
    }
    let labels: HashMap<_, _> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, line)| {
            let name = line.trim().strip_suffix(':')?;
            name.starts_with("L_").then_some((name.to_owned(), i))
        })
        .collect();
    let mut successors = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let text = line.trim_start();
        let parts = tokens(line);
        let branch = parts.windows(2).find(|pair| &line[pair[0].clone()] == "goto");
        // This pass expects the flat emitter. An already-structured conditional needs a different CFG.
        if (text.starts_with("if (") && branch.is_none())
            || text.starts_with("while (")
            || text == "do"
            || text == "else"
        {
            return None;
        }
        let mut next = Vec::new();
        if let Some(pair) = branch {
            next.push(*labels.get(&line[pair[1].clone()])?);
        }
        if index + 1 < lines.len()
            && !text.starts_with("goto ")
            && !super::stack_lift::begins_with_keyword(text, "return")
            && !text.starts_with("throw ")
        {
            next.push(index + 1);
        }
        successors.push(next);
    }
    let mut live = vec![false; lines.len()];
    if lines.is_empty() {
        return Some(live);
    }
    let mut work = VecDeque::from([0]);
    live[0] = true;
    while let Some(index) = work.pop_front() {
        for &next in &successors[index] {
            if !live[next] {
                live[next] = true;
                work.push_back(next);
            }
        }
    }
    Some(live)
}

fn remove_unreachable(lines: Vec<String>) -> Vec<String> {
    let Some(live) = reachable(&lines) else {
        return lines;
    };
    let declarations: HashMap<_, _> =
        lines.iter().enumerate().filter_map(|(i, line)| declaration(line).map(|name| (name.to_owned(), i))).collect();
    let mut needed = HashSet::new();
    let mut work = VecDeque::new();
    for (index, line) in lines.iter().enumerate() {
        if live[index] {
            for range in tokens(line) {
                if needed.insert(line[range.clone()].to_owned()) {
                    work.push_back(line[range].to_owned());
                }
            }
        }
    }
    // A retained declaration can itself need an earlier declaration, even when neither executes.
    while let Some(name) = work.pop_front() {
        if let Some(&index) = declarations.get(&name).filter(|&&i| !live[i]) {
            for range in tokens(&lines[index]) {
                if needed.insert(lines[index][range.clone()].to_owned()) {
                    work.push_back(lines[index][range].to_owned());
                }
            }
        }
    }
    lines
        .into_iter()
        .enumerate()
        .filter_map(|(i, line)| {
            let text = line.trim();
            let keep = live[i]
                || !text.ends_with(';')
                || text.starts_with("//")
                || declaration(&line).is_some_and(|name| needed.contains(name));
            keep.then_some(line)
        })
        .collect()
}

pub(super) fn simplify(lines: Vec<String>) -> Vec<String> {
    let lines =
        lines.into_iter().map(|line| fold_branch(normalize_line(&line))).filter(|line| !line.is_empty()).collect();
    remove_unreachable(lines)
}

/// Equality of a signed 32-bit interpretation depends only on its 32 bits. Recover the
/// ordinary unsigned mask predicate without changing the single evaluation of its operand.
/// Ordering comparisons and arithmetic contexts deliberately keep their original conversions.
pub(super) fn simplify_bit_tests(lines: Vec<String>) -> Vec<String> {
    lines.into_iter().map(|line| bit_test_line(&line)).collect()
}

fn exact_call<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    outer_parentheses(text.strip_prefix(name)?)
}

fn bit_test_line(line: &str) -> String {
    // The generated subset has ordinary strings only; do not interpret unfamiliar quote rules.
    if line.contains("@\"") || line.contains("\"\"\"") {
        return line.to_owned();
    }
    let mask = code_mask(line);
    let mut replacements = Vec::new();
    for range in tokens(line) {
        if &line[range.clone()] != "as_i32" || member(line, &range) || mask[range.start] == b' ' {
            continue;
        }
        let prefix = line[..range.start].trim_end();
        if !prefix.is_empty()
            && !prefix.ends_with('(')
            && !prefix.ends_with("return")
            && !prefix.ends_with("=>")
            && !prefix.ends_with("&&")
            && !prefix.ends_with("||")
            && !(prefix.ends_with(" =") || prefix == "=")
        {
            continue;
        }
        if mask.get(range.end) != Some(&b'(') {
            continue;
        }
        let Some(close) = matching_close(&mask, range.end) else { continue };
        let Some(inner) = exact_call(&line[range.end + 1..close], "unchecked") else { continue };
        let Some(left_open) = inner.strip_prefix("as_u32(") else { continue };
        let inner_mask = code_mask(inner);
        let Some(left_close) = matching_close(&inner_mask, 6) else { continue };
        let operand = &left_open[..left_close - 7];
        let Some(literal) = inner[left_close + 1..].strip_prefix(" & ").and_then(|s| exact_call(s, "as_u32")) else {
            continue;
        };
        let Some(bits) = parse_integer(literal).map(|n| n.cast(Kind::U32)) else { continue };
        let tail = &line[close + 1..];
        let (comparison, tail) = if let Some(t) = tail.strip_prefix(" == ") {
            ("==", t)
        } else if let Some(t) = tail.strip_prefix(" != ") {
            ("!=", t)
        } else {
            continue;
        };
        let start = line.len() - tail.len();
        let (expected, length) = if tail.starts_with("as_i32(") {
            let Some(end) = matching_close(&mask, start + 6) else { continue };
            let Some(n) = parse_integer(&line[start + 7..end]) else { continue };
            (n.cast(Kind::I32), end + 1 - start)
        } else {
            let length = tail.bytes().take_while(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-')).count();
            let Some(n) = parse_integer(&tail[..length]) else { continue };
            if n.kind != Kind::I32 {
                continue;
            }
            (n, length)
        };
        // A following arithmetic/member operator would make this only part of the RHS.
        let rest = tail[length..].trim_start();
        if !rest.is_empty()
            && !rest.starts_with([')', ';', ',', '?', ':', '}'])
            && !rest.starts_with("&&")
            && !rest.starts_with("||")
        {
            continue;
        }
        let expected = expected.cast(Kind::U32);
        replacements.push((
            range.start..start + length,
            format!("unchecked(as_u32({operand}) & {}) {comparison} {}", bits.literal(), expected.literal()),
        ));
    }
    let mut out = line.to_owned();
    let mut boundary = line.len();
    for (range, replacement) in replacements.into_iter().rev() {
        if range.end <= boundary {
            out.replace_range(range.clone(), &replacement);
            boundary = range.start;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(text: &str) -> String {
        simplify(text.lines().map(str::to_owned).collect()).join("\n")
    }

    #[test]
    fn bit_equalities_keep_width_and_one_operand_evaluation() {
        for (raw, expected) in [
            (
                "return as_i32(unchecked(as_u32(Tick(x)) & as_u32(4))) != 4;",
                "return unchecked(as_u32(Tick(x)) & 4U) != 4U;",
            ),
            (
                "if (as_i32(unchecked(as_u32(Tick(x)) & as_u32(0xFFFFFFFF80000000UL))) == -2147483648)",
                "if (unchecked(as_u32(Tick(x)) & 0x80000000U) == 0x80000000U)",
            ),
            (
                "return as_i32(unchecked(as_u32(x) & as_u32(-1))) == as_i32(0xFFFFFFFFU);",
                "return unchecked(as_u32(x) & 0xFFFFFFFFU) == 0xFFFFFFFFU;",
            ),
        ] {
            assert_eq!(bit_test_line(raw), expected);
        }
        for raw in [
            "return -as_i32(unchecked(as_u32(x) & as_u32(4))) == 4;",
            "return 2 + as_i32(unchecked(as_u32(x) & as_u32(4))) == 4;",
            "return as_i32(unchecked(as_u32(x) & as_u32(4))) == 4 + 1;",
            "return as_i32(unchecked(as_u32(x) & as_u32(4))) == 0xFFFFFFFFU;",
            "return as_i32(unchecked(as_u32(x) & as_u32(Tick(x)))) == 4;",
            "return as_i32(unchecked(as_u32(x) & as_u32(4))) > 4;",
            "return Other.as_i32(unchecked(as_u32(x) & as_u32(4))) == 4;",
            "string x = \"as_i32(unchecked(as_u32(x) & as_u32(4))) == 4\";",
            "// as_i32(unchecked(as_u32(x) & as_u32(4))) == 4;",
        ] {
            assert_eq!(bit_test_line(raw), raw);
        }
    }

    #[test]
    fn export_bit_test_regressions() {
        let Ok(directory) = std::env::var("SC_BIT_TEST_DIR") else { return };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><CheckForOverflowUnderflow>true</CheckForOverflowUnderflow></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut source = r#"using System;
using System.Collections.Generic;
struct VmValue { public ulong Bits; public static implicit operator VmValue(int x)=>new(){Bits=unchecked((ulong)(long)x)}; public static implicit operator VmValue(uint x)=>new(){Bits=x}; public static implicit operator VmValue(long x)=>new(){Bits=unchecked((ulong)x)}; public static implicit operator VmValue(ulong x)=>new(){Bits=x}; }
class Check {
static int calls, fail; static List<ulong> trace=new();
static uint as_u32(VmValue x)=>unchecked((uint)x.Bits); static int as_i32(VmValue x)=>unchecked((int)x.Bits);
static ulong as_u64(VmValue x)=>x.Bits;
static VmValue Tick(VmValue x) {trace.Add(x.Bits); if(++calls==fail) throw new Exception("operand"); return x;}
static string Observe(Func<bool> f,int mode) {calls=0;fail=mode;trace.Clear();string value;try{value=f().ToString();}catch(Exception e){value=e.GetType().Name+":"+e.Message;}return value+":"+string.Join(",",trace);}
"#.to_owned();
        let mut bodies = Vec::new();
        for mask in ["0", "1", "4", "0x20UL", "0x80000000U", "-1", "0xFFFFFFFF00000000UL"] {
            for expected in ["0", "1", "4", "-1", "-2147483648", "as_i32(0xFFFFFFFFU)"] {
                for comparison in ["==", "!="] {
                    bodies.push(format!(
                        "return as_i32(unchecked(as_u32(Tick(x)) & as_u32({mask}))) {comparison} {expected};"
                    ));
                }
            }
        }
        bodies.push("return as_i32(unchecked(as_u32(Tick(x)) & as_u32(4))) == 4 && as_i32(unchecked(as_u32(Tick(x)) & as_u32(32))) != 32;".into());
        bodies.push("return as_i32(unchecked(as_u32(Tick(x)) & as_u32(4))) != 4 || as_i32(unchecked(as_u32(Tick(x)) & as_u32(32))) == 32;".into());
        bodies.push("return unchecked(-as_i32(unchecked(as_u32(Tick(x)) & as_u32(-1)))) == 4;".into());
        bodies.push("return as_i32(unchecked(as_u32(Tick(x)) & as_u32(-1))) == 0xFFFFFFFFU;".into());
        for operand in
            ["as_u64(Tick(x)) + 1UL", "(uint)as_u64(Tick(x))", "-as_i32(Tick(x))", "checked(as_i32(Tick(x)) + 1)"]
        {
            bodies.push(format!("return as_i32(unchecked(as_u32({operand}) & as_u32(-1))) == 0;"));
        }
        for (i, body) in bodies.iter().enumerate() {
            source.push_str(&format!(
                "static bool Raw{i}(VmValue x){{{body}}}\nstatic bool Clean{i}(VmValue x){{{}}}\n",
                bit_test_line(body)
            ));
        }
        source.push_str("static void Main(){var values=new List<ulong>{0,1,4,32,36,0x7FFFFFFF,0x80000000,0xFFFFFFFF,0xFFFFFFFF00000000,ulong.MaxValue};var rng=new Random(8123);for(int i=0;i<128;i++){values.Add(unchecked((ulong)rng.NextInt64()));values.Add(unchecked((ulong)rng.NextInt64()|(1UL<<63)));}int count=0;foreach(ulong x in values)for(int mode=0;mode<3;mode++){\n");
        for i in 0..bodies.len() {
            source.push_str(&format!("if(Observe(()=>Raw{i}(x),mode)!=Observe(()=>Clean{i}(x),mode))throw new Exception(\"predicate{i}\");count++;\n"));
        }
        source
            .push_str("}Console.WriteLine(count+\" bit-predicate result/effect/exception comparisons matched.\");}}\n");
        std::fs::write(directory.join("Check.cs"), source).unwrap();
    }

    #[test]
    fn preserves_high_bits_and_signed_extension() {
        for (input, expected) in [
            ("as_i32(4)", "4"),
            ("as_u32(-1)", "0xFFFFFFFFU"),
            ("as_i32(0xFFFFFFFFU)", "-1"),
            ("as_i64(0xFFFFFFFFU)", "4294967295L"),
            ("as_i64(-1)", "-1L"),
            ("as_u64(-1)", "0xFFFFFFFFFFFFFFFFUL"),
            ("as_u32(0x100000000UL)", "0U"),
            ("as_i32(0xFFFFFFFF80000000UL)", "-2147483648"),
            ("as_i64(0x8000000000000000UL)", "-9223372036854775808L"),
            ("as_u64(as_i32(0xFFFFFFFFU))", "0xFFFFFFFFFFFFFFFFUL"),
            ("as_i64(as_u32(-1))", "4294967295L"),
        ] {
            assert_eq!(normalize_line(input), expected, "{input}");
        }
    }

    #[test]
    fn hexadecimal_comparison_keys_keep_their_searchable_spelling() {
        for text in [
            "if (as_i32(selector) == as_i32(0x162E1A24U)) goto L_1;",
            "if (as_i32(selector) == as_i32(0xFFFFFFFFFACEFAFDUL)) goto L_1;",
            "if (as_u32(selector) < as_u32(0x10000U)) goto L_1;",
            "if (as_i32(0x162E1A24U) >= as_i32(selector)) goto L_1;",
            "if (as_i32(selector) == (as_i32(0x162E1A24U))) goto L_1;",
            "if (as_u64(selector) == as_u64(as_i32(0xFFFFFFFFFACEFAFDUL))) goto L_1;",
        ] {
            assert_eq!(normalize_line(text), text);
        }
        assert_eq!(
            normalize_line("if (as_i32(selector) == as_i32(0xFFFFU)) goto L_1;"),
            "if (as_i32(selector) == 65535) goto L_1;"
        );
        assert_eq!(
            normalize_line("if (as_i32(selector) == as_i32(372120100)) goto L_1;"),
            "if (as_i32(selector) == 372120100) goto L_1;"
        );
        assert_eq!(normalize_line("return as_i32(0x162E1A24U);"), "return 372120100;");
        assert_eq!(normalize_line("VmValue v_0 = as_i32(0xFFFFFFFFFACEFAFDUL);"), "VmValue v_0 = -87098627;");
    }

    #[test]
    fn preserved_hex_spelling_does_not_block_constant_edge_evaluation() {
        let result = run("if (as_i32(0xFFFFFFFFFACEFAFDUL) == -87098627) goto L_1;\nTick();\nL_1:\nreturn;");
        assert!(result.contains("goto L_1;"), "{result}");
        assert!(!result.contains("Tick();"), "{result}");
        let result = run("if (as_u64(as_i32(0xFFFFFFFFU)) != as_u64(-1)) goto L_1;\nTick();\nL_1:\nreturn;");
        assert!(!result.contains("if ("));
        assert!(result.contains("Tick();"));
    }

    #[test]
    fn normalization_does_not_create_decrements_or_constant_arithmetic_errors() {
        assert_eq!(normalize_line("unchecked(-as_i32(-1))"), "unchecked(-(-1))");
        assert_eq!(normalize_line("unchecked(-as_i64(-9223372036854775808L))"), "unchecked(-(-9223372036854775808L))");
        assert_eq!(normalize_line("as_i32(4).ToString()"), "(4).ToString()");
        for expression in [
            "as_i32(1) / as_i32(0)",
            "unchecked(as_i32(1) % as_i32(0))",
            "as_i32(2147483647) + as_i32(1)",
            "unchecked(as_i32(2147483647)) + 1",
            "(int)as_u32(0xFFFFFFFFU)",
            "unchecked(as_u32(0xFFFFFFFFU) + as_i32(1))",
        ] {
            assert_eq!(normalize_line(expression), expression);
        }
    }

    #[test]
    fn rejects_unknown_malformed_and_overflow_inputs() {
        for text in [
            "as_i32(18446744073709551616UL)",
            "as_i32(-18446744073709551615)",
            "as_u32(-1UL)",
            "as_i32(-9223372036854775808U)",
            "as_i32(0x)",
            "as_i32(1UU)",
            "as_i32(1 + Tick())",
            "as_i32(4 /* note */)",
            "as_i32(Hashes.@combat)",
        ] {
            assert_eq!(normalize_line(text), text);
        }
        assert!(constant_condition("0UL < -1").is_none());
        assert!(constant_condition("0 == 0 && Tick() == 1").is_none());
    }

    #[test]
    fn never_rewrites_strings_comments_member_calls_or_floats() {
        let text =
            "Other.as_i32(4); @as_i32(4); as_f32(4); as_f64(4); Say(\"as_i32(4)\"); /* as_i32(4) */ // as_i32(4)";
        assert_eq!(normalize_line(text), text);
        assert_eq!(normalize_line("new as_i32(4)"), "new as_i32(4)");
        assert_eq!(normalize_line("as_i32(4); // note"), "4; // note");
    }

    #[test]
    fn folds_only_pure_constant_edges() {
        let result = run("if (as_u32(0) != 0) goto L_1;\nTick();\nL_1:\nreturn;");
        assert!(!result.contains("if ("));
        assert!(result.contains("Tick();"));
        let result = run("if (as_u32(0) == 0) goto L_1;\nTick();\nL_1:\nreturn;");
        assert!(result.contains("goto L_1;"));
        assert!(!result.contains("Tick();"));
        let code = "if (as_i32(Tick()) != 0) goto L_1;\nStore();\nL_1:\nreturn;";
        assert_eq!(run(code), code);
    }

    #[test]
    fn keeps_diagnostics_and_required_unreachable_declarations() {
        let code =
            "goto L_1;\nVmValue local_0 = Tick();\nVmValue local_1 = local_0;\nL_1:\nlocal_1 = 7;\nreturn local_1;";
        assert_eq!(run(code), code);
        let code = "goto L_1;\nUnresolved(1);\nL_1:\nreturn;";
        assert_eq!(run(code), code);
        let code = "return;\nVmValue v_0 = Call();\nswitch (as_u32(v_0))\n{\ncase 0U: goto L_0;\n}\nL_0:\nreturn;";
        assert_eq!(run(code), code);
        let code = "goto L_1;\nVmValue local_0 = Tick();\nL_1:\nreturn;";
        assert!(!run(code).contains("Tick();"));
    }

    #[test]
    fn constant_comparisons_respect_numeric_values() {
        assert_eq!(constant_condition("0xFFFFFFFFU > -1"), Some(true));
        assert_eq!(constant_condition("-2147483648 < 0"), Some(true));
        assert_eq!(constant_condition("18446744073709551615UL > 0UL"), Some(true));
        assert_eq!(constant_condition("1L == 1U"), Some(true));
        assert_eq!(constant_condition("(4U != 4)"), Some(false));
    }

    const LITERALS: &[&str] = &[
        "0",
        "1",
        "4",
        "-1",
        "-2147483648",
        "2147483647",
        "2147483648",
        "4294967295U",
        "4294967296L",
        "-9223372036854775808L",
        "9223372036854775807L",
        "18446744073709551615UL",
        "0xFFFFFFFFU",
        "0xFFFFFFFFFFFFFFFFUL",
        "0x8000000000000000UL",
        "0xFFFFFFFF80000000UL",
        "-1U",
        "-2147483648U",
        "-0x80000000",
        "0xFFFFFFFFFFFFFFFFL",
        "18446744073709551615",
        "(((4)))",
    ];

    const BRANCHES: &[&str] = &[
        "if (as_u32(0) != 0) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_u32(0) == 0) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_i32(Tick(0)) != 0) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "goto L_1;\nVmValue local_0 = Tick(1);\nVmValue local_1 = local_0;\nL_1:\nlocal_1 = 7;\nreturn local_1;",
        "if (as_i32(0xFFFFFFFFU) < as_i32(0)) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_u64(-1) > as_u64(0)) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_i32(Other.as_i32(4)) != 0) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_i32(Hashes.combat) == 0) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "return arg0;\nVmValue v_0 = Tick(0);\nswitch (as_u32(v_0))\n{\ncase 0U: goto L_0;\n}\nL_0:\nreturn arg0;",
        "arg0 = 0x162E1A24U;\nif (as_i32(arg0) == as_i32(0x162E1A24U)) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "arg0 = 0xFFFFFFFFFACEFAFDUL;\nif (as_i32(arg0) == as_i32(0xFFFFFFFFFACEFAFDUL)) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_u64(as_i32(0xFFFFFFFFU)) != as_u64(-1)) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
        "if (as_i32(0xFFFFFFFFFACEFAFDUL) == -87098627) goto L_1;\nTick(1);\nL_1:\nreturn arg0;",
    ];

    /// Export standalone C# checks when requested; the usual tests need no .NET dependency.
    #[test]
    fn export_compiled_regression_cases() {
        let Ok(directory) = std::env::var("SC_NUMBERS_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut source = "using System;\nusing System.Collections.Generic;\nstruct VmValue { public ulong Bits; public static implicit operator VmValue(int v) => new(){Bits=unchecked((ulong)(long)v)}; public static implicit operator VmValue(uint v) => new(){Bits=v}; public static implicit operator VmValue(long v) => new(){Bits=unchecked((ulong)v)}; public static implicit operator VmValue(ulong v) => new(){Bits=v}; }\nclass Other { public static int as_i32(int v) => v+100; }\nclass Hashes { public const uint combat=7; }\nclass Check {\nstatic List<int> trace=new();\nstatic int as_i32(VmValue v) => unchecked((int)v.Bits);\nstatic uint as_u32(VmValue v) => unchecked((uint)v.Bits);\nstatic long as_i64(VmValue v) => unchecked((long)v.Bits);\nstatic ulong as_u64(VmValue v) => v.Bits;\nstatic VmValue Tick(int v) {trace.Add(v);return v;}\n".to_owned();
        let mut values = Vec::new();
        for cast in ["as_i32", "as_u32", "as_i64", "as_u64"] {
            for literal in LITERALS {
                values.push(format!("{cast}({literal})"));
            }
        }
        values.extend(
            [
                "as_u64(as_i32(0xFFFFFFFFU))",
                "as_i64(as_u32(-1))",
                "unchecked(-as_i32(-1))",
                "unchecked(-as_i64(-9223372036854775808L))",
                "as_i32(4).ToString()",
                "as_i32(2147483647) + as_i32(1)",
                "unchecked(as_i32(2147483647)) + 1",
                "(int)as_u32(0xFFFFFFFFU)",
                "unchecked(as_u32(0xFFFFFFFFU) + as_i32(1))",
                "as_i32(1) / as_i32(0)",
                "unchecked(as_i32(1) % as_i32(0))",
                "unchecked(as_i32(0x80000000U) / as_i32(-1))",
            ]
            .map(str::to_owned),
        );
        for (i, value) in values.iter().enumerate() {
            source.push_str(&format!(
                "static object RawValue_{i}() => {value};\nstatic object CleanValue_{i}() => {};\n",
                normalize_line(value)
            ));
        }
        for (i, body) in BRANCHES.iter().enumerate() {
            let raw = format!("public static VmValue RawBranch_{i}(VmValue arg0)\n{{\n{body}\n}}");
            let cleaned = run(&raw).replace(&format!("RawBranch_{i}("), &format!("CleanBranch_{i}("));
            source.push_str(&raw);
            source.push('\n');
            source.push_str(&cleaned);
            source.push('\n');
        }
        source.push_str("static string Observe(Func<object> f) { try {var v=f(); return v.GetType()+\":\"+v;} catch(Exception e) {return e.GetType().FullName;} }\nstatic void Main() {\n");
        for i in 0..values.len() {
            source.push_str(&format!(
                "if(Observe(RawValue_{i})!=Observe(CleanValue_{i})) throw new Exception(\"Value/type mismatch {i}\");\n"
            ));
        }
        for i in 0..BRANCHES.len() {
            source.push_str(&format!("for(int x=-3;x<10;x++) {{trace.Clear();var a=RawBranch_{i}(x);var t=string.Join(\",\",trace);trace.Clear();var b=CleanBranch_{i}(x);if(a.Bits!=b.Bits || t!=string.Join(\",\",trace)) throw new Exception(\"Branch {i}\");}}\n"));
        }
        source.push_str(&format!(
            "Console.WriteLine(\"{} integer value/type checks and {} branch/effect comparisons matched.\");\n}}\n}}",
            values.len(),
            BRANCHES.len() * 13
        ));
        std::fs::write(directory.join("Check.cs"), source).unwrap();
    }
}
