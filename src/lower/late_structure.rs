//! Late structural tidying that only becomes visible after value presentation.
//!
//! Both rewrites keep every evaluated expression, its count and its order:
//!
//! * A conditional jump to the label that directly follows the enclosing `if`/`else` block
//!   skips the rest of that block. It is printed as the inverted condition guarding that rest.
//! * `_ = as_u32(X) != 0;` discards a pure projection of one evaluation of `X`; it is printed
//!   as `_ = X;`, which still performs the read.
//!
//! The emitter writes one statement per line with four spaces per block level; a function that
//! does not fit that shape at the relevant lines is left untouched.

pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    discarded_projections(guarded_tails(lines))
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

fn label_name(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Occurrences of `name` as a whole identifier outside comments and string literals.
fn mentions(line: &str, name: &str) -> usize {
    let bytes = line.as_bytes();
    let (mut count, mut i) = (0, 0);
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            break;
        }
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let quote = bytes[i];
            i += 1;
            while i < bytes.len() && bytes[i] != quote {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
        } else if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            count += usize::from(&line[start..i] == name);
        } else {
            i += 1;
        }
    }
    count
}

/// `A == B` and `A != B` with exactly one top-level comparison and no top-level operator of
/// lower precedence flip their operator; any other condition is wrapped as `!(...)`. Either
/// way the operands are evaluated once, in order.
fn negate(condition: &str) -> String {
    let bytes = condition.as_bytes();
    let (mut depth, mut i, mut found, mut simple) = (0i32, 0, None, true);
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' | b'?' | b':' => simple = false,
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth -= 1,
            // `&&`, `||` and also `&`, `|`, `^`: every one of them binds less tightly than
            // `==`, so the comparison is only one operand of the condition.
            b'&' | b'|' | b'^' if depth == 0 => simple = false,
            b'=' | b'!' if depth == 0 && bytes.get(i + 1) == Some(&b'=') => {
                if found.is_some() {
                    simple = false;
                }
                found = Some(i);
                i += 1;
            }
            b'<' | b'>' | b'=' if depth == 0 => simple = false,
            _ => {}
        }
        i += 1;
    }
    match found {
        Some(at) if simple && depth == 0 && at > 0 && at + 2 < bytes.len() => {
            let operator = if bytes[at] == b'=' { "!=" } else { "==" };
            format!("{}{operator}{}", &condition[..at], &condition[at + 2..])
        }
        _ => format!("!({condition})"),
    }
}

fn guarded_tails(mut lines: Vec<String>) -> Vec<String> {
    let mut at = 0;
    while at < lines.len() {
        if let Some(rewritten) = guarded_tail(&lines, at) {
            lines = rewritten;
        }
        at += 1;
    }
    lines
}

fn guarded_tail(lines: &[String], at: usize) -> Option<Vec<String>> {
    let line = &lines[at];
    let depth = indent(line);
    let (condition, label) = line.trim().strip_prefix("if (")?.strip_suffix(';')?.rsplit_once(") goto ")?;
    if depth < 4 || !label_name(label) || condition.contains("//") || condition.contains("/*") {
        return None;
    }
    // The jump is the label's only reference.
    if lines.iter().map(|line| mentions(line, label)).sum::<usize>() != 2 {
        return None;
    }
    // The enclosing block is the body of an `if` or `else`, never a loop, switch section,
    // try block or the function body.
    let open = (0..at).rev().find(|&i| indent(&lines[i]) < depth && !lines[i].trim().is_empty())?;
    if lines[open].trim() != "{" || indent(&lines[open]) != depth - 4 || open == 0 {
        return None;
    }
    let header = lines[open - 1].trim();
    if indent(&lines[open - 1]) != depth - 4
        || !(header == "else" || header.starts_with("if (") || header.starts_with("else if ("))
        || header.ends_with(';')
    {
        return None;
    }
    // The rest of that block: at least one line, none of them a label or a switch section.
    let close = (at + 1..lines.len()).find(|&i| indent(&lines[i]) < depth && !lines[i].trim().is_empty())?;
    if close == at + 1 || lines[close].trim() != "}" || indent(&lines[close]) != depth - 4 {
        return None;
    }
    for line in &lines[at + 1..close] {
        let text = line.trim();
        let code = text.split("//").next().unwrap_or("").trim_end();
        if text.is_empty()
            || code.ends_with(':') && !code.contains('?')
            || text.starts_with("case ")
            || text.starts_with("default:")
        {
            return None;
        }
    }
    // The label is the very next line after the block, at the block's own level.
    let target = lines.get(close + 1)?;
    if target.trim() != format!("{label}:") || lines.get(close + 2).is_none_or(|next| next.trim().is_empty()) {
        return None;
    }
    let pad = " ".repeat(depth);
    let mut output = lines[..at].to_vec();
    output.push(format!("{pad}if ({})", negate(condition)));
    output.push(format!("{pad}{{"));
    output.extend(lines[at + 1..close].iter().map(|line| format!("    {line}")));
    output.push(format!("{pad}}}"));
    output.push(lines[close].clone());
    output.extend_from_slice(&lines[close + 2..]);
    Some(output)
}

/// One balanced expression with no top-level operator: a name, member chain or call.
fn single_operand(text: &str) -> bool {
    let mut depth = 0i32;
    if text.is_empty() || text.starts_with('(') {
        return false;
    }
    for byte in text.bytes() {
        match byte {
            b'(' | b'[' => depth += 1,
            b')' | b']' => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            b'"' | b'\'' | b'{' | b'}' | b';' | b'?' | b'=' => return false,
            c if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' => {}
            _ if depth > 0 => {}
            _ => return false,
        }
    }
    depth == 0
}

fn discarded_projections(mut lines: Vec<String>) -> Vec<String> {
    for line in &mut lines {
        let text = line.trim();
        let Some(inner) = text
            .strip_prefix("_ = as_u32(")
            .or_else(|| text.strip_prefix("_ = as_i32("))
            .and_then(|rest| rest.strip_suffix(") != 0;").or_else(|| rest.strip_suffix(") == 0;")))
        else {
            continue;
        };
        // A bare literal has no type of its own for the discard to infer.
        if single_operand(inner)
            && !inner.bytes().all(|c| c.is_ascii_digit())
            && !matches!(inner, "default" | "null" | "true" | "false")
        {
            *line = format!("{}_ = {inner};", &line[..indent(line)]);
        }
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(text: &str) -> String {
        recover(text.lines().map(str::to_owned).collect()).join("\n")
    }

    const TAIL: &str = "    {\n        Before();\n        if (Flag() != 0)\n        {\n            VmValue mask = Get();\n            if (as_i64(mask & bit) == as_i64(bit)) goto L_000CEC;\n            _ = Set(mask | bit);\n            After();\n        }\n        L_000CEC:\n        return;\n    }";

    #[test]
    fn jump_past_the_enclosing_if_block_becomes_an_inverted_guard() {
        let output = run(TAIL);
        assert_eq!(
            output,
            "    {\n        Before();\n        if (Flag() != 0)\n        {\n            VmValue mask = Get();\n            if (as_i64(mask & bit) != as_i64(bit))\n            {\n                _ = Set(mask | bit);\n                After();\n            }\n        }\n        return;\n    }"
        );
        let other = run(&TAIL.replace("as_i64(mask & bit) == as_i64(bit)", "A() != 0 && B() == 1"));
        assert!(other.contains("if (!(A() != 0 && B() == 1))\n            {"), "{other}");
        let nested = run(&TAIL.replace("if (Flag() != 0)", "else"));
        assert!(nested.contains("if (as_i64(mask & bit) != as_i64(bit))"), "{nested}");
    }

    #[test]
    fn negation_flips_only_a_single_top_level_equality() {
        assert_eq!(negate("a == b"), "a != b");
        assert_eq!(negate("f(a == b, c) != g(d)"), "f(a == b, c) == g(d)");
        for condition in [
            "a < b",
            "a == b == c",
            "a == b || c",
            "x ? a == b : c",
            "s == \"a\"",
            "a",
            "(a == b)",
            "a >= b",
            // Audit round 23: bitwise operators bind less tightly than the comparison.
            "p & a == b",
            "a != b | p",
            "p ^ a == b",
            "a == b && c",
        ] {
            assert_eq!(negate(condition), format!("!({condition})"), "{condition}");
        }
    }

    #[test]
    fn loops_other_references_side_labels_and_distant_labels_refuse() {
        for text in [
            TAIL.replace("if (Flag() != 0)", "while (Flag() != 0)"),
            TAIL.replace("if (Flag() != 0)", "switch (Flag())"),
            TAIL.replace("Before();", "if (Early()) goto L_000CEC;"),
            TAIL.replace("            After();", "            L_000CAA:\n            After();"),
            TAIL.replace("        L_000CEC:", "        Between();\n        L_000CEC:"),
            TAIL.replace("            _ = Set(mask | bit);\n            After();\n", ""),
            TAIL.replace(
                "        }\n        L_000CEC:",
                "        }\n        else\n        {\n            Other();\n        }\n        L_000CEC:",
            ),
            TAIL.replace("goto L_000CEC;", "goto L_000CEC; // L_000CEC"),
        ] {
            assert_eq!(run(&text), text, "{text}");
        }
        // A character literal holding a quote does not hide a later reference to the label.
        let quoted = TAIL.replace("Before();", "if (Early() == '\"') goto L_000CEC;");
        assert_eq!(run(&quoted), quoted);
        // A mention inside a comment or string is not a reference.
        let commented = TAIL.replace("Before();", "Before(); // L_000CEC \"L_000CEC\"");
        assert!(run(&commented).contains("if (as_i64(mask & bit) != as_i64(bit))"));
    }

    #[test]
    fn discarded_projection_keeps_the_single_read() {
        assert_eq!(run("    _ = as_u32(membership.IsMember) != 0;"), "    _ = membership.IsMember;");
        assert_eq!(run("    _ = as_i32(Read(a, b[1])) == 0;"), "    _ = Read(a, b[1]);");
        for text in [
            "    _ = as_u32(a) != 0 && b;",
            "    _ = as_u32(a + b) != 0;",
            "    _ = as_u32(a) != 1;",
            "    _ = as_u32(a) + as_u32(b) != 0;",
            "    _ = as_u32((a)) != 0;",
            "    _ = as_u32(7) != 0;",
            "    x = as_u32(a) != 0;",
            "    _ = as_u32(a ? b : c) != 0;",
            "    _ = as_u32(default) != 0;",
        ] {
            assert_eq!(run(text), text);
        }
    }

    /// Optional export for compiled, trace-based differential validation with a .NET 8 runtime.
    #[test]
    fn export_compiled_guarded_tail_cases() {
        let Ok(directory) = std::env::var("SC_LATE_STRUCTURE_TEST_DIR") else { return };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        // (body, must be rewritten)
        let bodies: [(&str, bool); 12] = [
            // Audit round 23: `==` binds tighter than `&`, `|` and `^`.
            ("        if (A(a) != 0)\n        {\n            if (P(a) & B(b) == C(c)) goto L_1;\n            T(11);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            if (P(b) | B(b) != C(c)) goto L_1;\n            T(12);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            if (P(c) ^ B(b) == C(c)) goto L_1;\n            T(13);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            T(1);\n            if (B(b) == C(c)) goto L_1;\n            T(2);\n            T(3);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            T(1);\n        }\n        else\n        {\n            if (B(b) != C(c)) goto L_1;\n            if (A(c) == 2)\n            {\n                return R(b);\n            }\n            T(4);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            if (B(b) != 0 && C(c) == 1) goto L_1;\n            T(5);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            if (F(b) == F(c)) goto L_1;\n            T(6);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            if (F(b) != F(c)) goto L_1;\n            T(7);\n        }\n        L_1:\n        return R(a);", true),
            ("        if (A(a) != 0)\n        {\n            if (F(b) < F(c)) goto L_1;\n            T(8);\n        }\n        L_1:\n        return R(a);", true),
            ("        int i = 0;\n        while (i < 3)\n        {\n            if (A(i) != b)\n            {\n                if (B(i) == C(c)) goto L_1;\n                T(9);\n                if (A(c) == 1)\n                {\n                    break;\n                }\n            }\n            L_1:\n            i++;\n        }\n        return R(i);", true),
            ("        _ = as_u32(B(a)) != 0;\n        _ = as_i32(Member.Value) == 0;\n        return R(b);", true),
            // A loop body is not an `if` block: the jump leaves the loop and must stay a jump.
            ("        int i = 0;\n        while (i < 3)\n        {\n            i++;\n            if (B(i) == C(c)) goto L_1;\n            T(10);\n        }\n        L_1:\n        return R(i);", false),
        ];
        let mut code = r#"using System;
using System.Collections.Generic;
class Check {
static List<string> trace = new();
static int fail, events;
static void Event(string text) { trace.Add(text); if (++events == fail) throw new InvalidOperationException(text); }
static long A(long v) { Event("A:"+v); return v; }
static long B(long v) { Event("B:"+v); return v; }
static long C(long v) { Event("C:"+v); return v; }
static double F(long v) { Event("F:"+v); return v == 2 ? double.NaN : v; }
static void T(int v) { Event("T:"+v); }
static bool P(long v) { Event("P:"+v); return v != 1; }
static long R(long v) { Event("R:"+v); return v * 7 + 1; }
static uint as_u32(long v) => unchecked((uint)v);
static int as_i32(long v) => unchecked((int)v);
static class Member { public static long Value { get { Event("member"); return 3; } } }
static string Run(Func<long,long,long,long> body, long a, long b, long c, int failAt) {
 trace.Clear(); events = 0; fail = failAt; string result;
 try { result = "return:" + body(a, b, c); } catch (Exception e) { result = "throw:" + e.Message; }
 return result + "|" + string.Join(",", trace);
}
"#
        .to_owned();
        for (index, (body, rewritten)) in bodies.iter().enumerate() {
            let raw = format!("    static long Raw{index}(long a, long b, long c)\n    {{\n{body}\n    }}");
            let late = recover(raw.lines().map(str::to_owned).collect()).join("\n");
            assert_eq!(late != raw, *rewritten, "{late}");
            assert_eq!(late.contains("goto"), !*rewritten, "{late}");
            code.push_str(&raw);
            code.push('\n');
            code.push_str(&late.replace(&format!("Raw{index}("), &format!("Late{index}(")));
            code.push('\n');
        }
        code.push_str("static void Main() { int count = 0;\nfor (long a = 0; a < 3; a++) for (long b = 0; b < 3; b++) for (long c = 0; c < 3; c++) for (int failAt = 0; failAt < 12; failAt++) {\n");
        for index in 0..bodies.len() {
            code.push_str(&format!("{{ string x = Run(Raw{index}, a, b, c, failAt), y = Run(Late{index}, a, b, c, failAt); if (x != y) throw new Exception(\"case {index} \" + a + b + c + \" fail \" + failAt + \"\\n\" + x + \"\\n\" + y); count++; }}\n"));
        }
        code.push_str("}\nConsole.WriteLine(count + \" raw/late-structure executions matched (results, event order, injected faults, NaN comparisons).\"); } }\n");
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
}
