//! Conservative expression cleanup after stack lowering. Only generated identifiers are rewritten;
//! string literals and comments are opaque. Effects are never dropped, duplicated or moved past a
//! statement. Stack-address escape is handled by the emitter, which retains physical stack writes.
use std::collections::HashMap;
use std::ops::Range;

#[path = "switch_recovery.rs"]
mod switch_recovery;

#[path = "structure.rs"]
mod structure;

/// Normalize effect-free bytecode jump-table entries before private-frame analysis.
pub(super) fn flatten_literal_jump_tables(lines: Vec<String>) -> Vec<String> {
    switch_recovery::flatten_literal_jump_tables(lines)
}

/// Identifier tokens outside C# string literals and comments (including verbatim identifiers).
fn lexical_tokens(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i..].starts_with(b"//") {
            break;
        }
        if b[i..].starts_with(b"/*") {
            i += 2;
            while i < b.len() && !b[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(b.len());
        } else if b[i] == b'"' || b[i] == b'\'' {
            let quote = b[i];
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i] == quote {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else if b[i].is_ascii_alphabetic() || b[i] == b'_' || b[i] == b'@' {
            let start = i;
            i += 1;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push(start..i);
        } else {
            i += 1;
        }
    }
    out
}

/// Variable substitutions must not touch a member with the same spelling (e.g. Hashes.sp or
/// Hashes.v_000004_0). Those names belong to a different C# symbol scope.
fn tokens(text: &str) -> Vec<Range<usize>> {
    lexical_tokens(text)
        .into_iter()
        .filter(|range| !text[..range.start].trim_end().trim_end_matches('@').trim_end().ends_with('.'))
        .collect()
}

pub(super) fn uses_stack(text: &str) -> bool {
    tokens(text).iter().any(|r| matches!(&text[r.clone()], "stack" | "sp"))
}

fn temp(name: &str) -> bool {
    (name.starts_with("v_") || name.starts_with("stack_"))
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn definition(line: &str) -> Option<(&str, &str)> {
    let line = line.trim().strip_prefix("VmValue ")?;
    let (name, value) = line.split_once(" = ")?;
    temp(name).then_some((name, value.strip_suffix(';')?))
}

fn replace(text: &str, name: &str, expression: &str) -> String {
    let mut result = text.to_string();
    for range in tokens(text).into_iter().rev().filter(|r| &text[r.clone()] == name) {
        result.replace_range(range, expression);
    }
    result
}

fn literal(value: &str) -> bool {
    if let Some(name) = value.strip_prefix("Hashes.") {
        let name = name.strip_prefix('@').unwrap_or(name);
        if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return true;
        }
    }
    let value = value.split(" /*").next().unwrap_or(value);
    let value = value.strip_prefix('-').unwrap_or(value);
    !value.is_empty()
        && value.as_bytes()[0].is_ascii_digit()
        && value.bytes().all(|b| b.is_ascii_hexdigit() || matches!(b, b'x' | b'X' | b'U' | b'L'))
}

/// The RHS is already an atomic expression in this emitter (literal, index, call, or parenthesized
/// operator). No substitution is performed inside identifiers, strings or comments.
fn safe_destination(line: &str, name: &str, value: &str) -> bool {
    if uses_stack(value) && line.split_once(" = ").is_some_and(|(lhs, _)| uses_stack(lhs)) {
        return false;
    }
    let Some(at) = tokens(line).into_iter().find(|r| &line[r.clone()] == name) else {
        return false;
    };
    let prefix = &line[..at.start];
    // Strip the simple assignment target: evaluating a frame-slot lvalue has no observable effect.
    let prefix = prefix.split_once(" = ").map_or(prefix, |(_, rhs)| rhs);
    // No earlier completed call/index, conditional evaluation, mutation or mutable argument. This keeps
    // effectful expressions in their original evaluation order, including duplicate/rotate cases.
    !prefix.chars().any(|c| matches!(c, ')' | ']' | '?' | '&' | '|' | '+' | '-'))
        && lexical_tokens(prefix).into_iter().all(|r| {
            let token = &prefix[r.clone()];
            let after = prefix[r.end..].trim_start();
            temp(token)
                || token.starts_with("result_")
                || token == "return"
                || after.starts_with('(')
                || after.starts_with('.')
                || (r.start > 0 && prefix.as_bytes()[r.start - 1].is_ascii_digit())
                || prefix[..r.start].ends_with("Hashes.")
        })
}

fn discarded_copy_candidates(lines: &[String]) -> std::collections::HashSet<String> {
    let mut candidates = std::collections::HashSet::new();
    // Keep unfamiliar identifier/string spellings outside this deliberately small proof.
    // A real local named '_' turns apparent discard assignments into observable writes;
    // accept '_' only as the leading target of an otherwise ordinary discard statement.
    if lines.iter().any(|line| {
        !line.is_ascii()
            || line.contains("\"\"\"")
            || line.contains("$\"")
            || line.contains("@\"")
            || line.contains("\\u")
            || line.contains("\\U")
            || tokens(line).iter().any(|r| {
                let name = &line[r.clone()];
                name.starts_with('@')
                    || (name == "_" && !(line[..r.start].trim().is_empty() && line[r.end..].starts_with(" = ")))
            })
    }) {
        return candidates;
    }
    let generated = |name: &str| {
        (name.starts_with("local_") || name.starts_with("slot_") || temp(name))
            && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    let mut arrays = Vec::new();
    let mut aliases = HashMap::new();
    let mut declarations = HashMap::<String, usize>::new();
    for (at, line) in lines.iter().enumerate() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("VmValue ").or_else(|| line.strip_prefix("ref VmValue ")) {
            if let Some(name) = rest.split(|c: char| c.is_whitespace() || matches!(c, ';' | ',' | '=')).next() {
                *declarations.entry(name.to_owned()).or_default() += 1;
            }
        }
        if let Some((name, _)) = line.strip_prefix("VmValue ").and_then(|s| s.split_once(" = ")) {
            if generated(name) {
                candidates.insert(name.to_owned());
            }
        }
        if let Some((name, size)) = line.strip_prefix("VmValue[] ").and_then(|s| s.split_once(" = new VmValue[")) {
            if matches!(name, "locals" | "stack") {
                if let Some(size) = size.strip_suffix("];").and_then(|s| s.parse::<usize>().ok()) {
                    arrays.push((name, at, size));
                }
            }
        }
        if let Some((name, source)) = line.strip_prefix("ref VmValue ").and_then(|s| s.split_once(" = ref ")) {
            if let Some((array, index)) = source.strip_suffix("];").and_then(|s| s.split_once('[')) {
                if generated(name) && matches!(array, "locals" | "stack") {
                    if let Ok(index) = index.parse::<usize>() {
                        aliases.insert(at, (name, array, index));
                    }
                }
            }
        }
    }
    // Sibling scopes can declare the same spelling with different storage semantics.
    candidates.retain(|name| declarations.get(name) == Some(&1));
    // Arbitrary ref producers can have effects or yield null refs; subsequent rebinding can
    // also make a read fault. Only canonical frame bindings with no other ref operations qualify.
    if lines.iter().enumerate().any(|(at, line)| {
        tokens(line).iter().any(|r| {
            matches!(&line[r.clone()], "unsafe" | "fixed" | "Unsafe" | "__makeref")
                || (&line[r.clone()] == "ref" && !aliases.contains_key(&at))
        })
    }) {
        return std::collections::HashSet::new();
    }
    // Compute array stability once per backing array ("locals" / "stack") instead of per alias.
    let mut array_info: HashMap<&str, (usize, usize, bool)> = HashMap::new();
    for &(array, declaration, size) in &arrays {
        array_info
            .entry(array)
            .and_modify(|entry| entry.2 = false)
            .or_insert((declaration, size, true));
    }
    if !aliases.is_empty() && array_info.values().any(|&(_, _, unique)| unique) {
        for (line_index, line) in lines.iter().enumerate() {
            if aliases.contains_key(&line_index) {
                continue;
            }
            if !line.contains("locals") && !line.contains("stack") {
                continue;
            }
            for r in tokens(line) {
                let word = &line[r.clone()];
                if let Some((declaration, _, stable)) = array_info.get_mut(word) {
                    if *stable
                        && line_index != *declaration
                        && !line[r.end..].starts_with('[')
                        && !line[..r.start].ends_with("Vm.Address(")
                    {
                        *stable = false;
                    }
                }
            }
        }
    }
    for (&at, &(name, array, index)) in &aliases {
        let Some(&(declaration, size, stable)) = array_info.get(array) else {
            continue;
        };
        if !stable || declaration >= at || index >= size {
            continue;
        }
        if declarations.get(name) == Some(&1) {
            candidates.insert(name.to_owned());
        }
    }
    candidates
}

#[cfg(test)]
pub(super) fn simplify(lines: Vec<String>) -> Vec<String> {
    simplify_with_constants(lines, &HashMap::new())
}

pub(super) fn simplify_with_constants(mut lines: Vec<String>, constants: &HashMap<String, u64>) -> Vec<String> {
    let frame_aliases: HashMap<String, String> = lines
        .iter()
        .filter_map(|line| {
            let (name, slot) = line.trim().strip_prefix("ref VmValue ")?.split_once(" = ref ")?;
            Some((slot.strip_suffix(';')?.to_owned(), name.to_owned()))
        })
        .collect();
    // Use the already declared frame aliases; taking a frame address still uses the backing array.
    for line in &mut lines {
        if line.trim_start().starts_with("ref VmValue ") {
            continue;
        }
        let original = line.clone();
        for range in tokens(&original).into_iter().rev() {
            let frame = &original[range.clone()];
            if !matches!(frame, "locals" | "parameters") {
                continue;
            }
            let tail = &original[range.end..];
            if let Some(tail) = tail.strip_prefix('[') {
                if let Some((index, _)) = tail.split_once(']') {
                    if !index.is_empty() && index.bytes().all(|b| b.is_ascii_digit()) {
                        let full = range.start..range.end + index.len() + 2;
                        if let Some(alias) = frame_aliases.get(&original[full.clone()]) {
                            line.replace_range(full, alias);
                        }
                    }
                }
            }
        }
    }

    // Forward only immutable values globally. Generated temporaries are assigned exactly once.
    let mut aliases = HashMap::<String, String>::new();
    for line in &mut lines {
        let original = line.clone();
        for range in tokens(&original).into_iter().rev() {
            if let Some(value) = aliases.get(&original[range.clone()]) {
                line.replace_range(range, value);
            }
        }
        if let Some((name, value)) = definition(line) {
            if literal(value) || temp(value) {
                aliases.insert(name.to_owned(), value.to_owned());
                line.clear();
            }
        }
    }
    lines.retain(|line| !line.is_empty());

    // Fold a single-use temporary only into the immediately following statement and only where
    // it is evaluated first. Bound expression size to keep listings readable and processing cheap.
    let mut uses = HashMap::<String, usize>::new();
    for line in &lines {
        for range in tokens(line) {
            *uses.entry(line[range].to_string()).or_default() += 1;
        }
    }
    let mut output: Vec<String> = Vec::with_capacity(lines.len());
    for mut line in lines {
        while let Some(previous) = output.last() {
            let Some((name, value)) = definition(previous) else {
                break;
            };
            if uses.get(name) != Some(&2) || value.len() + line.len() > 240 || !safe_destination(&line, name, value) {
                break;
            }
            line = replace(&line, name, value);
            output.pop();
        }
        output.push(line);
    }

    // A discarded copy of an already-bound managed VmValue local has no getter, conversion
    // or memory-helper call. Retain all effectful producers and every nontrivial expression.
    let bound_values = discarded_copy_candidates(&output);
    output.retain(|line| {
        line.trim()
            .strip_prefix("_ = ")
            .and_then(|s| s.strip_suffix(';'))
            .is_none_or(|value| !bound_values.contains(value))
    });

    // Unused ref aliases and storage declarations add a lot of noise to tiny functions.
    let mut counts = HashMap::<String, usize>::new();
    for line in &output {
        for range in tokens(line) {
            *counts.entry(line[range].to_string()).or_default() += 1;
        }
    }
    output.retain(|line| {
        if let Some(rest) = line.trim().strip_prefix("ref VmValue ") {
            let name = rest.split_whitespace().next().unwrap_or("");
            counts.get(name) != Some(&1) || !bound_values.contains(name)
        } else if let Some(name) = line.trim().strip_prefix("VmValue ").and_then(|s| s.strip_suffix(" = default;")) {
            !name.starts_with("local_") || counts.get(name) != Some(&1)
        } else {
            true
        }
    });
    // Count stack/sp/locals/parameters in a single pass instead of four full tokenizations.
    let mut special = [0usize; 4];
    for line in &output {
        if !line.contains("stack") && !line.contains("sp") && !line.contains("locals") && !line.contains("parameters") {
            continue;
        }
        for r in tokens(line) {
            match &line[r] {
                "stack" => special[0] += 1,
                "sp" => special[1] += 1,
                "locals" => special[2] += 1,
                "parameters" => special[3] += 1,
                _ => {}
            }
        }
    }
    let drop_decls: Vec<&str> = [
        ("VmValue[] stack =", 0),
        ("int sp =", 1),
        ("VmValue[] locals =", 2),
        ("VmValue[] parameters =", 3),
    ]
    .into_iter()
    .filter(|&(_, idx)| special[idx] == 1)
    .map(|(decl, _)| decl)
    .collect();
    if !drop_decls.is_empty() {
        output.retain(|line| {
            let trimmed = line.trim();
            !drop_decls.iter().any(|decl| trimmed.starts_with(decl))
        });
    }
    // Remove a redundant fallthrough trap after an unconditional return.
    let mut previous_return = false;
    output.retain(|line| {
        let redundant = previous_return && line.contains("Unexpected bytecode fallthrough.");
        previous_return = line.trim().starts_with("return ") || line.trim() == "return;";
        !redundant
    });
    output.retain(|line| {
        let Some((lhs, rhs)) = line.trim().trim_end_matches(';').split_once(" = ") else {
            return true;
        };
        !(lhs == rhs && !lhs.is_empty() && lhs.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
    });
    let mut output = structure::recover(switch_recovery::recover(output, constants));
    finish_labels(&mut output);
    output
}

fn finish_labels(output: &mut [String]) {
    // A label that formerly targeted a join may become the last item in a recovered branch.
    // C# requires a statement after it even when control simply leaves that scope.
    for index in 0..output.len() {
        let text = output[index].trim();
        if text.starts_with("L_")
            && text.ends_with(':')
            && output[index + 1..]
                .iter()
                .map(|line| line.trim())
                .find(|line| !line.is_empty() && !line.starts_with("//"))
                == Some("}")
        {
            output[index].push_str(" ;");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn clean(text: &str) -> String {
        simplify(text.lines().map(str::to_owned).collect()).join("\n")
    }

    #[test]
    fn folds_constants_and_immediate_calls() {
        assert_eq!(clean("VmValue v_1 = 7;\nVmValue v_2 = Native.F(v_1);\nreturn v_2;"), "return Native.F(7);");
    }
    #[test]
    fn preserves_reads_across_writes_and_calls() {
        let code = "VmValue v_1 = local_0;\nlocal_0 = 7;\nreturn v_1;";
        assert_eq!(clean(code), code);
        let code = "VmValue v_1 = F();\nG();\nreturn v_1;";
        assert_eq!(clean(code), code);
    }
    #[test]
    fn never_duplicates_drops_or_reorders_effects() {
        let code = "VmValue v_1 = F();\nG(v_1, v_1);";
        assert_eq!(clean(code), code);
        let code = "VmValue v_1 = F();\nVmValue v_2 = G();\nH(v_1, v_2);";
        assert_eq!(clean(code), "H(F(), G());");
        let code = "VmValue v_1 = F();\nVmValue v_2 = G();\nH(v_2, v_1);";
        assert_eq!(clean(code), "VmValue v_1 = F();\nH(G(), v_1);");
        let code = "VmValue v_1 = F();\nreturn 0;";
        assert_eq!(clean(code), code);
        let code = "VmValue v_1 = F();\nreturn flag ? v_1 : 0;";
        assert_eq!(clean(code), code);
    }
    #[test]
    fn drops_only_discarded_copies_of_bound_vm_values() {
        let code = "VmValue[] locals = new VmValue[3];\nref VmValue local_1 = ref locals[1];\nVmValue v_saved = F();\nG();\n_ = local_1;\n_ = v_saved;\n_ = H();\n_ = receiver.Property;\n_ = locals[index];";
        let result = clean(code);
        assert!(!result.contains("_ = local_1;"));
        assert!(!result.contains("_ = v_saved;"));
        for retained in ["F()", "G()", "_ = H();", "_ = receiver.Property;", "_ = locals[index];"] {
            assert!(result.contains(retained), "{result}");
        }
        for raw in [
            "ref VmValue local_1 = ref GetRef();\n_ = local_1;\nreturn count;",
            "ref VmValue local_1 = ref Unsafe.NullRef<VmValue>();\n_ = local_1;",
            "VmValue[] locals = new VmValue[2];\nref VmValue local_1 = ref locals[1];\nlocal_1 = ref GetRef();\n_ = local_1;",
            "VmValue[] locals = new VmValue[2];\nlocals = null;\nref VmValue local_1 = ref locals[1];\n_ = local_1;",
            "VmValue[] locals = new VmValue[2];\nref VmValue local_1 = ref locals[2];\n_ = local_1;",
            "VmValue _ = 0;\nVmValue local_1 = F();\nG();\n_ = local_1;\nreturn _;",
            "VmValue @_ = 0;\nVmValue local_1 = F();\nG();\n_ = local_1;\nreturn @_;",
            "VmValue _;\nVmValue local_1 = F();\nG();\n_ = local_1;\nreturn _;",
            "VmValue[] locals = new VmValue[2];\n@locals = null;\nref VmValue local_1 = ref locals[1];\n_ = local_1;",
            "{\nVmValue local_1 = F();\nG();\n_ = local_1;\n}\n{\nref VmValue local_1 = ref Unsafe.NullRef<VmValue>();\n_ = local_1;\n}",
        ] {
            assert!(clean(raw).contains("_ = local_1;"), "{}", clean(raw));
        }
        for raw in [
            "ref VmValue local_1 = ref GetRef();\nreturn count;",
            "VmValue[] locals = new VmValue[2];\nref VmValue local_1 = ref locals[2];\nreturn 0;",
        ] {
            assert!(clean(raw).contains("ref VmValue local_1"), "{}", clean(raw));
        }
    }
    #[test]
    fn stack_index_is_not_moved_after_increment() {
        let code = "VmValue v_1 = stack[sp - 1];\nstack[sp++] = v_1;";
        assert_eq!(clean(code), code);
        let code = "VmValue v_1 = Vm.Address(stack, sp);\nstack[sp++] = v_1;";
        assert_eq!(clean(code), code);
    }
    #[test]
    fn mutable_reads_are_not_moved_before_effectful_calls() {
        let code = "VmValue v_1 = F();\nH(local_0, v_1);";
        assert_eq!(clean(code), code);
        let code = "VmValue v_1 = v_buffer[0];\nMutate(v_buffer);\nreturn v_1;";
        assert_eq!(clean(code), code);
    }
    #[test]
    fn forward_if_preserves_scopes() {
        assert!(clean("if (as_u32(p0) == 0) goto L_1;\nF();\nL_1:\nreturn;").contains("if (as_u32(p0) != 0)"));
        let code = "if (as_u32(p0) == 0) goto L_1;\nVmValue v_1 = F();\nG();\nL_1:\nreturn v_1;";
        assert_eq!(clean(code), code);
    }
    #[test]
    fn drops_unused_scalar_frame_slots() {
        let code = "VmValue local_0 = default;\nVmValue local_1 = default;\nF(local_1);";
        assert_eq!(clean(code), "VmValue local_1 = default;\nF(local_1);");
    }
    #[test]
    fn member_identifiers_are_not_temporary_aliases() {
        let code = "VmValue v_000004_0 = Hashes.v_000004_0;\nVmValue v_00000A_0 = Hashes.v_000004_0;\nF(v_000004_0, v_00000A_0);";
        assert_eq!(clean(code), "F(Hashes.v_000004_0, Hashes.v_000004_0);");
        assert!(!uses_stack("Hashes.sp"));
        assert!(!uses_stack("Natives.@stack()"));
    }
    #[test]
    fn strings_comments_and_label_boundaries_are_opaque() {
        assert_eq!(clean("VmValue v_1 = 7;\nF(v_1, \"v_1\"); // v_1"), "F(7, \"v_1\"); // v_1");
        let code = "VmValue v_1 = F();\nL_000010:\nreturn v_1;";
        assert_eq!(clean(code), "VmValue v_1 = F();\nreturn v_1;");
        assert!(!uses_stack("Vm.StringLiteral(\"stack sp\") /* stack */"));
        assert!(uses_stack("Vm.Address(stack, sp)"));
    }
}
