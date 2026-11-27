//! Private frame arrays (`locals`, `parameters`) as ordinary locals.
//!
//! `frame_escape` separates the frame cells no address can reach, but every cell that a
//! `Vm.Address(locals, n)` consumer touches keeps `ref VmValue local_n = ref locals[n]` and the
//! backing array, even when each of those consumers is a typed load, a typed store or a block
//! operation with a constant access range. Such an array is exactly what `stack_sroa` proves
//! private for the evaluation stack, so this pass reuses that proof unchanged: the frame array is
//! renamed to the evaluation-stack array (only when the function has none left) and the
//! `stack_sroa` dataflow decides. Any address that reaches a call, a return, arithmetic, heap
//! memory or another unknown consumer keeps the complete input function.
//!
//! Parameters start with the argument values instead of zero: the prepared text assigns each
//! cell from its argument before the first statement, and after a successful proof the cell is
//! simply the C# parameter again. See `docs/frame-cells.md`.
use super::stack_sroa::{self, Definitions, Outcome};
use super::stack_lift::tokens;
use super::stack_escape::NativeOutputEffect;

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn member(text: &str, start: usize) -> bool {
    text[..start].trim_end().trim_end_matches('@').trim_end().ends_with('.')
}

fn mentions(line: &str, name: &str) -> usize {
    tokens(line).into_iter().filter(|r| &line[r.clone()] == name && !member(line, r.start)).count()
}

fn rename(line: &str, from: &str, to: &str) -> String {
    let mut text = line.to_owned();
    for span in tokens(line).into_iter().rev() {
        if &line[span.clone()] == from && !member(line, span.start) {
            text.replace_range(span, to);
        }
    }
    text
}

fn indentation(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

/// `as_i32(ValueBytes.I32(e, 0x0))` and `as_u32(ValueBytes.I32(e, 0x0))` are the low 32 bits of
/// `e`: the helper sign-extends bytes 0..4 of a one-cell copy and has no effect or fault, and
/// `e` is evaluated exactly once in both forms. Runs late, after temporaries were inlined.
pub(super) fn simplify_low_reads(mut lines: Vec<String>) -> Vec<String> {
    const HELPER: &str = "(ValueBytes.I32(";
    for line in &mut lines {
        if !line.contains(HELPER) || line.contains('"') || line.contains('\'') {
            continue;
        }
        let mut from = 0;
        while let Some(found) = line[from..].find(HELPER) {
            let at = from + found;
            from = at + 1;
            let wrapped = ["as_i32", "as_u32"].iter().any(|name| {
                line[..at].ends_with(name)
                    && !line[..at - name.len()].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.')
            });
            if !wrapped {
                continue;
            }
            // The helper's argument list, split at its last top-level comma.
            let open = at + HELPER.len() - 1;
            let mut depth = 0usize;
            let mut comma = None;
            let mut close = None;
            for (index, byte) in line.bytes().enumerate().skip(open) {
                match byte {
                    b'(' | b'[' => depth += 1,
                    b')' | b']' => {
                        depth -= 1;
                        if depth == 0 {
                            close = Some(index);
                            break;
                        }
                    }
                    b',' if depth == 1 => comma = Some(index),
                    _ => {}
                }
            }
            let (Some(comma), Some(close)) = (comma, close) else { continue };
            if line[comma + 1..close].trim() != "0x0" || !line[close + 1..].starts_with(')') {
                continue;
            }
            let value = line[open + 1..comma].trim().to_owned();
            line.replace_range(at + 1..close + 1, &value);
        }
    }
    lines
}

struct Prepared {
    lines: Vec<String>,
    /// (cell alias, argument name) for a `parameters` array.
    arguments: Vec<(String, String)>,
}

/// The function text with `array` standing in for the evaluation-stack array.
fn prepare(lines: &[String], array: &str) -> Result<Option<Prepared>, &'static str> {
    let prefix = format!("VmValue[] {array} = new VmValue[");
    let declarations: Vec<usize> =
        lines.iter().enumerate().filter(|(_, l)| l.trim().starts_with(&prefix)).map(|(i, _)| i).collect();
    if declarations.is_empty() {
        return Ok(None);
    }
    if declarations.len() != 1 {
        return Err("several frame array declarations");
    }
    let declaration = declarations[0];
    if lines.iter().any(|line| mentions(line, "stack") != 0) {
        return Err("evaluation stack array still present");
    }
    let rest = &lines[declaration].trim()[prefix.len()..];
    let (count, names): (usize, Option<Vec<&str>>) = if let Some(count) = rest.strip_suffix("];") {
        (count.parse().map_err(|_| "unsupported frame array declaration")?, None)
    } else if let Some(list) = rest.strip_prefix("] { ").and_then(|s| s.strip_suffix(" };")) {
        let names: Vec<&str> = list.split(", ").collect();
        if !names.iter().all(|name| identifier(name)) {
            return Err("unsupported frame array declaration");
        }
        (names.len(), Some(names))
    } else {
        return Err("unsupported frame array declaration");
    };
    let normalized = stack_sroa::normalize(lines);
    let mut result = Vec::with_capacity(normalized.len() + count);
    let mut aliases: Vec<(usize, String)> = Vec::new();
    let mut last_alias = None;
    let alias_prefix = "ref VmValue ";
    for (index, line) in normalized.iter().enumerate() {
        if index == declaration {
            result.push(format!("{}{}", indentation(line), stack_sroa::DECLARATION));
            continue;
        }
        let renamed = rename(line, array, "stack");
        if let Some((name, cell)) = renamed
            .trim()
            .strip_prefix(alias_prefix)
            .and_then(|rest| rest.strip_suffix("];"))
            .and_then(|rest| rest.split_once(" = ref stack["))
        {
            let cell: usize = cell.parse().map_err(|_| "dynamic frame alias")?;
            if cell >= count {
                return Err("frame alias outside the array");
            }
            aliases.push((cell, name.to_owned()));
            last_alias = Some(result.len());
        }
        result.push(renamed);
    }
    let mut arguments = Vec::new();
    if let (Some(names), Some(last)) = (names, last_alias) {
        // Everything up to the last alias must be a declaration, so the argument values are in
        // the cells before any statement or label.
        for line in &result[declaration + 1..=last] {
            let text = line.trim();
            let scalar =
                text.strip_prefix("VmValue ").and_then(|rest| rest.strip_suffix(" = default;")).is_some_and(identifier);
            if !(text.starts_with("VmValue[] ") || text.starts_with(alias_prefix) || scalar) {
                return Err("frame prologue not recognized");
            }
        }
        let indent = indentation(&result[last]).to_owned();
        let mut at = last + 1;
        aliases.sort();
        for (cell, alias) in &aliases {
            result.insert(at, format!("{indent}{alias} = {};", names[*cell]));
            arguments.push((alias.clone(), names[*cell].to_owned()));
            at += 1;
        }
    }
    Ok(Some(Prepared { lines: result, arguments }))
}

/// After the proof: a parameter cell is the C# parameter itself. The argument name occurs only
/// in the signature and in the initial assignment, so renaming the cell to it changes nothing.
fn restore_parameters(mut lines: Vec<String>, arguments: &[(String, String)]) -> Result<Vec<String>, &'static str> {
    for (alias, name) in arguments {
        let initial = format!("{alias} = {name};");
        let declared = format!("VmValue {alias} = default;");
        let mut assignments = 0;
        let mut declarations = 0;
        for line in &lines {
            let text = line.trim();
            if text == initial {
                assignments += 1;
            } else if text == declared {
                declarations += 1;
            } else if mentions(line, name) != 0 && !text.starts_with("public static ") && !text.starts_with("//") {
                return Err("argument name used besides its frame cell");
            }
        }
        if assignments != 1 || declarations != 1 {
            return Err("frame prologue not recognized");
        }
        lines.retain(|line| {
            let text = line.trim();
            text != initial && text != declared
        });
        for line in &mut lines {
            let text = line.trim();
            if !text.starts_with("public static ") && !text.starts_with("//") && mentions(line, alias) != 0 {
                *line = rename(line, alias, name);
            }
        }
    }
    Ok(lines)
}

fn recover_array(
    lines: &[String],
    array: &str,
    effects: &[NativeOutputEffect],
    callees: Option<&dyn stack_sroa::Callees>,
    definitions: &mut Definitions,
) -> Result<Option<(Vec<String>, Outcome)>, &'static str> {
    let Some(prepared) = prepare(lines, array)? else { return Ok(None) };
    let mut probe = Definitions::default();
    let (cells, outcome) = stack_sroa::recover_prepared(&prepared.lines, effects, callees, &mut probe)?;
    let cells = restore_parameters(cells, &prepared.arguments)?;
    definitions.merge(probe);
    Ok(Some((cells, outcome)))
}

/// Rewrite one flat function, one frame array at a time. An array is rewritten only when the
/// complete proof holds for it; otherwise its text is unchanged. The second value lists the
/// outcome per array that the function declares.
pub(super) fn recover(
    lines: Vec<String>,
    effects: &[NativeOutputEffect],
    callees: Option<&dyn stack_sroa::Callees>,
    definitions: &mut Definitions,
) -> (Vec<String>, Vec<(&'static str, Outcome)>) {
    let mut lines = lines;
    let mut outcomes = Vec::new();
    for array in ["locals", "parameters"] {
        match recover_array(&lines, array, effects, callees, definitions) {
            Ok(None) => {}
            Ok(Some((cells, outcome))) => {
                lines = cells;
                outcomes.push((array, outcome));
            }
            Err(reason) => outcomes.push((array, Outcome::Refused(reason))),
        }
    }
    (lines, outcomes)
}

#[cfg(test)]
mod tests;
