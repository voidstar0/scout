//! Recover structured control flow from the emitted basic-block graph.
//!
//! A region is accepted only when its labels have no side entrances and its declarations do not
//! escape the scope we introduce. Branches not representable by the current enclosing loop remain
//! gotos. This includes irreducible flow and jumps out of multiple nested loops.
use std::collections::HashMap;
use std::ops::Range;

use super::tokens;

#[derive(Clone, Debug)]
struct Jump {
    condition: Option<String>,
    target: String,
}

fn label(line: &str) -> Option<&str> {
    let name = line.trim().strip_suffix(':')?;
    (name.starts_with("L_") && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')).then_some(name)
}

fn jump(line: &str) -> Option<Jump> {
    let line = line.trim();
    if let Some(target) = line.strip_prefix("goto ").and_then(|s| s.strip_suffix(';')) {
        return Some(Jump { condition: None, target: target.to_owned() });
    }
    let (condition, target) = line.strip_prefix("if (")?.rsplit_once(") goto ")?;
    let target = target.strip_suffix(';')?;
    Some(Jump { condition: Some(simplify_condition(condition)), target: target.to_owned() })
}

pub(super) fn declared(line: &str) -> Option<&str> {
    let line = line.trim().strip_prefix("ref ").unwrap_or(line.trim());
    let left = line.split_once(" = ").map_or_else(|| line.strip_suffix(';'), |(left, _)| Some(left))?;
    let (kind, name) = left.rsplit_once(' ')?;
    let name = name.strip_prefix('@').unwrap_or(name);
    if name.is_empty() || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') {
        return None;
    }
    (matches!(kind, "VmValue" | "VmValues" | "int" | "uint" | "long" | "ulong" | "float" | "double" | "bool" | "var")
        || kind.ends_with("[]"))
    .then_some(name)
}

/// Ignore punctuation inside literals/comments when recognizing the outer comparison.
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

fn comparison(condition: &str) -> Option<(usize, &'static str)> {
    let bytes = code_mask(condition);
    let mut depth = 0;
    let mut found = None;
    for (i, &c) in bytes.iter().enumerate() {
        match c {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth -= 1,
            _ => {}
        }
        if depth != 0 {
            continue;
        }
        if matches!(c, b'?' | b'&' | b'|') {
            return None;
        }
        for operator in [" == ", " != ", " < ", " > ", " <= ", " >= "] {
            if bytes[i..].starts_with(operator.as_bytes()) {
                if found.is_some() {
                    return None;
                }
                found = Some((i, operator));
            }
        }
    }
    found
}

fn simplify_condition(condition: &str) -> String {
    simplify_condition_depth(condition, 0)
}

fn simplify_condition_depth(condition: &str, depth: usize) -> String {
    if depth >= 32 {
        return condition.to_owned();
    }
    let Some((at, operator)) = comparison(condition) else {
        return condition.to_owned();
    };
    if !matches!(operator, " == " | " != ") || condition[at + operator.len()..].trim() != "0" {
        return condition.to_owned();
    }
    let lhs = condition[..at].trim();
    let Some(inner) = ["as_u32(", "as_i32(", "as_u64(", "as_i64("]
        .into_iter()
        .find_map(|prefix| lhs.strip_prefix(prefix).and_then(|s| s.strip_suffix(')')))
    else {
        return condition.to_owned();
    };
    let inner = inner.trim();
    let Some(inner) = inner.strip_prefix('(').and_then(|s| s.strip_suffix(')')).filter(|s| balanced(s)) else {
        return condition.to_owned();
    };
    let Some(predicate) = inner.strip_suffix(" ? 1U : 0U") else {
        return condition.to_owned();
    };
    if !balanced(predicate) {
        return condition.to_owned();
    }
    // NOT bytecode can wrap an already materialized Boolean. Peel every proven
    // zero/one wrapper before inversion, retaining a single evaluation of the predicate.
    let predicate = simplify_condition_depth(predicate, depth + 1);
    if operator == " == " {
        negate(&predicate)
    } else {
        predicate
    }
}

/// Invert only equality, or integral order comparisons. Reversing `<` to `>=` for floats changes
/// NaN behavior, so comparisons involving as_f32/as_f64 retain an explicit negation.
pub(super) fn negate(condition: &str) -> String {
    let condition = condition.trim();
    if let Some(inner) = condition.strip_prefix("!(").and_then(|s| s.strip_suffix(')')) {
        if balanced(inner) {
            return inner.to_owned();
        }
    }
    if condition == "true" {
        return "false".into();
    }
    if condition == "false" {
        return "true".into();
    }
    let floating = condition.contains("as_f32(") || condition.contains("as_f64(");
    if let Some((at, operator)) = comparison(condition) {
        let integral_cast = |value: &str| {
            ["as_i32(", "as_u32(", "as_i64(", "as_u64("].iter().any(|cast| {
                value.starts_with(cast)
                    && value.strip_prefix(cast).and_then(|v| v.strip_suffix(')')).is_some_and(balanced)
            })
        };
        let lhs = condition[..at].trim();
        let rhs = condition[at + operator.len()..].trim();
        let literal = rhs.strip_prefix('-').unwrap_or(rhs);
        let integer_literal = !literal.is_empty()
            && literal.as_bytes()[0].is_ascii_digit()
            && literal.bytes().all(|c| c.is_ascii_hexdigit() || matches!(c, b'x' | b'X' | b'U' | b'L'));
        let integral = !floating && integral_cast(lhs) && (integral_cast(rhs) || integer_literal);
        let opposite = match operator {
            " == " => Some(" != "),
            " != " => Some(" == "),
            " < " if integral => Some(" >= "),
            " > " if integral => Some(" <= "),
            " <= " if integral => Some(" > "),
            " >= " if integral => Some(" < "),
            _ => None,
        };
        if let Some(opposite) = opposite {
            return format!("{}{}{}", &condition[..at], opposite, &condition[at + operator.len()..]);
        }
    }
    format!("!({condition})")
}

fn balanced(text: &str) -> bool {
    let mut depth = 0;
    for c in code_mask(text) {
        match c {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

struct Graph<'a> {
    lines: &'a [String],
    labels: HashMap<String, usize>,
    label_positions: Vec<usize>,
    incoming: HashMap<usize, Vec<usize>>,
    uses: HashMap<String, (usize, usize)>,
    declarations: Vec<Option<String>>,
    jumps: Vec<Option<Jump>>,
    /// Lexical scope at each line, to keep switches and other existing blocks opaque.
    scopes: Vec<usize>,
}

#[derive(Clone, Default)]
struct LoopContext {
    continue_target: Option<String>,
    break_target: Option<String>,
}

impl<'a> Graph<'a> {
    fn new(lines: &'a [String]) -> Self {
        let labels: HashMap<_, _> =
            lines.iter().enumerate().filter_map(|(i, line)| label(line).map(|l| (l.to_owned(), i))).collect();
        let mut incoming = HashMap::<usize, Vec<usize>>::new();
        let mut uses = HashMap::<String, (usize, usize)>::new();
        let mut scopes = Vec::new();
        let mut scope_stack = vec![0usize];
        let mut next_scope = 1;
        for (index, line) in lines.iter().enumerate() {
            let trimmed = line.trim();
            if trimmed == "}" && scope_stack.len() > 1 {
                scope_stack.pop();
            }
            scopes.push(*scope_stack.last().unwrap());
            if trimmed == "{" {
                scope_stack.push(next_scope);
                next_scope += 1;
            }
            let parts = tokens(line);
            for (n, range) in parts.iter().enumerate() {
                let name = line[range.clone()].trim_start_matches('@');
                uses.entry(name.to_owned()).and_modify(|v| v.1 = index).or_insert((index, index));
                if name == "goto" {
                    if let Some(target) = parts.get(n + 1).and_then(|r| labels.get(&line[r.clone()])) {
                        incoming.entry(*target).or_default().push(index);
                    }
                }
            }
        }
        let mut label_positions: Vec<usize> = labels.values().copied().collect();
        label_positions.sort_unstable();
        Self {
            lines,
            labels,
            label_positions,
            incoming,
            uses,
            scopes,
            declarations: lines.iter().map(|l| declared(l).map(str::to_owned)).collect(),
            jumps: lines.iter().map(|l| jump(l)).collect(),
        }
    }

    fn scope_safe(&self, region: Range<usize>) -> bool {
        self.declarations[region.clone()]
            .iter()
            .flatten()
            .all(|name| self.uses.get(name).is_none_or(|&(first, last)| first >= region.start && last < region.end))
    }

    /// The entry label can have incoming edges from outside; every other label must be local.
    fn single_entry(&self, region: Range<usize>, entry: Option<usize>) -> bool {
        let lo = self.label_positions.partition_point(|&at| at < region.start);
        for &at in &self.label_positions[lo..] {
            if at >= region.end {
                break;
            }
            if Some(at) == entry {
                continue;
            }
            if let Some(sources) = self.incoming.get(&at) {
                if !sources.iter().all(|source| region.contains(source)) {
                    return false;
                }
            }
        }
        true
    }

    fn same_scope(&self, a: usize, b: usize) -> bool {
        self.scopes[a] == self.scopes[b]
    }

    fn line(&self, index: usize, indent: usize, context: &LoopContext, out: &mut Vec<String>) {
        let line = &self.lines[index];
        let mut rendered = line.trim_start().to_owned();
        if let Some(branch) = &self.jumps[index] {
            rendered = branch
                .condition
                .as_ref()
                .map_or_else(|| format!("goto {};", branch.target), |c| format!("if ({c}) goto {};", branch.target));
            let action = if context.continue_target.as_deref() == Some(&branch.target) {
                Some("continue;")
            } else if context.break_target.as_deref() == Some(&branch.target) {
                Some("break;")
            } else {
                None
            };
            if let Some(action) = action {
                rendered =
                    branch.condition.as_ref().map_or_else(|| action.to_owned(), |c| format!("if ({c}) {action}"));
            }
        }
        // A switch's case indentation is relative to its surrounding function body.
        let extra = if rendered.starts_with("case ") || rendered.starts_with("default:") { 1 } else { 0 };
        for line in rendered.lines() {
            out.push(format!("{}{}", "    ".repeat(indent + extra), line));
        }
    }

    fn block(&self, keyword: &str, range: Range<usize>, indent: usize, context: &LoopContext, out: &mut Vec<String>) {
        out.push(format!("{}{keyword}", "    ".repeat(indent)));
        out.push(format!("{}{{", "    ".repeat(indent)));
        self.region(range, indent + 1, context, out);
        out.push(format!("{}}}", "    ".repeat(indent)));
    }

    fn region(&self, range: Range<usize>, indent: usize, context: &LoopContext, out: &mut Vec<String>) {
        let mut at = range.start;
        while at < range.end {
            // A branch to this region's immediate continuation is redundant when every
            // remaining line is the same unconditional jump. Keep the condition evaluation:
            // apparently empty bytecode branches can still read memory or throw.
            if let Some(target) = self.lines.get(range.end).and_then(|line| label(line)) {
                if let Some(branch) = self.jumps[at].as_ref().filter(|branch| branch.target == target) {
                    if self.same_scope(at, range.end)
                        && (at + 1..range.end).all(|next| {
                            self.same_scope(at, next)
                                && self.jumps[next]
                                    .as_ref()
                                    .is_some_and(|jump| jump.condition.is_none() && jump.target == target)
                        })
                    {
                        if let Some(condition) = &branch.condition {
                            out.push(format!("{}_ = {condition};", "    ".repeat(indent)));
                        }
                        return;
                    }
                }
            }
            if let Some(next) = self.rotated_loop(at, range.end, indent, context, out) {
                at = next;
                continue;
            }
            if label(&self.lines[at]).is_some() {
                if let Some(next) = self.loop_region(at, range.end, indent, out) {
                    at = next;
                    continue;
                }
            }
            if let Some(next) = self.guarded_diamond(at, range.end, indent, context, out) {
                at = next;
                continue;
            }
            if let Some(next) = self.conditional(at, range.end, indent, context, out) {
                at = next;
                continue;
            }
            self.line(at, indent, context, out);
            at += 1;
        }
    }

    /// Two guards sharing a fallback may have an effectful prelude between them. Capture
    /// only the second Boolean, preserving the prelude's conditional execution and order.
    /// Both alternatives then have one lexical body, without duplicating their effects.
    fn guarded_diamond(
        &self,
        at: usize,
        limit: usize,
        indent: usize,
        context: &LoopContext,
        out: &mut Vec<String>,
    ) -> Option<usize> {
        let first = self.jumps[at].as_ref()?;
        let first_condition = first.condition.as_ref()?;
        let &fallback = self.labels.get(&first.target)?;
        if fallback <= at + 3 || fallback >= limit || !self.same_scope(at, fallback) {
            return None;
        }
        let tail = self.jumps[fallback - 1].as_ref().filter(|j| j.condition.is_none())?;
        let &end = self.labels.get(&tail.target)?;
        if end <= fallback || end > limit || !self.same_scope(at, end) {
            return None;
        }
        let second_at = (at + 1..fallback - 1).find(|&i| self.jumps[i].is_some())?;
        let second = self.jumps[second_at].as_ref()?;
        let second_condition = second.condition.as_ref()?;
        let prelude = at + 1..second_at;
        let success = second_at + 1..fallback - 1;
        let failure = fallback + 1..end;
        let sources = self.incoming.get(&fallback)?;
        if prelude.is_empty()
            || second.target != first.target
            || sources.len() != 2
            || !sources.contains(&at)
            || !sources.contains(&second_at)
            || !self.same_scope(at, second_at)
            || !self.single_entry(prelude.start..success.end, None)
            || !self.single_entry(failure.clone(), None)
            || !self.scope_safe(prelude.start..second_at + 1)
            || !self.scope_safe(success.clone())
            || !self.scope_safe(failure.clone())
            || (prelude.start..second_at + 1).any(|i| {
                tokens(&self.lines[i]).iter().any(|r| matches!(&self.lines[i][r.clone()], "out" | "is" | "delegate"))
            })
            || prelude.clone().any(|i| {
                let line = self.lines[i].trim();
                let mask = code_mask(line);
                let mut depth = 0isize;
                let untracked_declaration = mask.iter().any(|&c| match c {
                    b'(' | b'[' => {
                        depth += 1;
                        false
                    }
                    b')' | b']' => {
                        depth -= 1;
                        false
                    }
                    b',' => depth == 0,
                    b'{' | b'}' => true,
                    _ => false,
                }) || line
                    .split_once(" = ")
                    .is_some_and(|(lhs, _)| lhs.contains(' ') && self.declarations[i].is_none());
                !self.same_scope(at, i)
                    || untracked_declaration
                    || label(line).is_some()
                    || line == "{"
                    || line == "}"
                    || ["return", "throw", "break", "continue"]
                        .iter()
                        .any(|word| crate::lower::stack_lift::begins_with_keyword(line, word))
                    || !line.ends_with(';')
            })
        {
            return None;
        }
        let mut name = "branchSelected".to_owned();
        let mut suffix = 2;
        while self.uses.contains_key(&name) {
            name = format!("branchSelected{suffix}");
            suffix += 1;
        }
        // Multiple disjoint diamonds in the same method need distinct generated declarations.
        let base = name.clone();
        while out.iter().any(|line| tokens(line).iter().any(|r| line[r.clone()].trim_start_matches('@') == name)) {
            name = format!("{base}{suffix}");
            suffix += 1;
        }
        out.push(format!("{}bool {name} = false;", "    ".repeat(indent)));
        out.push(format!("{}if ({})", "    ".repeat(indent), negate(first_condition)));
        out.push(format!("{}{{", "    ".repeat(indent)));
        self.region(prelude, indent + 1, context, out);
        out.push(format!("{}{name} = {};", "    ".repeat(indent + 1), negate(second_condition)));
        out.push(format!("{}}}", "    ".repeat(indent)));
        self.block(&format!("if ({name})"), success, indent, context, out);
        self.block("else", failure, indent, context, out);
        Some(end)
    }

    fn conditional(
        &self,
        at: usize,
        limit: usize,
        indent: usize,
        context: &LoopContext,
        out: &mut Vec<String>,
    ) -> Option<usize> {
        let branch = self.jumps[at].as_ref()?;
        let condition = branch.condition.as_ref()?;
        let &target = self.labels.get(&branch.target)?;
        if target <= at || target >= limit || !self.same_scope(at, target) {
            return None;
        }
        // Adjacent tests of the same exit form a short-circuit disjunction. Combining their
        // inverses with && retains both evaluation order and the conditional execution of effects.
        let mut header_end = at;
        let mut conditions = vec![negate(condition)];
        while header_end + 1 < target {
            let Some(next) = self.jumps[header_end + 1].as_ref().filter(|j| j.target == branch.target) else {
                break;
            };
            let Some(next_condition) = next.condition.as_ref() else {
                break;
            };
            conditions.push(negate(next_condition));
            header_end += 1;
        }
        let guard = if conditions.len() == 1 {
            conditions.remove(0)
        } else {
            conditions.iter().map(|c| format!("({c})")).collect::<Vec<_>>().join(" && ")
        };
        // The then arm's final jump identifies a common successor for an if/else diamond.
        if target > header_end + 1 {
            if let Some(tail) = self.jumps[target - 1].as_ref().filter(|j| j.condition.is_none()) {
                if let Some(&end) = self.labels.get(&tail.target).filter(|&&end| end > target && end <= limit) {
                    let then_arm = header_end + 1..target - 1;
                    let else_arm = target + 1..end;
                    let else_sources = self.incoming.get(&target).map(Vec::as_slice).unwrap_or(&[]);
                    if else_sources.len() == header_end - at + 1
                        && else_sources.iter().all(|source| (at..=header_end).contains(source))
                        && self.same_scope(at, end)
                        && self.single_entry(then_arm.clone(), None)
                        && self.single_entry(else_arm.clone(), None)
                        && self.scope_safe(then_arm.clone())
                        && self.scope_safe(else_arm.clone())
                    {
                        let only_exit = |range: Range<usize>| {
                            range.into_iter().all(|index| {
                                self.jumps[index]
                                    .as_ref()
                                    .is_some_and(|jump| jump.condition.is_none() && jump.target == tail.target)
                            })
                        };
                        if only_exit(then_arm.clone()) && only_exit(else_arm.clone()) {
                            out.push(format!("{}_ = {guard};", "    ".repeat(indent)));
                        } else if then_arm.is_empty() && !else_arm.is_empty() {
                            self.block(&format!("if ({})", negate(&guard)), else_arm, indent, context, out);
                        } else {
                            self.block(&format!("if ({guard})"), then_arm, indent, context, out);
                            if !else_arm.is_empty() {
                                self.block("else", else_arm, indent, context, out);
                            }
                        }
                        return Some(end);
                    }
                }
            }
        }
        let body = header_end + 1..target;
        if !self.single_entry(body.clone(), None) || !self.scope_safe(body.clone()) {
            return None;
        }
        self.block(&format!("if ({guard})"), body, indent, context, out);
        Some(target)
    }

    fn loop_region(&self, head: usize, limit: usize, indent: usize, out: &mut Vec<String>) -> Option<usize> {
        let name = label(&self.lines[head])?;
        let sources = self.incoming.get(&head)?;
        // Use the outermost eligible latch; nested loops are reconstructed recursively.
        for &latch in sources.iter().rev() {
            if latch <= head || latch >= limit || !self.same_scope(head, latch) {
                continue;
            }
            let Some(backedge) = self.jumps[latch].as_ref() else {
                continue;
            };
            if !self.single_entry(head..latch + 1, Some(head)) || !self.scope_safe(head + 1..latch + 1) {
                continue;
            }
            let default_context = LoopContext::default();
            if let Some(condition) = &backedge.condition {
                self.line(head, indent, &default_context, out);
                let body = head + 1..latch;
                let condition_names: Vec<_> =
                    tokens(condition).iter().map(|r| condition[r.clone()].trim_start_matches('@')).collect();
                let condition_uses_body_local =
                    self.declarations[body.clone()].iter().flatten().any(|d| condition_names.contains(&d.as_str()));
                if !condition_uses_body_local {
                    self.block("do", body, indent, &default_context, out);
                    out.push(format!("{}while ({condition});", "    ".repeat(indent)));
                } else {
                    out.push(format!("{}while (true)", "    ".repeat(indent)));
                    out.push(format!("{}{{", "    ".repeat(indent)));
                    self.region(body, indent + 1, &default_context, out);
                    out.push(format!("{}if ({}) break;", "    ".repeat(indent + 1), negate(condition)));
                    out.push(format!("{}}}", "    ".repeat(indent)));
                }
                return Some(latch + 1);
            }
            // A guard near the head exits to the first label after the latch. Any prelude must
            // stay inside the loop and run before every condition evaluation.
            let mut guard = None;
            for i in head + 1..latch {
                if !self.same_scope(head, i) {
                    break;
                }
                if let Some(branch) = &self.jumps[i] {
                    if let Some(condition) = &branch.condition {
                        if self.labels.get(&branch.target) == Some(&(latch + 1)) {
                            guard = Some((i, branch, condition));
                        }
                    }
                    break;
                }
                if label(&self.lines[i]).is_some()
                    || crate::lower::stack_lift::begins_with_keyword(self.lines[i].trim(), "return")
                    || !self.same_scope(head, i)
                {
                    break;
                }
            }
            self.line(head, indent, &default_context, out);
            let loop_context = LoopContext {
                continue_target: Some(name.to_owned()),
                break_target: guard.map(|(_, b, _)| b.target.clone()),
            };
            if let Some((check, _, condition)) = guard {
                if check == head + 1 {
                    self.block(&format!("while ({})", negate(condition)), check + 1..latch, indent, &loop_context, out);
                } else {
                    out.push(format!("{}while (true)", "    ".repeat(indent)));
                    out.push(format!("{}{{", "    ".repeat(indent)));
                    self.region(head + 1..check, indent + 1, &loop_context, out);
                    out.push(format!("{}if ({condition}) break;", "    ".repeat(indent + 1)));
                    self.region(check + 1..latch, indent + 1, &loop_context, out);
                    out.push(format!("{}}}", "    ".repeat(indent)));
                }
            } else {
                self.block("while (true)", head + 1..latch, indent, &loop_context, out);
            }
            return Some(latch + 1);
        }
        None
    }

    fn rotated_loop(
        &self,
        at: usize,
        limit: usize,
        indent: usize,
        outer: &LoopContext,
        out: &mut Vec<String>,
    ) -> Option<usize> {
        let initial = self.jumps[at].as_ref().filter(|j| j.condition.is_none())?;
        let &test = self.labels.get(&initial.target)?;
        let body = at + 1;
        let body_label = label(self.lines.get(body)?)?;
        if test <= body || test >= limit || !self.same_scope(at, test) {
            return None;
        }
        let mut latch = test + 1;
        while latch < limit
            && self.jumps[latch].is_none()
            && label(&self.lines[latch]).is_none()
            && self.same_scope(at, latch)
            && !crate::lower::stack_lift::begins_with_keyword(self.lines[latch].trim(), "return")
        {
            latch += 1;
        }
        if latch >= limit || !self.same_scope(at, latch) {
            return None;
        }
        let branch = self.jumps.get(latch)?.as_ref()?;
        let condition = branch.condition.as_ref()?;
        if branch.target != body_label || !self.single_entry(at..latch + 1, None) || !self.scope_safe(body..latch + 1) {
            return None;
        }
        // Moving the test ahead of the body must not move a use ahead of its declaration.
        if self.declarations[body..test]
            .iter()
            .flatten()
            .any(|d| self.uses.get(d).is_some_and(|&(_, last)| last > test))
        {
            return None;
        }
        let context = LoopContext { continue_target: Some(initial.target.clone()), break_target: None };
        let mut rendered = Vec::new();
        if latch == test + 1 {
            self.block(&format!("while ({condition})"), body..test, indent, &context, &mut rendered);
        } else {
            rendered.push(format!("{}while (true)", "    ".repeat(indent)));
            rendered.push(format!("{}{{", "    ".repeat(indent)));
            self.region(test + 1..latch, indent + 1, outer, &mut rendered);
            rendered.push(format!("{}if ({}) break;", "    ".repeat(indent + 1), negate(condition)));
            self.region(body..test, indent + 1, &context, &mut rendered);
            rendered.push(format!("{}}}", "    ".repeat(indent)));
        }
        // Neither form prints the label of the test. A jump to it from the loop's own level
        // became `continue`, but one from inside a nested loop cannot (`continue` would bind to
        // the inner loop) and is still a `goto`. Then the test keeps its label at the top of
        // the loop body, where such a jump continues this loop exactly as the bytecode does.
        if jumps_to(&rendered, &initial.target) {
            rendered.clear();
            rendered.push(format!("{}while (true)", "    ".repeat(indent)));
            rendered.push(format!("{}{{", "    ".repeat(indent)));
            self.line(test, indent + 1, &LoopContext::default(), &mut rendered);
            self.region(test + 1..latch, indent + 1, outer, &mut rendered);
            rendered.push(format!("{}if ({}) break;", "    ".repeat(indent + 1), negate(condition)));
            self.region(body..test, indent + 1, &context, &mut rendered);
            rendered.push(format!("{}}}", "    ".repeat(indent)));
        }
        out.append(&mut rendered);
        Some(latch + 1)
    }
}

/// Whether any of `lines` still jumps to `target`.
fn jumps_to(lines: &[String], target: &str) -> bool {
    lines.iter().flat_map(|line| line.lines()).any(|part| {
        let parts = tokens(part);
        parts.windows(2).any(|pair| &part[pair[0].clone()] == "goto" && &part[pair[1].clone()] == target)
    })
}

pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    let graph = Graph::new(&lines);
    let function_body = lines.iter().position(|l| l.trim() == "{").zip(lines.iter().rposition(|l| l.trim() == "}"));
    let (start, end, indent) = if lines.iter().any(|l| l.trim().starts_with("public static ")) {
        function_body.map_or((0, lines.len(), 0), |(open, close)| (open + 1, close, 2))
    } else {
        (0, lines.len(), 0)
    };
    let mut output = lines[..start].to_vec();
    graph.region(start..end, indent, &LoopContext::default(), &mut output);
    output.extend_from_slice(&lines[end..]);
    // An unconditional jump to the immediately following label has no observable operation.
    // Do not remove conditional jumps here: evaluating their condition can have effects.
    let mut keep = vec![true; output.len()];
    let mut any_dropped = false;
    for i in 0..output.len().saturating_sub(1) {
        if let Some(target) = output[i].trim().strip_prefix("goto ").and_then(|s| s.strip_suffix(';')) {
            if label(&output[i + 1]) == Some(target) {
                keep[i] = false;
                any_dropped = true;
            }
        }
    }
    if any_dropped {
        let mut idx = 0;
        output.retain(|_| {
            let k = keep[idx];
            idx += 1;
            k
        });
    }
    // Labels whose only incoming edges were consumed by a structured region are now unnecessary.
    let mut referenced = HashMap::<String, usize>::new();
    for line in &output {
        for part in line.lines() {
            let parts = tokens(part);
            for pair in parts.windows(2) {
                if &part[pair[0].clone()] == "goto" {
                    *referenced.entry(part[pair[1].clone()].to_owned()).or_default() += 1;
                }
            }
        }
    }
    output.retain(|l| label(l).is_none_or(|l| referenced.contains_key(l)));
    // Every remaining jump must have its label. A structured form that lost one would not
    // compile; the flat statements it was built from are always valid, so keep those.
    let defined: std::collections::HashSet<&str> = output.iter().filter_map(|line| label(line)).collect();
    if referenced.keys().any(|target| !defined.contains(target.as_str()) && graph.labels.contains_key(target)) {
        return lines;
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    fn structured(text: &str) -> String {
        recover(text.lines().map(str::to_owned).collect()).join("\n")
    }

    const CASES: &[(&str, &str)] = &[
        ("diamond", "if (x <= 0) goto L_else;\nx = Tick(x) + 2;\ngoto L_end;\nL_else:\nx = Tick(x) - 2;\nL_end:\nreturn x;"),
        ("while", "L_head:\nif (x <= 0) goto L_exit;\nx = Tick(x) - 1;\ngoto L_head;\nL_exit:\nreturn x;"),
        ("do", "L_head:\nx = Tick(x) - 1;\nif (x > 0) goto L_head;\nreturn x;"),
        ("while_prelude", "L_head:\nint test = Tick(x);\nif (test <= 0) goto L_exit;\nx--;\ngoto L_head;\nL_exit:\nreturn x;"),
        ("do_scoped_condition", "L_head:\nint test = Tick(x);\nx--;\nif (test > 0) goto L_head;\nreturn x;"),
        ("rotated", "goto L_test;\nL_body:\nx = Tick(x) - 1;\nL_test:\nif (x > 0) goto L_body;\nreturn x;"),
        ("rotated_prelude", "goto L_test;\nL_body:\nx--;\nL_test:\nint test = Tick(x);\nif (test > 0) goto L_body;\nreturn x;"),
        ("continue_break", "L_head:\nif (x <= 0) goto L_exit;\nx = Tick(x) - 1;\nif (x == 3) goto L_head;\nif (x == 1) goto L_exit;\nTick(x + 20);\ngoto L_head;\nL_exit:\nreturn x;"),
        ("nested", "int y = 0;\nL_outer:\nif (x <= 0) goto L_exit;\nint inner = 3;\nL_inner:\nif (inner <= 0) goto L_next;\ninner--;\nif (inner == 2) goto L_inner;\nif (x == 2) goto L_exit;\ny += Tick(x);\ngoto L_inner;\nL_next:\nx--;\ngoto L_outer;\nL_exit:\nreturn x + y;"),
        ("side_entry", "if (x > 2) goto L_middle;\nL_head:\nif (x <= 0) goto L_exit;\nx--;\nL_middle:\nx = Tick(x) - 1;\nif (x > 0) goto L_head;\nL_exit:\nreturn x;"),
        ("do_restart", "L_head:\nx = Tick(x) - 1;\nif (x == 3) goto L_head;\nTick(20);\nif (x > 0) goto L_head;\nreturn x;"),
        ("float_nan", "if (as_f64(x) < double.NaN) goto L_exit;\nx = Tick(x) + 1;\nL_exit:\nreturn x;"),
        ("short_circuit", "if (Tick(x) < 0) goto L_exit;\nif (Tick(x + 1) > 5) goto L_exit;\nx = Tick(x) + 3;\nL_exit:\nreturn x;"),
        ("nested_boolean", "if (as_u32((as_i32((Tick(x) == Tick(2) ? 1U : 0U)) == 0 ? 1U : 0U)) == 0) goto L_else;\ngoto L_end;\nL_else:\nx = Tick(20);\nL_end:\nreturn x;"),
        ("empty_then_float", "if (as_f64(x) < double.NaN) goto L_else;\ngoto L_end;\nL_else:\nx = Tick(20);\nL_end:\nreturn x;"),
        ("empty_else", "if (Tick(x) == 2) goto L_else;\nx = Tick(20);\ngoto L_end;\nL_else:\nL_end:\nreturn x;"),
        ("empty_arms", "if (Tick(x) == 2) goto L_else;\ngoto L_end;\nL_else:\nL_end:\nreturn x;"),
        ("duplicate_continuation", "if (Tick(x) == 0) goto L_end;\nif (Tick(x + 1) != 0) goto L_end;\ngoto L_end;\nL_end:\nreturn x;"),
        ("continuation_effect", "if (Tick(x) == 0) goto L_end;\nif (Tick(x + 1) != 0) goto L_end;\nTick(20);\ngoto L_end;\nL_end:\nreturn x;"),
        ("different_continuation", "if (Tick(x) == 0) goto L_end;\nif (Tick(x + 1) != 0) goto L_other;\ngoto L_end;\nL_other:\nx = Tick(20);\nL_end:\nreturn x;"),
        ("nested_empty_diamond", "if (Tick(x) == 0) goto L_end;\nif (Tick(x + 1) == 0) goto L_other;\ngoto L_end;\nL_other:\ngoto L_end;\nL_end:\nreturn x;"),
        ("nested_live_diamond", "if (Tick(x) == 0) goto L_end;\nif (Tick(x + 1) == 0) goto L_other;\nx = Tick(20);\ngoto L_end;\nL_other:\nx = Tick(21);\nL_end:\nreturn x;"),
        ("guard_prelude", "if (Tick(x) == 0) goto L_other;\nx = Tick(x + 1);\nif (Tick(x) != 4) goto L_other;\nx = Tick(20);\ngoto L_end;\nL_other:\nx = Tick(21);\nL_end:\nreturn x;"),
        ("guard_local", "if (Tick(x) == 0) goto L_other;\nint test = Tick(x + 1);\nif (Tick(test) != 4) goto L_other;\nx = Tick(20);\ngoto L_end;\nL_other:\nx = Tick(21);\nL_end:\nreturn x;"),
        ("guard_nan", "if (Tick(x) == 0) goto L_other;\nx = Tick(x + 1);\nif (as_f64(Tick(x)) < double.NaN) goto L_other;\nx = Tick(20);\ngoto L_end;\nL_other:\nx = Tick(21);\nL_end:\nreturn x;"),
        ("guard_name", "bool @branchSelected = true;\nif (Tick(x) == 0) goto L_other;\nx = Tick(x + 1);\nif (Tick(x) != 4) goto L_other;\nx = Tick(20);\ngoto L_end;\nL_other:\nx = Tick(21);\nL_end:\nreturn @branchSelected ? x : 30;"),
        ("guard_side_entry", "if (x == 0) goto L_middle;\nif (Tick(x) == 0) goto L_other;\nx = Tick(x + 1);\nL_middle:\nif (Tick(x) != 4) goto L_other;\nx = Tick(20);\ngoto L_end;\nL_other:\nx = Tick(21);\nL_end:\nreturn x;"),
        // A jump from a nested loop to the test of the enclosing rotated loop ("continue outer"):
        // the test keeps its label inside the loop (audit, missing label CS0159).
        ("rotated_nested_continue", "int outer = 3;\nint inner = 0;\ngoto L_otest;\nL_obody:\ninner = 2;\ngoto L_itest;\nL_ibody:\ninner--;\nif (x == inner) goto L_otest;\nx = Tick(x) - 1;\nL_itest:\nif (inner > 0) goto L_ibody;\nTick(x + 10);\nL_otest:\nif (outer-- > 0) goto L_obody;\nreturn x;"),
        ("rotated_prelude_nested_continue", "int outer = 3;\nint inner = 0;\ngoto L_otest;\nL_obody:\ninner = 2;\nL_inner:\nif (inner <= 0) goto L_next;\ninner--;\nif (x == inner) goto L_otest;\nx = Tick(x) - 1;\ngoto L_inner;\nL_next:\nTick(x + 10);\nL_otest:\nint test = Tick(outer--);\nif (test > 0) goto L_obody;\nreturn x;"),
    ];

    #[test]
    fn reconstructs_diamond_and_loop_forms() {
        assert!(structured(CASES[0].1).contains("else\n{"));
        for &index in &[1, 3, 4, 5, 6, 7, 8] {
            assert!(structured(CASES[index].1).contains("while ("), "{}", CASES[index].0);
        }
        assert!(structured(CASES[2].1).contains("do\n{"));
        assert!(structured(CASES[4].1).contains("while (true)"));
        let output = structured(CASES[7].1);
        assert!(output.contains("continue;"), "{output}");
        assert!(output.contains("break;"), "{output}");
        assert!(structured(CASES[12].1).contains(" && "));
    }

    #[test]
    fn preserves_irreducible_entries_and_escaping_declarations() {
        let code =
            "if (x > 0) goto L_else;\nint escaped = Tick(x);\ngoto L_end;\nL_else:\nx--;\nL_end:\nreturn escaped;";
        assert!(structured(code).contains("goto L_else;"));
        let code = "L_head:\nint escaped = Tick(x);\nx--;\nif (x > 0) goto L_head;\nreturn escaped;";
        assert!(!structured(code).contains("while ("));
        assert!(structured(CASES[9].1).contains("goto L_middle;"));
    }

    #[test]
    fn inversion_retains_unordered_float_and_compound_conditions() {
        assert_eq!(negate("as_i32(x) < as_i32(y)"), "as_i32(x) >= as_i32(y)");
        assert_eq!(negate("as_f64(x) < as_f64(y)"), "!(as_f64(x) < as_f64(y))");
        assert_eq!(negate("as_f32(x) <= as_f32(y)"), "!(as_f32(x) <= as_f32(y))");
        assert_eq!(negate("x == y && x != z"), "!(x == y && x != z)");
        assert_eq!(negate("GetDouble(as_i32(x)) < y"), "!(GetDouble(as_i32(x)) < y)");
        assert_eq!(negate("F(\") != \") == 0"), "F(\") != \") != 0");
        assert_eq!(simplify_condition("as_u32((as_i32(x) < as_i32(y) ? 1U : 0U)) == 0"), "as_i32(x) >= as_i32(y)");
        assert_eq!(simplify_condition("as_u32((as_f64(x) < as_f64(y) ? 1U : 0U)) != 0"), "as_f64(x) < as_f64(y)");
    }

    #[test]
    fn peels_nested_booleans_and_keeps_effectful_empty_conditions() {
        let code = structured(CASES[13].1);
        assert!(code.contains("if (Tick(x) == Tick(2))"), "{code}");
        assert!(!code.contains("1U : 0U") && !code.contains("else"), "{code}");
        let code = structured(CASES[14].1);
        assert!(code.contains("if (as_f64(x) < double.NaN)"), "{code}");
        assert!(!structured(CASES[15].1).contains("else"));
        assert!(structured(CASES[16].1).contains("Tick(x)"));
        let unsupported = "as_u32((Tick(x) > 0 ? 2U : 0U)) == 0";
        assert_eq!(simplify_condition(unsupported), unsupported);
    }

    #[test]
    fn redundant_region_exits_preserve_conditional_reads() {
        let raw = "if (Tick(x) == 0) goto L_end;\nTick(8);\nif (Tick(x + 1) != 0) goto L_end;\ngoto L_end;\nL_end:\nreturn x;";
        let result = structured(raw);
        assert!(result.contains("if (Tick(x) != 0)"), "{result}");
        assert!(result.contains("_ = Tick(x + 1) != 0;"), "{result}");
        assert!(!result.contains("goto"), "{result}");
        let effect = structured(&raw.replace("goto L_end;\nL_end:", "Tick(20);\ngoto L_end;\nL_end:"));
        assert!(effect.contains("Tick(20)"), "{effect}");
        let nested = structured("if (Tick(x) == 0) goto L_end;\nif (Tick(x + 1) == 0) goto L_other;\ngoto L_end;\nL_other:\ngoto L_end;\nL_end:\nreturn x;");
        assert!(nested.contains("if (Tick(x) != 0)"), "{nested}");
        assert!(nested.contains("_ = Tick(x + 1) != 0;"), "{nested}");
        assert!(!nested.contains("goto"), "{nested}");
    }

    #[test]
    fn nested_loop_outer_edges_retain_gotos() {
        let output = structured(CASES[8].1);
        assert!(output.contains("goto L_exit;"), "{output}");
        assert!(output.contains("L_exit:"), "{output}");
        assert!(!output.contains("goto L_inner;"), "{output}");
    }

    #[test]
    fn a_nested_jump_to_the_test_of_a_rotated_loop_keeps_its_label() {
        for name in ["rotated_nested_continue", "rotated_prelude_nested_continue"] {
            let body = CASES.iter().find(|case| case.0 == name).unwrap().1;
            let output = structured(body);
            assert!(output.contains("while (true)\n{\n    L_otest:"), "{output}");
            assert!(output.contains("goto L_otest;"), "{output}");
            // Every jump has its label.
            for line in output.lines() {
                if let Some(target) = line.trim().rsplit_once("goto ").and_then(|(_, t)| t.strip_suffix(';')) {
                    assert!(output.lines().any(|l| l.trim() == format!("{target}:")), "{target}\n{output}");
                }
            }
        }
        // Without the nested jump the plain `while (condition)` form is kept and no label remains.
        let plain = structured(CASES[5].1);
        assert!(plain.contains("while (x > 0)") && !plain.contains("L_test"), "{plain}");
    }

    #[test]
    fn guarded_diamonds_keep_prelude_order_scope_and_names() {
        let body = CASES.iter().find(|(name, _)| *name == "guard_prelude").unwrap().1;
        let result = structured(body);
        assert!(result.contains("bool branchSelected = false;"), "{result}");
        assert!(result.contains("branchSelected = Tick(x) == 4;"), "{result}");
        assert!(!result.contains("goto"), "{result}");
        let local =
            body.replace("x = Tick(x + 1);", "int captured = Tick(x + 1);").replace("Tick(20)", "Tick(captured)");
        assert!(!structured(&local).contains("bool branchSelected"));
        assert!(!structured(&local.replace("Tick(captured)", "Tick(@captured)")).contains("bool branchSelected"));
        assert!(!structured(&local.replace("int captured", "int @captured")).contains("bool branchSelected"));
        let declared_in_guard = body
            .replace("Tick(x) != 4", "!int.TryParse(x.ToString(), out var parsed)")
            .replace("Tick(20)", "Tick(parsed)");
        assert!(!structured(&declared_in_guard).contains("bool branchSelected"));
        let multiple = body
            .replace("x = Tick(x + 1);", "int first = Tick(x), second = Tick(x + 1);")
            .replace("Tick(20)", "Tick(second)");
        assert!(!structured(&multiple).contains("bool branchSelected"));
        let side = CASES.iter().find(|(name, _)| *name == "guard_side_entry").unwrap().1;
        assert!(!structured(side).contains("bool branchSelected"));
        let collision = CASES.iter().find(|(name, _)| *name == "guard_name").unwrap().1;
        assert!(structured(collision).contains("bool branchSelected2 = false;"));
    }

    /// Set SC_STRUCTURE_TEST_DIR to export a standalone C# semantic regression executable.
    /// The normal Rust tests remain independent of .NET; CI/manual validation can execute this.
    #[test]
    fn export_compiled_regression_cases() {
        let Ok(directory) = std::env::var("SC_STRUCTURE_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0164;0162</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut code = "using System;\nusing System.Collections.Generic;\nclass Check {\nstatic List<int> trace = new();\nstatic int calls, failure;\nstatic int Tick(int x) { trace.Add(x); if (++calls == failure) throw new InvalidOperationException(); return x; }\nstatic string Outcome(Func<int> run) { calls=0; try { return run().ToString(); } catch(Exception e) { return e.GetType().Name; } }\nstatic double as_f64(int x) => x;\nstatic int as_i32(uint x) => unchecked((int)x);\nstatic uint as_u32(uint x) => x;\n".to_owned();
        for (i, &(name, body)) in CASES.iter().enumerate() {
            code.push_str(&format!(
                "static int Raw_{i}(int x) {{\n{body}\n}}\nstatic int Clean_{i}(int x) {{\n{}\n}}\n// {name}\n",
                structured(body)
            ));
        }
        code.push_str("static void Main() {\n");
        for (i, &(name, _)) in CASES.iter().enumerate() {
            code.push_str(&format!("for(int x=-3;x<10;x++) for(failure=0;failure<17;failure++) {{ trace.Clear(); var a=Outcome(()=>Raw_{i}(x)); var t=string.Join(\",\",trace); trace.Clear(); var b=Outcome(()=>Clean_{i}(x)); if(a!=b || t!=string.Join(\",\",trace)) throw new Exception(\"{name}: \"+x); }}\n"));
        }
        code.push_str(&format!(
            "Console.WriteLine(\"{} raw/structured executions matched, including effects.\");\n}}\n}}",
            CASES.len() * 13 * 17
        ));
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
}
