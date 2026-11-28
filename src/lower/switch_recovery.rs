//! Recover finite 32/64-bit dispatch from pure comparison trees. A complete interval partition
//! proves the default path: no threshold is discarded based on sampling or guessed hash names.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::{structure, tokens};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Domain {
    Bits32,
    Bits64,
}
impl Domain {
    fn width(self) -> u32 {
        match self {
            Self::Bits32 => 32,
            Self::Bits64 => 64,
        }
    }
    fn mask(self, value: u64) -> u64 {
        match self {
            Self::Bits32 => value as u32 as u64,
            Self::Bits64 => value,
        }
    }
    fn switch(self, selector: &str) -> String {
        format!("switch (as_u{}({selector}))", self.width())
    }
    fn literal(self, value: u64) -> String {
        let suffix = if self == Self::Bits32 { "U" } else { "UL" };
        if value < 10 {
            format!("{value}{suffix}")
        } else {
            format!("0x{value:0width$X}{suffix}", width = (self.width() / 4) as usize)
        }
    }
    fn cuts(self) -> BTreeSet<u128> {
        BTreeSet::from([0, 1u128 << (self.width() - 1), 1u128 << self.width()])
    }
}

#[derive(Clone, Debug)]
struct Test {
    selector: String,
    signed: bool,
    operator: String,
    value: u64,
    domain: Domain,
    spelling: String,
    target: String,
}

fn label(text: &str) -> Option<&str> {
    let name = text.trim().strip_suffix(':')?;
    (name.starts_with("L_") && identifier(name)).then_some(name)
}
fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.as_bytes()[0].is_ascii_alphabetic() || text.starts_with('_'))
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
fn target(text: &str) -> Option<&str> {
    let name = text.trim().strip_prefix("goto ")?.strip_suffix(';')?;
    identifier(name).then_some(name)
}
fn returned(text: &str) -> bool {
    let text = text.trim();
    (text == "return;" || text.starts_with("return ")) && text.ends_with(';')
}
fn bits(text: &str, constants: &HashMap<String, u64>) -> Option<u64> {
    if let Some(&value) = constants.get(text) {
        return Some(value);
    }
    for cast in ["as_i32(", "as_u32(", "as_i64(", "as_u64("] {
        if let Some(inner) = text.strip_prefix(cast).and_then(|s| s.strip_suffix(')')) {
            let value = bits(inner, constants)?;
            return Some(match cast {
                "as_i32(" => value as u32 as i32 as i64 as u64,
                "as_u32(" => value as u32 as u64,
                _ => value,
            });
        }
    }
    let number = text.trim_end_matches(['U', 'L']);
    if let Some(hex) = number.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()
    } else if number.starts_with('-') {
        number.parse::<i64>().ok().map(|v| v as u64)
    } else {
        number.parse().ok()
    }
}
fn test(text: &str, constants: &HashMap<String, u64>) -> Option<Test> {
    let (condition, dest) = text.trim().strip_prefix("if (")?.rsplit_once(") goto ")?;
    let dest = dest.strip_suffix(';')?;
    if !identifier(dest) {
        return None;
    }
    let (prefix, signed, domain, rest) = [
        ("as_i32(", true, Domain::Bits32),
        ("as_u32(", false, Domain::Bits32),
        ("as_i64(", true, Domain::Bits64),
        ("as_u64(", false, Domain::Bits64),
    ]
    .into_iter()
    .find_map(|(prefix, signed, domain)| condition.strip_prefix(prefix).map(|rest| (prefix, signed, domain, rest)))?;
    let (selector, rest) = rest.split_once(") ")?;
    if !identifier(selector) {
        return None;
    }
    let (operator, rhs) = rest.split_once(' ')?;
    if !matches!(operator, "==" | "!=" | "<" | ">" | "<=" | ">=") {
        return None;
    }
    // Restrict RHS to the matching 32-bit interpretation or a representable literal. C# mixed
    // signed/unsigned promotions must not silently become a different predicate.
    let spelling = if let Some(inner) = rhs.strip_prefix(prefix).and_then(|s| s.strip_suffix(')')) {
        inner
    } else {
        let value = bits(rhs, constants)?;
        let fits = if domain == Domain::Bits32 {
            (!signed || value as i64 == value as i32 as i64) && (signed || value <= u32::MAX as u64)
        } else {
            // Only ordinary integer literals may rely on C# binary numeric promotion here.
            // Matching explicit helper casts above accept every exact64-bit bit pattern.
            let literal = rhs.trim_end_matches(['U', 'L']);
            let is_literal = literal
                .strip_prefix('-')
                .unwrap_or(literal)
                .bytes()
                .all(|c| c.is_ascii_hexdigit() || matches!(c, b'x' | b'X'));
            is_literal
                && if signed {
                    !rhs.ends_with("UL")
                        && !(rhs.ends_with('U') && value > u32::MAX as u64)
                        && (value <= i64::MAX as u64 || (rhs.starts_with('-') && !rhs.ends_with('U')))
                } else {
                    !rhs.starts_with('-') && (!rhs.ends_with('L') || rhs.ends_with("UL"))
                }
        };
        if rhs.starts_with("Hashes.") || !fits {
            return None;
        }
        rhs
    };
    let value = domain.mask(bits(spelling, constants)?);
    let spelling = if constants.contains_key(spelling) {
        format!("unchecked(({}){spelling})", if domain == Domain::Bits32 { "uint" } else { "ulong" })
    } else {
        domain.literal(value)
    };
    Some(Test {
        selector: selector.to_owned(),
        signed,
        operator: operator.to_owned(),
        value,
        domain,
        spelling,
        target: dest.to_owned(),
    })
}
impl Test {
    fn accepts(&self, value: u64) -> bool {
        let (a, b) = match (self.domain, self.signed) {
            (Domain::Bits32, true) => (value as i32 as i128, self.value as i32 as i128),
            (Domain::Bits64, true) => (value as i64 as i128, self.value as i64 as i128),
            (_, false) => (value as i128, self.value as i128),
        };
        match self.operator.as_str() {
            "==" => a == b,
            "!=" => a != b,
            "<" => a < b,
            ">" => a > b,
            "<=" => a <= b,
            ">=" => a >= b,
            _ => unreachable!(),
        }
    }
}

struct FunctionIndex<'a> {
    labels: HashMap<&'a str, usize>,
    sorted_labels: Vec<usize>,
    incoming_gotos: HashMap<usize, Vec<usize>>,
    token_bounds: HashMap<&'a str, (usize, usize)>,
}

impl<'a> FunctionIndex<'a> {
    fn new(lines: &'a [String]) -> Self {
        let labels: HashMap<&'a str, usize> =
            lines.iter().enumerate().filter_map(|(i, l)| label(l).map(|name| (name, i))).collect();
        let mut sorted_labels: Vec<usize> = labels.values().copied().collect();
        sorted_labels.sort_unstable();
        let mut incoming_gotos: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut token_bounds: HashMap<&'a str, (usize, usize)> = HashMap::new();
        if !labels.is_empty() {
            for (at, line) in lines.iter().enumerate() {
                let parts = tokens(line);
                for range in &parts {
                    let word = &line[range.clone()];
                    token_bounds.entry(word).and_modify(|bounds| bounds.1 = at).or_insert((at, at));
                }
                for pair in parts.windows(2) {
                    if &line[pair[0].clone()] == "goto" {
                        if let Some(&to) = labels.get(&line[pair[1].clone()]) {
                            incoming_gotos.entry(to).or_default().push(at);
                        }
                    }
                }
            }
        }
        Self { labels, sorted_labels, incoming_gotos, token_bounds }
    }

    fn has_external_entry(&self, region: std::ops::Range<usize>) -> bool {
        let lo = self.sorted_labels.partition_point(|&pos| pos < region.start);
        for &to in &self.sorted_labels[lo..] {
            if to >= region.end {
                break;
            }
            if let Some(sources) = self.incoming_gotos.get(&to) {
                if sources.iter().any(|at| !region.contains(at)) {
                    return true;
                }
            }
        }
        false
    }

    fn token_escapes(&self, name: &str, region: std::ops::Range<usize>) -> bool {
        self.token_bounds
            .get(name)
            .is_some_and(|&(first, last)| first < region.start || last >= region.end)
    }

    fn labels_in(&self, lo_excl: usize, hi_incl: usize) -> &[usize] {
        if lo_excl >= hi_incl {
            return &[];
        }
        let lo = self.sorted_labels.partition_point(|&pos| pos <= lo_excl);
        let hi = self.sorted_labels.partition_point(|&pos| pos <= hi_incl);
        &self.sorted_labels[lo..hi]
    }
}

struct Candidate<'a> {
    lines: &'a [String],
    labels: &'a HashMap<&'a str, usize>,
    tests: HashMap<usize, Test>,
    nodes: HashSet<usize>,
    leaves: BTreeSet<usize>,
    selector: String,
    domain: Domain,
    /// A joining dispatch keeps this label and everything after it outside its case bodies.
    stop: Option<usize>,
}
impl<'a> Candidate<'a> {
    fn explore(&mut self, at: usize, constants: &HashMap<String, u64>, active: &mut HashSet<usize>) -> Option<()> {
        if self.stop == Some(at) {
            self.leaves.insert(at);
            return Some(());
        }
        if active.contains(&at) || self.nodes.len() > 256 {
            return None;
        }
        if self.nodes.contains(&at) || self.leaves.contains(&at) {
            return Some(());
        }
        let text = self.lines.get(at)?.trim();
        active.insert(at);
        if label(text).is_some() {
            self.nodes.insert(at);
            self.explore(at + 1, constants, active)?;
        } else if let Some(dest) = target(text) {
            let to = *self.labels.get(dest)?;
            self.nodes.insert(at);
            self.explore(to, constants, active)?;
        } else if let Some(branch) =
            test(text, constants).filter(|t| t.selector == self.selector && t.domain == self.domain)
        {
            let to = *self.labels.get(branch.target.as_str())?;
            self.nodes.insert(at);
            self.tests.insert(at, branch);
            self.explore(to, constants, active)?;
            self.explore(at + 1, constants, active)?;
        } else {
            self.leaves.insert(at);
        }
        active.remove(&at);
        Some(())
    }
    fn exit(&self, mut at: usize, value: u64) -> usize {
        while self.nodes.contains(&at) {
            if let Some(branch) = self.tests.get(&at) {
                at = if branch.accepts(value) { self.labels[branch.target.as_str()] } else { at + 1 };
            } else if let Some(dest) = target(&self.lines[at]) {
                at = self.labels[dest];
            } else {
                at += 1;
            }
        }
        at
    }
    fn canonical(&self, at: usize) -> usize {
        if returned(&self.lines[at]) {
            *self.leaves.iter().find(|&&other| self.lines[other].trim() == self.lines[at].trim()).unwrap()
        } else {
            at
        }
    }
    fn return_target(&self, name: &str) -> Option<&str> {
        let mut at = *self.labels.get(name)?;
        while label(self.lines.get(at)?).is_some() {
            at += 1;
        }
        returned(&self.lines[at]).then(|| self.lines[at].trim())
    }
    fn action(&self, start: usize) -> Option<(usize, Vec<String>)> {
        let mut end = start;
        loop {
            let text = self.lines.get(end)?.trim();
            if matches!(text, "{" | "}") || self.tests.contains_key(&end) {
                return None;
            }
            if end != start && self.leaves.contains(&end) && !returned(text) {
                return None;
            }
            end += 1;
            if returned(text) || target(text).is_some_and(|t| self.return_target(t).is_some()) {
                break;
            }
            if target(text).is_some() {
                return None;
            }
            if end - start > 256 {
                return None;
            }
        }
        let mut body = Vec::new();
        for line in &self.lines[start..end] {
            if label(line).is_some() {
                body.push(line.clone());
                continue;
            }
            // Keep arbitrary case-body predicates and effects exactly once. A shared return tail
            // is inlined; cross-case jumps to nontrivial code are deliberately refused.
            let branch = line.trim().rsplit_once("goto ");
            if let Some((prefix, dest)) = branch {
                let dest = dest.strip_suffix(';')?;
                if let Some(ret) = self.return_target(dest) {
                    body.push(format!("{prefix}{ret}"));
                } else {
                    let &to = self.labels.get(dest)?;
                    if !(start..end).contains(&to) {
                        return None;
                    }
                    body.push(line.clone());
                }
            } else {
                body.push(line.clone());
            }
        }
        Some((end, body))
    }
}

fn recover_at<'a>(
    lines: &'a [String],
    start: usize,
    constants: &HashMap<String, u64>,
    index: &FunctionIndex<'a>,
) -> Option<(usize, String)> {
    let initial = test(&lines[start], constants)?;
    let mut graph = Candidate {
        lines,
        labels: &index.labels,
        tests: HashMap::new(),
        nodes: HashSet::new(),
        leaves: BTreeSet::new(),
        selector: initial.selector,
        domain: initial.domain,
        stop: None,
    };
    graph.explore(start, constants, &mut HashSet::new())?;
    if graph.tests.len() < 3 || graph.nodes.iter().any(|&at| at < start) {
        return None;
    }
    // Predicates are constant between these cuts, including the signed wrap point. Evaluate
    // every interval, rather than a few boundary samples, to establish equivalence for all 2^32 inputs.
    let mut cuts = graph.domain.cuts();
    for branch in graph.tests.values() {
        cuts.insert(branch.value as u128);
        cuts.insert(branch.value as u128 + 1);
    }
    let cuts: Vec<_> = cuts.into_iter().collect();
    let mut default = None;
    let mut singleton = BTreeMap::new();
    for pair in cuts.windows(2) {
        let leaf = graph.canonical(graph.exit(start, pair[0] as u64));
        if pair[1] - pair[0] > 1 {
            if default.is_some_and(|other| other != leaf) {
                return None;
            }
            default = Some(leaf);
        } else {
            singleton.insert(pair[0] as u64, leaf);
        }
    }
    let default = default?;
    let explicit_default: Vec<_> = singleton
        .iter()
        .filter(|(value, leaf)| {
            **leaf == default
                && graph.tests.values().any(|t| t.value == **value && matches!(t.operator.as_str(), "==" | "!="))
        })
        .map(|(&value, _)| value)
        .collect();
    singleton.retain(|_, leaf| *leaf != default);
    if singleton.len() < 3 || singleton.len() > 128 {
        return None;
    }
    // Keep unreachable or unsupported arms in the original listing rather than erasing their
    // provenance (in particular unresolved VM sites).
    let used: HashSet<_> = singleton.values().copied().chain([default]).collect();
    if graph.leaves.iter().any(|&leaf| !used.contains(&graph.canonical(leaf))) {
        return None;
    }
    let prefix_end = graph.nodes.iter().copied().max()? + 1;
    let mut covered = graph.nodes.clone();
    let mut actions = BTreeMap::new();
    let mut end = prefix_end;
    for &leaf in &graph.leaves {
        let (tail, body) = graph.action(leaf)?;
        // Case-local declarations cannot escape into other arms or the function tail.
        for line in &lines[leaf..tail] {
            if let Some(name) = structure::declared(line) {
                if index.token_escapes(name, leaf..tail) {
                    return None;
                }
            }
        }
        covered.extend(leaf..tail);
        end = end.max(tail);
        actions.insert(leaf, body);
    }
    // No displaced statements and no external side entrances. A label before the root remains
    // outside the replacement, so loops can still enter the dispatch through its original root.
    if (start..end).any(|at| !covered.contains(&at) && label(&lines[at]).is_none()) {
        return None;
    }
    if index.has_external_entry(start..end) {
        return None;
    }
    // Bodies may share only labels and return statements; duplicating other work is unsafe.
    let mut seen = HashSet::new();
    for &leaf in &graph.leaves {
        let (tail, _) = graph.action(leaf)?;
        for at in leaf..tail {
            if !seen.insert(at) && !returned(&lines[at]) && label(&lines[at]).is_none() {
                return None;
            }
        }
    }
    let mut grouped = BTreeMap::<usize, Vec<u64>>::new();
    for (value, leaf) in singleton {
        grouped.entry(leaf).or_default().push(value);
    }
    // Atomic regions carry relative indentation; the enclosing structurer supplies
    // their final nesting depth, including when this switch moves into an if body.
    let pad = "";
    let mut result = vec![graph.domain.switch(&graph.selector), format!("{pad}{{")];
    let mut emit_body = |leaf: usize, labels: Vec<String>| {
        for case in labels {
            result.push(format!("{pad}    {case}"));
        }
        result.push(format!("{pad}    {{"));
        let mut body = structure::recover(actions[&leaf].clone());
        super::finish_labels(&mut body);
        for line in body {
            result.push(format!("{pad}        {line}"));
        }
        result.push(format!("{pad}    }}"));
    };
    for (leaf, values) in grouped {
        let labels = values
            .into_iter()
            .map(|v| {
                let spelling = graph
                    .tests
                    .values()
                    .filter(|t| t.value == v && matches!(t.operator.as_str(), "==" | "!="))
                    .map(|t| t.spelling.clone())
                    .min()
                    .unwrap_or_else(|| graph.domain.literal(v));
                format!("case {spelling}:")
            })
            .collect();
        emit_body(leaf, labels);
    }
    let mut default_labels: Vec<_> = explicit_default
        .into_iter()
        .map(|value| {
            if graph.domain == Domain::Bits32 {
                format!("case 0x{value:08X}U:")
            } else {
                format!("case {}:", graph.domain.literal(value))
            }
        })
        .collect();
    default_labels.push("default:".to_owned());
    emit_body(default, default_labels);
    result.push(format!("{pad}}}"));
    Some((end, result.join("\n")))
}

/// One scalar assignment, followed by a direct jump or fallthrough to a label. Keeping this
/// boundary narrow avoids moving declarations or merging arbitrary effectful basic blocks.
fn assignment_arm(lines: &[String], leaf: usize, labels: &HashMap<&str, usize>) -> Option<(usize, usize, String)> {
    let statement = lines.get(leaf)?.trim();
    let (lhs, rhs) = statement.strip_suffix(';')?.split_once(" = ")?;
    if !identifier(lhs) || rhs.is_empty() || statement.contains('\n') {
        return None;
    }
    let tail = lines.get(leaf + 1)?;
    if let Some(dest) = target(tail) {
        Some((*labels.get(dest)?, leaf + 2, statement.to_owned()))
    } else {
        label(tail).map(|_| (leaf + 1, leaf + 1, statement.to_owned()))
    }
}

fn case_label(graph: &Candidate<'_>, value: u64) -> String {
    let spelling = graph
        .tests
        .values()
        .filter(|t| t.value == value && matches!(t.operator.as_str(), "==" | "!="))
        .map(|t| t.spelling.clone())
        .min()
        .unwrap_or_else(|| graph.domain.literal(value));
    format!("case {spelling}:")
}

/// Recover value-producing dispatches that assign one existing scalar and meet at a shared
/// forward label. A default may perform no assignment, preserving the prior scalar value.
fn recover_join_at<'a>(
    lines: &'a [String],
    start: usize,
    constants: &HashMap<String, u64>,
    index: &FunctionIndex<'a>,
) -> Option<(usize, String)> {
    let initial = test(&lines[start], constants)?;
    let mut initial_graph = Candidate {
        lines,
        labels: &index.labels,
        tests: HashMap::new(),
        nodes: HashSet::new(),
        leaves: BTreeSet::new(),
        selector: initial.selector,
        domain: initial.domain,
        stop: None,
    };
    initial_graph.explore(start, constants, &mut HashSet::new())?;
    if initial_graph.tests.len() < 2 {
        return None;
    }
    // Actual case assignments identify candidate joins. Re-explore with that join as a boundary
    // so a no-op/default edge cannot consume the shared continuation.
    let joins: BTreeSet<_> = initial_graph
        .leaves
        .iter()
        .filter_map(|&leaf| assignment_arm(lines, leaf, initial_graph.labels).map(|arm| arm.0))
        .filter(|&join| join > start)
        .collect();
    for join in joins {
        if let Some(replacement) = joining_region(&initial_graph, start, join, constants, index) {
            return Some((join, replacement));
        }
    }
    None
}

fn joining_region<'a>(
    initial: &Candidate<'a>,
    start: usize,
    join: usize,
    constants: &HashMap<String, u64>,
    index: &FunctionIndex<'a>,
) -> Option<String> {
    if index.has_external_entry(start..join) {
        return None;
    }
    let lines = initial.lines;
    let mut graph = Candidate {
        lines,
        labels: initial.labels,
        tests: HashMap::new(),
        nodes: HashSet::new(),
        leaves: BTreeSet::new(),
        selector: initial.selector.clone(),
        domain: initial.domain,
        stop: Some(join),
    };
    graph.explore(start, constants, &mut HashSet::new())?;
    if graph.tests.len() < 2 || graph.nodes.iter().any(|&at| !(start..join).contains(&at)) {
        return None;
    }
    let mut covered = graph.nodes.clone();
    let mut destination = None;
    let mut actions = BTreeMap::<usize, String>::new();
    let mut canonical = HashMap::new();
    for &leaf in &graph.leaves {
        let statement = if leaf == join {
            String::new()
        } else {
            let (next, end, statement) = assignment_arm(lines, leaf, graph.labels)?;
            if next != join || leaf < start || end > join {
                return None;
            }
            let lhs = statement.split_once(" = ")?.0;
            if destination.as_deref().is_some_and(|name| name != lhs) {
                return None;
            }
            destination = Some(lhs.to_owned());
            covered.extend(leaf..end);
            statement
        };
        // Identical actions are exclusive paths through a pure tree. Grouping them executes the
        // same RHS exactly once, including calls, loads and exceptions within that RHS.
        let representative =
            actions.iter().find(|(_, action)| **action == statement).map(|(&at, _)| at).unwrap_or(leaf);
        actions.insert(leaf, statement);
        canonical.insert(leaf, representative);
    }
    destination?;
    if (start..join).any(|at| !covered.contains(&at) && label(&lines[at]).is_none()) {
        return None;
    }
    let mut cuts = graph.domain.cuts();
    for branch in graph.tests.values() {
        cuts.insert(branch.value as u128);
        cuts.insert(branch.value as u128 + 1);
    }
    let cuts: Vec<_> = cuts.into_iter().collect();
    let mut default = None;
    let mut singleton = BTreeMap::new();
    for pair in cuts.windows(2) {
        let leaf = canonical[&graph.exit(start, pair[0] as u64)];
        if pair[1] - pair[0] > 1 {
            if default.is_some_and(|other| other != leaf) {
                return None;
            }
            default = Some(leaf);
        } else {
            singleton.insert(pair[0] as u64, leaf);
        }
    }
    let default = default?;
    let explicit_default: Vec<_> = singleton
        .iter()
        .filter(|(value, leaf)| {
            **leaf == default
                && graph.tests.values().any(|t| t.value == **value && matches!(t.operator.as_str(), "==" | "!="))
        })
        .map(|(&value, _)| value)
        .collect();
    singleton.retain(|_, leaf| *leaf != default);
    if singleton.len() < 2 || singleton.len() > 128 {
        return None;
    }
    let used: HashSet<_> = singleton.values().copied().chain([default]).collect();
    if graph.leaves.iter().any(|leaf| !used.contains(&canonical[leaf])) {
        return None;
    }
    let mut grouped = BTreeMap::<usize, Vec<u64>>::new();
    for (value, leaf) in singleton {
        grouped.entry(leaf).or_default().push(value);
    }
    let mut result = vec![graph.domain.switch(&graph.selector), "{".into()];
    let mut emit = |leaf: usize, labels: Vec<String>| {
        for case in labels {
            result.push(format!("    {case}"));
        }
        result.push("    {".into());
        if !actions[&leaf].is_empty() {
            result.push(format!("        {}", actions[&leaf]));
        }
        result.push("        break;".into());
        result.push("    }".into());
    };
    for (leaf, values) in grouped {
        emit(leaf, values.into_iter().map(|value| case_label(&graph, value)).collect());
    }
    let mut labels: Vec<_> = explicit_default.into_iter().map(|value| case_label(&graph, value)).collect();
    labels.push("default:".into());
    emit(default, labels);
    result.push("}".into());
    Some(result.join("\n"))
}

/// Multi-statement arms may branch internally, but all nonterminal exits must reach one
/// forward join. Keep this separate from the smaller scalar-join strategy: no RHS or memory
/// operation is synthesized, shared, hoisted or dropped by this recovery.
fn recover_effectful_join_at<'a>(
    lines: &'a [String],
    start: usize,
    constants: &HashMap<String, u64>,
    index: &FunctionIndex<'a>,
) -> Option<(usize, String)> {
    let initial = test(lines.get(start)?, constants)?;
    let mut graph = Candidate {
        lines,
        labels: &index.labels,
        tests: HashMap::new(),
        nodes: HashSet::new(),
        leaves: BTreeSet::new(),
        selector: initial.selector,
        domain: initial.domain,
        stop: None,
    };
    graph.explore(start, constants, &mut HashSet::new())?;
    if graph.tests.len() < 3 || graph.nodes.iter().chain(&graph.leaves).any(|&at| at < start) {
        return None;
    }
    let first_leaf = *graph.leaves.first()?;
    for &join in index.labels_in(first_leaf, start + 2048) {
        if let Some(body) = effectful_join_region(&graph, start, join, constants, index) {
            return Some((join, body));
        }
    }
    None
}

fn effectful_join_region<'a>(
    initial: &Candidate<'a>,
    start: usize,
    join: usize,
    constants: &HashMap<String, u64>,
    index: &FunctionIndex<'a>,
) -> Option<String> {
    if index.has_external_entry(start..join) {
        return None;
    }
    let lines = initial.lines;
    let reexplored;
    let graph: &Candidate<'a> = if initial.nodes.contains(&join) || initial.leaves.contains(&join) {
        let mut g = Candidate {
            lines,
            labels: initial.labels,
            tests: HashMap::new(),
            nodes: HashSet::new(),
            leaves: BTreeSet::new(),
            selector: initial.selector.clone(),
            domain: initial.domain,
            stop: Some(join),
        };
        g.explore(start, constants, &mut HashSet::new())?;
        reexplored = g;
        &reexplored
    } else {
        initial
    };
    if graph.tests.len() < 3
        || graph.nodes.iter().any(|&at| !(start..join).contains(&at))
        || graph.leaves.iter().any(|&at| at < start || at > join)
    {
        return None;
    }
    // Validate all arm boundaries, control-flow, declaration scopes, and full coverage BEFORE
    // running the interval partition or the expensive structurer on any arm body.
    let mut covered = graph.nodes.clone();
    let mut arm_ranges: Vec<(usize, usize)> = Vec::with_capacity(graph.leaves.len());
    for &leaf in &graph.leaves {
        if leaf == join {
            arm_ranges.push((leaf, join));
            continue;
        }
        let end = (leaf + 1..join).find(|at| graph.nodes.contains(at) || graph.leaves.contains(at)).unwrap_or(join);
        if end - leaf > 512 {
            return None;
        }
        verify_join_arm(graph, leaf, end, join)?;
        for line in &lines[leaf..end] {
            if let Some(name) = structure::declared(line) {
                if index.token_escapes(name, leaf..end) {
                    return None;
                }
            }
        }
        covered.extend(leaf..end);
        arm_ranges.push((leaf, end));
    }
    if (start..join).any(|at| !covered.contains(&at) && label(&lines[at]).is_none()) {
        return None;
    }
    // The complete interval partition remains the authority for signedness and default reachability.
    let mut cuts = graph.domain.cuts();
    for branch in graph.tests.values() {
        cuts.insert(branch.value as u128);
        cuts.insert(branch.value as u128 + 1);
    }
    let cuts: Vec<_> = cuts.into_iter().collect();
    let mut default = None;
    let mut singleton = BTreeMap::new();
    for pair in cuts.windows(2) {
        let leaf = graph.exit(start, pair[0] as u64);
        if pair[1] - pair[0] > 1 {
            if default.is_some_and(|other| other != leaf) {
                return None;
            }
            default = Some(leaf);
        } else {
            singleton.insert(pair[0] as u64, leaf);
        }
    }
    let default = default?;
    let explicit_default: Vec<_> = singleton
        .iter()
        .filter(|(value, leaf)| {
            **leaf == default
                && graph
                    .tests
                    .values()
                    .any(|test| test.value == **value && matches!(test.operator.as_str(), "==" | "!="))
        })
        .map(|(&value, _)| value)
        .collect();
    singleton.retain(|_, leaf| *leaf != default);
    if singleton.len() < 3 || singleton.len() > 128 {
        return None;
    }
    let used: HashSet<_> = singleton.values().copied().chain([default]).collect();
    if graph.leaves.iter().any(|leaf| !used.contains(leaf)) {
        return None;
    }
    let mut actions = BTreeMap::new();
    for (leaf, end) in arm_ranges {
        if leaf == join {
            actions.insert(leaf, Vec::new());
            continue;
        }
        let mut exit = format!("L_dispatch_end_{start}_{leaf}");
        while graph.labels.contains_key(exit.as_str()) {
            exit.push('_');
        }
        let mut body = Vec::new();
        for line in &lines[leaf..end] {
            if let Some((prefix, dest)) = line.trim().rsplit_once("goto ") {
                if graph.labels.get(dest.strip_suffix(';')?) == Some(&join) {
                    body.push(format!("{prefix}goto {exit};"));
                    continue;
                }
            }
            body.push(line.clone());
        }
        // The private end label lets the ordinary structurer recover if/else arms first.
        // Append break only afterwards so it cannot be mistaken for a nested loop's break.
        body.push(format!("{exit}:"));
        let mut body = structure::recover(body);
        super::finish_labels(&mut body);
        body.push("break;".into());
        actions.insert(leaf, body);
    }
    let mut grouped = BTreeMap::<usize, Vec<u64>>::new();
    for (value, leaf) in singleton {
        grouped.entry(leaf).or_default().push(value);
    }
    let mut result = vec![graph.domain.switch(&graph.selector), "{".into()];
    let mut emit = |leaf: usize, labels: Vec<String>| {
        result.extend(labels.into_iter().map(|label| format!("    {label}")));
        result.push("    {".into());
        if actions[&leaf].is_empty() {
            result.push("        break;".into());
        } else {
            result.extend(actions[&leaf].iter().map(|line| format!("        {line}")));
        }
        result.push("    }".into());
    };
    for (leaf, values) in grouped {
        emit(leaf, values.into_iter().map(|value| case_label(graph, value)).collect());
    }
    let mut labels: Vec<_> = explicit_default.into_iter().map(|value| case_label(graph, value)).collect();
    labels.push("default:".into());
    emit(default, labels);
    result.push("}".into());
    Some(result.join("\n"))
}

fn verify_join_arm(graph: &Candidate<'_>, start: usize, end: usize, join: usize) -> Option<()> {
    let mut pending = vec![start];
    let mut visited = HashSet::new();
    while let Some(at) = pending.pop() {
        if at == join {
            continue;
        }
        if !(start..end).contains(&at) {
            return None;
        }
        if !visited.insert(at) {
            continue;
        }
        let text = graph.lines[at].trim();
        if text.contains('\n')
            || matches!(text, "{" | "}")
            || text.starts_with("switch ")
            || text.starts_with("while ")
            || text.starts_with("for ")
            || matches!(text, "else" | "do" | "break;" | "continue;")
        {
            return None;
        }
        if returned(text) || text.starts_with("throw ") {
            continue;
        }
        let branch = if let Some(dest) = target(text) {
            Some((dest, false))
        } else if text.starts_with("if (") {
            let (_, dest) = text.rsplit_once(") goto ")?;
            Some((dest.strip_suffix(';')?, true))
        } else {
            None
        };
        if let Some((dest, conditional)) = branch {
            let &to = graph.labels.get(dest)?;
            // Arm backedges require a separate loop proof; outer loops are unaffected.
            if to <= at || (to != join && !(start..end).contains(&to)) {
                return None;
            }
            pending.push(to);
            if conditional {
                pending.push(at + 1);
            }
        } else {
            if tokens(text).iter().any(|r| &text[r.clone()] == "goto") {
                return None;
            }
            pending.push(at + 1);
        }
    }
    // Preserve otherwise-unreachable statements and unresolved provenance by declining the fold.
    (start..end).all(|at| visited.contains(&at) || label(&graph.lines[at]).is_some()).then_some(())
}

/// A64-bit tree can share action labels with another selector (for example a bounded jump
/// table). Recover its pure decision prefix while retaining all action labels and their join.
/// This fallback deliberately does not change the audited32-bit body-moving strategies.
fn recover_wide_branch_at<'a>(
    lines: &'a [String],
    start: usize,
    constants: &HashMap<String, u64>,
    index: &FunctionIndex<'a>,
) -> Option<(usize, String)> {
    let initial = test(lines.get(start)?, constants)?;
    if initial.domain != Domain::Bits64 {
        return None;
    }
    let mut graph = Candidate {
        lines,
        labels: &index.labels,
        tests: HashMap::new(),
        nodes: HashSet::new(),
        leaves: BTreeSet::new(),
        selector: initial.selector,
        domain: initial.domain,
        stop: None,
    };
    graph.explore(start, constants, &mut HashSet::new())?;
    if graph.tests.len() < 3 || graph.nodes.iter().chain(&graph.leaves).any(|&at| at < start) {
        return None;
    }
    let mut end = start;
    while graph.nodes.contains(&end) {
        end += 1;
    }
    while end > start && label(&lines[end - 1]).is_some() {
        end -= 1;
    }
    if end <= start {
        return None;
    }
    let mut cuts = graph.domain.cuts();
    for branch in graph.tests.values() {
        cuts.insert(branch.value as u128);
        cuts.insert(branch.value as u128 + 1);
    }
    let cuts: Vec<_> = cuts.into_iter().collect();
    let mut default = None;
    let mut singletons = BTreeMap::new();
    for pair in cuts.windows(2) {
        let leaf = graph.exit(start, pair[0] as u64);
        if pair[1] - pair[0] > 1 {
            if default.is_some_and(|old| old != leaf) {
                return None;
            }
            default = Some(leaf);
        } else {
            singletons.insert(pair[0] as u64, leaf);
        }
    }
    let default = default?;
    singletons.retain(|_, leaf| *leaf != default);
    if singletons.len() < 3 || singletons.len() > 128 {
        return None;
    }
    let used: HashSet<_> = singletons.values().copied().chain([default]).collect();
    if graph.leaves.iter().any(|leaf| !used.contains(leaf)) {
        return None;
    }
    let mut destinations = HashMap::new();
    for &leaf in &graph.leaves {
        let mut first = leaf;
        while first > 0 && label(&lines[first - 1]).is_some() {
            first -= 1;
        }
        if first == end {
            destinations.insert(leaf, "break;".to_owned());
        } else {
            let name = label(lines.get(first)?)?;
            if first < end {
                return None;
            }
            destinations.insert(leaf, format!("goto {name};"));
        }
    }
    if index.has_external_entry(start..end) {
        return None;
    }
    let mut result = vec![graph.domain.switch(&graph.selector), "{".into()];
    for (value, leaf) in singletons {
        result.push(format!("    {} {}", case_label(&graph, value), destinations[&leaf]));
    }
    result.push(format!("    default: {}", destinations[&default]));
    result.push("}".into());
    Some((end, result.join("\n")))
}

/// Normalize only primitive literal jump tables before private-storage analysis. The original
/// selector is captured once, including when it is a reference to mutable backing storage.
/// Cases contain no operations besides direct label jumps; unsupported switches remain intact.
pub(super) fn flatten_literal_jump_tables(lines: Vec<String>) -> Vec<String> {
    let mut names: HashSet<String> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|span| line[span].trim_start_matches('@').to_owned()))
        .collect();
    let mut output = Vec::new();
    let mut at = 0;
    let mut serial = 0;
    while at < lines.len() {
        if let Some((end, selector, cases, default)) = literal_jump_table(&lines, at) {
            let name = loop {
                let name = format!("v_dispatch_key_{serial}");
                serial += 1;
                if names.insert(name.clone()) {
                    break name;
                }
            };
            let indent = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
            output.push(format!("{indent}VmValue {name} = as_u32({selector});"));
            for (value, target) in cases {
                output.push(format!("{indent}if (as_u32({name}) == 0x{value:08X}U) goto {target};"));
            }
            if let Some(target) = default {
                output.push(format!("{indent}goto {target};"));
            }
            at = end;
        } else {
            output.push(lines[at].clone());
            at += 1;
        }
    }
    output
}

type LiteralTable<'a> = (usize, &'a str, Vec<(u32, &'a str)>, Option<&'a str>);
fn literal_jump_table(lines: &[String], start: usize) -> Option<LiteralTable<'_>> {
    let selector = lines.get(start)?.trim().strip_prefix("switch (as_u32(")?.strip_suffix("))")?;
    if !identifier(selector) || lines.get(start + 1)?.trim() != "{" {
        return None;
    }
    let mut at = start + 2;
    let mut cases = Vec::new();
    let mut default = None;
    let mut seen = HashSet::new();
    loop {
        let text = lines.get(at)?.trim();
        if text == "}" {
            return (!cases.is_empty()).then_some((at + 1, selector, cases, default));
        }
        let (key, statement) = text.split_once(':')?;
        let destination = target(statement)?;
        if destination == "default" || destination == "case" {
            return None;
        }
        if key == "default" {
            if default.replace(destination).is_some() {
                return None;
            }
        } else {
            let key = key.strip_prefix("case ")?;
            if key.starts_with('-')
                || key.ends_with('L')
                || !key.trim_end_matches('U').bytes().all(|c| c.is_ascii_hexdigit() || matches!(c, b'x' | b'X'))
            {
                return None;
            }
            let value = u32::try_from(bits(key, &HashMap::new())?).ok()?;
            if !seen.insert(value) || cases.len() >= 128 {
                return None;
            }
            cases.push((value, destination));
        }
        at += 1;
    }
}

/// Lift one exact compiler jump-table idiom into its original full-width selector domain.
/// The unsigned guard proves that truncating the subtraction to32 bits loses no information;
/// exhaustive table coverage then makes its impossible fallthrough irrelevant. No sampling,
/// source names or particular masks participate in this proof.
fn affine_table_at(lines: &[String], start: usize) -> Option<(usize, Vec<String>)> {
    let declaration = lines.get(start)?.trim().strip_prefix("VmValue ")?;
    let (delta, rhs) = declaration.split_once(" = ")?;
    if !identifier(delta) {
        return None;
    }
    let subtraction = rhs.strip_prefix("unchecked(as_i64(")?.strip_suffix(");")?;
    let (selector, literal) = subtraction.split_once(") - as_i64(")?;
    let literal = literal.strip_suffix(')')?;
    if !identifier(selector) || selector == delta {
        return None;
    }
    // This parser accepts only a literal, never a selector read or a named/executable expression.
    let base = bits(literal, &HashMap::new())?;
    let number = literal.trim_end_matches(['U', 'L']).trim_start_matches('-');
    if !number.bytes().all(|c| c.is_ascii_hexdigit() || matches!(c, b'x' | b'X')) {
        return None;
    }
    let guard = test(lines.get(start + 1)?, &HashMap::new())?;
    if guard.domain != Domain::Bits64
        || guard.signed
        || guard.selector != delta
        || guard.operator != "<="
        || guard.value > 127
    {
        return None;
    }
    let otherwise = target(lines.get(start + 2)?)?;
    if label(lines.get(start + 3)?)? != guard.target {
        return None;
    }
    let capture = lines.get(start + 4)?.trim().strip_prefix("VmValue ")?;
    let (captured, rhs) = capture.split_once(" = ")?;
    if !identifier(captured) || captured == delta || captured == selector || rhs != format!("as_u32({delta});") {
        return None;
    }
    let end = start.checked_add(6 + guard.value as usize)?;
    if label(lines.get(end)?)? != otherwise {
        return None;
    }
    let mut cases = BTreeMap::new();
    for line in lines.get(start + 5..end)? {
        let branch = test(line, &HashMap::new())?;
        if branch.domain != Domain::Bits32
            || branch.signed
            || branch.selector != captured
            || branch.operator != "=="
            || branch.value > guard.value
            || cases.insert(branch.value, branch.target).is_some()
        {
            return None;
        }
    }
    if cases.len() as u64 != guard.value + 1 {
        return None;
    }
    // Neither temporary may be reused, escape this scope, or be entered after its definition.
    // The original source must be an ordinary generated scalar, never a ref alias/addressed
    // variable: lifting comparisons would otherwise reread potentially mutable backing storage.
    let mut labels = HashMap::new();
    for (at, line) in lines.iter().enumerate() {
        if let Some(name) = label(line) {
            if labels.insert(name, at).is_some() {
                return None;
            }
        }
        let parts = tokens(line);
        for (i, span) in parts.iter().enumerate() {
            let name = line[span.clone()].trim_start_matches('@');
            if (name == delta || name == captured) && !(start..end).contains(&at) {
                return None;
            }
            if name == selector {
                let prior = i.checked_sub(1).map(|j| &line[parts[j].clone()]);
                let ref_declaration = i >= 2
                    && &line[parts[i - 1].clone()] == "VmValue"
                    && parts[..i - 1].iter().any(|r| &line[r.clone()] == "ref");
                if matches!(prior, Some("ref" | "out" | "in"))
                    || ref_declaration
                    || line[..span.start].trim_end().ends_with('&')
                {
                    return None;
                }
            }
            if name == "goto" {
                let dest = parts.get(i + 1)?;
                if &line[dest.clone()] == guard.target && at != start + 1 {
                    return None;
                }
            }
        }
    }
    if cases.values().any(|dest| labels.get(dest.as_str()).is_none_or(|at| (start..end).contains(at))) {
        return None;
    }
    let indent = &lines[start][..lines[start].len() - lines[start].trim_start().len()];
    let mut replacement = Vec::new();
    for (key, destination) in cases {
        let value = Domain::Bits64.literal(base.wrapping_add(key));
        replacement.push(format!("{indent}if (as_u64({selector}) == {value}) goto {destination};"));
    }
    replacement.push(format!("{indent}goto {otherwise};"));
    Some((end, replacement))
}

fn normalize_affine_tables(lines: Vec<String>) -> Vec<String> {
    let mut result = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        if let Some((end, replacement)) = affine_table_at(&lines, at) {
            result.extend(replacement);
            at = end;
        } else {
            result.push(lines[at].clone());
            at += 1;
        }
    }
    result
}

pub(super) fn recover(lines: Vec<String>, constants: &HashMap<String, u64>) -> Vec<String> {
    let lines = normalize_affine_tables(lines);
    let index = FunctionIndex::new(&lines);
    if index.labels.is_empty() {
        return lines;
    }
    let mut result = Vec::with_capacity(lines.len());
    let mut at = 0;
    while at < lines.len() {
        if let Some((end, replacement)) = recover_at(&lines, at, constants, &index)
            .or_else(|| recover_join_at(&lines, at, constants, &index))
            .or_else(|| recover_effectful_join_at(&lines, at, constants, &index))
            .or_else(|| recover_wide_branch_at(&lines, at, constants, &index))
        {
            result.push(replacement);
            at = end;
        } else {
            result.push(lines[at].clone());
            at += 1;
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    fn clean(text: &str) -> String {
        recover(text.lines().map(str::to_owned).collect(), &HashMap::new()).join("\n")
    }
    const TREE: &str = "if (as_i32(x) > 1) goto L_high;\nif (as_i32(x) == as_i32(0xFFFFFFFFU)) goto L_neg;\nif (as_i32(x) == 1) goto L_one;\ngoto L_default;\nL_high:\nif (as_i32(x) != 7) goto L_default;\nTick(7);\nreturn 70;\nL_neg:\nTick(-1);\nreturn -10;\nL_one:\nTick(1);\nreturn 10;\nL_default:\nTick(0);\nreturn 0;";
    const SHARED: &str = "if (as_u32(x) > as_u32(0x80000000U)) goto L_high;\nif (as_i32(x) == 1) goto L_one;\nif (as_i32(x) == 2) goto L_one;\nif (as_i32(x) == 3) goto L_three;\nreturn 0;\nL_high:\nif (as_i32(x) != as_i32(0xFFFFFFFFU)) goto L_zero;\nTick(4);\nif (as_i32(y) == 0) goto L_zero;\nreturn 4;\nL_one:\nTick(1);\nreturn 1;\nL_three:\nTick(3);\nL_zero:\nreturn 0;";
    const JOIN_TREE: &str = "int result = 19;\nif (as_i32(x) > 5) goto L_high;\nif (as_i32(x) == -1) goto L_neg;\nif (as_i32(x) == 5) goto L_five;\ngoto L_default;\nL_high:\nif (as_i32(x) == 7) goto L_seven;\nif (as_i32(x) == 9) goto L_nine;\ngoto L_default;\nL_seven:\nresult = Tick(3);\ngoto L_join;\nL_nine:\nresult = Tick(3);\ngoto L_join;\nL_neg:\nresult = Tick(2);\ngoto L_join;\nL_five:\nresult = Tick(5);\ngoto L_join;\nL_default:\nresult = Tick(3);\nL_join:\nTick(result);\nreturn result + Tick(100);";
    const JOIN_NOP: &str = "int result = Tick(19);\nif (as_i32(x) == 1) goto L_one;\nif (as_i32(x) == 2) goto L_two;\ngoto L_join;\nL_one:\nresult = Tick(1);\ngoto L_join;\nL_two:\nresult = Tick(2);\nL_join:\nreturn result + Tick(100);";
    #[test]
    fn joins_value_arms_and_preserves_shared_default_case_identities() {
        let output = clean(JOIN_TREE);
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("case 0xFFFFFFFFU:"), "{output}");
        assert!(output.contains("case 7U:\n    case 9U:\n    default:"), "{output}");
        assert_eq!(output.matches("result = Tick(3);").count(), 1);
        assert!(!output.contains("goto "), "{output}");
        assert!(output.contains("L_join:\nTick(result);\nreturn result + Tick(100);"));
    }
    #[test]
    fn two_case_join_preserves_noop_default_and_the_old_destination_value() {
        let output = clean(JOIN_NOP);
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("default:\n    {\n        break;"), "{output}");
        assert_eq!(output.matches("Tick(19)").count(), 1);
        assert!(!output.contains("goto "), "{output}");
        let named = JOIN_NOP.replace(" == 1", " == as_i32(Hashes.first)").replace(" == 2", " == as_i32(Hashes.second)");
        let constants =
            HashMap::from([("Hashes.first".into(), 0xFFFF_FFFF_B22A_E005), ("Hashes.second".into(), 0xB3DF_CCD9)]);
        let output = recover(named.lines().map(str::to_owned).collect(), &constants).join("\n");
        assert!(output.contains("case unchecked((uint)Hashes.first):"), "{output}");
        assert!(output.contains("case unchecked((uint)Hashes.second):"), "{output}");
    }
    #[test]
    fn refuses_wrong_partition_side_entries_cross_destinations_and_extra_effects() {
        let wrong = JOIN_TREE.replace("if (as_i32(x) > 5) goto L_high;", "if (as_i32(x) > 5) goto L_neg;");
        assert!(!clean(&wrong).contains("switch ("));
        let side = format!("if (y != 0) goto L_one;\n{JOIN_NOP}");
        assert!(!clean(&side).contains("switch ("));
        let extra = JOIN_NOP.replace("result = Tick(1);", "Tick(200);\nresult = Tick(1);");
        assert!(!clean(&extra).contains("switch ("));
        let destinations = JOIN_NOP.replace("result = Tick(2);", "other = Tick(2);");
        assert!(!clean(&destinations).contains("switch ("));
        let declaration = JOIN_NOP.replace("result = Tick(2);", "int local = Tick(2);");
        assert!(!clean(&declaration).contains("switch ("));
    }
    #[test]
    fn joining_switch_remains_inside_a_loop_with_an_atomic_break_scope() {
        let code = format!(
            "int result = 0;\nint index = 0;\nL_loop:\n{}\nindex++;\nif (index < 3) goto L_loop;\nreturn result;",
            JOIN_NOP.replace("int result = Tick(19);\n", "").replace("return result + Tick(100);", "Tick(result);")
        );
        let output = super::super::simplify(code.lines().map(str::to_owned).collect()).join("\n");
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("do\n"), "{output}");
        assert_eq!(output.matches("break;").count(), 3);
        assert!(!output.contains("goto "), "{output}");
    }
    #[test]
    fn recovers_signed_tree_with_default_and_effects() {
        let output = clean(TREE);
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("case 0xFFFFFFFFU:"));
        assert!(!output.contains("goto "), "{output}");
        assert_eq!(output.matches("Tick(").count(), 4);
    }
    #[test]
    fn groups_shared_targets_and_inlines_shared_return_tail() {
        let output = clean(SHARED);
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("case 1U:\n    case 2U:"), "{output}");
        assert!(!output.contains("goto "), "{output}");
        assert_eq!(output.matches("Tick(1)").count(), 1);
        let no_op = TREE.replace("if (as_i32(x) > 1)", "if (as_i32(x) == 9) goto L_default;\nif (as_i32(x) > 1)");
        assert!(clean(&no_op).contains("case 0x00000009U:\n    default:"));
    }
    #[test]
    fn rejects_range_defaults_effectful_selectors_and_side_entries() {
        let ranges = TREE.replace("if (as_i32(x) > 1) goto L_high;", "if (as_i32(x) > 1) goto L_neg;");
        assert!(!clean(&ranges).contains("switch ("));
        let effects = TREE.replace("as_i32(x)", "as_i32(Tick(x))");
        assert_eq!(clean(&effects), effects);
        let entry = format!("if (y != 0) goto L_one;\n{TREE}");
        assert!(!clean(&entry).contains("switch ("));
    }
    #[test]
    fn rejects_declarations_escaping_an_arm() {
        let code = TREE.replace("Tick(7);", "int escape = Tick(7);").replace("return 0;", "return escape;");
        assert!(!clean(&code).contains("switch ("));
    }
    #[test]
    fn resolves_exact_named_constant_bits() {
        let tree = TREE.replace("as_i32(0xFFFFFFFFU)", "as_i32(Hashes.Inferred_example)");
        assert!(!clean(&tree).contains("switch ("));
        let constants = HashMap::from([("Hashes.Inferred_example".into(), 0xFFFFFFFFFFFFFFFF)]);
        let output = recover(tree.lines().map(str::to_owned).collect(), &constants).join("\n");
        assert!(output.contains("case unchecked((uint)Hashes.Inferred_example):"), "{output}");
    }
    #[test]
    fn rejects_cycles_and_nontrivial_cross_arm_edges() {
        let code = TREE.replace("return 70;", "goto L_neg;");
        assert!(!clean(&code).contains("switch ("));
        let code = format!("L_root:\n{}", TREE.replace("goto L_default;", "goto L_root;"));
        assert!(!clean(&code).contains("switch ("));
    }
    const EFFECT_TREE: &str = "int result = 17;\nif (as_i32(x) > as_i32(0xFFFFFFFFC987FD45UL)) goto L_high;\nif (as_i32(x) == as_i32(0xFFFFFFFF8273EF04UL)) goto L_third;\nif (as_i32(x) == as_i32(0xFFFFFFFFC987FD45UL)) goto L_second;\ngoto L_default;\nL_high:\nif (as_i32(x) == as_i32(0x02EAF93EU)) goto L_fourth;\nif (as_i32(x) != as_i32(0x1D7A1F19U)) goto L_default;\nTick(11);\nif (as_u32(Pick(y)) != 0) goto L_positive;\nresult = Tick(12);\ngoto L_armjoin;\nL_positive:\nint local = Tick(13);\nresult = local + Tick(14);\nL_armjoin:\nTick(result);\ngoto L_join;\nL_second:\nTick(21);\nresult = Tick(22);\ngoto L_join;\nL_third:\nTick(31);\nresult = Tick(32);\ngoto L_join;\nL_fourth:\nTick(41);\nresult = Tick(42);\ngoto L_join;\nL_default:\nTick(51);\nresult = Tick(52);\nL_join:\nTick(900);\nreturn result + Tick(999);";

    #[test]
    fn effectful_arms_recover_actual_signed_selector_shape_and_keep_one_shared_tail() {
        let output = clean(EFFECT_TREE);
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        for key in ["0x1D7A1F19U", "0xC987FD45U", "0x8273EF04U", "0x02EAF93EU"] {
            assert!(output.contains(&format!("case {key}:")));
        }
        assert!(!output.contains("goto "), "{output}");
        assert_eq!(output.matches("Tick(900)").count(), 1);
        assert_eq!(output.matches("Pick(y)").count(), 1);
        assert!(output.contains("L_join:\nTick(900);\nreturn result + Tick(999);"));
        assert_eq!(output.matches("break;").count(), 5);
        let floating = clean(&EFFECT_TREE.replace("as_u32(Pick(y)) != 0", "as_f64(y) < 0.0"));
        assert!(floating.contains("!(as_f64(y) < 0.0)"), "{floating}");
        assert!(!floating.contains("as_f64(y) >= 0.0"));
    }
    #[test]
    fn effectful_join_refuses_cross_arm_edges_side_entries_escape_cycles_and_selector_effects() {
        for code in [
            format!("if (y != 0) goto L_positive;\n{EFFECT_TREE}"),
            EFFECT_TREE.replace("result = Tick(22);\ngoto L_join;", "result = Tick(22);\ngoto L_third;"),
            EFFECT_TREE.replace("result = local + Tick(14);", "result = local + Tick(14);\ngoto L_positive;"),
            EFFECT_TREE.replace("return result + Tick(999);", "return local + Tick(999);"),
            EFFECT_TREE.replace("as_i32(x)", "as_i32(Selector(x))"),
            EFFECT_TREE.replace("as_i32(x)", "as_f64(x)"),
            EFFECT_TREE.replace("goto L_armjoin;", "goto L_armjoin;\nUnresolved();"),
            EFFECT_TREE.replace(
                "if (as_i32(x) > as_i32(0xFFFFFFFFC987FD45UL)) goto L_high;",
                "if (as_i32(x) > as_i32(0xFFFFFFFFC987FD45UL)) goto L_second;",
            ),
        ] {
            assert!(!clean(&code).contains("switch ("), "{code}\n{}", clean(&code));
        }
        let earlier = format!(
            "goto L_start;\nL_earlier:\nTick(123);\nreturn 1;\nL_start:\n{}",
            EFFECT_TREE.replace("goto L_default;", "goto L_earlier;")
        );
        assert!(!clean(&earlier).contains("switch ("));
    }
    #[test]
    fn effectful_join_accepts_conditional_exits_noop_default_and_external_join_entries() {
        let conditional = EFFECT_TREE.replace("Tick(11);", "Tick(11);\nif (y == 9) goto L_join;");
        assert!(clean(&conditional).contains("switch (as_u32(x))"));
        let no_op = EFFECT_TREE
            .replace("L_default:\nTick(51);\nresult = Tick(52);\n", "")
            .replace("goto L_default;", "goto L_join;");
        let output = clean(&no_op);
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("default:\n    {\n        break;"));
        let outside = EFFECT_TREE.replace("int result = 17;", "int result = 17;\nif (y == 9) goto L_join;");
        assert!(clean(&outside).contains("switch (as_u32(x))"));
    }
    #[test]
    fn effectful_switch_breaks_stay_within_switch_inside_outer_loop() {
        let body = EFFECT_TREE
            .replace("int result = 17;\n", "")
            .replace("return result + Tick(999);", "index++;\nif (index < 3) goto L_loop;\nreturn result + Tick(999);");
        let source = format!("int result = 17;\nint index = 0;\nL_loop:\n{body}");
        let output = super::super::simplify(source.lines().map(str::to_owned).collect()).join("\n");
        assert!(output.contains("switch (as_u32(x))"), "{output}");
        assert!(output.contains("do\n"), "{output}");
        assert_eq!(output.matches("break;").count(), 5);
    }

    #[test]
    fn export_effectful_join_regressions() {
        let Ok(directory) = std::env::var("SC_EFFECT_DISPATCH_TEST_DIR") else { return };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut variants = vec![
            EFFECT_TREE.to_owned(),
            EFFECT_TREE.replace("as_u32(Pick(y)) != 0", "as_f64(y) < 0.0"),
            EFFECT_TREE.replace("as_u32(Pick(y)) != 0", "as_f64(y) >= 0.0"),
            EFFECT_TREE.replace("Tick(11);", "Tick(11);\nif (y == 9) goto L_join;"),
            EFFECT_TREE
                .replace("Tick(11);", "Tick(11);\nif (y == 9) goto L_join;")
                .replace("result = local + Tick(14);", "result = local + Tick(14);\nif (y == 8) goto L_join;"),
            EFFECT_TREE
                .replace("L_default:\nTick(51);\nresult = Tick(52);\n", "")
                .replace("goto L_default;", "goto L_join;"),
            EFFECT_TREE.replace("int result = 17;", "int result = 17;\nif (y == 9) goto L_join;"),
            EFFECT_TREE.replace("0xFFFFFFFF8273EF04UL", "0xFFFFFFFF80000000UL").replace("0x1D7A1F19U", "0x7FFFFFFFU"),
            EFFECT_TREE.replace("as_i32(x)", "as_u32(x)").replace("as_i32(0x", "as_u32(0x"),
            EFFECT_TREE.replace("result = Tick(22);\ngoto L_join;", "result = Tick(22);\ngoto L_third;"),
            EFFECT_TREE.replace("as_i32(x)", "as_i32(Selector(x))"),
        ];
        variants.push(format!(
            "int result = 17;\nint index = 0;\nL_loop:\n{}",
            EFFECT_TREE.replace("int result = 17;\n", "").replace(
                "return result + Tick(999);",
                "index++;\nif (index < 3) goto L_loop;\nreturn result + Tick(999);"
            )
        ));
        let mut code="using System; using System.Collections.Generic; class Check { static List<string> trace=new(); static int Tick(int n){trace.Add(\"tick:\"+n);return n;} static long Selector(long n){trace.Add(\"selector:\"+n);return n;} static int Pick(long n){trace.Add(\"pick:\"+n);if(n==7)throw new InvalidOperationException(\"pick\");return unchecked((int)n);} static int as_i32(long n)=>unchecked((int)n);static int as_i32(ulong n)=>unchecked((int)n);static uint as_u32(long n)=>unchecked((uint)n);static uint as_u32(ulong n)=>unchecked((uint)n);static double as_f64(long n)=>BitConverter.Int64BitsToDouble(n);static string Outcome(Func<long,long,int> body,long x,long y){try{return \"result:\"+body(x,y);}catch(Exception e){return \"exception:\"+e.GetType().FullName+\":\"+e.Message;}}\n".to_owned();
        for (i, body) in variants.iter().enumerate() {
            let body = format!("long x = Selector(input);\n{body}");
            let clean = super::super::simplify(body.lines().map(str::to_owned).collect()).join("\n");
            if i < 8 || i == 11 {
                assert!(clean.contains("switch (as_u32(x))"), "case{i}: {clean}");
            }
            code.push_str(&format!(
                "static int Raw{i}(long input,long y){{{body}}}\nstatic int Clean{i}(long input,long y){{{clean}}}\n"
            ));
        }
        code.push_str("static void Main(){var values=new List<long>{0,1,-1,int.MinValue,int.MaxValue,0xFFFFFFFFL,0x100000001L};foreach(long key in new long[]{0xC987FD45L,0x8273EF04L,0x02EAF93EL,0x1D7A1F19L,0x80000000L,0x7FFFFFFFL})for(int d=-1;d<=1;d++)values.Add(key+d);var rng=new Random(182);for(int i=0;i<256;i++)values.Add(rng.NextInt64(0,0x100000000L));int count=0;foreach(long x in values)foreach(long y in new long[]{0,1,7,8,9,-1,BitConverter.DoubleToInt64Bits(double.NaN),BitConverter.DoubleToInt64Bits(double.PositiveInfinity),BitConverter.DoubleToInt64Bits(double.NegativeInfinity),BitConverter.DoubleToInt64Bits(-0.0),BitConverter.DoubleToInt64Bits(-1.0)}){\n");
        for i in 0..variants.len() {
            code.push_str(&format!("trace.Clear();var a{i}=Outcome(Raw{i},x,y);var t{i}=string.Join(\"|\",trace);trace.Clear();var b{i}=Outcome(Clean{i},x,y);if(a{i}!=b{i} || t{i}!=string.Join(\"|\",trace))throw new Exception(\"effectful{i} x\"+x+\" y\"+y+\": \"+a{i}+\" / \"+b{i}+\"; \"+t{i}+\" / \"+string.Join(\"|\",trace));count++;\n"));
        }
        code.push_str("}Console.WriteLine(count+\" effectful joined-dispatch return/exception/evaluation-order comparisons matched, including NaN, extrema, shared tails and outer loops.\");}}\n");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }

    const WIDE_SIGNED:&str="if (as_i64(x) > 0L) goto L_high;\nif (as_i64(x) == as_i64(0x8000000000000000UL)) goto L_min;\nif (as_i64(x) == -1L) goto L_neg;\ngoto L_default;\nL_high:\nif (as_i64(x) != 4294967297L) goto L_default;\nTick(1);\nreturn 1;\nL_min:\nTick(2);\nreturn 2;\nL_neg:\nTick(3);\nreturn 3;\nL_default:\nTick(4);\nreturn 4;";
    const WIDE_UNSIGNED:&str="if (as_u64(x) > 0x8000000000000000UL) goto L_high;\nif (as_u64(x) == 1UL) goto L_low;\nif (as_u64(x) == 0x100000001UL) goto L_wide;\ngoto L_default;\nL_high:\nif (as_u64(x) != 0xFFFFFFFFFFFFFFFFUL) goto L_default;\nTick(1);\nreturn 1;\nL_low:\nTick(2);\nreturn 2;\nL_wide:\nTick(3);\nreturn 3;\nL_default:\nTick(4);\nreturn 4;";
    const TABLE:&str="switch (as_u32(key))\n{\ncase 0U: goto L_zero;\ncase 1U: goto L_one;\ncase 0xFFFFFFFFU: goto L_max;\ndefault: goto L_default;\n}";
    const AFFINE_TABLE: &str = "VmValue delta = unchecked(as_i64(x) - as_i64(1));\nif (as_u64(delta) <= 3UL) goto L_table;\ngoto L_after;\nL_table:\nVmValue captured = as_u32(delta);\nif (as_u32(captured) == 0U) goto L_one;\nif (as_u32(captured) == 1U) goto L_two;\nif (as_u32(captured) == 2U) goto L_default;\nif (as_u32(captured) == 3U) goto L_four;\nL_after:\n";
    fn affine_fixture() -> String {
        // The complete decision prefix is the actual0012BC shape; effects stand in for its
        // ten scalar constructions. Case3 intentionally shares the default construction.
        let mut source = format!("if (as_i64(x) > 32L) goto L_high;\nif (as_i64(x) > 8L) goto L_mid;\n{AFFINE_TABLE}if (as_i64(x) == 8L) goto L_eight;\ngoto L_default;\nL_mid:\nif (as_i64(x) == 16L) goto L_sixteen;\nif (as_i64(x) == 32L) goto L_thirtytwo;\ngoto L_default;\nL_high:\nif (as_i64(x) > 128L) goto L_upper;\nif (as_i64(x) == 64L) goto L_sixtyfour;\nif (as_i64(x) == 128L) goto L_128;\ngoto L_default;\nL_upper:\nif (as_i64(x) == 256L) goto L_256;\nif (as_i64(x) == 512L) goto L_512;\ngoto L_default;\n");
        for (name, value) in [
            ("one", 1),
            ("two", 2),
            ("four", 4),
            ("eight", 8),
            ("sixteen", 16),
            ("thirtytwo", 32),
            ("sixtyfour", 64),
            ("128", 128),
            ("256", 256),
            ("512", 512),
            ("default", 0),
        ] {
            source.push_str(&format!("L_{name}:\nTick({value});\nreturn {value};\n"));
        }
        source
    }
    fn affine_small(base: &str) -> String {
        format!("{}goto L_default;\nL_one:\nTick(1);\nreturn 1;\nL_two:\nTick(2);\nreturn 2;\nL_four:\nTick(4);\nreturn 4;\nL_default:\nTick(0);\nreturn 0;", AFFINE_TABLE.replace("as_i64(1)", &format!("as_i64({base})")))
    }
    #[test]
    fn affine_guard_lifts_complete_table_into_one_full_width_dispatch() {
        let source = affine_fixture();
        let output = clean(&source);
        assert_eq!(output.matches("switch (as_u64(x))").count(), 1, "{output}");
        assert!(!output.contains("goto "), "{output}");
        assert!(!output.contains("delta") && !output.contains("captured"), "{output}");
        for value in [1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512] {
            assert!(output.contains(&format!("case {}:", Domain::Bits64.literal(value))), "{value}: {output}");
        }
        for base in [
            "0",
            "1",
            "-1L",
            "0xFFFFFFFFFFFFFFFEUL",
            "0x7FFFFFFFFFFFFFFFUL",
            "0x8000000000000000UL",
            "0x1234567800000001UL",
        ] {
            let output = clean(&affine_small(base));
            assert!(output.contains("switch (as_u64(x))"), "{base}: {output}");
            let base = bits(base, &HashMap::new()).unwrap();
            for delta in 0..=3 {
                assert!(
                    output.contains(&format!("case {}:", Domain::Bits64.literal(base.wrapping_add(delta)))),
                    "{output}"
                );
            }
        }
    }
    #[test]
    fn affine_guard_refuses_partial_coverage_aliases_escapes_and_interior_entries() {
        let source = affine_small("1");
        let refused = [
            source.replace("unchecked(as_i64(x) - as_i64(1))", "as_i64(x) - as_i64(1)"),
            source.replace("as_i64(x)", "as_i32(x)"),
            source.replace("as_i64(x)", "as_i64(Select(x))"),
            source.replace("as_i64(1)", "as_u64(1)"),
            source.replace("as_u64(delta)", "as_u32(delta)"),
            source.replace("<= 3UL", "<= 4UL"),
            source.replace("<= 3UL", "<= 0x100000003UL"),
            source.replace("== 2U", "== 1U"),
            source.replace("== 3U", "== 4U"),
            source.replace("== 3U", ">= 3U"),
            source.replace("L_after:\n", "L_after:\nObserve(delta);\n"),
            source.replace("L_after:\n", "L_after:\nObserve(captured);\n"),
            source.replace("goto L_one;", "goto L_table;"),
            format!("if (y != 0) goto L_table;\n{source}"),
            format!("ref VmValue x = ref values[0];\n{source}"),
            format!("ref readonly VmValue x = ref values[0];\n{source}"),
            format!("ref VmValue alias = ref x;\n{source}"),
            format!("Keep(ref @x);\n{source}"),
        ];
        for code in refused {
            let output = normalize_affine_tables(code.lines().map(str::to_owned).collect()).join("\n");
            assert_eq!(output, code.trim_end(), "{code}");
        }
        let side_to_continuation = format!("if (y != 0) goto L_after;\n{source}");
        let output = normalize_affine_tables(side_to_continuation.lines().map(str::to_owned).collect()).join("\n");
        assert!(!output.contains("delta"), "{output}");
    }
    #[test]
    fn export_affine_dispatch_regressions() {
        let Ok(directory) = std::env::var("SC_AFFINE_DISPATCH_TEST_DIR") else { return };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut variants = vec![affine_fixture()];
        for base in [
            "0",
            "1",
            "-1L",
            "0xFFFFFFFFFFFFFFFEUL",
            "0x7FFFFFFFFFFFFFFFUL",
            "0x8000000000000000UL",
            "0x1234567800000001UL",
        ] {
            variants.push(affine_small(base));
        }
        variants.push(
            affine_fixture().replace("Tick(4);", "Tick(4);\nx = Select(91, y);\nTick(unchecked((int)as_u64(x)));"),
        );
        variants.push(
            affine_fixture()
                .replace("Tick(4);", "Tick(4);\nif (y == 3) throw new InvalidOperationException(\"arm\");\nTick(40);"),
        );
        variants.push(format!("if (y == 2) goto L_after;\n{}", affine_small("1")));
        variants.push(format!("ref VmValue alias = ref x;\n{}", affine_small("1")));
        let loop_body = affine_fixture()
            .lines()
            .map(|line| {
                if let Some(value) = line.strip_prefix("return ").and_then(|s| s.strip_suffix(';')) {
                    format!("result += {value};\ngoto L_join;")
                } else {
                    line.to_owned()
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        variants.push(format!("int iteration = 0;\nint result = 0;\nL_loop:\n{loop_body}\nL_join:\niteration++;\nif (iteration >= 3) goto L_done;\nx = unchecked(as_u64(x) + 1UL);\ngoto L_loop;\nL_done:\nreturn result;"));
        let mut code = "using System;using System.Collections.Generic;class Check { static List<string> trace=new();struct VmValue{public ulong Bits;public static implicit operator VmValue(int n)=>new(){Bits=unchecked((ulong)(long)n)};public static implicit operator VmValue(uint n)=>new(){Bits=n};public static implicit operator VmValue(long n)=>new(){Bits=unchecked((ulong)n)};public static implicit operator VmValue(ulong n)=>new(){Bits=n};} static long as_i64(VmValue v)=>unchecked((long)v.Bits);static ulong as_u64(VmValue v)=>v.Bits;static uint as_u32(VmValue v)=>unchecked((uint)v.Bits);static void Tick(int n){trace.Add(\"tick:\"+n);}static VmValue Select(ulong n,int mode){trace.Add(\"select:\"+n);if(mode==1)throw new InvalidOperationException(\"selector\");return n;}static string Run(Func<ulong,int,int> f,ulong input,int y){try{return \"return:\"+f(input,y);}catch(Exception e){return \"throw:\"+e.GetType().FullName+\":\"+e.Message;}}\n".to_owned();
        for (i, variant) in variants.iter().enumerate() {
            let body = format!("VmValue x = Select(input, y);\n{variant}");
            let output = clean(&body);
            if i < 10 {
                assert!(output.contains("switch (as_u64(x))"), "{i}:{output}");
            }
            code.push_str(&format!(
                "static int Raw{i}(ulong input,int y){{{body}}}\nstatic int Clean{i}(ulong input,int y){{{output}}}\n"
            ));
        }
        code.push_str("static void Main(){var values=new List<ulong>{0,1,2,3,4,7,8,16,32,64,128,256,512,ulong.MaxValue,ulong.MaxValue-1,0x8000000000000000UL,0x7FFFFFFFFFFFFFFFUL};foreach(ulong b in new ulong[]{0,1,ulong.MaxValue,ulong.MaxValue-1,0x7FFFFFFFFFFFFFFFUL,0x8000000000000000UL,0x1234567800000001UL})for(int d=-4;d<=8;d++){ulong k=unchecked(b+(ulong)d);values.Add(k);values.Add(unchecked(k+0x100000000UL));}var random=new Random(6712);for(int i=0;i<1024;i++){byte[] b=new byte[8];random.NextBytes(b);values.Add(BitConverter.ToUInt64(b));}int count=0;foreach(ulong input in values)for(int y=0;y<4;y++){\n");
        for i in 0..variants.len() {
            code.push_str(&format!("trace.Clear();var a{i}=Run(Raw{i},input,y);var t{i}=string.Join(\"|\",trace);trace.Clear();var b{i}=Run(Clean{i},input,y);if(a{i}!=b{i}||t{i}!=string.Join(\"|\",trace))throw new Exception(\"affine{i} \"+input+\" mode\"+y+\": \"+a{i}+\"/\"+b{i}+\";\"+t{i}+\"/\"+string.Join(\"|\",trace));count++;\n"));
        }
        code.push_str("}Console.WriteLine(count+\" affine64 result/exception/effect comparisons matched.\");}}\n");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }
    #[test]
    fn wide_signed_unsigned_partitions_keep_all_bits_and_domain_endpoints() {
        for source in [WIDE_SIGNED, WIDE_UNSIGNED] {
            let out = clean(source);
            assert!(out.contains("switch (as_u64(x))"), "{out}");
            assert!(!out.contains("switch (as_u32(x))"));
            assert!(out.contains("case 0x0000000100000001UL:"));
            assert!(out.contains("case 0xFFFFFFFFFFFFFFFFUL:"));
        }
        let out = clean(WIDE_SIGNED);
        assert!(out.contains("case 0x8000000000000000UL:"));
        let out = clean(WIDE_UNSIGNED);
        assert!(out.contains("case 1UL:"));
        let named = WIDE_UNSIGNED.replace("0xFFFFFFFFFFFFFFFFUL", "as_u64(Hashes.fullWidth)");
        let constants = HashMap::from([("Hashes.fullWidth".into(), u64::MAX)]);
        let out = recover(named.lines().map(str::to_owned).collect(), &constants).join("\n");
        assert!(out.contains("case unchecked((ulong)Hashes.fullWidth):"));
        assert_eq!(Domain::Bits64.cuts().last(), Some(&(1u128 << 64)));
        for line in [
            "if (as_i64(x) == 0xFFFFFFFFFFFFFFFFUL) goto L_bad;",
            "if (as_u64(x) == -1L) goto L_bad;",
            "if (as_i64(x) == as_u64(1)) goto L_bad;",
            "if (as_f64(x) == 1.0) goto L_bad;",
        ] {
            assert!(test(line, &HashMap::new()).is_none(), "{line}");
        }
    }
    #[test]
    fn literal_jump_tables_capture_selector_once_and_refuse_unsupported_forms() {
        let run = |s: &str| flatten_literal_jump_tables(s.lines().map(str::to_owned).collect()).join("\n");
        let out = run(TABLE);
        assert_eq!(out.matches("as_u32(key)").count(), 1);
        assert!(out.contains("VmValue v_dispatch_key_0 = as_u32(key);"));
        assert!(!out.contains("switch ("));
        let collision = format!("VmValue @v_dispatch_key_0 = 3;\n{TABLE}");
        assert!(run(&collision).contains("VmValue v_dispatch_key_1 = as_u32(key);"));
        let no_default = TABLE.replace("default: goto L_default;\n", "");
        assert!(!run(&no_default).contains("goto L_default;"));
        for code in [
            TABLE.replace("as_u32(key)", "as_u32(Read())"),
            TABLE.replace("case 1U:", "case 0U:"),
            TABLE.replace("case 1U:", "case 0x100000000UL:"),
            TABLE.replace("case 1U:", "case as_u32(1):"),
            TABLE.replace("goto L_one;", "Tick(); goto L_one;"),
            TABLE.replace("goto L_one;", "goto default;"),
            TABLE.replace("goto L_one;", "goto case 0;"),
            TABLE.replace("case 1U:", "case Hashes.one:"),
        ] {
            assert_eq!(run(&code), code, "{code}");
        }
    }
    #[test]
    fn wide_decision_prefix_keeps_shared_labels_and_early_returns() {
        let source = format!("if (y != 0) goto L_low;\n{WIDE_UNSIGNED}");
        let out = clean(&source);
        assert!(out.contains("switch (as_u64(x))"), "{out}");
        assert!(out.contains("goto L_low;"));
        assert_eq!(out.matches("Tick(2)").count(), 1);
        let side = format!("if (y != 0) goto L_high;\n{WIDE_UNSIGNED}");
        assert!(!clean(&side).contains("switch (as_u64(x))"));
        let mutable = WIDE_UNSIGNED.replace("Tick(3);", "Tick(3);\nx = 0;\nTick(5);");
        assert!(clean(&mutable).contains("x = 0;"));
    }
    #[test]
    fn export_wide_dispatch_regressions() {
        let Ok(directory) = std::env::var("SC_WIDE_DISPATCH_TEST_DIR") else { return };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let variants=[WIDE_SIGNED.to_owned(),WIDE_UNSIGNED.to_owned(),format!("if (y != 0) goto L_low;\n{WIDE_UNSIGNED}"),WIDE_SIGNED.replace(" == -1L"," == as_i64(0xFFFFFFFF00000001UL)"),WIDE_UNSIGNED.replace("0x100000001UL","0x1234567800000001UL"),WIDE_UNSIGNED.replace("as_u64(x) >", "as_i64(x) >").replace("> 0x8000000000000000UL","> as_i64(0x8000000000000000UL)"),WIDE_SIGNED.replace("as_i64(x)","as_i64(Select(x))"),WIDE_UNSIGNED.replace("Tick(3);","Tick(3);\nif (y != 0) goto L_throw;\nTick(5);\nL_throw:\nthrow new InvalidOperationException(\"arm\");")];
        let mut code="using System;using System.Collections.Generic;class Check{static List<string> trace=new();static int Tick(int n){trace.Add(\"tick:\"+n);return n;}static ulong Select(ulong n){trace.Add(\"select:\"+n);return n;}static long as_i64(ulong n)=>unchecked((long)n);static ulong as_u64(ulong n)=>n;static string Run(Func<ulong,int,int> body,ulong x,int y){try{return \"return:\"+body(x,y);}catch(Exception e){return \"throw:\"+e.GetType().FullName+\":\"+e.Message;}}\n".to_owned();
        code.push_str("struct VmValue{public ulong Bits;public bool Source;public VmValue[] Owner;public static implicit operator VmValue(uint n)=>new VmValue{Bits=n};public static implicit operator VmValue(int n)=>new VmValue{Bits=unchecked((ulong)n)};}static int tableMode;static uint as_u32(VmValue v){if(v.Source){trace.Add(\"source-read:\"+v.Bits);if(tableMode!=0&&v.Bits==ulong.MaxValue)throw new InvalidOperationException(\"selector\");v.Owner[0]=new VmValue{Bits=unchecked(v.Bits+13UL)};}return unchecked((uint)v.Bits);}\n");
        let tables = [
            TABLE.to_owned(),
            TABLE.replace("default: goto L_default;\n", ""),
            format!("VmValue @v_dispatch_key_0 = 91;\n{TABLE}"),
        ];
        for (i, table) in tables.iter().enumerate() {
            let body=format!("tableMode=y;VmValue[] storage=new VmValue[1];storage[0]=new VmValue{{Bits=x,Source=true,Owner=storage}};ref VmValue key=ref storage[0];\n{table}\nreturn Tick(99)+unchecked((int)key.Bits);\nL_zero:\nreturn Tick(0)+unchecked((int)key.Bits);\nL_one:\nreturn Tick(1)+unchecked((int)key.Bits);\nL_max:\nreturn Tick(2)+unchecked((int)key.Bits);\nL_default:\nreturn Tick(3)+unchecked((int)key.Bits);");
            let clean = flatten_literal_jump_tables(body.lines().map(str::to_owned).collect()).join("\n");
            assert!(!clean.contains("switch ("));
            assert_eq!(clean.matches("as_u32(key)").count(), 1);
            code.push_str(&format!(
                "static int TableRaw{i}(ulong x,int y){{{body}}}\nstatic int TableClean{i}(ulong x,int y){{{clean}}}\n"
            ));
        }
        for (i, body) in variants.iter().enumerate() {
            let clean = clean(body);
            if i < 5 {
                assert!(clean.contains("switch (as_u64(x))"), "{i}:{clean}");
            }
            code.push_str(&format!(
                "static int Raw{i}(ulong x,int y){{{body}}}\nstatic int Clean{i}(ulong x,int y){{{clean}}}\n"
            ));
        }
        code.push_str("static void Main(){var values=new List<ulong>{0,1,2,ulong.MaxValue,ulong.MaxValue-1,0x8000000000000000UL,0x7FFFFFFFFFFFFFFFUL};foreach(ulong k in new ulong[]{0x100000001UL,0x1234567800000001UL,0xFFFFFFFF00000001UL})for(int d=-1;d<=1;d++)values.Add(unchecked(k+(ulong)d));var rng=new Random(64);for(int i=0;i<1024;i++){var b=new byte[8];rng.NextBytes(b);values.Add(BitConverter.ToUInt64(b));}int count=0;foreach(ulong x in values)foreach(int y in new int[]{0,1}){\n");
        for i in 0..variants.len() {
            code.push_str(&format!("trace.Clear();var a{i}=Run(Raw{i},x,y);var t{i}=string.Join(\"|\",trace);trace.Clear();var b{i}=Run(Clean{i},x,y);if(a{i}!=b{i}||t{i}!=string.Join(\"|\",trace))throw new Exception(\"wide{i} \"+x+\": \"+a{i}+\"/\"+b{i}+\";\"+t{i}+\"/\"+string.Join(\"|\",trace));count++;\n"));
        }
        for i in 0..tables.len() {
            code.push_str(&format!("trace.Clear();var ta{i}=Run(TableRaw{i},x,y);var tt{i}=string.Join(\"|\",trace);trace.Clear();var tb{i}=Run(TableClean{i},x,y);if(ta{i}!=tb{i}||tt{i}!=string.Join(\"|\",trace))throw new Exception(\"table{i} \"+x+\": \"+ta{i}+\"/\"+tb{i}+\";\"+tt{i}+\"/\"+string.Join(\"|\",trace));count++;\n"));
        }
        code.push_str("}Console.WriteLine(count+\" wide dispatch and captured jump-table result/exception/effect comparisons matched.\");}}\n");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }

    #[test]
    fn export_compiled_regressions() {
        let Ok(directory) = std::env::var("SC_DISPATCH_TEST_DIR") else {
            return;
        };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let variants = [
            TREE.to_owned(),
            SHARED.to_owned(),
            TREE.replace(" > 1", " >= 2"),
            TREE.replace(" > 1", " > 6"),
            TREE.replace("as_i32(x)", "as_u32(x)").replace("as_i32(0xFFFFFFFFU)", "as_u32(0xFFFFFFFFU)"),
        ];
        let mut code="using System; using System.Collections.Generic; class Check { static List<int> trace = new(); static int Tick(int x) { trace.Add(x); return x; } static int as_i32(long x) => unchecked((int)x); static uint as_u32(long x) => unchecked((uint)x);\n".to_owned();
        for (i, body) in variants.iter().enumerate() {
            code.push_str(&format!(
                "static int Raw{i}(long x,long y) {{ {body} }}\nstatic int Clean{i}(long x,long y) {{ {} }}\n",
                clean(body)
            ));
        }
        code.push_str("static void Main() { var values = new List<long> { 0,1,2,3,6,7,8,-1,-2,int.MinValue,int.MaxValue,0x80000000L,0xFFFFFFFFL,0x100000001L }; var rng=new Random(337); for(int n=0;n<1000;n++) values.Add(rng.NextInt64(0,0x100000000L)); int count=0; foreach(long x in values) foreach(long y in new long[] {0,1}) {\n");
        for i in 0..variants.len() {
            code.push_str(&format!("trace.Clear(); var a{i}=Raw{i}(x,y); var t{i}=string.Join(\",\",trace); trace.Clear(); var b{i}=Clean{i}(x,y); if(a{i}!=b{i} || t{i}!=string.Join(\",\",trace)) throw new Exception(\"case {i}: \"+x); count++;\n"));
        }
        code.push_str("} Console.WriteLine(count+\" raw/switch executions matched, including effects.\"); }}");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }

    #[test]
    fn export_joined_compiled_regressions() {
        let Ok(directory) = std::env::var("SC_JOIN_DISPATCH_TEST_DIR") else {
            return;
        };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut variants = vec![
            JOIN_TREE.to_owned(),
            JOIN_NOP.to_owned(),
            JOIN_TREE.replace(" > 5", " >= 6"),
            JOIN_TREE.replace("as_i32(x)", "as_u32(x)").replace(" == -1", " == as_u32(0xFFFFFFFFU)"),
            JOIN_TREE.replace(" == -1", " == as_i32(0x80000000U)"),
            JOIN_TREE.replace(" == 9", " == 2147483647"),
            JOIN_TREE.replace("if (as_i32(x) > 5) goto L_high;", "if (as_i32(x) > 5) goto L_neg;"),
            format!("if (y != 0) goto L_one;\n{JOIN_NOP}"),
            JOIN_NOP.replace("result = Tick(1);", "Tick(200);\nresult = Tick(1);"),
        ];
        variants.push(format!(
            "int result = 0;\nint index = 0;\nL_loop:\n{}\nindex++;\nif (index < 3) goto L_loop;\nreturn result;",
            JOIN_NOP.replace("int result = Tick(19);\n", "").replace("return result + Tick(100);", "Tick(result);")
        ));
        // Exercise the actual signed keys from the carwash value-producing dispatch.
        variants.push(
            JOIN_TREE
                .replace(" > 5", " > as_i32(0x52429A14U)")
                .replace(" == -1", " == as_i32(0xFFFFFFFFAA21F724UL)")
                .replace(" == 5", " == as_i32(0x52429A14U)")
                .replace(" == 7", " == as_i32(0x77BAC405U)")
                .replace(" == 9", " == as_i32(0x79DC5A30U)"),
        );
        let mut code = "using System; using System.Collections.Generic; class Check { static List<int> trace = new(); static int Tick(int x) { trace.Add(x); return x; } static int as_i32(long x) => unchecked((int)x); static int as_i32(ulong x) => unchecked((int)x); static uint as_u32(long x) => unchecked((uint)x);\n".to_owned();
        for (i, body) in variants.iter().enumerate() {
            let readable = super::super::simplify(body.lines().map(str::to_owned).collect()).join("\n");
            code.push_str(&format!(
                "static int Raw{i}(long x,long y) {{ {body} }}\nstatic int Clean{i}(long x,long y) {{ {readable} }}\n"
            ));
        }
        code.push_str("static void Main() { var values = new List<long> { 0,1,2,3,4,5,6,7,8,9,10,-1,-2,int.MinValue,int.MaxValue,0x80000000L,0xFFFFFFFFL,0x100000001L }; foreach(long key in new long[] {0x52429A14L,0xAA21F724L,0x77BAC405L,0x79DC5A30L}) for(int delta=-1;delta<=1;delta++) values.Add(key+delta); var rng=new Random(5227); for(int n=0;n<1000;n++) values.Add(rng.NextInt64(0,0x100000000L)); int count=0; foreach(long x in values) foreach(long y in new long[] {0,1}) {\n");
        for i in 0..variants.len() {
            code.push_str(&format!("trace.Clear(); var a{i}=Raw{i}(x,y); var t{i}=string.Join(\",\",trace); trace.Clear(); var b{i}=Clean{i}(x,y); if(a{i}!=b{i} || t{i}!=string.Join(\",\",trace)) throw new Exception(\"case {i}: \"+x); count++;\n"));
        }
        code.push_str("} Console.WriteLine(count+\" raw/joined-switch executions matched, including effects.\"); }}");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }
}
