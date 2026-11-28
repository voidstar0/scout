//! Value-level cleanup over the flat statement CFG, after stack and frame cells are scalarized.
//!
//! `copy_prop` forwards atoms only. This pass adds, for plain C# locals (never `ref`, never
//! passed by `ref`/`out`):
//!
//! * forwarding of pure expressions (`(ulong)as_u32(Hashes.X)`, `unchecked(...)`, conversions)
//!   into positions whose destination type is `VmValue`, when the defining assignment is the
//!   only definition reaching the use and none of its operands changed in between;
//! * removal of assignments whose value is never read and whose right-hand side is pure;
//! * splitting of one reused cell into one local per independent value (def-use web).
//!
//! For cells that are still `ref` aliases of a backing array (`ref VmValue slot_2 = ref
//! stack[2];`) it removes a whole-cell store only when every path overwrites the same cell
//! before any statement that could observe memory. Every call, load, block operation, return
//! and unrecognized statement is such an observer, so an escaped address never changes the
//! result. An effectful right-hand side is kept as a discard at its original position.
//!
//! Purity is a whitelist: literals, `Hashes.X`, variables, the `as_*` conversions, lossless
//! casts, comparisons, bit operations, and arithmetic or narrowing casts only inside
//! `unchecked(...)`. Division, indexing, member access, loads and calls are never pure.
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::ops::Range;

use super::copy_prop::{self, assignment, label, member, Model};
use super::stack_lift::tokens;

const PURE_FUNCTIONS: [&str; 10] =
    ["as_i8", "as_u8", "as_i16", "as_u16", "as_i32", "as_u32", "as_i64", "as_u64", "as_f32", "as_f64"];
const CAST_TYPES: [&str; 8] = ["ulong", "long", "uint", "int", "ushort", "short", "byte", "sbyte"];
/// Longest constant expression that is copied to every use instead of being kept in a local.
const CONSTANT_LIMIT: usize = 64;

/// What the pass did to one function; reported by `SC_VALUE_FLOW_STATS`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Summary {
    pub forwarded: usize,
    pub dead_local_stores: usize,
    pub dead_cell_stores: usize,
    pub discarded_cell_results: usize,
    pub split_values: usize,
    pub threaded_jumps: usize,
    /// Jumps a rejected candidate would have threaded (see `recover_with_summary`).
    pub rejected_threading: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Word,
    Number,
    Punct,
}

#[derive(Clone, Debug)]
struct Token {
    kind: Kind,
    range: Range<usize>,
}

/// Tokens of one expression. Strings, characters, line comments and non-ASCII text refuse.
fn lex(text: &str) -> Option<Vec<Token>> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if !c.is_ascii() {
            return None;
        }
        if c.is_ascii_whitespace() {
            i += 1;
        } else if bytes[i..].starts_with(b"/*") {
            let end = text[i + 2..].find("*/")?;
            i += end + 4;
        } else if bytes[i..].starts_with(b"//") || c == b'"' || c == b'\'' {
            return None;
        } else if c.is_ascii_alphabetic() || c == b'_' || c == b'@' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if c == b'@' && i == start + 1 {
                return None;
            }
            out.push(Token { kind: Kind::Word, range: start..i });
        } else if c.is_ascii_digit() {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || (bytes[i] == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)))
            {
                i += 1;
            }
            out.push(Token { kind: Kind::Number, range: start..i });
        } else {
            let two = bytes.get(i..i + 2).unwrap_or(&[]);
            let len = if matches!(two, b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||" | b"<<" | b">>") { 2 } else { 1 };
            out.push(Token { kind: Kind::Punct, range: i..i + len });
            i += len;
        }
    }
    Some(out)
}

fn lossless_cast(target: &str, source: &str) -> bool {
    matches!(
        (target, source),
        ("ulong", "as_u8" | "as_u16" | "as_u32" | "as_u64")
            | ("long", "as_i8" | "as_u8" | "as_i16" | "as_u16" | "as_i32" | "as_u32" | "as_i64")
            | ("uint", "as_u8" | "as_u16" | "as_u32")
    )
}

/// The variables a pure expression reads, or None when the expression is not provably free of
/// effects, faults and memory access in both checked and unchecked compilation contexts.
fn pure(text: &str, model: &Model) -> Option<Vec<usize>> {
    let toks = lex(text)?;
    if toks.is_empty() {
        return None;
    }
    let word = |i: usize| toks.get(i).filter(|t| t.kind == Kind::Word).map(|t| &text[t.range.clone()]);
    let punct = |i: usize| toks.get(i).filter(|t| t.kind == Kind::Punct).map(|t| &text[t.range.clone()]);
    let mut reads = Vec::new();
    // One entry per open parenthesis: whether its contents are in an unchecked context.
    let mut scopes: Vec<bool> = Vec::new();
    let mut pending_unchecked = false;
    let mut i = 0;
    while i < toks.len() {
        let unchecked = scopes.last().copied().unwrap_or(false);
        let piece = &text[toks[i].range.clone()];
        match toks[i].kind {
            Kind::Number => {}
            Kind::Word => {
                let next = punct(i + 1);
                if piece == "unchecked" && next == Some("(") {
                    pending_unchecked = true;
                } else if PURE_FUNCTIONS.contains(&piece) && next == Some("(") {
                } else if piece == "Hashes" && next == Some(".") && word(i + 2).is_some() {
                    if punct(i + 3).is_some_and(|p| matches!(p, "(" | "." | "[")) {
                        return None;
                    }
                    i += 2;
                } else if matches!(piece, "default" | "true" | "false") {
                    if next.is_some_and(|p| matches!(p, "(" | "." | "[")) {
                        return None;
                    }
                } else if CAST_TYPES.contains(&piece) && i > 0 && punct(i - 1) == Some("(") && next == Some(")") {
                    let lossless = word(i + 2).is_some_and(|f| lossless_cast(piece, f)) && punct(i + 3) == Some("(");
                    if !unchecked && !lossless {
                        return None;
                    }
                } else if let Some(&id) = model.ids.get(piece) {
                    if next.is_some_and(|p| matches!(p, "(" | "." | "[")) || (i > 0 && punct(i - 1) == Some(".")) {
                        return None;
                    }
                    reads.push(id);
                } else {
                    return None;
                }
            }
            Kind::Punct => match piece {
                "(" => {
                    scopes.push(unchecked || pending_unchecked);
                    pending_unchecked = false;
                }
                ")" => {
                    scopes.pop()?;
                }
                "," | "?" | ":" | "==" | "!=" | "<" | ">" | "<=" | ">=" | "&" | "|" | "^" | "~" | "!" | "&&" | "||"
                | "<<" | ">>" => {}
                "+" | "*" => {
                    if !unchecked {
                        return None;
                    }
                }
                "-" => {
                    // Outside unchecked only a negative literal is accepted.
                    let literal = toks.get(i + 1).is_some_and(|t| t.kind == Kind::Number)
                        && (i == 0 || toks[i - 1].kind == Kind::Punct && punct(i - 1) != Some(")"));
                    if !unchecked && !literal {
                        return None;
                    }
                }
                _ => return None,
            },
        }
        i += 1;
    }
    (scopes.is_empty() && !pending_unchecked).then_some(reads)
}

/// `Vm.Address(array, constant)` builds an address value; it neither reads nor writes memory.
fn address_form(text: &str) -> bool {
    text.strip_prefix("Vm.Address(").and_then(|rest| rest.strip_suffix(')')).is_some_and(|inner| {
        inner.split_once(", ").is_some_and(|(array, index)| {
            identifier(array)
                && !index.is_empty()
                && index.bytes().all(|b| b.is_ascii_digit() || matches!(b, b' ' | b'+' | b'-'))
        })
    })
}

fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.as_bytes()[0].is_ascii_alphabetic() || text.starts_with('_'))
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn atom(text: &str) -> bool {
    identifier(text)
        || text.strip_prefix("Hashes.").is_some_and(identifier)
        || (text.as_bytes().first().is_some_and(u8::is_ascii_digit) && text.bytes().all(|b| b.is_ascii_alphanumeric()))
}

enum Class {
    /// Cannot read or write memory, cannot fault: a pure assignment, a pure conditional jump,
    /// a label, a jump, a declaration of the backing arrays or of a `ref` alias.
    Neutral { def: Option<usize>, reads: Vec<usize>, removable: bool },
    /// Anything else may read and write every cell.
    Observer { def: Option<usize> },
}

fn classify(line: &str, model: &Model) -> Class {
    let text = line.trim();
    let nothing = Class::Neutral { def: None, reads: Vec::new(), removable: false };
    if text.is_empty()
        || text.starts_with("//")
        || text.starts_with('[')
        || text == "{"
        || text == "}"
        || text.starts_with("public ")
        || label(line).is_some()
    {
        return nothing;
    }
    if let Some(target) = text.strip_prefix("goto ").and_then(|rest| rest.strip_suffix(';')) {
        return if identifier(target) { nothing } else { Class::Observer { def: None } };
    }
    if let Some((condition, target)) = text.strip_prefix("if (").and_then(|rest| rest.rsplit_once(") goto ")) {
        if target.strip_suffix(';').is_some_and(identifier) {
            if let Some(reads) = pure(condition, model) {
                return Class::Neutral { def: None, reads, removable: false };
            }
        }
        return Class::Observer { def: None };
    }
    if text.starts_with("VmValue[] ") && text.contains(" = new VmValue[") && text.ends_with("];") {
        return nothing;
    }
    let Some(assign) = assignment(line) else { return Class::Observer { def: None } };
    if assign.reference {
        return if assign.rhs.starts_with("ref ") { nothing } else { Class::Observer { def: None } };
    }
    let def = model.ids.get(assign.lhs).copied();
    if def.is_none() {
        return Class::Observer { def: None };
    }
    if address_form(assign.rhs) {
        return Class::Neutral { def, reads: Vec::new(), removable: true };
    }
    match pure(assign.rhs, model) {
        Some(reads) => Class::Neutral { def, reads, removable: true },
        None => Class::Observer { def },
    }
}

fn bit(bits: &[u64], id: usize) -> bool {
    bits[id / 64] & (1 << (id % 64)) != 0
}
fn set(bits: &mut [u64], id: usize) {
    bits[id / 64] |= 1 << (id % 64);
}
fn unset(bits: &mut [u64], id: usize) {
    bits[id / 64] &= !(1 << (id % 64));
}

/// Memory identity of every variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Storage {
    /// An ordinary C# local or value parameter.
    Plain,
    /// The only alias of one array element.
    Cell,
    /// A reference whose referent is unknown or shared; it may be any cell.
    Unknown,
}

fn storage(model: &Model) -> Vec<Storage> {
    let mut count: HashMap<&str, usize> = HashMap::new();
    for variable in &model.variables {
        if let Some(cell) = variable.cell.as_deref().filter(|_| variable.reference) {
            *count.entry(cell).or_default() += 1;
        }
    }
    model
        .variables
        .iter()
        .map(|variable| match (&variable.cell, variable.reference) {
            (_, false) => Storage::Plain,
            (Some(cell), true) if count[cell.as_str()] == 1 && cell.ends_with(']') => Storage::Cell,
            _ => Storage::Unknown,
        })
        .collect()
}

/// Backward liveness of plain locals and array cells; returns whether each line's defined
/// variable (if any) is live immediately after that line.
fn def_live_after(model: &Model, lines: &[String], classes: &[Class], kinds: &[Storage]) -> Vec<bool> {
    let words = model.variables.len().div_ceil(64).max(1);
    let mut memory = vec![0u64; words];
    for (id, kind) in kinds.iter().enumerate() {
        if *kind != Storage::Plain {
            set(&mut memory, id);
        }
    }
    let transfer = |index: usize, live: &mut Vec<u64>| match &classes[index] {
        Class::Neutral { def, reads, removable } => {
            if let Some(id) = def.filter(|&id| kinds[id] != Storage::Unknown) {
                // A removable store whose target is dead is deleted: it reads nothing.
                if *removable && !bit(live, id) {
                    return;
                }
                unset(live, id);
            }
            for &id in reads {
                if kinds[id] == Storage::Unknown {
                    live.iter_mut().zip(&memory).for_each(|(l, m)| *l |= m);
                }
                set(live, id);
            }
        }
        Class::Observer { def } => {
            if let Some(id) = def.filter(|&id| kinds[id] == Storage::Plain) {
                unset(live, id);
            }
            for &id in &model.statements[index].uses {
                set(live, id);
            }
            live.iter_mut().zip(&memory).for_each(|(l, m)| *l |= m);
        }
    };
    let mut live_in = vec![vec![0u64; words]; model.blocks.len()];
    let mut queue: VecDeque<usize> = (0..model.blocks.len()).rev().collect();
    let mut queued = vec![true; model.blocks.len()];
    let mut live = vec![0u64; words];
    while let Some(b) = queue.pop_front() {
        queued[b] = false;
        let block = &model.blocks[b];
        if block.successors.is_empty() {
            live.copy_from_slice(&memory);
        } else {
            live.fill(0);
            for &next in &block.successors {
                for w in 0..words {
                    live[w] |= live_in[next][w];
                }
            }
        }
        for index in block.lines.clone().rev() {
            transfer(index, &mut live);
        }
        if live != live_in[b] {
            live_in[b].copy_from_slice(&live);
            for &pred in &model.predecessors[b] {
                if !queued[pred] {
                    queued[pred] = true;
                    queue.push_back(pred);
                }
            }
        }
    }
    let mut def_live = vec![true; lines.len()];
    for block in &model.blocks {
        if block.successors.is_empty() {
            live.copy_from_slice(&memory);
        } else {
            live.fill(0);
            for &next in &block.successors {
                for w in 0..words {
                    live[w] |= live_in[next][w];
                }
            }
        }
        for index in block.lines.clone().rev() {
            match &classes[index] {
                Class::Neutral { def: Some(id), removable: true, .. } | Class::Observer { def: Some(id) } => {
                    def_live[index] = bit(&live, *id);
                }
                _ => {}
            }
            transfer(index, &mut live);
        }
    }
    def_live
}

/// Remove stores nothing can read. A pure store disappears; a dead store into an array cell
/// whose right-hand side has effects keeps that evaluation as a discard.
fn remove_dead_stores(lines: Vec<String>, model: &Model, summary: &mut Summary) -> (Vec<String>, bool) {
    let kinds = storage(model);
    let classes: Vec<Class> = lines.iter().map(|line| classify(line, model)).collect();
    let def_live = def_live_after(model, &lines, &classes, &kinds);
    let mut output = Vec::with_capacity(lines.len());
    let mut changed = false;
    for (index, line) in lines.iter().enumerate() {
        let (def, removable) = match &classes[index] {
            Class::Neutral { def: Some(id), removable: true, .. } => (*id, true),
            Class::Observer { def: Some(id) } if kinds[*id] == Storage::Cell => (*id, false),
            _ => {
                output.push(line.clone());
                continue;
            }
        };
        if kinds[def] == Storage::Unknown || def_live[index] {
            output.push(line.clone());
            continue;
        }
        let assign = assignment(line).expect("classified as an assignment");
        let indent = &line[..line.len() - line.trim_start().len()];
        match (assign.declaration, removable) {
            (Some(_), true) if assign.rhs == "default" => output.push(line.clone()),
            (Some(kind), true) => {
                output.push(format!("{indent}{kind} {} = default;", assign.lhs));
                summary.dead_local_stores += 1;
                changed = true;
            }
            (None, true) => {
                if kinds[def] == Storage::Plain {
                    summary.dead_local_stores += 1;
                } else {
                    summary.dead_cell_stores += 1;
                }
                changed = true;
            }
            (None, false) => {
                output.push(format!("{indent}_ = {};", assign.rhs));
                summary.discarded_cell_results += 1;
                changed = true;
            }
            (Some(_), false) => output.push(line.clone()),
        }
    }
    (output, changed)
}

fn reachable_lines(model: &Model, count: usize) -> Vec<bool> {
    let mut seen = vec![false; model.blocks.len()];
    let mut work = vec![0usize];
    while let Some(b) = work.pop() {
        if b >= seen.len() || std::mem::replace(&mut seen[b], true) {
            continue;
        }
        work.extend(model.blocks[b].successors.iter().copied());
    }
    let mut lines = vec![false; count];
    for (b, block) in model.blocks.iter().enumerate() {
        if seen[b] {
            block.lines.clone().for_each(|i| lines[i] = true);
        }
    }
    lines
}

/// Reaching definitions of plain variables. Definition `v` (for `v < variables`) is the value
/// a variable has on entry; later indexes are assignment statements.
struct Reaching {
    statement: Vec<usize>,
    by_variable: Vec<Vec<usize>>,
    at_line: Vec<usize>,
    block_in: Vec<Vec<u64>>,
}

impl Reaching {
    fn new(model: &Model, kinds: &[Storage]) -> Self {
        let variables = model.variables.len();
        let mut statement = vec![usize::MAX; variables];
        let mut by_variable: Vec<Vec<usize>> = (0..variables).map(|v| vec![v]).collect();
        let mut at_line = vec![usize::MAX; model.statements.len()];
        for (index, s) in model.statements.iter().enumerate() {
            if let Some(id) = s.definition.filter(|&id| s.assignment && kinds[id] == Storage::Plain) {
                at_line[index] = statement.len();
                by_variable[id].push(statement.len());
                statement.push(index);
            }
        }
        let words = statement.len().div_ceil(64).max(1);
        let nblocks = model.blocks.len();
        // Precompute per-block (gen, keep = !kill) bitsets once.
        let mut gen = vec![vec![0u64; words]; nblocks];
        let mut keep = vec![vec![!0u64; words]; nblocks];
        for (b, block) in model.blocks.iter().enumerate() {
            for index in block.lines.clone() {
                let def = at_line[index];
                if def != usize::MAX {
                    let id = model.statements[index].definition.expect("definition statement");
                    for &other in &by_variable[id] {
                        unset(&mut keep[b], other);
                        unset(&mut gen[b], other);
                    }
                    set(&mut gen[b], def);
                }
            }
        }
        let mut block_in = vec![vec![0u64; words]; nblocks];
        let mut block_out = vec![vec![0u64; words]; nblocks];
        let mut queue: VecDeque<usize> = (0..nblocks).collect();
        let mut queued = vec![true; nblocks];
        let mut computed = vec![false; nblocks];
        let mut in_buf = vec![0u64; words];
        let mut out_buf = vec![0u64; words];
        while let Some(b) = queue.pop_front() {
            queued[b] = false;
            in_buf.fill(0);
            if b == 0 {
                (0..variables).for_each(|v| set(&mut in_buf, v));
            }
            for &pred in &model.predecessors[b] {
                for w in 0..words {
                    in_buf[w] |= block_out[pred][w];
                }
            }
            block_in[b].copy_from_slice(&in_buf);
            for w in 0..words {
                out_buf[w] = (in_buf[w] & keep[b][w]) | gen[b][w];
            }
            let first = !std::mem::replace(&mut computed[b], true);
            if first || out_buf != block_out[b] {
                block_out[b].copy_from_slice(&out_buf);
                for &next in &model.blocks[b].successors {
                    if !queued[next] {
                        queued[next] = true;
                        queue.push_back(next);
                    }
                }
            }
        }
        Self { statement, by_variable, at_line, block_in }
    }

    fn apply(&self, model: &Model, index: usize, current: &mut [u64]) {
        let definition = self.at_line[index];
        if definition != usize::MAX {
            let id = model.statements[index].definition.expect("definition statement");
            for &other in &self.by_variable[id] {
                unset(current, other);
            }
            set(current, definition);
        }
    }

    /// Calls `visit(line, definitions reaching the start of that line)` for every line.
    fn walk(&self, model: &Model, mut visit: impl FnMut(usize, &[u64])) {
        let words = self.statement.len().div_ceil(64).max(1);
        let mut current = vec![0u64; words];
        for (b, block) in model.blocks.iter().enumerate() {
            current.copy_from_slice(&self.block_in[b]);
            for index in block.lines.clone() {
                visit(index, &current);
                self.apply(model, index, &mut current);
            }
        }
    }

    fn of(&self, variable: usize, current: &[u64]) -> Vec<usize> {
        self.by_variable[variable].iter().copied().filter(|&d| bit(current, d)).collect()
    }
}

/// Variable tokens a line reads: not the assigned name, not member names, not `ref`/`out`.
fn read_tokens(line: &str, model: &Model) -> Vec<(Range<usize>, usize)> {
    let assign = assignment(line);
    let parts = tokens(line);
    let mut out = Vec::new();
    for (position, range) in parts.iter().enumerate() {
        if member(line, range) || assign.as_ref().is_some_and(|a| a.lhs_range == *range) {
            continue;
        }
        if position > 0 && matches!(&line[parts[position - 1].clone()], "ref" | "out" | "in") {
            continue;
        }
        if let Some(&id) = model.ids.get(&line[range.clone()]) {
            out.push((range.clone(), id));
        }
    }
    out
}

/// Names declared `VmValue` (locals and value parameters).
fn vm_values(lines: &[String]) -> HashSet<String> {
    let mut names = HashSet::new();
    for line in lines {
        let text = line.trim();
        if text.starts_with("public ") {
            if let Some(parameters) = text.split_once('(').and_then(|(_, rest)| rest.rsplit_once(')')) {
                for parameter in parameters.0.split(',') {
                    if let Some(name) = parameter.trim().strip_prefix("VmValue ") {
                        names.insert(name.to_owned());
                    }
                }
            }
        } else if let Some(rest) = text.strip_prefix("VmValue ").or_else(|| text.strip_prefix("ref VmValue ")) {
            if let Some((name, _)) = rest.split_once(" = ") {
                names.insert(name.to_owned());
            }
        }
    }
    names
}

/// Whether the token at `range` is a complete argument or right-hand side whose destination
/// is statically `VmValue`, so replacing it by an expression of another numeric type applies
/// the same implicit conversion the original assignment applied.
fn vm_value_destination(line: &str, range: &Range<usize>, typed: &HashSet<String>) -> bool {
    let before = line[..range.start].trim_end();
    let after = line[range.end..].trim_start();
    if before.ends_with(" =") && after == ";" {
        // The whole right-hand side of an assignment to a VmValue variable.
        return assignment(line).is_some_and(|a| !a.reference && typed.contains(a.lhs));
    }
    if !(before.ends_with('(') || before.ends_with(',')) || !(after.starts_with(',') || after.starts_with(')')) {
        return false;
    }
    // Find the call this argument belongs to and its position.
    let bytes = line.as_bytes();
    let mut depth = 0usize;
    let mut index = 0usize;
    let mut at = range.start;
    let open = loop {
        if at == 0 {
            return false;
        }
        at -= 1;
        match bytes[at] {
            b')' | b']' => depth += 1,
            b'(' | b'[' if depth > 0 => depth -= 1,
            b'(' => break at,
            b',' if depth == 0 => index += 1,
            b'"' => {
                // Skip a plain string literal (type and intrinsic names); escapes refuse.
                let Some(start) = line[..at].rfind('"') else { return false };
                if line[start..at].contains('\\') {
                    return false;
                }
                at = start;
            }
            b'\'' | b'[' | b'{' | b'}' | b';' => return false,
            _ => {}
        }
    };
    let head = line[..open].trim_end();
    let start =
        head.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')).map_or(0, |position| position + 1);
    let callee = &head[start..];
    let constructor = callee == "VmValues" && head[..start].trim_end().ends_with("new");
    if constructor || PURE_FUNCTIONS.contains(&callee) {
        return true;
    }
    if head[..start].trim_end().ends_with("new") || callee.is_empty() {
        return false;
    }
    match callee {
        "Vm.Script" | "Vm.Native" | "Vm.Virtual" | "Vm.Builtin" => index >= 3,
        "Vm.Intrinsic" => index >= 2,
        "load_i8" | "load_u8" | "load_i16" | "load_u16" | "load_i32" | "load_u32" | "load_u64" | "load_f32" => {
            index == 0
        }
        "store_i8" | "store_i16" | "store_i32" | "store_u64" | "store_ref" | "store_f32" => index == 0 || index == 2,
        _ => {
            // Generated native wrappers and functions of this listing take VmValue parameters
            // at this stage; typed parameters are introduced by a later whole-script pass.
            callee.strip_prefix("Natives.").is_some_and(identifier)
                || (identifier(callee)
                    && callee.rsplit_once('_').is_some_and(|(_, pc)| {
                        pc.len() == 6 && pc.bytes().all(|b| b.is_ascii_digit() || (b'A'..=b'F').contains(&b))
                    }))
        }
    }
}

/// For `(ulong)as_u32(X)`, `(uint)as_u32(X)` or `(long)as_i32(X)` returns `X`: converted to
/// `VmValue`, both have the same low 32 bits.
fn low_bits_operand(expression: &str) -> Option<&str> {
    let inner = ["(ulong)as_u32(", "(uint)as_u32(", "(long)as_i32("]
        .iter()
        .find_map(|prefix| expression.strip_prefix(prefix))?
        .strip_suffix(')')?;
    // The stripped parenthesis must be the one that closes the call.
    let mut depth = 0usize;
    for byte in inner.bytes() {
        match byte {
            b'(' => depth += 1,
            b')' => depth = depth.checked_sub(1)?,
            b'"' | b'\'' => return None,
            _ => {}
        }
    }
    (depth == 0).then_some(inner)
}

/// Forward pure expressions from their only reaching definition to their uses.
fn forward_expressions(lines: Vec<String>, model: &Model, summary: &mut Summary) -> (Vec<String>, bool) {
    let kinds = storage(model);
    let typed = vm_values(&lines);
    // Candidate definitions: `x = E;` with x a plain VmValue local and E pure over plain locals.
    let mut candidates: HashMap<usize, (String, Vec<usize>)> = HashMap::new();
    for (index, line) in lines.iter().enumerate() {
        let s = &model.statements[index];
        let Some(id) = s.definition.filter(|&id| s.assignment && kinds[id] == Storage::Plain) else { continue };
        let Some(assign) = assignment(line) else { continue };
        // Temporaries are left to `expr_prop`, which knows their static types.
        if !typed.contains(assign.lhs) || temporary_name(assign.lhs) || atom(assign.rhs) || assign.rhs == "default" {
            continue;
        }
        let Some(reads) = pure(assign.rhs, model) else { continue };
        if reads.iter().any(|&r| r == id || kinds[r] != Storage::Plain) {
            continue;
        }
        candidates.insert(index, (assign.rhs.to_owned(), reads));
    }
    if candidates.is_empty() {
        return (lines, false);
    }
    // Uses reached by each definition, counted over the whole function.
    let reaching = Reaching::new(model, &kinds);
    let mut reached = vec![0usize; reaching.statement.len()];
    reaching.walk(model, |index, current| {
        if lines[index].contains("in ") {
            for (_, id) in read_tokens(&lines[index], model) {
                if kinds[id] == Storage::Plain {
                    reaching.of(id, current).into_iter().for_each(|d| reached[d] += 1);
                }
            }
        } else {
            for &id in &model.statements[index].uses {
                if kinds[id] == Storage::Plain {
                    reaching.of(id, current).into_iter().for_each(|d| reached[d] += 1);
                }
            }
        }
    });
    // Available expressions: variable -> defining line, valid while no operand was reassigned.
    let nvars = model.variables.len();
    #[derive(Clone, PartialEq, Eq)]
    struct ExprFacts {
        values: Vec<usize>,
        len: usize,
    }
    impl ExprFacts {
        fn new(nvars: usize) -> Self {
            Self { values: vec![usize::MAX; nvars], len: 0 }
        }
        #[inline]
        fn is_empty(&self) -> bool {
            self.len == 0
        }
        #[inline]
        fn set(&mut self, id: usize, line: usize) {
            if self.values[id] == usize::MAX {
                self.len += 1;
            }
            self.values[id] = line;
        }
        #[inline]
        fn remove(&mut self, id: usize) {
            if self.values[id] != usize::MAX {
                self.values[id] = usize::MAX;
                self.len -= 1;
            }
        }
        fn intersect(&mut self, other: &Self) {
            if self.len == 0 {
                return;
            }
            if other.len == 0 {
                self.values.fill(usize::MAX);
                self.len = 0;
                return;
            }
            for i in 0..self.values.len() {
                if self.values[i] != usize::MAX && self.values[i] != other.values[i] {
                    self.values[i] = usize::MAX;
                    self.len -= 1;
                }
            }
        }
    }
    let transfer = |facts: &mut ExprFacts, index: usize| {
        let s = &model.statements[index];
        if let Some(id) = s.definition {
            facts.remove(id);
            if facts.len != 0 {
                for v in 0..nvars {
                    let src = facts.values[v];
                    if src != usize::MAX && candidates[&src].1.contains(&id) {
                        facts.values[v] = usize::MAX;
                        facts.len -= 1;
                    }
                }
            }
            if s.assignment && candidates.contains_key(&index) {
                facts.set(id, index);
            }
        }
    };
    let mut inputs: Vec<Option<ExprFacts>> = vec![None; model.blocks.len()];
    let mut outputs: Vec<Option<ExprFacts>> = vec![None; model.blocks.len()];
    if !inputs.is_empty() {
        inputs[0] = Some(ExprFacts::new(nvars));
        let mut queue = VecDeque::from([0usize]);
        let mut queued = vec![false; model.blocks.len()];
        queued[0] = true;
        while let Some(b) = queue.pop_front() {
            queued[b] = false;
            let Some(mut facts) = inputs[b].clone() else { continue };
            for index in model.blocks[b].lines.clone() {
                transfer(&mut facts, index);
            }
            if outputs[b].as_ref() == Some(&facts) {
                continue;
            }
            outputs[b] = Some(facts);
            for &next in &model.blocks[b].successors {
                let mut merged: Option<ExprFacts> = if next == 0 { Some(ExprFacts::new(nvars)) } else { None };
                for &pred in &model.predecessors[next] {
                    if let Some(incoming) = &outputs[pred] {
                        match &mut merged {
                            None => merged = Some(incoming.clone()),
                            Some(current) => current.intersect(incoming),
                        }
                    }
                }
                if inputs[next] != merged {
                    inputs[next] = merged;
                    if !queued[next] {
                        queued[next] = true;
                        queue.push_back(next);
                    }
                }
            }
        }
    }
    let mut output = lines.clone();
    let mut changed = false;
    for (b, block) in model.blocks.iter().enumerate() {
        let Some(mut facts) = inputs[b].clone() else { continue };
        for index in block.lines.clone() {
            let line = &lines[index];
            if !facts.is_empty() && model.statements[index].uses.iter().any(|&id| facts.values[id] != usize::MAX) {
                for (range, id) in read_tokens(line, model).into_iter().rev() {
                    let source = facts.values[id];
                    if source == usize::MAX {
                        continue;
                    }
                    let (expression, reads) = &candidates[&source];
                    let definition = reaching.at_line[source];
                    let constant = reads.is_empty() && expression.len() <= CONSTANT_LIMIT;
                    if !(constant || reached[definition] == 1) || !vm_value_destination(line, &range, &typed) {
                        continue;
                    }
                    // `as_u32`/`as_i32` read the low 32 bits, which a widening round trip keeps.
                    let low_reader = ["as_u32(", "as_i32("].iter().any(|f| line[..range.start].ends_with(f))
                        && line[range.end..].starts_with(')');
                    let inner = low_reader.then(|| low_bits_operand(expression)).flatten();
                    output[index].replace_range(range, inner.unwrap_or(expression));
                    summary.forwarded += 1;
                    changed = true;
                }
            }
            transfer(&mut facts, index);
        }
    }
    (output, changed)
}

/// Give every independent value of a reused plain local its own variable.
fn split_values(lines: Vec<String>, model: &Model, summary: &mut Summary) -> (Vec<String>, bool) {
    let kinds = storage(model);
    // Only locals declared once as `VmValue name = default;` are split.
    let mut declarations: HashMap<usize, usize> = HashMap::new();
    let mut declared_twice = HashSet::new();
    for (index, line) in lines.iter().enumerate() {
        if let Some(assign) = assignment(line).filter(|a| a.declaration.is_some() && !a.reference) {
            if let Some(&id) = model.ids.get(assign.lhs) {
                let plain = assign.declaration == Some("VmValue") && assign.rhs == "default";
                if !plain || declarations.insert(id, index).is_some() {
                    declared_twice.insert(id);
                }
            }
        }
    }
    declarations.retain(|id, _| !declared_twice.contains(id) && kinds[*id] == Storage::Plain);
    if declarations.is_empty() {
        return (lines, false);
    }
    let reaching = Reaching::new(model, &kinds);
    let mut parent: Vec<usize> = (0..reaching.statement.len()).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    let mut used = vec![false; reaching.statement.len()];
    let mut uses_by_var: Vec<Vec<(usize, Range<usize>, usize)>> = vec![Vec::new(); model.variables.len()];
    let mut unreachable_use = HashSet::new();
    let reachable = reachable_lines(model, lines.len());
    reaching.walk(model, |index, current| {
        if !model.statements[index].uses.iter().any(|id| declarations.contains_key(id)) {
            return;
        }
        for (range, id) in read_tokens(&lines[index], model) {
            if !declarations.contains_key(&id) {
                continue;
            }
            let definitions = reaching.of(id, current);
            let Some(&first) = definitions.first() else {
                unreachable_use.insert(id);
                continue;
            };
            for &other in &definitions[1..] {
                let (a, b) = (find(&mut parent, first), find(&mut parent, other));
                parent[a] = b;
            }
            used[first] = true;
            uses_by_var[id].push((index, range, first));
        }
    });
    // Tokens the scan above does not classify (`in` arguments; `ref`/`out` are already non-Plain)
    // or unreachable code keep the variable whole.
    for (index, line) in lines.iter().enumerate() {
        if reachable[index] && !line.contains("in ") {
            continue;
        }
        let parts = tokens(line);
        for (position, range) in parts.iter().enumerate() {
            if let Some(&id) = model.ids.get(&line[range.clone()]) {
                let by_reference = position > 0 && matches!(&line[parts[position - 1].clone()], "ref" | "out" | "in");
                if declarations.contains_key(&id) && !member(line, range) && (by_reference || !reachable[index]) {
                    unreachable_use.insert(id);
                }
            }
        }
    }
    let mut taken: Option<HashSet<String>> = None;
    let mut edits: Vec<Vec<(Range<usize>, String)>> = vec![Vec::new(); lines.len()];
    let mut new_declarations: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut ids: Vec<_> = declarations.keys().copied().collect();
    ids.sort_unstable();
    let mut changed = false;
    for id in ids {
        if unreachable_use.contains(&id) {
            continue;
        }
        let name = &model.variables[id].name;
        // Group this variable's definitions that have uses; the entry value never reaches a use
        // because the declaration dominates the body.
        let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut used_roots = HashSet::new();
        for &definition in &reaching.by_variable[id] {
            let root = find(&mut parent, definition);
            groups.entry(root).or_default().push(definition);
            if used[definition] {
                used_roots.insert(root);
            }
        }
        // `used` is recorded on one member only; a group is live if any use maps to its root.
        for &(_, _, first) in &uses_by_var[id] {
            used_roots.insert(find(&mut parent, first));
        }
        let mut live: Vec<(usize, Vec<usize>)> = groups
            .into_iter()
            .filter(|(root, _)| used_roots.contains(root))
            .map(|(root, members)| {
                let first = members.iter().map(|&d| reaching.statement[d]).min().unwrap_or(usize::MAX);
                (first, vec![root])
            })
            .collect();
        if live.len() < 2 || live.iter().any(|(first, _)| *first == usize::MAX) {
            continue;
        }
        let taken = taken.get_or_insert_with(|| {
            lines.iter().flat_map(|line| tokens(line).into_iter().map(|r| line[r].to_owned())).collect()
        });
        live.sort();
        let declaration = declarations[&id];
        let mut renamed: HashMap<usize, String> = HashMap::new();
        for (serial, (_, roots)) in live.iter().enumerate().skip(1) {
            let mut suffix = serial + 1;
            let fresh = loop {
                let candidate = format!("{name}_v{suffix}");
                if taken.insert(candidate.clone()) {
                    break candidate;
                }
                suffix += 1;
            };
            let indent = &lines[declaration][..lines[declaration].len() - lines[declaration].trim_start().len()];
            new_declarations.entry(declaration).or_default().push(format!("{indent}VmValue {fresh} = default;"));
            renamed.insert(roots[0], fresh);
            summary.split_values += 1;
            changed = true;
        }
        for &definition in &reaching.by_variable[id] {
            let line = reaching.statement[definition];
            if line == usize::MAX || line == declaration {
                continue;
            }
            if let Some(fresh) = renamed.get(&find(&mut parent, definition)) {
                let assign = assignment(&lines[line]).expect("definition line");
                edits[line].push((assign.lhs_range, fresh.clone()));
            }
        }
        for (line, range, first) in &uses_by_var[id] {
            if let Some(fresh) = renamed.get(&find(&mut parent, *first)) {
                edits[*line].push((range.clone(), fresh.clone()));
            }
        }
    }
    if !changed {
        return (lines, false);
    }
    let mut output = Vec::with_capacity(lines.len());
    for (index, mut line) in lines.into_iter().enumerate() {
        let mut changes = std::mem::take(&mut edits[index]);
        changes.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
        for (range, text) in changes {
            line.replace_range(range, &text);
        }
        output.push(line);
        if let Some(added) = new_declarations.remove(&index) {
            output.extend(added);
        }
    }
    (output, true)
}

/// A value computed while evaluating a jump condition for known operands.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Known {
    Number(i128),
    Truth(bool),
}

/// The mathematical value of a C# integer literal (`12`, `0x1FU`, `0xFFFFFFFF00000000UL`).
fn literal_value(text: &str) -> Option<i128> {
    let digits = text.trim_end_matches(['U', 'L', 'u', 'l']);
    if digits.is_empty() || text.len() - digits.len() > 2 {
        return None;
    }
    let value = match digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(hex, 16).ok()? as i128,
        None => digits.parse::<u64>().ok()? as i128,
    };
    Some(value)
}

/// Generated value temporaries (`v_00203A_1`), as in `expr_prop`.
fn temporary_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("v_") else { return false };
    let Some((pc, serial)) = rest.split_once('_') else { return false };
    pc.len() == 6
        && pc.bytes().all(|b| b.is_ascii_digit() || (b'A'..=b'F').contains(&b))
        && !serial.is_empty()
        && serial.bytes().all(|b| b.is_ascii_digit())
}

/// Evaluates the comparison subset of pure expressions with some variables bound to the bits
/// of known `VmValue`s. Anything outside the subset yields None and the jump is left alone.
struct Evaluator<'a> {
    text: &'a str,
    toks: Vec<Token>,
    at: usize,
    known: &'a HashMap<String, u64>,
}

impl Evaluator<'_> {
    fn piece(&self, index: usize) -> Option<&str> {
        self.toks.get(index).map(|t| &self.text[t.range.clone()])
    }
    fn peek(&self) -> Option<&str> {
        self.piece(self.at)
    }
    fn eat(&mut self, piece: &str) -> bool {
        let found = self.peek() == Some(piece);
        if found {
            self.at += 1;
        }
        found
    }
    /// Bits of a numeric value converted to `VmValue` (sign extension for negative values).
    fn bits_of(value: Known) -> Option<u64> {
        match value {
            Known::Number(n) => Some(n as u64),
            Known::Truth(_) => None,
        }
    }
    fn ternary(&mut self) -> Option<Known> {
        let condition = self.or()?;
        if !self.eat("?") {
            return Some(condition);
        }
        let Known::Truth(truth) = condition else { return None };
        let yes = self.ternary()?;
        if !self.eat(":") {
            return None;
        }
        let no = self.ternary()?;
        Some(if truth { yes } else { no })
    }
    fn or(&mut self) -> Option<Known> {
        let mut left = self.and()?;
        while self.eat("||") {
            let right = self.and()?;
            let (Known::Truth(a), Known::Truth(b)) = (left, right) else { return None };
            left = Known::Truth(a || b);
        }
        Some(left)
    }
    fn and(&mut self) -> Option<Known> {
        let mut left = self.comparison()?;
        while self.eat("&&") {
            let right = self.comparison()?;
            let (Known::Truth(a), Known::Truth(b)) = (left, right) else { return None };
            left = Known::Truth(a && b);
        }
        Some(left)
    }
    fn comparison(&mut self) -> Option<Known> {
        let left = self.unary()?;
        let Some(op) = self.peek().filter(|p| matches!(*p, "==" | "!=" | "<" | ">" | "<=" | ">=")).map(str::to_owned)
        else {
            return Some(left);
        };
        self.at += 1;
        let right = self.unary()?;
        let (Known::Number(a), Known::Number(b)) = (left, right) else { return None };
        Some(Known::Truth(match op.as_str() {
            "==" => a == b,
            "!=" => a != b,
            "<" => a < b,
            ">" => a > b,
            "<=" => a <= b,
            _ => a >= b,
        }))
    }
    fn unary(&mut self) -> Option<Known> {
        if self.eat("!") {
            let Known::Truth(value) = self.unary()? else { return None };
            return Some(Known::Truth(!value));
        }
        if self.eat("-") {
            let token = self.toks.get(self.at)?.clone();
            self.at += 1;
            return (token.kind == Kind::Number)
                .then(|| literal_value(&self.text[token.range]))
                .flatten()
                .map(|value| Known::Number(-value));
        }
        if self.eat("(") {
            // A lossless widening cast leaves the mathematical value unchanged.
            if let (Some(target), Some(")"), Some(source)) =
                (self.peek(), self.piece(self.at + 1), self.piece(self.at + 2))
            {
                if CAST_TYPES.contains(&target) {
                    if !lossless_cast(target, source) {
                        return None;
                    }
                    self.at += 2;
                    return self.unary();
                }
            }
            let value = self.ternary()?;
            return self.eat(")").then_some(value);
        }
        let token = self.toks.get(self.at)?.clone();
        let piece = &self.text[token.range.clone()];
        self.at += 1;
        match token.kind {
            Kind::Number => literal_value(piece).map(Known::Number),
            Kind::Word if piece == "unchecked" => {
                if !self.eat("(") {
                    return None;
                }
                let value = self.ternary()?;
                self.eat(")").then_some(value)
            }
            Kind::Word if matches!(piece, "as_u32" | "as_i32" | "as_u64" | "as_i64") => {
                if !self.eat("(") {
                    return None;
                }
                // The argument is a VmValue: a known variable or a numeric value converted.
                let variable = self.peek().and_then(|name| self.known.get(name)).copied();
                let bits = match variable {
                    Some(bits) if self.piece(self.at + 1) == Some(")") => {
                        self.at += 1;
                        bits
                    }
                    _ => Self::bits_of(self.ternary()?)?,
                };
                if !self.eat(")") {
                    return None;
                }
                Some(Known::Number(match piece {
                    "as_u32" => i128::from(bits as u32),
                    "as_i32" => i128::from(bits as u32 as i32),
                    "as_u64" => i128::from(bits),
                    _ => i128::from(bits as i64),
                }))
            }
            _ => None,
        }
    }
}

fn evaluate(expression: &str, known: &HashMap<String, u64>) -> Option<Known> {
    let toks = lex(expression)?;
    let mut evaluator = Evaluator { text: expression, toks, at: 0, known };
    let value = evaluator.ternary()?;
    (evaluator.at == evaluator.toks.len()).then_some(value)
}

/// The outcome of a test block (temporaries, then a condition) for one known variable.
fn evaluate_test(temporaries: &[(String, String)], condition: &str, variable: &str, bits: u64) -> Option<bool> {
    let mut known = HashMap::from([(variable.to_owned(), bits)]);
    for (name, expression) in temporaries {
        let bits = Evaluator::bits_of(evaluate(expression, &known)?)?;
        known.insert(name.clone(), bits);
    }
    match evaluate(condition, &known)? {
        Known::Truth(truth) => Some(truth),
        Known::Number(_) => None,
    }
}

fn unconditional_transfer(line: &str) -> bool {
    let text = line.trim();
    text.starts_with("goto ") || super::stack_lift::begins_with_keyword(text, "return") || text.starts_with("throw ")
}

/// The bits a variable is known to hold after `last`, scanning back to the nearest label.
fn known_bits(lines: &[String], last: usize, variable: usize, model: &Model, kinds: &[Storage]) -> Option<u64> {
    let name = &model.variables[variable].name;
    for index in (0..=last).rev() {
        let line = &lines[index];
        if label(line).is_some() || line.trim().starts_with("public ") {
            return None;
        }
        let class = classify(line, model);
        if let Class::Neutral { def: Some(id), .. } | Class::Observer { def: Some(id) } = &class {
            if *id == variable {
                let assign = assignment(line)?;
                return if assign.reference || assign.lhs != name {
                    None
                } else if let Some(negative) = assign.rhs.strip_prefix('-') {
                    literal_value(negative).map(|value| (-value) as u64)
                } else {
                    literal_value(assign.rhs).map(|value| value as u64)
                };
            }
            // A store through a reference of unknown referent may be a store to this very
            // variable (audit VF1); liveness treats such references the same way.
            if kinds[*id] == Storage::Unknown {
                return None;
            }
        }
        // A cell keeps its value only across statements that cannot write memory.
        if kinds[variable] == Storage::Cell && matches!(class, Class::Observer { .. }) {
            return None;
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Threading {
    /// No jump threading.
    None,
    /// Thread a test only when every way into it is decided, so the test disappears.
    Complete,
    /// Thread every predecessor whose outcome is known.
    All,
}

/// Jump threading. A test block is a label, optional pure temporaries used nowhere else, and
/// a conditional jump, all depending on one variable. A predecessor that has just stored a
/// literal into that variable jumps straight to the successor the test selects; everything
/// it skips is pure and dead outside the block.
fn thread_jumps(lines: Vec<String>, model: &Model, mode: Threading, summary: &mut Summary) -> (Vec<String>, bool) {
    if mode == Threading::None {
        return (lines, false);
    }
    if !lines.iter().any(|l| l.contains(") goto ")) {
        return (lines, false);
    }
    let labels: HashMap<&str, usize> =
        lines.iter().enumerate().filter_map(|(i, line)| label(line).map(|name| (name, i))).collect();
    if labels.is_empty() {
        return (lines, false);
    }
    let kinds = storage(model);
    fn jump_target(line: &str) -> Option<(bool, &str)> {
        let text = line.trim();
        if let Some(target) = text.strip_prefix("goto ").and_then(|rest| rest.strip_suffix(';')) {
            return Some((false, target));
        }
        let (_, target) = text.strip_prefix("if (")?.rsplit_once(") goto ")?;
        Some((true, target.strip_suffix(';')?))
    }
    // References by label name; any other mention of a label name keeps that label untouched.
    let mut references: HashMap<String, usize> = HashMap::new();
    let mut explicit_gotos: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut opaque: HashSet<String> = HashSet::new();
    let mut temporary_mentions: HashMap<&str, Vec<usize>> = HashMap::new();
    for (index, line) in lines.iter().enumerate() {
        let is_label = label(line).is_some();
        let jt = if is_label { None } else { jump_target(line) };
        if let Some((conditional, target)) = jt {
            *references.entry(target.to_owned()).or_default() += 1;
            if !conditional && index > 0 {
                explicit_gotos.entry(target).or_default().push(index);
            }
        }
        let need_temp = line.contains("v_");
        let need_opaque = !is_label && jt.is_none();
        if need_temp || need_opaque {
            for range in tokens(line) {
                let word = &line[range.clone()];
                if need_temp && temporary_name(word) && !member(line, &range) {
                    temporary_mentions.entry(word).or_default().push(index);
                }
                if need_opaque && labels.contains_key(word) {
                    opaque.insert(word.to_owned());
                }
            }
        }
    }
    let mut taken: HashSet<String> = labels.keys().map(|name| (*name).to_owned()).collect();
    let mut replace: HashMap<usize, String> = HashMap::new();
    let mut insert_before: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut tests: Vec<(usize, usize, String, bool)> = Vec::new();
    let mut ordered: Vec<(&str, usize)> = labels.iter().map(|(name, at)| (*name, *at)).collect();
    ordered.sort_by_key(|(_, at)| *at);
    for (name, at) in ordered {
        if opaque.contains(name) {
            continue;
        }
        // The block: temporaries, then the conditional jump.
        let mut temporaries: Vec<(String, String)> = Vec::new();
        let mut reads: Vec<usize> = Vec::new();
        let mut test = at + 1;
        let parsed = loop {
            let Some(line) = lines.get(test) else { break None };
            if let Some((condition, target)) =
                line.trim().strip_prefix("if (").and_then(|rest| rest.rsplit_once(") goto "))
            {
                break target.strip_suffix(';').map(|target| (condition, target));
            }
            let Some(assign) = assignment(line) else { break None };
            if assign.declaration != Some("VmValue") || assign.reference || !temporary_name(assign.lhs) {
                break None;
            }
            let Some(mut used) = pure(assign.rhs, model) else { break None };
            reads.append(&mut used);
            temporaries.push((assign.lhs.to_owned(), assign.rhs.to_owned()));
            test += 1;
        };
        let Some((condition, taken_target)) = parsed else { continue };
        if !labels.contains_key(taken_target) {
            continue;
        }
        let Some(mut used) = pure(condition, model) else { continue };
        reads.append(&mut used);
        let temporary_ids: Vec<usize> =
            temporaries.iter().filter_map(|(name, _)| model.ids.get(name).copied()).collect();
        reads.retain(|id| !temporary_ids.contains(id));
        let Some(&variable) = reads.first() else { continue };
        if reads.iter().any(|&r| r != variable) || kinds[variable] == Storage::Unknown {
            continue;
        }
        // The temporaries die with the block.
        if temporaries.iter().any(|(name, _)| {
            temporary_mentions.get(name.as_str()).is_none_or(|uses| uses.iter().any(|&i| i <= at || i > test))
        }) {
            continue;
        }
        let variable_name = model.variables[variable].name.clone();
        let outcome = |last: usize| -> Option<bool> {
            let bits = known_bits(&lines, last, variable, model, &kinds)?;
            evaluate_test(&temporaries, condition, &variable_name, bits)
        };
        let falls = at > 0 && !unconditional_transfer(&lines[at - 1]);
        let fall_outcome = if falls { outcome(at - 1) } else { None };
        let explicit: Vec<(usize, Option<bool>)> = explicit_gotos
            .get(name)
            .map(Vec::as_slice)
            .unwrap_or(&[])
            .iter()
            .map(|&index| (index, outcome(index - 1)))
            .collect();
        let complete = (!falls || fall_outcome.is_some())
            && explicit.iter().all(|(_, outcome)| outcome.is_some())
            && references.get(name).copied().unwrap_or(0) == explicit.len();
        if (mode == Threading::Complete && !complete)
            || (fall_outcome.is_none() && explicit.iter().all(|(_, outcome)| outcome.is_none()))
        {
            continue;
        }
        // Where control continues when the condition is false.
        let fall_target = match lines.get(test + 1).and_then(|next| label(next)) {
            Some(existing) => existing.to_owned(),
            None => {
                let mut serial = 0;
                let fresh = loop {
                    let candidate = if serial == 0 { format!("{name}_else") } else { format!("{name}_else{serial}") };
                    if taken.insert(candidate.clone()) {
                        break candidate;
                    }
                    serial += 1;
                };
                let needed = fall_outcome == Some(false) || explicit.iter().any(|(_, outcome)| *outcome == Some(false));
                if needed {
                    let indent = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
                    insert_before.entry(test + 1).or_default().push(format!("{indent}{fresh}:"));
                }
                fresh
            }
        };
        let target_of = |truth: bool| if truth { taken_target.to_owned() } else { fall_target.clone() };
        let indent = &lines[test][..lines[test].len() - lines[test].trim_start().len()];
        if let Some(truth) = fall_outcome {
            let target = target_of(truth);
            insert_before.entry(at).or_default().push(format!("{indent}goto {target};"));
            *references.entry(target).or_default() += 1;
            summary.threaded_jumps += 1;
        }
        for (index, outcome) in &explicit {
            let Some(truth) = outcome else { continue };
            let target = target_of(*truth);
            let source = &lines[*index];
            let source_indent = &source[..source.len() - source.trim_start().len()];
            replace.insert(*index, format!("{source_indent}goto {target};"));
            *references.entry(target).or_default() += 1;
            *references.entry(name.to_owned()).or_default() -= 1;
            summary.threaded_jumps += 1;
        }
        tests.push((at, test, name.to_owned(), !falls || fall_outcome.is_some()));
    }
    // A test nothing reaches any more disappears together with its label and temporaries.
    let mut remove: HashSet<usize> = HashSet::new();
    for (at, test, name, unreachable_by_fall) in tests {
        if unreachable_by_fall && references.get(&name).copied().unwrap_or(0) == 0 {
            remove.extend(at..=test);
        }
    }
    if replace.is_empty() && insert_before.is_empty() {
        return (lines, false);
    }
    let mut output = Vec::with_capacity(lines.len() + insert_before.len());
    for (index, line) in lines.into_iter().enumerate() {
        if let Some(added) = insert_before.remove(&index) {
            output.extend(added);
        }
        if remove.contains(&index) {
            continue;
        }
        output.push(replace.remove(&index).unwrap_or(line));
    }
    (output, true)
}

/// Jump bookkeeping after threading: a label whose block is only `goto M;` is bypassed, a
/// jump to the statement that follows it disappears, as do unreachable jumps and labels that
/// nothing references. No statement other than a jump is added, removed or reordered.
fn simplify_jumps(lines: Vec<String>) -> (Vec<String>, bool) {
    let labels: HashMap<String, usize> =
        lines.iter().enumerate().filter_map(|(i, line)| label(line).map(|name| (name.to_owned(), i))).collect();
    if labels.is_empty() {
        return (lines, false);
    }
    let jump = |line: &str| -> Option<(Option<String>, String)> {
        let text = line.trim();
        if let Some(target) = text.strip_prefix("goto ").and_then(|rest| rest.strip_suffix(';')) {
            return identifier(target).then(|| (None, target.to_owned()));
        }
        let (condition, target) = text.strip_prefix("if (")?.rsplit_once(") goto ")?;
        let target = target.strip_suffix(';')?;
        identifier(target).then(|| (Some(condition.to_owned()), target.to_owned()))
    };
    let mut opaque: HashSet<String> = HashSet::new();
    for line in &lines {
        if label(line).is_none() && jump(line).is_none() {
            for range in tokens(line) {
                if labels.contains_key(&line[range.clone()]) {
                    opaque.insert(line[range].to_owned());
                }
            }
        }
    }
    // Final destination of a label that only forwards.
    let forward = |name: &str| -> Option<String> {
        let mut current = name.to_owned();
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(current.clone()) {
                return None;
            }
            let &at = labels.get(&current)?;
            match lines.get(at + 1).and_then(|line| jump(line)) {
                Some((None, next)) if !opaque.contains(&current) && labels.contains_key(&next) => current = next,
                _ => break,
            }
        }
        (current != name).then_some(current)
    };
    let mut output: Vec<String> = Vec::with_capacity(lines.len());
    let mut any_change = false;
    for (index, line) in lines.iter().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        if let Some(name) = label(line) {
            // Control that falls into a forwarding label continues at its destination.
            if let Some(target) = forward(name) {
                if index > 0 && !unconditional_transfer(&lines[index - 1]) && label(&lines[index - 1]).is_none() {
                    let previous = &lines[index - 1];
                    let previous_indent = &previous[..previous.len() - previous.trim_start().len()];
                    output.push(format!("{previous_indent}goto {target};"));
                    any_change = true;
                }
            }
            output.push(line.clone());
            continue;
        }
        match jump(line) {
            Some((condition, target)) => {
                if let Some(forwarded) = forward(&target) {
                    any_change = true;
                    output.push(match condition {
                        Some(condition) => format!("{indent}if ({condition}) goto {forwarded};"),
                        None => format!("{indent}goto {forwarded};"),
                    });
                } else {
                    output.push(line.clone());
                }
            }
            None => output.push(line.clone()),
        }
    }
    // Remove jumps that cannot execute or that go to the next statement, then unused labels.
    loop {
        let mut referenced: HashSet<String> = opaque.clone();
        for line in &output {
            if let Some((_, target)) = jump(line) {
                referenced.insert(target);
            }
        }
        let mut next: Vec<String> = Vec::with_capacity(output.len());
        let mut changed = false;
        for (index, line) in output.iter().enumerate() {
            if let Some(name) = label(line) {
                if !referenced.contains(name) {
                    changed = true;
                    continue;
                }
            } else if let Some((None, target)) = jump(line) {
                let dead = next.last().is_some_and(|previous| unconditional_transfer(previous));
                let mut following = output[index + 1..].iter().map_while(|later| label(later));
                if dead || following.any(|name| name == target) {
                    changed = true;
                    continue;
                }
            }
            next.push(line.clone());
        }
        output = next;
        any_change |= changed;
        if !changed {
            break;
        }
    }
    (output, any_change)
}

/// `copy_prop` keeps a dead non-atom right-hand side as a discard; a pure one needs no trace.
fn drop_pure_discards(lines: Vec<String>, model: &Model) -> (Vec<String>, bool) {
    if !lines.iter().any(|line| line.trim_start().starts_with("_ = ")) {
        return (lines, false);
    }
    let before = lines.len();
    let out: Vec<String> = lines
        .into_iter()
        .filter(|line| {
            !line
                .trim()
                .strip_prefix("_ = ")
                .and_then(|rest| rest.strip_suffix(';'))
                .is_some_and(|expression| pure(expression, model).is_some())
        })
        .collect();
    let changed = out.len() != before;
    (out, changed)
}

fn run(mut lines: Vec<String>, mode: Threading, mut model: Option<Model>) -> (Vec<String>, Summary) {
    let mut summary = Summary::default();
    macro_rules! ensure_model {
        () => {{
            if model.is_none() {
                model = Model::new(&lines);
            }
            match model.as_ref() {
                Some(m) => m,
                None => return (lines, summary),
            }
        }};
    }
    for _ in 0..12 {
        let mut iter_changed = false;
        let (next, changed) = {
            let _p = crate::profile::span("jt.forward_expressions");
            let m = ensure_model!();
            forward_expressions(lines, m, &mut summary)
        };
        lines = next;
        if changed {
            model = None;
            iter_changed = true;
        }
        let (next, changed) = {
            let _p = crate::profile::span("jt.thread_jumps");
            let m = ensure_model!();
            thread_jumps(lines, m, mode, &mut summary)
        };
        lines = next;
        if changed {
            model = None;
            iter_changed = true;
        }
        if summary.threaded_jumps != 0 {
            let (next, changed) = {
                let _p = crate::profile::span("jt.simplify_jumps");
                let _ = ensure_model!();
                simplify_jumps(lines)
            };
            lines = next;
            if changed {
                model = None;
                iter_changed = true;
            }
        }
        let (next, changed) = {
            let _p = crate::profile::span("jt.remove_dead_stores");
            let m = ensure_model!();
            remove_dead_stores(lines, m, &mut summary)
        };
        lines = next;
        if changed {
            model = None;
            iter_changed = true;
        }
        let (next, next_model, cp_changed) = {
            let _p = crate::profile::span("jt.copy_prop");
            copy_prop::simplify_with_model(lines, model.take())
        };
        if cp_changed {
            iter_changed = true;
        }
        lines = next;
        model = next_model;
        let (next, changed) = {
            let _p = crate::profile::span("jt.drop_pure_discards");
            let m = ensure_model!();
            drop_pure_discards(lines, m)
        };
        lines = next;
        if changed {
            model = None;
            iter_changed = true;
        }
        let (next, changed) = {
            let _p = crate::profile::span("jt.split_values");
            let m = ensure_model!();
            split_values(lines, m, &mut summary)
        };
        lines = next;
        if changed {
            model = None;
            iter_changed = true;
        }
        if !iter_changed {
            break;
        }
    }
    (lines, summary)
}

#[cfg(test)]
pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    recover_with_summary(lines, &HashMap::new()).0
}

/// Jumps and switches left by the structuring passes that depend only on the statement text
/// (the early structurer, late inlining, late structure and late control); used only to
/// compare two candidates.
fn structure_score(lines: &[String], constants: &HashMap<String, u64>) -> (usize, usize) {
    let _p = crate::profile::span("jt.structure_score");
    let structured = super::expr_simplify::simplify_with_constants(super::const_fold::simplify(lines.to_vec()), constants);
    if !structured.iter().any(|line| line.contains("goto "))
        && !structured.iter().any(|line| line.trim_start().starts_with("switch ("))
    {
        return (0, 0);
    }
    let structured = super::late_structure::recover(super::expr_prop::recover(structured));
    let structured = super::late_control::recover_with_summary(structured).0;
    let gotos = structured.iter().map(|line| line.matches("goto ").count()).sum();
    let switches = structured.iter().filter(|line| line.trim_start().starts_with("switch (")).count();
    (gotos, switches)
}

pub(super) fn recover_with_summary(lines: Vec<String>, constants: &HashMap<String, u64>) -> (Vec<String>, Summary) {
    if lines.is_empty() {
        return (lines, Summary::default());
    }
    let Some(initial_model) = Model::new(&lines) else {
        return (lines, Summary::default());
    };
    // Validation aid: SC_VALUE_FLOW_THREADING=none|complete|all forces one candidate.
    match std::env::var("SC_VALUE_FLOW_THREADING").as_deref() {
        Ok("none") => return run(lines, Threading::None, Some(initial_model)),
        Ok("complete") => return run(lines, Threading::Complete, Some(initial_model)),
        Ok("all") => return run(lines, Threading::All, Some(initial_model)),
        _ => {}
    }
    // Run Threading::All first: when it threads zero jumps, Threading::None and
    // Threading::Complete are mathematically identical (Complete is a strict subset of All),
    // saving two full fixpoint runs on the vast majority of functions.
    let (all_lines, all_summary) = run(lines.clone(), Threading::All, Some(initial_model));
    if all_summary.threaded_jumps == 0 {
        return (all_lines, all_summary);
    }
    // Threading is kept only if the structurer then leaves no more jumps and no fewer switches
    // than without it; otherwise the flag-materializing form stays.
    let (plain, mut plain_summary) = run(lines.clone(), Threading::None, None);
    plain_summary.rejected_threading = all_summary.threaded_jumps;
    let (plain_gotos, plain_switches) = structure_score(&plain, constants);
    let (all_gotos, all_switches) = structure_score(&all_lines, constants);
    if all_gotos <= plain_gotos && all_switches >= plain_switches {
        return (all_lines, all_summary);
    }
    let (complete_lines, complete_summary) = run(lines, Threading::Complete, None);
    if complete_summary.threaded_jumps != 0 {
        plain_summary.rejected_threading = plain_summary.rejected_threading.max(complete_summary.threaded_jumps);
        let (gotos, switches) = structure_score(&complete_lines, constants);
        if gotos <= plain_gotos && switches >= plain_switches {
            return (complete_lines, complete_summary);
        }
    }
    (plain, plain_summary)
}

#[cfg(test)]
mod tests;
