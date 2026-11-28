//! Copy propagation and dead scalar stores over the flat statement CFG.
//!
//! Only atoms (variables and constants) are forwarded. Loads, allocation and calls stay at their
//! original evaluation sites. Ref locals are observable memory cells: their writes are retained,
//! and calls invalidate facts involving those cells. Branch joins intersect copy facts.
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::Range;

use super::stack_lift::{tokens, tokens_into};

#[derive(Default)]
pub(super) struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        let mut hash = self.0;
        while bytes.len() >= 8 {
            let word = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
            hash = (hash.rotate_left(5) ^ word).wrapping_mul(0x517cc1b727220a95);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let word = u32::from_ne_bytes(bytes[..4].try_into().unwrap()) as u64;
            hash = (hash.rotate_left(5) ^ word).wrapping_mul(0x517cc1b727220a95);
            bytes = &bytes[4..];
        }
        for &b in bytes {
            hash = (hash.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517cc1b727220a95);
        }
        self.0 = hash;
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
}

pub(super) type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

const FACT_NONE: u32 = u32::MAX;
const FACT_CONST_BIT: u32 = 0x8000_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Atom {
    Variable(usize),
    Constant(u32),
}

impl Atom {
    #[inline]
    fn encode(self) -> u32 {
        match self {
            Atom::Variable(id) => id as u32,
            Atom::Constant(cid) => FACT_CONST_BIT | cid,
        }
    }
    #[inline]
    fn decode(raw: u32) -> Atom {
        if raw & FACT_CONST_BIT != 0 {
            Atom::Constant(raw & !FACT_CONST_BIT)
        } else {
            Atom::Variable(raw as usize)
        }
    }
}

#[derive(Clone)]
struct Facts {
    values: Vec<u32>,
    len: usize,
    /// Number of entries involving at least one `reference` variable (as key or source).
    ref_count: usize,
    /// Number of entries whose value is `Atom::Variable(src)`, indexed by `src`.
    src_counts: Vec<u32>,
}

impl PartialEq for Facts {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.values == other.values
    }
}
impl Eq for Facts {}

impl Facts {
    fn new(nvars: usize) -> Self {
        Self { values: vec![FACT_NONE; nvars], len: 0, ref_count: 0, src_counts: vec![0; nvars] }
    }
    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }
    #[inline]
    fn contains_key(&self, id: &usize) -> bool {
        self.values[*id] != FACT_NONE
    }
    #[inline]
    fn get(&self, id: &usize) -> Option<Atom> {
        let raw = self.values[*id];
        (raw != FACT_NONE).then(|| Atom::decode(raw))
    }
    #[inline]
    fn involves_ref(variables: &[Variable], key: usize, value: Atom) -> bool {
        variables[key].reference || matches!(value, Atom::Variable(src) if variables[src].reference)
    }
    #[inline]
    fn clear(&mut self) {
        if self.len != 0 {
            self.values.fill(FACT_NONE);
            self.src_counts.fill(0);
            self.len = 0;
            self.ref_count = 0;
        }
    }
    #[inline]
    fn remove_key(&mut self, variables: &[Variable], key: usize) {
        let raw = self.values[key];
        if raw != FACT_NONE {
            self.values[key] = FACT_NONE;
            self.len -= 1;
            let old = Atom::decode(raw);
            if Self::involves_ref(variables, key, old) {
                self.ref_count -= 1;
            }
            if let Atom::Variable(src) = old {
                self.src_counts[src] -= 1;
            }
        }
    }
    #[inline]
    fn insert(&mut self, variables: &[Variable], key: usize, value: Atom) {
        self.remove_key(variables, key);
        self.values[key] = value.encode();
        self.len += 1;
        if Self::involves_ref(variables, key, value) {
            self.ref_count += 1;
        }
        if let Atom::Variable(src) = value {
            self.src_counts[src] += 1;
        }
    }
    fn retain(&mut self, variables: &[Variable], mut keep: impl FnMut(usize, Atom) -> bool) {
        if self.len == 0 {
            return;
        }
        for key in 0..self.values.len() {
            let raw = self.values[key];
            if raw == FACT_NONE {
                continue;
            }
            let val = Atom::decode(raw);
            if !keep(key, val) {
                self.values[key] = FACT_NONE;
                self.len -= 1;
                if Self::involves_ref(variables, key, val) {
                    self.ref_count -= 1;
                }
                if let Atom::Variable(src) = val {
                    self.src_counts[src] -= 1;
                }
            }
        }
    }
    fn intersect_with(&mut self, variables: &[Variable], other: &Facts) {
        if self.len == 0 {
            return;
        }
        if other.len == 0 {
            self.clear();
            return;
        }
        for key in 0..self.values.len() {
            let raw = self.values[key];
            if raw != FACT_NONE && raw != other.values[key] {
                self.values[key] = FACT_NONE;
                self.len -= 1;
                let old = Atom::decode(raw);
                if Self::involves_ref(variables, key, old) {
                    self.ref_count -= 1;
                }
                if let Atom::Variable(src) = old {
                    self.src_counts[src] -= 1;
                }
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct Variable {
    pub(super) name: String,
    pub(super) reference: bool,
    /// Known ref-cell identity. None means that its referent could alias any other ref local.
    pub(super) cell: Option<String>,
}

pub(super) struct Assignment<'a> {
    pub(super) lhs: &'a str,
    pub(super) rhs: &'a str,
    pub(super) lhs_range: Range<usize>,
    pub(super) declaration: Option<&'a str>,
    pub(super) reference: bool,
}

fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.as_bytes()[0].is_ascii_alphabetic() || text.starts_with('_'))
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn scalar_type(text: &str) -> bool {
    matches!(text, "VmValue" | "VmValues" | "int" | "uint" | "long" | "ulong" | "float" | "double" | "bool" | "var")
}

pub(super) fn assignment(line: &str) -> Option<Assignment<'_>> {
    let leading = line.len() - line.trim_start().len();
    let text = line.trim();
    let text = text.strip_suffix(';')?;
    let (left, rhs) = text.split_once(" = ")?;
    if rhs.starts_with('=') {
        return None;
    }
    let (left, reference) = left.strip_prefix("ref ").map_or((left, false), |left| (left, true));
    let (declaration, lhs) = match left.rsplit_once(' ') {
        Some((kind, name)) if scalar_type(kind) => (Some(kind), name),
        Some(_) => return None,
        None => (None, left),
    };
    if !identifier(lhs) {
        return None;
    }
    let offset = leading + if reference { 4 } else { 0 } + declaration.map_or(0, |kind| kind.len() + 1);
    Some(Assignment {
        lhs,
        rhs,
        lhs_range: offset..offset + lhs.len(),
        declaration,
        reference,
    })
}

fn number(text: &str) -> bool {
    let text = if let Some((value, comment)) = text.split_once(" /*") {
        if !comment.ends_with("*/") || comment[..comment.len() - 2].contains("*/") {
            return false;
        }
        value
    } else {
        text
    };
    let text = text.strip_prefix('-').unwrap_or(text);
    !text.is_empty()
        && text.as_bytes()[0].is_ascii_digit()
        && text.bytes().all(|b| b.is_ascii_hexdigit() || matches!(b, b'x' | b'X' | b'U' | b'L'))
}

fn named_constant(text: &str) -> bool {
    text.strip_prefix("Hashes.").is_some_and(|name| identifier(name.strip_prefix('@').unwrap_or(name)))
}

fn atom(
    text: &str,
    variables: &FastMap<String, usize>,
    constants: &mut Vec<String>,
    const_ids: &mut FastMap<String, u32>,
) -> Option<Atom> {
    if number(text) || named_constant(text) {
        if let Some(&id) = const_ids.get(text) {
            return Some(Atom::Constant(id));
        }
        let id = constants.len() as u32;
        constants.push(text.to_owned());
        const_ids.insert(text.to_owned(), id);
        return Some(Atom::Constant(id));
    }
    variables.get(text).copied().map(Atom::Variable)
}

fn pure_atom(text: &str, variables: &FastMap<String, usize>) -> bool {
    matches!(text, "default" | "true" | "false" | "null")
        || number(text)
        || named_constant(text)
        || variables.contains_key(text)
}

pub(super) fn label(line: &str) -> Option<&str> {
    let name = line.trim().strip_suffix(':')?;
    (name.starts_with("L_") && identifier(name)).then_some(name)
}

/// The first closing parenthesis may finish a call with memory effects. Invalidating ref facts
/// there is deliberately conservative; it also covers nested calls evaluated before later args.
fn first_call_end_with_tokens(line: &str, spans: &[Range<usize>]) -> Option<usize> {
    if !spans.iter().any(|r| line[r.end..].trim_start().starts_with('(')) {
        return None;
    }
    // Parentheses inside literals/comments must not count as completed calls.
    let mut i = 0;
    let bytes = line.as_bytes();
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
        } else if bytes[i] == b')' {
            return Some(i);
        } else {
            i += 1;
        }
    }
    None
}

pub(super) fn member(line: &str, range: &Range<usize>) -> bool {
    let prefix = line[..range.start].trim_end().trim_end_matches('@').trim_end();
    prefix.ends_with('.')
}

#[derive(Clone)]
pub(super) struct Statement {
    pub(super) definition: Option<usize>,
    pub(super) assignment: bool,
    atom: Option<Atom>,
    effects: bool,
    pub(super) uses: Vec<usize>,
}

pub(super) struct Block {
    pub(super) lines: Range<usize>,
    pub(super) successors: Vec<usize>,
}

pub(super) struct Model {
    pub(super) variables: Vec<Variable>,
    pub(super) ids: FastMap<String, usize>,
    constants: Vec<String>,
    const_ids: FastMap<String, u32>,
    /// First line index of an initializing declaration (`Type x = ...;`), or `0` if none.
    declared_at: Vec<usize>,
    labels_overlap_ids: bool,
    pub(super) statements: Vec<Statement>,
    pub(super) blocks: Vec<Block>,
    pub(super) predecessors: Vec<Vec<usize>>,
}

#[derive(Clone, Copy)]
enum DeadEdit {
    /// `VmValue x = default;` (declaration + pure rhs)
    DeclDefault(usize),
    /// `VmValue x = default;\n_ = rhs;` (declaration + impure rhs)
    DeclDiscard(usize),
    /// Removed completely (non-decl + pure rhs)
    Removed,
    /// `_ = rhs;` (non-decl + impure rhs)
    Discard,
}

impl Model {
    pub(super) fn new(lines: &[String]) -> Option<Self> {
        let mut token_buf: Vec<Range<usize>> = Vec::with_capacity(lines.len() * 4);
        let mut token_bounds: Vec<Range<usize>> = Vec::with_capacity(lines.len());
        for line in lines {
            let start = token_buf.len();
            tokens_into(line, &mut token_buf);
            token_bounds.push(start..token_buf.len());
        }
        let arrays: BTreeSet<&str> = lines
            .iter()
            .filter_map(|line| {
                let (lhs, rhs) = line.trim().split_once(" = ")?;
                let name = lhs.strip_prefix("VmValue[] ")?;
                rhs.starts_with("new VmValue[").then_some(name)
            })
            .collect();
        let mut variables: Vec<Variable> = Vec::new();
        let mut ids: FastMap<String, usize> = FastMap::default();
        let mut declared_at: Vec<usize> = Vec::new();
        let mut add = |name: &str, reference: bool, cell: Option<String>, decl_line: Option<usize>| {
            if let Some(&id) = ids.get(name) {
                if reference {
                    variables[id].reference = true;
                    variables[id].cell = cell;
                }
                if let Some(line_idx) = decl_line {
                    if declared_at[id] == 0 {
                        declared_at[id] = line_idx;
                    }
                }
            } else {
                let id = variables.len();
                ids.insert(name.to_owned(), id);
                variables.push(Variable { name: name.to_owned(), reference, cell });
                declared_at.push(decl_line.unwrap_or(0));
            }
        };
        for (line_idx, line) in lines.iter().enumerate() {
            let text = line.trim_start();
            let check_goto = text.starts_with("if (") || text.starts_with("case ") || text.starts_with("default:");
            let has_goto = check_goto
                && line.contains("goto")
                && token_buf[token_bounds[line_idx].clone()].iter().any(|r| &line[r.clone()] == "goto");
            if (text.starts_with("if (") && !has_goto)
                || ["while (", "for (", "foreach (", "else", "do"].iter().any(|prefix| {
                    text == *prefix
                        || (prefix.ends_with('(') && text.starts_with(prefix))
                        || text.strip_prefix(prefix).is_some_and(|rest| rest.starts_with(' '))
                })
                || ((text.starts_with("case ") || text.starts_with("default:")) && !has_goto)
                || (!arrays.is_empty() && text.split_once(" = ").is_some_and(|(lhs, _)| arrays.contains(lhs)))
            {
                return None;
            }
            if text.starts_with("Unresolved(") {
                return None;
            }
            if let Some(assign) = assignment(line).filter(|a| a.declaration.is_some()) {
                let cell = if assign.reference {
                    assign
                        .rhs
                        .strip_prefix("ref ")
                        .filter(|cell| {
                            identifier(cell)
                                || cell.strip_suffix(']').and_then(|s| s.split_once('[')).is_some_and(
                                    |(array, index)| {
                                        arrays.contains(array)
                                            && !index.is_empty()
                                            && index.bytes().all(|b| b.is_ascii_digit())
                                    },
                                )
                        })
                        .map(str::to_owned)
                } else {
                    None
                };
                add(assign.lhs, assign.reference, cell, Some(line_idx));
            } else if let Some((kind, name)) = text.strip_suffix(';').and_then(|s| s.rsplit_once(' ')) {
                if scalar_type(kind) && identifier(name) {
                    add(name, false, None, None);
                }
            }
            // Parameters are values too; writes to them must invalidate their dependent copies.
            if text.starts_with("public ") && line.contains('(') {
                let params = line.split_once('(')?.1.rsplit_once(')')?.0;
                for parameter in params.split(',') {
                    if let Some((kind, name)) = parameter.trim().rsplit_once(' ') {
                        let (kind, reference) = ["ref ", "out ", "in "]
                            .iter()
                            .find_map(|prefix| kind.strip_prefix(prefix))
                            .map_or((kind, false), |kind| (kind, true));
                        if scalar_type(kind) && identifier(name) {
                            add(name, reference, None, None);
                        }
                    }
                }
            }
        }
        // Binding a ref to another scalar exposes the original scalar's storage too.
        let referenced_scalars: Vec<_> = variables
            .iter()
            .enumerate()
            .filter(|(_, v)| v.reference)
            .filter_map(|(alias, v)| {
                v.cell.as_ref().and_then(|name| ids.get(name)).copied().map(|referent| (alias, referent))
            })
            .collect();
        for (alias, referent) in referenced_scalars {
            variables[alias].cell = None;
            variables[referent].reference = true;
            variables[referent].cell = None;
        }
        // Explicit ref/out arguments expose otherwise scalar storage to called code.
        for (line_idx, line) in lines.iter().enumerate() {
            if line.trim_start().starts_with("ref ") || (!line.contains("ref") && !line.contains("out")) {
                continue;
            }
            let parts = &token_buf[token_bounds[line_idx].clone()];
            for pair in parts.windows(2) {
                if matches!(&line[pair[0].clone()], "ref" | "out") {
                    if let Some(&id) = ids.get(&line[pair[1].clone()]) {
                        variables[id].reference = true;
                        variables[id].cell = None;
                    }
                }
            }
        }
        let mut constants: Vec<String> = Vec::new();
        let mut const_ids: FastMap<String, u32> = FastMap::default();
        let mut statements = Vec::with_capacity(lines.len());
        for (line_idx, line) in lines.iter().enumerate() {
            // A deconstructing assignment writes several variables at once (audit VF2).
            if super::stack_lift::tuple_assignment(line) {
                return None;
            }
            let assign = assignment(line);
            let parts = &token_buf[token_bounds[line_idx].clone()];
            // The emitter uses simple assignments. Refuse unfamiliar mutation syntax instead of
            // replacing a writable location in ++/compound/conditional assignments.
            let mut uses = Vec::new();
            for range in parts {
                if member(line, range) || assign.as_ref().is_some_and(|a| a.lhs_range == *range) {
                    continue;
                }
                if let Some(&id) = ids.get(&line[range.clone()]) {
                    let tail = line[range.end..].trim_start();
                    let prefix = line[..range.start].trim_end();
                    if super::stack_lift::begins_with_update(tail)
                        || prefix.ends_with("++")
                        || prefix.ends_with("--")
                        || (tail.starts_with('=') && !tail.starts_with("==") && !tail.starts_with("=>"))
                    {
                        return None;
                    }
                    uses.push(id);
                }
            }
            let definition = assign.as_ref().and_then(|a| ids.get(a.lhs).copied());
            let value = assign
                .as_ref()
                .filter(|a| !a.reference)
                .and_then(|a| atom(a.rhs, &ids, &mut constants, &mut const_ids));
            let has_call = line.contains('(') && first_call_end_with_tokens(line, parts).is_some();
            statements.push(Statement {
                definition,
                assignment: assign.as_ref().is_some_and(|a| !a.reference),
                atom: value,
                effects: has_call || (line.contains(" = ") && assign.is_none()),
                uses,
            });
        }
        let labels: FastMap<&str, usize> =
            lines.iter().enumerate().filter_map(|(i, s)| label(s).map(|l| (l, i))).collect();
        let labels_overlap_ids = labels.keys().any(|k| ids.contains_key(*k));
        let mut branches = vec![None; lines.len()];
        let mut leaders = BTreeSet::from([0]);
        leaders.extend(labels.values().copied());
        for (index, line) in lines.iter().enumerate() {
            if line.contains("goto") {
                let parts = &token_buf[token_bounds[index].clone()];
                for pair in parts.windows(2) {
                    if &line[pair[0].clone()] == "goto" {
                        branches[index] = Some(*labels.get(&line[pair[1].clone()])?);
                        break;
                    }
                }
            }
            let text = line.trim_start();
            if (branches[index].is_some()
                || super::stack_lift::begins_with_keyword(text, "return")
                || text.starts_with("throw "))
                && index + 1 < lines.len()
            {
                leaders.insert(index + 1);
            }
        }
        let starts: Vec<_> = leaders.into_iter().collect();
        let mut blocks = Vec::new();
        for (b, &start) in starts.iter().enumerate() {
            let end = starts.get(b + 1).copied().unwrap_or(lines.len());
            if start == end {
                continue;
            }
            let last = end - 1;
            let mut successors = Vec::new();
            if let Some(target) = branches[last] {
                successors.push(starts.binary_search(&target).ok()?);
            }
            let text = lines[last].trim_start();
            if b + 1 < starts.len()
                && !text.starts_with("goto ")
                && !super::stack_lift::begins_with_keyword(text, "return")
                && !text.starts_with("throw ")
            {
                successors.push(b + 1);
            }
            successors.sort_unstable();
            successors.dedup();
            blocks.push(Block { lines: start..end, successors });
        }
        let mut predecessors = vec![Vec::new(); blocks.len()];
        for (b, block) in blocks.iter().enumerate() {
            for &next in &block.successors {
                predecessors[next].push(b);
            }
        }
        Some(Self {
            variables,
            ids,
            constants,
            const_ids,
            declared_at,
            labels_overlap_ids,
            statements,
            blocks,
            predecessors,
        })
    }

    /// Update only the lines edited by `propagate`, avoiding a full `Model::new` rebuild.
    fn refresh_lines(&mut self, lines: &[String], modified: &[usize]) {
        let mut parts = Vec::new();
        for &idx in modified {
            let line = &lines[idx];
            let assign = assignment(line);
            parts.clear();
            tokens_into(line, &mut parts);
            let stmt = &mut self.statements[idx];
            stmt.uses.clear();
            for range in &parts {
                if member(line, range) || assign.as_ref().is_some_and(|a| a.lhs_range == *range) {
                    continue;
                }
                if let Some(&id) = self.ids.get(&line[range.clone()]) {
                    stmt.uses.push(id);
                }
            }
            stmt.atom = assign
                .as_ref()
                .filter(|a| !a.reference)
                .and_then(|a| atom(a.rhs, &self.ids, &mut self.constants, &mut self.const_ids));
        }
    }

    fn invalidate(&self, facts: &mut Facts, id: usize) {
        let written = &self.variables[id];
        if !written.reference {
            facts.remove_key(&self.variables, id);
            if facts.src_counts[id] != 0 {
                facts.retain(&self.variables, |_, value| value != Atom::Variable(id));
            }
            return;
        }
        if facts.ref_count == 0 {
            return;
        }
        let aliases = |other: usize| {
            if other == id {
                return true;
            }
            let other = &self.variables[other];
            other.reference && (written.cell.is_none() || other.cell.is_none() || written.cell == other.cell)
        };
        facts.retain(&self.variables, |key, value| {
            !aliases(key) && !matches!(value, Atom::Variable(source) if aliases(source))
        });
    }

    fn invalidate_memory(&self, facts: &mut Facts) {
        if facts.ref_count == 0 {
            return;
        }
        facts.retain(&self.variables, |key, value| {
            !self.variables[key].reference
                && !matches!(value, Atom::Variable(source) if self.variables[source].reference)
        });
    }

    fn transfer(&self, facts: &mut Facts, statement: &Statement) {
        if statement.effects {
            self.invalidate_memory(facts);
        }
        if let Some(id) = statement.definition {
            if statement.assignment {
                self.invalidate(facts, id);
                if let Some(value) = statement.atom {
                    if value != Atom::Variable(id) {
                        facts.insert(&self.variables, id, value);
                    }
                }
            }
        }
    }

    fn incoming_facts(&self) -> Vec<Option<Facts>> {
        let nvars = self.variables.len();
        if self.blocks.is_empty() {
            return Vec::new();
        }
        if self.blocks.len() == 1 && self.predecessors[0].is_empty() {
            return vec![Some(Facts::new(nvars))];
        }
        let mut inputs: Vec<Option<Facts>> = vec![None; self.blocks.len()];
        let mut outputs: Vec<Option<Facts>> = vec![None; self.blocks.len()];
        inputs[0] = Some(Facts::new(nvars));
        let mut queue = VecDeque::from([0]);
        let mut queued = vec![false; self.blocks.len()];
        queued[0] = true;
        while let Some(b) = queue.pop_front() {
            queued[b] = false;
            let Some(mut facts) = inputs[b].clone() else {
                continue;
            };
            for i in self.blocks[b].lines.clone() {
                self.transfer(&mut facts, &self.statements[i]);
            }
            if outputs[b].as_ref() == Some(&facts) {
                continue;
            }
            outputs[b] = Some(facts);
            for &next in &self.blocks[b].successors {
                let mut merged = if next == 0 { Some(Facts::new(nvars)) } else { None };
                for &pred in &self.predecessors[next] {
                    if let Some(incoming) = &outputs[pred] {
                        match &mut merged {
                            None => merged = Some(incoming.clone()),
                            Some(current) => current.intersect_with(&self.variables, incoming),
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
        inputs
    }

    fn resolve(&self, id: usize, facts: &Facts) -> Atom {
        let mut current = id;
        let mut seen: Vec<usize> = Vec::with_capacity(4);
        while !seen.contains(&current) {
            seen.push(current);
            match facts.get(&current) {
                Some(Atom::Constant(cid)) => return Atom::Constant(cid),
                Some(Atom::Variable(next)) => current = next,
                None => break,
            }
        }
        Atom::Variable(current)
    }

    fn propagate(&self, lines: &mut [String]) -> Vec<usize> {
        let incoming = self.incoming_facts();
        let mut modified = Vec::new();
        let mut parts: Vec<Range<usize>> = Vec::new();
        for (block, initial) in self.blocks.iter().zip(incoming) {
            let Some(mut facts) = initial else {
                continue;
            };
            for index in block.lines.clone() {
                let statement = &self.statements[index];
                if !facts.is_empty() && statement.uses.iter().any(|id| facts.contains_key(id)) {
                    let line = &lines[index];
                    let assign = assignment(line);
                    if !assign.as_ref().is_some_and(|a| a.reference) {
                        parts.clear();
                        tokens_into(line, &mut parts);
                        let call_end = first_call_end_with_tokens(line, &parts);
                        let mut after_call: Option<Facts> = None;
                        let mut edited: Option<String> = None;
                        for (position, range) in parts.iter().enumerate().rev() {
                            if member(line, range) || assign.as_ref().is_some_and(|a| a.lhs_range == *range) {
                                continue;
                            }
                            if position > 0 && matches!(&line[parts[position - 1].clone()], "ref" | "out") {
                                continue;
                            }
                            if let Some(&id) = self.ids.get(&line[range.clone()]) {
                                let state = if call_end.is_some_and(|end| range.start > end) {
                                    after_call.get_or_insert_with(|| {
                                        let mut invalidated = facts.clone();
                                        self.invalidate_memory(&mut invalidated);
                                        invalidated
                                    })
                                } else {
                                    &facts
                                };
                                if !state.contains_key(&id) {
                                    continue;
                                }
                                let resolved = match self.resolve(id, state) {
                                    Atom::Constant(cid) => self.constants[cid as usize].as_str(),
                                    Atom::Variable(var_id) => {
                                        // A name must be declared textually before it is used.
                                        if self.declared_at[var_id] > index {
                                            continue;
                                        }
                                        self.variables[var_id].name.as_str()
                                    }
                                };
                                let buf = edited.get_or_insert_with(|| line.clone());
                                buf.replace_range(range.clone(), resolved);
                            }
                        }
                        if let Some(new_line) = edited {
                            if new_line != *line {
                                lines[index] = new_line;
                                modified.push(index);
                            }
                        }
                    }
                }
                self.transfer(&mut facts, statement);
            }
        }
        modified
    }

    fn eliminate(&self, lines: &mut Vec<String>) -> bool {
        let words = self.variables.len().div_ceil(64);
        let nblocks = self.blocks.len();
        let single_block = nblocks == 1 && self.blocks[0].successors.is_empty();
        let live_out_flat = if single_block {
            vec![0u64; words]
        } else {
            let mut uses = vec![0u64; nblocks * words];
            let mut defs = vec![0u64; nblocks * words];
            for (b, block) in self.blocks.iter().enumerate() {
                let off = b * words;
                let u_slice = &mut uses[off..off + words];
                let d_slice = &mut defs[off..off + words];
                for i in block.lines.clone() {
                    let statement = &self.statements[i];
                    for &id in &statement.uses {
                        if !bit(d_slice, id) {
                            set(u_slice, id);
                        }
                    }
                    if let Some(id) = statement.definition.filter(|_| statement.assignment) {
                        set(d_slice, id);
                    }
                }
            }
            let mut live_in = vec![0u64; nblocks * words];
            let mut live_out = vec![0u64; nblocks * words];
            let mut queue: VecDeque<_> = (0..nblocks).rev().collect();
            let mut queued = vec![true; nblocks];
            let mut out_buf = vec![0u64; words];
            let mut in_buf = vec![0u64; words];
            while let Some(b) = queue.pop_front() {
                queued[b] = false;
                out_buf.fill(0);
                for &next in &self.blocks[b].successors {
                    let n_off = next * words;
                    for (word, &next_w) in out_buf.iter_mut().zip(&live_in[n_off..n_off + words]) {
                        *word |= next_w;
                    }
                }
                let off = b * words;
                for w in 0..words {
                    in_buf[w] = (out_buf[w] & !defs[off + w]) | uses[off + w];
                }
                live_out[off..off + words].copy_from_slice(&out_buf);
                if in_buf.as_slice() != &live_in[off..off + words] {
                    live_in[off..off + words].copy_from_slice(&in_buf);
                    for &pred in &self.predecessors[b] {
                        if !queued[pred] {
                            queued[pred] = true;
                            queue.push_back(pred);
                        }
                    }
                }
            }
            live_out
        };
        let mut live = vec![0u64; words];
        let mut edits: Option<Vec<Option<(DeadEdit, String)>>> = None;
        let mut any_decl_default = false;
        for (b, block) in self.blocks.iter().enumerate() {
            let off = b * words;
            live.copy_from_slice(&live_out_flat[off..off + words]);
            for index in block.lines.clone().rev() {
                let statement = &self.statements[index];
                let mut removed = false;
                if let Some(id) = statement.definition.filter(|_| statement.assignment) {
                    if !self.variables[id].reference && !bit(&live, id) {
                        if let Some(assign) = assignment(&lines[index]) {
                            let pure = pure_atom(assign.rhs, &self.ids);
                            let indent = &lines[index][..lines[index].len() - lines[index].trim_start().len()];
                            let declaration =
                                assign.declaration.map(|kind| format!("{indent}{kind} {} = default;", assign.lhs));
                            let (kind, text) = match (declaration, pure) {
                                (Some(declaration), true) => {
                                    any_decl_default = true;
                                    (DeadEdit::DeclDefault(id), declaration)
                                }
                                (Some(declaration), false) => {
                                    any_decl_default = true;
                                    (DeadEdit::DeclDiscard(id), format!("{declaration}\n{indent}_ = {};", assign.rhs))
                                }
                                (None, true) => (DeadEdit::Removed, String::new()),
                                (None, false) => (DeadEdit::Discard, format!("{indent}_ = {};", assign.rhs)),
                            };
                            if text != lines[index] {
                                let table = edits.get_or_insert_with(|| vec![None; lines.len()]);
                                table[index] = Some((kind, text));
                            }
                            removed = pure;
                        }
                    }
                    unset(&mut live, id);
                }
                if !removed {
                    for &id in &statement.uses {
                        set(&mut live, id);
                    }
                }
            }
        }
        let has_default = any_decl_default || lines.iter().any(|line| line.trim_end().ends_with("= default;"));
        if edits.is_none() && !has_default {
            return false;
        }
        let mut counts = if has_default { vec![0usize; self.variables.len()] } else { Vec::new() };
        let exact_counts = has_default && !self.ids.contains_key("default") && !self.ids.contains_key("_");
        if exact_counts {
            for (index, stmt) in self.statements.iter().enumerate() {
                match edits.as_ref().and_then(|t| t[index].as_ref().map(|(k, _)| *k)) {
                    None => {
                        if let Some(id) = stmt.definition {
                            counts[id] += 1;
                        }
                        for &u in &stmt.uses {
                            counts[u] += 1;
                        }
                    }
                    Some(DeadEdit::DeclDefault(id)) => {
                        counts[id] += 1;
                    }
                    Some(DeadEdit::DeclDiscard(id)) => {
                        counts[id] += 1;
                        for &u in &stmt.uses {
                            counts[u] += 1;
                        }
                    }
                    Some(DeadEdit::Removed) => {}
                    Some(DeadEdit::Discard) => {
                        for &u in &stmt.uses {
                            counts[u] += 1;
                        }
                    }
                }
            }
        }
        if edits.is_none() {
            if !exact_counts {
                for line in lines.iter() {
                    for range in tokens(line) {
                        if !member(line, &range) {
                            if let Some(&id) = self.ids.get(&line[range]) {
                                counts[id] += 1;
                            }
                        }
                    }
                }
            }
            let before = lines.len();
            lines.retain(|line| {
                !assignment(line).is_some_and(|a| {
                    a.declaration.is_some()
                        && !a.reference
                        && a.rhs == "default"
                        && self.ids.get(a.lhs).is_some_and(|&id| counts[id] == 1)
                })
            });
            return lines.len() != before;
        }
        let table = edits.unwrap();
        let mut expanded = Vec::with_capacity(lines.len());
        for (line, edit) in lines.drain(..).zip(table) {
            let line = match edit {
                Some((_, text)) => text,
                None => line,
            };
            if line.contains('\n') {
                expanded.extend(line.lines().map(str::to_owned));
            } else if !line.is_empty() {
                expanded.push(line);
            }
        }
        if has_default {
            if !exact_counts {
                for line in &expanded {
                    for range in tokens(line) {
                        if !member(line, &range) {
                            if let Some(&id) = self.ids.get(&line[range]) {
                                counts[id] += 1;
                            }
                        }
                    }
                }
            }
            expanded.retain(|line| {
                !assignment(line).is_some_and(|a| {
                    a.declaration.is_some()
                        && !a.reference
                        && a.rhs == "default"
                        && self.ids.get(a.lhs).is_some_and(|&id| counts[id] == 1)
                })
            });
        }
        *lines = expanded;
        true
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

pub(super) fn simplify(lines: Vec<String>) -> Vec<String> {
    simplify_with_model(lines, None).0
}

pub(super) fn simplify_with_model(
    mut lines: Vec<String>,
    mut cached: Option<Model>,
) -> (Vec<String>, Option<Model>, bool) {
    if lines.is_empty() {
        return (lines, None, false);
    }
    let mut any_changed = false;
    for _ in 0..8 {
        let Some(mut model) = cached.take().or_else(|| Model::new(&lines)) else {
            return (lines, None, any_changed);
        };
        if model.variables.is_empty() {
            return (lines, Some(model), any_changed);
        }
        let modified = model.propagate(&mut lines);
        let prop_changed = !modified.is_empty();
        if prop_changed {
            any_changed = true;
            if model.labels_overlap_ids {
                let Some(rebuilt) = Model::new(&lines) else {
                    return (lines, None, any_changed);
                };
                model = rebuilt;
            } else {
                model.refresh_lines(&lines, &modified);
            }
        }
        let elim_changed = model.eliminate(&mut lines);
        if elim_changed {
            any_changed = true;
        } else if !prop_changed {
            return (lines, Some(model), any_changed);
        } else {
            cached = Some(model);
        }
    }
    (lines, None, any_changed)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(text: &str) -> String {
        simplify(text.lines().map(str::to_owned).collect()).join("\n")
    }

    #[test]
    fn a_copy_is_not_forwarded_to_a_use_that_precedes_the_declaration_of_its_source() {
        // The only definition of `kept` that reaches the use at `L_1` copies a temporary that is
        // declared further down and reaches the use through a backward jump.
        let code = "VmValue kept = default;\ngoto L_2;\nL_1:\nUse(kept);\nreturn 0;\nL_2:\nVmValue made = Make();\nkept = made;\ngoto L_1;";
        let result = run(code);
        assert!(result.contains("Use(kept);") && result.contains("kept = made;"), "{result}");
        // In text order the same copy is forwarded.
        let forward = "VmValue kept = default;\nVmValue made = Make();\nkept = made;\nUse(kept);\nreturn 0;";
        assert!(run(forward).contains("Use(made);"), "{}", run(forward));
    }

    #[test]
    fn collapses_object_handle_copies_without_repeating_allocation() {
        let code = "VmValue local_0 = default;\nVmValue local_1 = default;\nVmValue slot_0 = default;\nslot_0 = NewObject();\nVmValue v_0 = slot_0;\nlocal_0 = v_0;\nStore(v_0, 2);\nStore(local_0, 3);\nlocal_1 = slot_0;\nreturn local_1;";
        let result = run(code);
        assert_eq!(result.matches("NewObject()").count(), 1);
        assert!(!result.contains("local_"), "{result}");
        assert!(!result.contains("v_0"), "{result}");
        assert!(result.contains("Store(slot_0, 2)"), "{result}");
        assert!(result.contains("return slot_0;"), "{result}");
    }

    #[test]
    fn snapshots_survive_source_reassignments() {
        let code = "VmValue local_0 = Source();\nVmValue v_0 = local_0;\nlocal_0 = 9;\nreturn v_0;";
        let result = run(code);
        assert!(result.contains("Source()"));
        assert!(!result.contains("return 9;"), "{result}");
        let code = "VmValue a = Source();\nVmValue b = a;\nVmValue c = b;\na = 9;\nb = 10;\nreturn c;";
        let result = run(code);
        assert!(!result.contains("return 9;") && !result.contains("return 10;"), "{result}");
    }

    #[test]
    fn branch_joins_intersect_facts_and_liveness_preserves_both_paths() {
        let code = "VmValue local_0 = 1;\nif (flag) goto L_1;\nlocal_0 = 2;\nL_1:\nreturn local_0;";
        let result = run(code);
        assert!(result.contains("local_0 = 1;"), "{result}");
        assert!(result.contains("local_0 = 2;"), "{result}");
        assert!(result.contains("return local_0;"), "{result}");
    }

    #[test]
    fn loop_copies_are_invalidated_on_backedges() {
        let code = "VmValue local_0 = 0;\nVmValue v_0 = local_0;\nL_1:\nv_0 = local_0;\nlocal_0 = Add(local_0, 1);\nif (Less(local_0, 3)) goto L_1;\nreturn v_0;";
        let result = run(code);
        assert!(result.contains("v_0 = local_0;"), "{result}");
        assert!(result.contains("return v_0;"), "{result}");
    }

    #[test]
    fn reference_writes_and_captured_values_survive_native_mutation() {
        let code = "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = 7;\nVmValue v_0 = slot_0;\nMutate(stack);\nreturn v_0;";
        let result = run(code);
        assert!(result.contains("slot_0 = 7;"), "{result}");
        assert!(result.contains("Mutate(stack);"));
        assert!(result.contains("return 7;"), "{result}");
        let code = "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = Source();\nVmValue v_0 = slot_0;\nMutate(stack);\nreturn v_0;";
        let result = run(code);
        assert!(result.contains("VmValue v_0 = slot_0;"), "{result}");
        assert!(result.contains("return v_0;"));
    }

    #[test]
    fn nested_effects_do_not_reorder_ref_reads() {
        let code = "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = 7;\nreturn Combine(Mutate(stack), slot_0);";
        let result = run(code);
        assert!(result.contains("Combine(Mutate(stack), slot_0)"), "{result}");
        let code = "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = 7;\nreturn Combine(slot_0, Mutate(stack));";
        assert!(run(code).contains("Combine(7, Mutate(stack))"));
    }

    #[test]
    fn aliases_of_scalar_refs_keep_original_storage() {
        let code = "VmValue local_0 = 7;\nref VmValue alias = ref local_0;\nMutate(ref alias);\nreturn local_0;";
        let result = run(code);
        assert!(result.contains("VmValue local_0 = 7;"), "{result}");
        assert!(result.contains("ref local_0;"));
        assert!(result.contains("return local_0;"), "{result}");
    }

    #[test]
    fn uninitialized_scalar_declarations_are_known_ref_referents() {
        let code =
            "VmValue local_0;\nlocal_0 = 0;\nref VmValue alias = ref local_0;\nalias = 7;\nlocal_0 = 9;\nreturn alias;";
        let result = run(code);
        assert!(!result.contains("return 7;"), "{result}");
        assert!(result.contains("local_0 = 9;"), "{result}");
    }

    #[test]
    fn dead_results_retain_calls_and_loads() {
        let result = run("VmValue local_0 = Call();\nlocal_0 = load_i32(pointer, 0);\nreturn;");
        assert!(result.contains("_ = Call();"), "{result}");
        assert!(result.contains("_ = load_i32(pointer, 0);"), "{result}");
        assert!(!result.contains("local_0"));
    }

    #[test]
    fn named_hashes_are_atoms_and_strings_are_opaque() {
        let result = run("VmValue local_0 = Hashes.@combat;\nSay(\"local_0\");\nreturn local_0;");
        assert!(result.contains("return Hashes.@combat;"), "{result}");
        assert!(result.contains("Say(\"local_0\");"));
        assert!(!number("7 /* note */ + Call()"));
    }

    #[test]
    fn unfamiliar_mutations_and_unresolved_effects_are_left_alone() {
        for code in [
            "VmValue local_0 = 7;\nlocal_0++;\nreturn local_0;",
            "VmValue local_0 = 7;\nUnresolved(1);\nreturn local_0;",
        ] {
            assert_eq!(run(code), code);
        }
    }

    const RUNTIME_CASES: &[&str] = &[
        "VmValue local_0 = default;\nVmValue local_1 = default;\nVmValue slot_0 = default;\nslot_0 = Source();\nVmValue v_0 = slot_0;\nlocal_0 = v_0;\nStore(v_0, 2);\nStore(local_0, 3);\nlocal_1 = slot_0;\nreturn local_1;",
        "VmValue local_0 = Source();\nVmValue v_0 = local_0;\nlocal_0 = 9;\nreturn v_0;",
        "VmValue a = Source();\nVmValue b = a;\nVmValue c = b;\na = 9;\nb = 10;\nreturn c;",
        "VmValue local_0 = 1;\nif (arg0 > 0) goto L_1;\nlocal_0 = 2;\nL_1:\nreturn local_0;",
        "VmValue local_0 = 0;\nVmValue v_0 = local_0;\nL_1:\nv_0 = local_0;\nlocal_0 = Add(local_0, 1);\nif (local_0 < 3) goto L_1;\nreturn v_0;",
        "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = 7;\nVmValue v_0 = slot_0;\nMutate(stack);\nreturn v_0;",
        "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = Source();\nVmValue v_0 = slot_0;\nMutate(stack);\nreturn v_0;",
        "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = 7;\nreturn Combine(Mutate(stack), slot_0);",
        "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nslot_0 = 7;\nreturn Combine(slot_0, Mutate(stack));",
        "VmValue local_0 = 7;\nref VmValue alias = ref local_0;\nMutate(ref alias);\nreturn local_0;",
        "VmValue local_0 = 7;\nref VmValue alias = ref local_0;\nref VmValue alias2 = ref alias;\nalias2 = 12;\nreturn local_0;",
        "VmValue local_0 = Source();\nlocal_0 = load_i32(arg0, 0);\nreturn 7;",
        "VmValue local_0 = Hashes.@combat;\nStore(arg0, 1);\nreturn local_0;",
        "VmValue local_0 = 7;\nVmValue v_0 = local_0;\narg0 = 9;\nlocal_0 = arg0;\nreturn v_0;",
        "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nref VmValue slot_1 = ref stack[1];\nslot_0 = 7;\nslot_1 = slot_0;\nslot_0 = 8;\nreturn slot_1;",
        "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nref VmValue alias = ref stack[0];\nslot_0 = 7;\nVmValue v_0 = slot_0;\nalias = 8;\nreturn Combine(slot_0, v_0);",
        "VmValue local_0 = 7;\nVmValue local_1 = 5;\nswitch (arg0)\n{\ncase 0: goto L_0;\ncase 1: goto L_1;\n}\nlocal_0 = 10;\ngoto L_end;\nL_0:\nlocal_1 = 11;\ngoto L_end;\nL_1:\nlocal_0 = 20;\nL_end:\nreturn Add(local_0, local_1);",
    ];

    #[test]
    fn export_compiled_regression_cases() {
        let Ok(directory) = std::env::var("SC_COALESCE_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219;1717</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let mut cases: Vec<String> = RUNTIME_CASES.iter().map(|s| s.replace("\\n", "\n")).collect();
        for seed in 0..120 {
            let mut random = seed as u64 + 10;
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (random >> 32) as usize
            };
            let mut case = "VmValue[] stack = new VmValue[2];\nref VmValue slot_0 = ref stack[0];\nref VmValue slot_1 = ref stack[1];\nVmValue local_0 = arg0;\nVmValue local_1 = default;\nVmValue local_2 = default;\nVmValue local_3 = default;\nint counter = 3;\nL_loop:\n".replace("\\n", "\n");
            let vars = ["local_0", "local_1", "local_2", "local_3", "slot_0", "slot_1"];
            for i in 0..30 {
                let (dest, src, src2) =
                    (vars[next() % vars.len()], vars[next() % vars.len()], vars[next() % vars.len()]);
                let statement = match next() % 8 {
                    0 | 1 => format!("{dest} = {src};"),
                    2 => format!("{dest} = {};", next() % 20),
                    3 => format!("{dest} = Source();"),
                    4 => format!("{dest} = Add({src}, {src2});"),
                    5 => format!("Store({src}, {src2});"),
                    6 => format!("{dest} = Mutate(stack);"),
                    _ => format!("if ({src} > 5) goto L_skip_{i};\n{dest} = {src2};\nL_skip_{i}:").replace("\\n", "\n"),
                };
                case.push_str(&statement);
                case.push('\n');
            }
            case.push_str("counter = counter - 1;\nif (counter > 0) goto L_loop;\nreturn Add(local_0, Add(local_1, Add(local_2, Add(local_3, Add(slot_0, slot_1)))));");
            cases.push(case);
        }
        let mut code = "using System;\nusing System.Collections.Generic;\nusing VmValue = System.Int64;\nclass Hashes { public const long combat = 7; }\nclass Check {\nstatic List<long> trace = new();\nstatic long Source() { trace.Add(100); return trace.Count; }\nstatic long Add(long a,long b) => unchecked(a+b);\nstatic long Combine(long a,long b) => unchecked(a*31+b);\nstatic void Store(long a,long b) { trace.Add(a); trace.Add(b); }\nstatic long load_i32(long a,long b) {trace.Add(a);return a+b;}\nstatic long Mutate(long[] a) { a[0]=42; a[1]=31; trace.Add(42);return 42; }\nstatic void Mutate(ref long a) {a=42;trace.Add(42);}\n".to_owned();
        for (i, body) in cases.iter().enumerate() {
            let raw = format!("public static VmValue Raw_{i}(VmValue arg0)\n{{\n{body}\n}}");
            let clean = run(&raw).replace(&format!("Raw_{i}("), &format!("Clean_{i}("));
            code.push_str(&raw);
            code.push('\n');
            code.push_str(&clean);
            code.push('\n');
        }
        code.push_str("static void Main() {\n");
        for i in 0..cases.len() {
            code.push_str(&format!("for(int x=-3;x<10;x++) {{ trace.Clear(); var a=Raw_{i}(x); var t=string.Join(\",\",trace); trace.Clear(); var b=Clean_{i}(x); if(a!=b || t!=string.Join(\",\",trace)) throw new Exception(\"Case {i}: \"+x+\" got \"+b+\" expected \"+a); }}\n"));
        }
        code.push_str(&format!(
            "Console.WriteLine(\"{} raw/coalesced executions matched, including effects.\");\n}}\n}}",
            cases.len() * 13
        ));
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
}
