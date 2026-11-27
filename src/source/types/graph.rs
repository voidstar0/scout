//! A directed value-flow graph. Observed values flow forward. Requirements flow backward.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::io::{self, BufRead, Write};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Key {
    Function(u32, u32, usize, usize),
    Slot(u64, u32, usize, usize),
    Field(u64, u64, usize),
    Global(u32, u32),
}

impl Key {
    pub(super) fn write(self, out: &mut impl Write) -> io::Result<()> {
        match self {
            Self::Function(program, pc, arity, pos) => write!(out, "f\t{program:08X}\t{pc:06X}\t{arity}\t{pos}"),
            Self::Slot(ty, slot, arity, pos) => write!(out, "v\t{ty:016X}\t{slot}\t{arity}\t{pos}"),
            Self::Field(ty, offset, width) => write!(out, "m\t{ty:016X}\t{offset:X}\t{width}"),
            Self::Global(program, slot) => write!(out, "g\t{program:08X}\t{slot}"),
        }
    }

    pub(super) fn parse<'a>(parts: &mut impl Iterator<Item = &'a str>) -> Option<Self> {
        fn hex<'a>(iter: &mut impl Iterator<Item = &'a str>) -> Option<u64> {
            u64::from_str_radix(iter.next()?, 16).ok()
        }
        Some(match parts.next()? {
            "f" => Self::Function(
                hex(parts)?.try_into().ok()?,
                hex(parts)?.try_into().ok()?,
                parts.next()?.parse().ok()?,
                parts.next()?.parse().ok()?,
            ),
            "v" => Self::Slot(
                hex(parts)?,
                parts.next()?.parse().ok()?,
                parts.next()?.parse().ok()?,
                parts.next()?.parse().ok()?,
            ),
            "m" => Self::Field(hex(parts)?, hex(parts)?, parts.next()?.parse().ok()?),
            "g" => Self::Global(hex(parts)?.try_into().ok()?, parts.next()?.parse().ok()?),
            _ => return None,
        })
    }
}

pub(super) const RESULT: usize = 255;
pub(super) const ZERO: u32 = 1;
pub(super) const ONE: u32 = 2;
pub(super) const NUMBER: u32 = 4;

pub(super) type Node = u32;
type Ty = u32;
const UNKNOWN: Ty = 0;
const CONFLICT: Ty = 1;

#[derive(Default)]
pub(super) struct Hierarchy {
    parents: HashMap<Ty, Ty>,
    interfaces: HashMap<Ty, Vec<Ty>>,
}

#[derive(Clone, Copy, Default)]
struct Fact {
    ty: Ty,
    literals: u32,
}

#[derive(Clone, Copy, Default)]
struct Vertex {
    values: Fact,
    requires: Ty,
    legacy_integer_requirements: u8,
    /// Explicitly observed reference passing, with the byte extent of the pointee.
    pointer: u16,
    cells: u16,
    declared: bool,
    blocks_backward: bool,
    address: bool,
}

pub(super) struct Graph {
    ids: HashMap<String, Ty>,
    labels: Vec<String>,
    pub keys: HashMap<Key, Node>,
    vertices: Vec<Vertex>,
    edges: Vec<(Node, Node)>,
    hierarchy: Hierarchy,
    aliases: Vec<(Node, Node)>,
}

pub(super) fn script_type(hash: u64) -> String {
    format!("@{hash:016X}")
}

impl Graph {
    pub(super) fn new() -> Self {
        let mut graph = Self {
            ids: HashMap::new(),
            labels: vec![String::new(), String::new()],
            keys: HashMap::new(),
            vertices: Vec::new(),
            edges: Vec::new(),
            hierarchy: Hierarchy::default(),
            aliases: Vec::new(),
        };
        for (ty, (width, base)) in &super::super::native_types::BUILTIN.handles {
            if super::super::native_types::BUILTIN.handles.get(base).is_some_and(|(cells, _)| cells == width) {
                graph.base(ty, base);
            }
        }
        graph
    }

    fn intern(&mut self, label: &str) -> Ty {
        if let Some(&id) = self.ids.get(label) {
            return id;
        }
        let id = self.labels.len() as Ty;
        self.labels.push(label.to_string());
        self.ids.insert(label.to_string(), id);
        id
    }

    pub(super) fn base(&mut self, derived: &str, parent: &str) {
        let derived = self.intern(derived);
        let parent = if parent.is_empty() { CONFLICT } else { self.intern(parent) };
        if derived != parent {
            self.hierarchy
                .parents
                .entry(derived)
                .and_modify(|old| {
                    if *old != parent {
                        *old = CONFLICT;
                    }
                })
                .or_insert(parent);
        }
    }

    pub(super) fn interface(&mut self, derived: &str, parent: &str) {
        let derived = self.intern(derived);
        let parent = self.intern(parent);
        let list = self.hierarchy.interfaces.entry(derived).or_default();
        if derived != parent && !list.contains(&parent) {
            list.push(parent);
        }
    }

    fn subtype(&self, derived: Ty, base: Ty) -> bool {
        let mut current = derived;
        for _ in 0..64 {
            if current == base || self.hierarchy.interfaces.get(&current).is_some_and(|v| v.contains(&base)) {
                return true;
            }
            let Some(next) = self.hierarchy.parents.get(&current) else { break };
            if *next < 2 {
                break;
            }
            current = *next;
        }
        false
    }

    fn join(&self, left: Ty, right: Ty) -> Ty {
        if left == right || right == UNKNOWN {
            return left;
        }
        if left == UNKNOWN {
            return right;
        }
        if left == CONFLICT || right == CONFLICT {
            return CONFLICT;
        }
        let mut current = left;
        for _ in 0..64 {
            let mut other = right;
            for _ in 0..64 {
                if other == current {
                    return current;
                }
                let Some(next) = self.hierarchy.parents.get(&other) else { break };
                if *next < 2 {
                    break;
                }
                other = *next;
            }
            let Some(next) = self.hierarchy.parents.get(&current) else { break };
            if *next < 2 {
                break;
            }
            current = *next;
        }
        CONFLICT
    }

    fn meet(&self, left: Ty, right: Ty) -> Ty {
        if left == right || right == UNKNOWN {
            return left;
        }
        if left == UNKNOWN {
            return right;
        }
        if left == CONFLICT || right == CONFLICT {
            return CONFLICT;
        }
        if self.subtype(left, right) {
            return left;
        }
        if self.subtype(right, left) {
            return right;
        }
        CONFLICT
    }

    pub(super) fn node(&mut self) -> Node {
        let node = self.vertices.len() as Node;
        self.vertices.push(Vertex::default());
        node
    }

    pub(super) fn key(&mut self, key: Key) -> Node {
        if let Some(node) = self.keys.get(&key) {
            return *node;
        }
        let node = self.node();
        self.keys.insert(key, node);
        node
    }

    pub(super) fn edge(&mut self, from: Node, to: Node) {
        if from != to {
            self.edges.push((from, to));
        }
    }

    pub(super) fn observed(&mut self, node: Node, ty: &str) {
        let ty = self.intern(ty);
        let value = self.join(self.vertices[node as usize].values.ty, ty);
        self.vertices[node as usize].values.ty = value;
    }

    pub(super) fn require(&mut self, node: Node, ty: &str) {
        let ty = self.intern(ty);
        let value = self.meet(self.vertices[node as usize].requires, ty);
        self.vertices[node as usize].requires = value;
    }

    pub(super) fn literal(&mut self, node: Node, bits: u32) {
        self.vertices[node as usize].values.literals |= bits;
    }

    pub(super) fn conflict(&mut self, node: Node) {
        self.vertices[node as usize].values.ty = CONFLICT;
    }

    pub(super) fn block_backward(&mut self, node: Node) {
        self.vertices[node as usize].blocks_backward = true;
    }

    pub(super) fn address(&mut self, node: Node) {
        self.vertices[node as usize].address = true;
    }

    pub(super) fn declared(&mut self, node: Node) {
        self.vertices[node as usize].declared = true;
    }

    pub(super) fn cells(&mut self, node: Node, cells: usize) {
        let Ok(cells) = u16::try_from(cells) else { return };
        if cells == 0 {
            return;
        }
        let previous = &mut self.vertices[node as usize].cells;
        *previous = if *previous == 0 || *previous == cells { cells } else { u16::MAX };
    }

    pub(super) fn pointer(&mut self, node: Node, bytes: usize) {
        let Ok(bytes) = u16::try_from(bytes) else { return };
        if bytes == 0 {
            return;
        }
        let previous = &mut self.vertices[node as usize].pointer;
        *previous = if *previous == 0 || *previous == bytes { bytes } else { u16::MAX };
    }

    pub(super) fn solve(&mut self) {
        for (alias, canonical) in std::mem::take(&mut self.aliases) {
            let vertex = self.vertices[alias as usize];
            self.cells(canonical, usize::from(vertex.cells));
            self.pointer(canonical, usize::from(vertex.pointer));
            if vertex.address {
                self.address(canonical);
            }
            if vertex.declared {
                self.declared(canonical);
            }
        }
        self.edges.sort_unstable();
        self.edges.dedup();
        self.propagate(false);
        self.edges.iter_mut().for_each(|(from, to)| std::mem::swap(from, to));
        self.edges.sort_unstable();
        self.propagate(true);
        self.edges.iter_mut().for_each(|(from, to)| std::mem::swap(from, to));
        // Values constrained only by a typed use still provide evidence to other copies
        // and to callers of a function returning that value. Preserve any concrete seed.
        let mut activated = false;
        for index in 0..self.vertices.len() {
            let vertex = self.vertices[index];
            if vertex.values.ty == UNKNOWN && vertex.requires >= 2 && self.resolved(index as Node).is_some() {
                self.vertices[index].values.ty = vertex.requires;
                activated = true;
            }
        }
        if activated {
            self.edges.sort_unstable();
            self.propagate(false);
        }
    }

    fn propagate(&mut self, backwards: bool) {
        let count = self.vertices.len();
        let mut ranges = vec![0; count + 1];
        let mut edge = 0;
        for (from, start) in ranges.iter_mut().take(count).enumerate() {
            *start = edge;
            while self.edges.get(edge).is_some_and(|pair| pair.0 as usize == from) {
                edge += 1;
            }
        }
        ranges[count] = edge;
        let mut queue = VecDeque::new();
        let mut queued = vec![false; count];
        for (index, vertex) in self.vertices.iter().enumerate() {
            let has_fact = if backwards {
                vertex.requires != UNKNOWN || vertex.legacy_integer_requirements != 0
            } else {
                vertex.values.ty != UNKNOWN || vertex.values.literals != 0
            };
            if has_fact && ranges[index] != ranges[index + 1] {
                queue.push_back(index);
                queued[index] = true;
            }
        }
        while let Some(from) = queue.pop_front() {
            queued[from] = false;
            let hint = self.vertices[from];
            for &(_, to) in &self.edges[ranges[from]..ranges[from + 1]] {
                let to = to as usize;
                let old = self.vertices[to];
                if backwards && (hint.blocks_backward || old.blocks_backward) {
                    continue;
                }
                let changed = if backwards {
                    let next = self.meet(old.requires, hint.requires);
                    let legacy = old.legacy_integer_requirements | hint.legacy_integer_requirements;
                    self.vertices[to].requires = next;
                    self.vertices[to].legacy_integer_requirements = legacy;
                    old.requires != next || old.legacy_integer_requirements != legacy
                } else {
                    let next = self.join(old.values.ty, hint.values.ty);
                    let literals = old.values.literals | hint.values.literals;
                    self.vertices[to].values = Fact { ty: next, literals };
                    old.values.ty != next || old.values.literals != literals
                };
                if changed && !queued[to] && ranges[to] != ranges[to + 1] {
                    queue.push_back(to);
                    queued[to] = true;
                }
            }
        }
    }

    pub(super) fn resolved(&self, node: Node) -> Option<&str> {
        let vertex = self.vertices[node as usize];
        let ty = match (vertex.values.ty, vertex.requires) {
            (CONFLICT, _) | (_, CONFLICT) => return None,
            (UNKNOWN, ty) | (ty, UNKNOWN) => ty,
            (value, required) if self.subtype(value, required) => value,
            _ => return None,
        };
        let label = self.labels.get(ty as usize)?.as_str();
        if ty < 2
            || vertex.cells == u16::MAX
            || vertex.pointer == u16::MAX
            || vertex.address && !label.starts_with('@') && !label.ends_with("[]") && label != "Delegate"
        {
            return None;
        }
        // V3 projections can contradict an observed integer signedness, but cannot
        // establish a numeric type on their own or reject a known hash value.
        if label == "int" && vertex.legacy_integer_requirements & 2 != 0
            || label == "uint" && vertex.legacy_integer_requirements & 1 != 0
        {
            return None;
        }
        let bits = vertex.values.literals;
        let integer =
            matches!(label, "byte" | "sbyte" | "short" | "ushort" | "int" | "uint" | "long" | "ulong" | "HashString");
        if bits == 0
            || integer
            || label == "bool" && bits & NUMBER == 0
            || bits == ZERO
                && (label.starts_with('@')
                    || label.ends_with("[]")
                    || matches!(label, "string" | "Delegate" | "object"))
        {
            return Some(label);
        }
        None
    }

    pub(super) fn write_summary(&self, mut out: impl Write) -> io::Result<()> {
        writeln!(out, "# source type evidence v4")?;
        writeln!(out, "count\t{}", self.vertices.len())?;
        for (derived, base) in &self.hierarchy.parents {
            writeln!(out, "base\t{}\t{}", self.labels[*derived as usize], self.labels[*base as usize])?;
        }
        for (derived, interfaces) in &self.hierarchy.interfaces {
            for interface in interfaces {
                writeln!(out, "iface\t{}\t{}", self.labels[*derived as usize], self.labels[*interface as usize])?;
            }
        }
        for (key, node) in &self.keys {
            write!(out, "key\t{node}\t")?;
            key.write(&mut out)?;
            writeln!(out)?;
        }
        for (index, vertex) in self.vertices.iter().enumerate() {
            if vertex.values.ty != UNKNOWN
                || vertex.requires != UNKNOWN
                || vertex.values.literals != 0
                || vertex.pointer != 0
                || vertex.cells != 0
                || vertex.declared
                || vertex.blocks_backward
                || vertex.address
            {
                let text = |ty| if ty == CONFLICT { "!" } else { self.labels[ty as usize].as_str() };
                writeln!(
                    out,
                    "fact\t{index}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    text(vertex.values.ty),
                    text(vertex.requires),
                    vertex.values.literals,
                    vertex.pointer,
                    vertex.cells,
                    u8::from(vertex.declared),
                    u8::from(vertex.blocks_backward),
                    u8::from(vertex.address)
                )?;
            }
        }
        for (from, to) in &self.edges {
            writeln!(out, "flow\t{from}\t{to}")?;
        }
        Ok(())
    }

    pub(super) fn read_summary(&mut self, mut input: impl BufRead) -> io::Result<()> {
        let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid source type evidence");
        let mut line = String::new();
        input.read_line(&mut line)?;
        let strict_integer_requirements = match line.trim_end() {
            "# source type evidence v4" => true,
            "# source type evidence v3" => false,
            _ => return Err(invalid()),
        };
        line.clear();
        input.read_line(&mut line)?;
        let count =
            line.trim_end().strip_prefix("count\t").and_then(|n| n.parse::<usize>().ok()).ok_or_else(invalid)?;
        if count > 15_000_000 {
            return Err(invalid());
        }
        let start = self.vertices.len() as Node;
        self.vertices.resize(self.vertices.len() + count, Vertex::default());
        let node = |text: &str| text.parse::<Node>().ok().filter(|id| (*id as usize) < count).map(|id| start + id);
        while {
            line.clear();
            input.read_line(&mut line)? != 0
        } {
            let cols: Vec<_> = line.trim_end_matches(['\n', '\r']).split('\t').collect();
            match cols.as_slice() {
                ["base", derived, base] => self.base(derived, base),
                ["iface", derived, base] => self.interface(derived, base),
                ["key", local, rest @ ..] => {
                    let local = node(local).ok_or_else(invalid)?;
                    let key = Key::parse(&mut rest.iter().copied()).ok_or_else(invalid)?;
                    match self.keys.entry(key) {
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            entry.insert(local);
                        }
                        std::collections::hash_map::Entry::Occupied(entry) => {
                            // A keyed vertex is one shared storage location. Connect summaries to its representative.
                            let canonical = *entry.get();
                            self.aliases.push((local, canonical));
                            self.edge(local, canonical);
                            self.edge(canonical, local);
                        }
                    }
                }
                ["fact", local, ty, requirement, literals, pointer, cells, declared, barrier, address] => {
                    let local = node(local).ok_or_else(invalid)?;
                    if *ty == "!" {
                        self.conflict(local);
                    } else if !ty.is_empty() {
                        self.observed(local, ty);
                    }
                    if *requirement == "!" {
                        self.vertices[local as usize].requires = CONFLICT;
                    } else if !requirement.is_empty() {
                        if !strict_integer_requirements && matches!(*requirement, "int" | "uint") {
                            self.vertices[local as usize].legacy_integer_requirements =
                                if *requirement == "int" { 1 } else { 2 };
                        } else {
                            self.require(local, requirement);
                        }
                    }
                    self.literal(local, literals.parse().map_err(|_| invalid())?);
                    self.pointer(local, pointer.parse().map_err(|_| invalid())?);
                    self.cells(local, cells.parse().map_err(|_| invalid())?);
                    if *barrier == "1" {
                        self.block_backward(local);
                    }
                    if *address == "1" {
                        self.address(local);
                    }
                    if *declared == "1" {
                        self.declared(local);
                    }
                }
                ["flow", from, to] => self.edge(node(from).ok_or_else(invalid)?, node(to).ok_or_else(invalid)?),
                _ => return Err(invalid()),
            }
        }
        Ok(())
    }

    pub(super) fn write_database(&self, mut out: impl Write) -> io::Result<()> {
        writeln!(out, "# source type database v1")?;
        let widths: HashSet<_> = self
            .keys
            .keys()
            .filter_map(|key| {
                let Key::Field(ty, offset, width) = *key else { return None };
                Some((ty, offset, width))
            })
            .collect();
        let mixed: HashSet<_> = widths
            .iter()
            .filter(|(ty, offset, width)| {
                [1, 2, 4, 8, 16].into_iter().any(|other| other != *width && widths.contains(&(*ty, *offset, other)))
            })
            .map(|(ty, offset, _)| (*ty, *offset))
            .collect();
        for (key, node) in self.keys.iter().collect::<BTreeMap<_, _>>() {
            let vertex = self.vertices[*node as usize];
            if let Key::Function(program, pc, arity, _) = *key {
                if self
                    .keys
                    .get(&Key::Function(program, pc, arity, RESULT))
                    .is_none_or(|function| !self.vertices[*function as usize].declared)
                {
                    continue;
                }
            }
            if matches!(key, Key::Field(ty, offset, _) if mixed.contains(&(*ty, *offset))) {
                continue;
            }
            let mut ty = self.resolved(*node).unwrap_or("-");
            if matches!(key, Key::Function(_, _, _, pos) | Key::Slot(_, _, _, pos) if *pos != RESULT)
                && matches!(ty, "int" | "uint")
                && self.labels[vertex.requires as usize] != ty
            {
                // A caller's projection can marshal a number or a key over the same VM slot.
                // Require a surviving callee/use constraint for the signedness of an argument.
                ty = "-";
            }
            // Keep a function marker even when there is no inference.
            if ty == "-" && !matches!(key, Key::Function(_, _, _, RESULT)) && vertex.pointer == 0 {
                continue;
            }
            key.write(&mut out)?;
            writeln!(out, "\t{ty}\t{}\t{}", vertex.cells, vertex.pointer)?;
        }
        Ok(())
    }
}
