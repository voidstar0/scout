//! Bounded pointer-flow recovery for private evaluation-stack and local-frame cells.
//! Unknown escapes or unmodeled pointer operations preserve the complete input function.
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::ops::Range;
/// An opt-in contract for a metadata-verified native wrapper. This is deliberately limited to
/// explicitly enumerated signatures with synchronous, nonescaping output pointers.
/// Each output may write its bounded byte range, never reads it, and may leave it unchanged.
/// The caller must establish executable identity; a descriptive/guessed method name is no proof.
#[derive(Clone, Debug)]
pub(super) struct NativeOutputEffect {
    qualified_name: String,
    arity: usize,
    outputs: Vec<(usize, usize)>,
}
impl NativeOutputEffect {
    pub(super) fn two_optional_16_byte_outputs(qualified_name: String, arity: usize) -> Option<Self> {
        if arity != 4 || !qualified_name.strip_prefix("Natives.").is_some_and(identifier) {
            return None;
        }
        Some(Self { qualified_name, arity, outputs: vec![(2, 16), (3, 16)] })
    }

    pub(super) fn one_optional_160_byte_output(qualified_name: String, arity: usize) -> Option<Self> {
        if arity != 2 || !qualified_name.strip_prefix("Natives.").is_some_and(identifier) {
            return None;
        }
        Some(Self { qualified_name, arity, outputs: vec![(1, 160)] })
    }

    /// Qualified wrapper name, exact argument count and `(argument index, byte count)` outputs.
    pub(super) fn contract(&self) -> (&str, usize, &[(usize, usize)]) {
        (&self.qualified_name, self.arity, &self.outputs)
    }
}

#[derive(Clone)]
struct Call {
    name: String,
    range: Range<usize>,
    arguments: Vec<Range<usize>>,
}
fn tokens(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b[i..].starts_with(b"//") {
            break;
        }
        if b[i..].starts_with(b"/*") {
            i += 2;
            while i < b.len() && !b[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(b.len());
            continue;
        }
        let start = i;
        if matches!(b[i], b'"' | b'\'') {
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
        } else if b[i].is_ascii_alphanumeric() || matches!(b[i], b'_' | b'@') {
            i += 1;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else {
            i += 1;
        }
        spans.push(start..i);
    }
    spans
}

fn member(text: &str, range: &Range<usize>) -> bool {
    text[..range.start].trim_end().ends_with(['.', '@'])
}

fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.as_bytes()[0].is_ascii_alphabetic() || text.starts_with('_'))
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn number(text: &str) -> Option<u64> {
    let text = text.trim().trim_end_matches(['u', 'U', 'l', 'L']);
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}

fn calls(text: &str) -> Vec<Call> {
    let t = tokens(text);
    let mut result = Vec::new();
    for i in 0..t.len().saturating_sub(1) {
        if !identifier(&text[t[i].clone()]) || &text[t[i + 1].clone()] != "(" {
            continue;
        }
        let mut start = i;
        while start >= 2 && &text[t[start - 1].clone()] == "." && identifier(&text[t[start - 2].clone()]) {
            start -= 2;
        }
        let name: String = t[start..=i].iter().map(|r| &text[r.clone()]).collect();
        let mut depth = vec![")"];
        let mut args = Vec::new();
        let mut begin = t[i + 1].end;
        for span in &t[i + 2..] {
            match &text[span.clone()] {
                "(" => depth.push(")"),
                "[" => depth.push("]"),
                "{" => depth.push("}"),
                ")" | "]" | "}" => {
                    if depth.pop() != Some(&text[span.clone()]) {
                        break;
                    }
                    if depth.is_empty() {
                        if !text[begin..span.start].trim().is_empty() {
                            args.push(begin..span.start);
                        }
                        result.push(Call { name, range: t[start].start..span.end, arguments: args });
                        break;
                    }
                }
                "," if depth.len() == 1 => {
                    args.push(begin..span.start);
                    begin = span.end;
                }
                _ => {}
            }
        }
    }
    result
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Address {
    buffer: usize,
    offset: usize,
}
type Value = BTreeSet<Address>;
const EXTERNAL: Address = Address { buffer: usize::MAX, offset: 0 };
fn opaque() -> Value {
    Value::from([EXTERNAL])
}
fn private(value: &Value) -> bool {
    value.iter().any(|a| *a != EXTERNAL)
}
type State = HashMap<String, Value>;

struct Buffer {
    name: &'static str,
    length: usize,
    declaration: usize,
    aliases: HashMap<usize, (String, usize)>,
}
#[derive(Clone, Default)]
struct Effects {
    direct_reads: HashSet<String>,
    memory_reads: HashSet<String>,
    writes: HashSet<String>,
    memory_writes: HashSet<String>,
    kills: HashSet<String>,
}
struct Model<'a> {
    lines: &'a [String],
    native_effects: &'a [NativeOutputEffect],
    buffers: Vec<Buffer>,
    refs: HashMap<String, (usize, usize)>,
    observed: Vec<Vec<bool>>,
    successors: Vec<Vec<usize>>,
    recording: Option<Effects>,
}

fn integer(text: &str) -> Option<usize> {
    fn sum(t: &[&str], at: &mut usize) -> Option<i128> {
        let mut value = 0i128;
        let mut sign = 1i128;
        let mut want = true;
        while *at < t.len() {
            match t[*at] {
                ")" => break,
                "+" | "-" => {
                    if !want {
                        want = true;
                    }
                    if t[*at] == "-" {
                        sign = -sign;
                    }
                    *at += 1;
                }
                "(" if want => {
                    *at += 1;
                    let n = sum(t, at)?;
                    if t.get(*at) != Some(&")") {
                        return None;
                    }
                    *at += 1;
                    value = value.checked_add(n.checked_mul(sign)?)?;
                    sign = 1;
                    want = false;
                }
                s if want => {
                    let n = number(s)? as i128;
                    *at += 1;
                    value = value.checked_add(n.checked_mul(sign)?)?;
                    sign = 1;
                    want = false;
                }
                _ => return None,
            }
        }
        (!want).then_some(value)
    }
    let spans = tokens(text);
    let t: Vec<_> = spans.iter().map(|r| &text[r.clone()]).collect();
    let mut at = 0;
    let n = sum(&t, &mut at)?;
    (at == t.len()).then(|| usize::try_from(n).ok()).flatten()
}
fn width(kind: &str) -> Option<usize> {
    match kind {
        "i8" | "u8" => Some(1),
        "i16" | "u16" => Some(2),
        "i32" | "u32" | "f32" => Some(4),
        "i64" | "u64" | "f64" | "ref" => Some(8),
        _ => None,
    }
}
fn cell(buffer: usize, index: usize) -> String {
    format!("#{buffer}:{index}")
}
fn merge(into: &mut Value, other: &Value) -> Option<()> {
    into.extend(other);
    (into.len() <= 32).then_some(())
}
fn assign(state: &mut State, name: String, value: Value) {
    if value == opaque() || value.is_empty() {
        state.remove(&name);
    } else {
        state.insert(name, value);
    }
}
fn statement_assignment(text: &str) -> Option<(&str, &str)> {
    let text = text.trim().strip_suffix(';')?;
    let (lhs, rhs) = text.split_once(" = ")?;
    Some((
        lhs.strip_prefix("VmValue ")
            .or_else(|| lhs.strip_prefix("VmValues "))
            .or_else(|| lhs.strip_prefix("var "))
            .unwrap_or(lhs),
        rhs,
    ))
}

impl<'a> Model<'a> {
    fn new(lines: &'a [String], native_effects: &'a [NativeOutputEffect]) -> Option<Self> {
        let mut buffers = Vec::new();
        for name in ["locals", "stack"] {
            let prefix = format!("VmValue[] {name} = new VmValue[");
            let defs: Vec<_> = lines
                .iter()
                .enumerate()
                .filter_map(|(i, l)| Some((i, integer(l.trim().strip_prefix(&prefix)?.strip_suffix("];")?)?)))
                .collect();
            if defs.len() > 1 {
                return None;
            }
            if let Some(&(declaration, length)) = defs.first() {
                if length > 1_048_576 {
                    return None;
                }
                buffers.push(Buffer { name, length, declaration, aliases: HashMap::new() });
            }
        }
        if buffers.is_empty() {
            return None;
        }
        // Emitted identifiers never use C#'s escaped spelling. Treating @name as a
        // distinct variable would miss aliases, writes, and escapes of name.
        if lines.iter().any(|line| {
            tokens(line).iter().any(|r| r.len() > 1 && line[r.clone()].starts_with('@') && !member(line, r))
        }) {
            return None;
        }
        let mut refs = HashMap::new();
        for (i, line) in lines.iter().enumerate() {
            if let Some(text) = line.trim().strip_prefix("ref VmValue ") {
                let (name, rhs) = text.strip_suffix(';')?.split_once(" = ref ")?;
                if let Some((b, index)) = Self::indexed_static(&buffers, rhs) {
                    if !identifier(name)
                        || index >= buffers[b].length
                        || refs.insert(name.to_string(), (b, index)).is_some()
                        || buffers[b].aliases.insert(index, (name.into(), i)).is_some()
                    {
                        return None;
                    }
                } else {
                    return None;
                }
            }
        }
        let labels: HashMap<_, _> =
            lines.iter().enumerate().filter_map(|(i, l)| Some((l.trim().strip_suffix(':')?.to_string(), i))).collect();
        let mut successors = Vec::new();
        for (i, line) in lines.iter().enumerate() {
            let text = line.trim();
            if text.starts_with("Unresolved(")
                || text.starts_with("switch (")
                || text.starts_with("while (")
                || text.starts_with("for (")
                || text == "else"
                || text == "do"
            {
                return None;
            }
            let mut next = Vec::new();
            if let Some(target) = text.strip_prefix("goto ").and_then(|s| s.strip_suffix(';')) {
                next.push(*labels.get(target)?);
            } else if text.starts_with("if (") {
                let (_, target) = text.rsplit_once(") goto ")?;
                next.push(*labels.get(target.strip_suffix(';')?)?);
                if i + 1 < lines.len() {
                    next.push(i + 1);
                }
            } else if !super::stack_lift::begins_with_keyword(text, "return")
                && !text.starts_with("throw ")
                && i + 1 < lines.len()
            {
                next.push(i + 1);
            }
            successors.push(next);
        }
        // Fresh private arrays must exist before the first control edge or label.
        let first_edge = lines
            .iter()
            .position(|l| l.trim().starts_with("if (") || l.trim().starts_with("goto ") || l.trim().starts_with("L_"))
            .unwrap_or(lines.len());
        if buffers.iter().any(|b| b.declaration >= first_edge) {
            return None;
        }
        let observed = buffers.iter().map(|b| vec![false; b.length]).collect();
        Some(Self { lines, native_effects, buffers, refs, observed, successors, recording: None })
    }
    fn indexed_static(buffers: &[Buffer], expr: &str) -> Option<(usize, usize)> {
        let (base, index) = expr.trim().strip_suffix(']')?.split_once('[')?;
        let b = buffers.iter().position(|b| b.name == base.trim())?;
        Some((b, integer(index)?))
    }
    fn indexed(&self, expr: &str) -> Option<(usize, usize)> {
        Self::indexed_static(&self.buffers, expr)
    }
    fn key(&self, name: &str) -> Option<String> {
        if let Some(&(b, i)) = self.refs.get(name) {
            return Some(cell(b, i));
        }
        if let Some((b, i)) = self.indexed(name) {
            return (i < self.buffers[b].length).then(|| cell(b, i));
        }
        identifier(name).then(|| name.to_string())
    }
    fn direct_read(&mut self, key: &str) {
        if key.starts_with('#') {
            if let Some(effects) = &mut self.recording {
                effects.direct_reads.insert(key.to_string());
            }
        }
    }
    fn direct_write(&mut self, key: &str) {
        if key.starts_with('#') {
            if let Some(effects) = &mut self.recording {
                effects.writes.insert(key.to_string());
                effects.kills.insert(key.to_string());
            }
        }
    }
    fn span(&mut self, a: Address, count: usize) -> Option<Range<usize>> {
        let end = a.offset.checked_add(count)?;
        if end > self.buffers[a.buffer].length.checked_mul(8)? {
            return None;
        }
        let range = if count == 0 { 0..0 } else { a.offset / 8..end.div_ceil(8) };
        for i in range.clone() {
            self.observed[a.buffer][i] = true;
        }
        Some(range)
    }
    fn load(&mut self, addresses: &Value, offset: usize, count: usize, state: &State) -> Option<Value> {
        let mut value = Value::new();
        if addresses.contains(&EXTERNAL) {
            value.insert(EXTERNAL);
        }
        for &a in addresses.iter().filter(|a| **a != EXTERNAL) {
            let a = Address { offset: a.offset.checked_add(offset)?, ..a };
            for i in self.span(a, count)? {
                if let Some(effects) = &mut self.recording {
                    effects.memory_reads.insert(cell(a.buffer, i));
                }
                let v = state.get(&cell(a.buffer, i)).cloned().unwrap_or_else(opaque);
                // A fragment is not the original address. Refuse rather than silently keeping
                // an address whose bits were truncated, sign-extended or misaligned.
                if private(&v) && (count != 8 || a.offset % 8 != 0) {
                    return None;
                }
                merge(&mut value, &v)?;
            }
        }
        if value.is_empty() {
            value = opaque();
        }
        Some(value)
    }
    fn store(
        &mut self,
        addresses: &Value,
        offset: usize,
        count: usize,
        value: &Value,
        state: &mut State,
        exact: bool,
    ) -> Option<()> {
        if addresses.contains(&EXTERNAL) && private(value) && count != 0 {
            return None;
        }
        for &a in addresses.iter().filter(|a| **a != EXTERNAL) {
            let a = Address { offset: a.offset.checked_add(offset)?, ..a };
            let end = a.offset.checked_add(count)?;
            if private(value) && (count != 8 || a.offset % 8 != 0) {
                return None;
            }
            for i in self.span(a, count)? {
                let key = cell(a.buffer, i);
                let old = state.get(&key).cloned().unwrap_or_else(opaque);
                let covers = a.offset <= i * 8 && end >= (i + 1) * 8;
                if let Some(effects) = &mut self.recording {
                    effects.writes.insert(key.clone());
                    effects.memory_writes.insert(key.clone());
                    // A complete cell is killed only if this is the sole possible destination.
                    // Partial writes leave the untouched bytes live.
                    if covers && addresses.len() == 1 {
                        effects.kills.insert(key.clone());
                    }
                }
                if private(&old) && !covers {
                    return None;
                }
                let mut v = if exact && addresses.len() == 1 && covers { Value::new() } else { old };
                merge(&mut v, value)?;
                assign(state, key, v);
            }
        }
        Some(())
    }
    /// Optional native writes invalidate known scalar contents but cannot kill prior values.
    /// Unlike store(exact=false), even a singleton complete-cell destination has no definite write.
    fn may_write_native_output(&mut self, addresses: &Value, count: usize, state: &mut State) -> Option<()> {
        for &address in addresses.iter().filter(|a| **a != EXTERNAL) {
            let end = address.offset.checked_add(count)?;
            for index in self.span(address, count)? {
                let key = cell(address.buffer, index);
                let mut old = state.get(&key).cloned().unwrap_or_else(opaque);
                let covers = address.offset <= index * 8 && end >= (index + 1) * 8;
                // A partial overwrite can synthesize an untracked pointer representation.
                // Keeping only the old address plus opaque would not model that possibility.
                if private(&old) && !covers {
                    return None;
                }
                if let Some(effects) = &mut self.recording {
                    effects.writes.insert(key.clone());
                    effects.memory_writes.insert(key.clone());
                    // No memory read and, crucially, no effects.kills entry.
                }
                merge(&mut old, &opaque())?;
                assign(state, key, old);
            }
        }
        Some(())
    }
    fn copy(&mut self, to: &Value, from: &Value, count: usize, state: &mut State, exact: bool) -> Option<()> {
        if count > 65536 {
            return None;
        }
        let aligned = count % 8 == 0 && to.iter().chain(from).filter(|a| **a != EXTERNAL).all(|a| a.offset % 8 == 0);
        let unit = if aligned { 8 } else { 1 };
        let mut values = Vec::new();
        for offset in (0..count).step_by(unit) {
            values.push((offset, self.load(from, offset, unit, state)?));
        }
        // Snapshot before writes preserves overlapping-copy semantics.
        for (offset, value) in values {
            self.store(to, offset, unit, &value, state, exact)?;
        }
        Some(())
    }
    fn whole_call(text: &str) -> Option<Call> {
        calls(text).into_iter().find(|c| c.range == (0..text.len()))
    }
    fn evaluate(&mut self, text: &str, state: &mut State) -> Option<Value> {
        let text = text.trim();
        if let Some(key) = self.key(text) {
            if self.buffers.iter().any(|b| b.name == text) {
                return None;
            }
            self.direct_read(&key);
            return Some(state.get(&key).cloned().unwrap_or_else(opaque));
        }
        if let Some(call) = Self::whole_call(text) {
            let receiver = call.name.split('.').next()?;
            if self.buffers.iter().any(|b| b.name == receiver)
                || self.refs.contains_key(receiver)
                || self.key(receiver).and_then(|key| state.get(&key)).is_some_and(private)
            {
                return None;
            }
            let args: Vec<_> = call.arguments.iter().map(|r| text[r.clone()].trim()).collect();
            if call.name == "Vm.Address" && args.len() == 2 {
                if let Some(b) = self.buffers.iter().position(|b| b.name == args[0]) {
                    let offset = integer(args[1])?.checked_mul(8)?;
                    if offset > self.buffers[b].length * 8 {
                        return None;
                    }
                    return Some(Value::from([Address { buffer: b, offset }]));
                }
            }
            if call.name == "byte_offset" && args.len() == 2 {
                let value = self.evaluate(args[0], state)?;
                if !private(&value) {
                    if private(&self.evaluate(args[1], state)?) {
                        return None;
                    }
                    return Some(value);
                }
                let offset = integer(args[1])?;
                let mut result = Value::new();
                for a in value {
                    if a == EXTERNAL {
                        result.insert(EXTERNAL);
                        continue;
                    }
                    let a = Address { offset: a.offset.checked_add(offset)?, ..a };
                    if a.offset > self.buffers[a.buffer].length * 8 {
                        return None;
                    }
                    result.insert(a);
                }
                return Some(result);
            }
            if let Some(kind) = call.name.strip_prefix("load_") {
                if args.len() == 2 {
                    let address = self.evaluate(args[0], state)?;
                    if let Some(width) = width(kind) {
                        if private(&address) {
                            return self.load(&address, integer(args[1])?, width, state);
                        }
                    }
                }
            }
            if let Some(kind) = call.name.strip_prefix("store_") {
                if args.len() == 3 {
                    if let Some(width) = width(kind) {
                        let to = self.evaluate(args[0], state)?;
                        let value = self.evaluate(args[2], state)?;
                        if private(&to) || private(&value) {
                            if kind == "ref" {
                                // Preserve the old destination bits for barrier implementations
                                // that inspect the previous reference before storing the new one.
                                // The read is an analysis Mod/Ref range, not an emitted extra load.
                                let offset = integer(args[1])?;
                                for &address in to.iter().filter(|a| **a != EXTERNAL) {
                                    let address = Address { offset: address.offset.checked_add(offset)?, ..address };
                                    for index in self.span(address, width)? {
                                        if let Some(effects) = &mut self.recording {
                                            effects.memory_reads.insert(cell(address.buffer, index));
                                        }
                                    }
                                }
                            }
                            self.store(&to, integer(args[1])?, width, &value, state, false)?;
                            return Some(opaque());
                        }
                    }
                }
            }
            if call.name == "Vm.Intrinsic" && args.get(1) == Some(&"0") {
                if args.first() == Some(&"\"clear_bytes\"") && args.len() == 4 {
                    let to = self.evaluate(args[2], state)?;
                    if private(&to) {
                        self.store(&to, 0, integer(args[3])?, &opaque(), state, false)?;
                        return Some(opaque());
                    }
                }
                if matches!(args.first().copied(), Some("\"copy_bytes\"" | "\"move_bytes\"")) && args.len() == 5 {
                    let to = self.evaluate(args[2], state)?;
                    let from = self.evaluate(args[3], state)?;
                    if private(&to) || private(&from) {
                        self.copy(&to, &from, integer(args[4])?, state, false)?;
                        return Some(opaque());
                    }
                }
            }
            if matches!(call.name.as_str(), "Array.Copy" | "Array.Clear") {
                let base = |model: &Self, expr: &str, index: &str| -> Option<Value> {
                    if let Some(b) = model.buffers.iter().position(|b| b.name == expr) {
                        Some(Value::from([Address { buffer: b, offset: integer(index)?.checked_mul(8)? }]))
                    } else {
                        Some(opaque())
                    }
                };
                if call.name == "Array.Clear" && args.len() == 3 {
                    let to = base(self, args[0], args[1])?;
                    if private(&to) {
                        self.store(&to, 0, integer(args[2])?.checked_mul(8)?, &opaque(), state, true)?;
                        return Some(opaque());
                    }
                }
                if call.name == "Array.Copy" && args.len() == 5 {
                    let from = base(self, args[0], args[1])?;
                    let to = base(self, args[2], args[3])?;
                    if private(&to) || private(&from) {
                        if !private(&from) {
                            if private(&self.evaluate(args[0], state)?) || private(&self.evaluate(args[1], state)?) {
                                return None;
                            }
                        }
                        if !private(&to) {
                            if private(&self.evaluate(args[2], state)?) || private(&self.evaluate(args[3], state)?) {
                                return None;
                            }
                        }
                        self.copy(&to, &from, integer(args[4])?.checked_mul(8)?, state, true)?;
                        return Some(opaque());
                    }
                }
            }
            if let Some(effect) = self
                .native_effects
                .iter()
                .find(|effect| effect.qualified_name == call.name && effect.arity == args.len())
                .cloned()
            {
                // Evaluate every argument before applying the synchronous call effects. In
                // particular, aliased output pointers must retain their pre-call values.
                let values = args.iter().map(|arg| self.evaluate(arg, state)).collect::<Option<Vec<_>>>()?;
                if values
                    .iter()
                    .enumerate()
                    .any(|(index, value)| private(value) && !effect.outputs.iter().any(|&(output, _)| output == index))
                {
                    return None;
                }
                for (output, count) in effect.outputs {
                    self.may_write_native_output(&values[output], count, state)?;
                }
                return Some(opaque());
            }
            // Any unknown consumer of a private pointer is an escape. Its calls cannot be speculated about.
            for arg in args {
                if private(&self.evaluate(arg, state)?) {
                    return None;
                }
            }
            return Some(opaque());
        }
        // Nested calls/index reads in a larger ordinary expression may be observed, but pointer
        // arithmetic, casts, comparisons and constructor arguments are outside this small proof.
        let spans = tokens(text);
        if spans.iter().any(|r| &text[r.clone()] == "&")
            && spans.iter().any(|r| {
                self.buffers.iter().any(|b| b.name == &text[r.clone()]) || self.refs.contains_key(&text[r.clone()])
            })
        {
            return None;
        }
        for (i, r) in spans.iter().enumerate() {
            let token = &text[r.clone()];
            if self.refs.contains_key(token)
                && (spans.get(i + 1).is_some_and(|next| matches!(&text[next.clone()], "." | "["))
                    || text.contains(")."))
            {
                return None;
            }
            if member(text, r) {
                continue;
            }
            if self.buffers.iter().any(|b| b.name == token) {
                if let Some(open) = spans.get(i + 1).filter(|r| &text[(*r).clone()] == "[") {
                    let mut j = i + 2;
                    while j < spans.len() && &text[spans[j].clone()] != "]" {
                        j += 1;
                    }
                    let close = spans.get(j)?;
                    if spans.get(j + 1).is_some_and(|next| matches!(&text[next.clone()], "." | "["))
                        || text.contains(").")
                    {
                        return None;
                    }
                    let expr = &text[r.start..close.end];
                    let key = self.key(expr)?;
                    self.direct_read(&key);
                    if state.get(&key).is_some_and(private) {
                        return None;
                    }
                    let _ = open;
                } else {
                    return None;
                }
            }
            if let Some(key) = self.key(token) {
                self.direct_read(&key);
                if state.get(&key).is_some_and(private) {
                    return None;
                }
            }
        }
        // Handle embedded memory reads for their observed Mod/Ref ranges. Never invoke nested calls twice:
        // only outermost calls participate, in textual evaluation order.
        let all = calls(text);
        let mut covered = 0;
        for call in all {
            if call.range.start < covered {
                continue;
            }
            let value = self.evaluate(&text[call.range.clone()], state)?;
            if private(&value) {
                return None;
            }
            covered = call.range.end;
        }
        Some(opaque())
    }
    fn transfer(&mut self, index: usize, state: &mut State) -> Option<()> {
        let line = &self.lines[index];
        let text = line.trim();
        if self.buffers.iter().any(|b| b.declaration == index || b.aliases.values().any(|(_, i)| *i == index)) {
            return Some(());
        }
        if text.starts_with("//")
            || text.starts_with('[')
            || text.starts_with("public ")
            || text.is_empty()
            || matches!(text, "{" | "}")
            || text.ends_with(':')
            || text.starts_with("goto ")
        {
            return Some(());
        }
        if text.contains("ref") || text.contains("out") || text.contains("in") {
            let spans = tokens(text);
            if spans.iter().any(|r| matches!(&text[r.clone()], "ref" | "out" | "in" | "__makeref")) {
                // Other arrays/ref cells cannot alias these fresh buffers unless a tracked address reaches them.
                if spans.iter().any(|r| {
                    self.buffers.iter().any(|b| b.name == &text[r.clone()]) || self.refs.contains_key(&text[r.clone()])
                }) {
                    return None;
                }
            }
        }
        if let Some((lhs, rhs)) = statement_assignment(text) {
            let value = self.evaluate(rhs, state)?;
            if let Some(key) = self.key(lhs) {
                if self.buffers.iter().any(|b| b.name == lhs) {
                    return None;
                }
                self.direct_write(&key);
                assign(state, key, value);
                return Some(());
            }
            if private(&value) {
                return None;
            }
            self.evaluate(lhs, state)?;
            return Some(());
        }
        let expr = if let Some(t) = text.strip_prefix("if (") {
            t.rsplit_once(") goto ")?.0
        } else if let Some(t) = text.strip_prefix("return ") {
            let v = self.evaluate(t.trim_end_matches(';'), state)?;
            return (!private(&v)).then_some(());
        } else if text == "return;" || text.starts_with("throw ") {
            return Some(());
        } else {
            text.trim_end_matches(';')
        };
        self.evaluate(expr, state)?;
        Some(())
    }
    fn prove(&mut self) -> Option<(Vec<Range<usize>>, Vec<Option<State>>)> {
        let count = self.lines.len();
        if count == 0 {
            return Some((Vec::new(), Vec::new()));
        }
        let mut in_degree = vec![0u32; count];
        for succs in &self.successors {
            for &next in succs {
                in_degree[next] += 1;
            }
        }
        let mut block_of = vec![0usize; count];
        let mut blocks: Vec<Range<usize>> = Vec::new();
        let mut start = 0;
        for i in 1..count {
            let is_leader = in_degree[i] != 1 || self.successors[i - 1].as_slice() != [i];
            if is_leader {
                let bid = blocks.len();
                blocks.push(start..i);
                for slot in &mut block_of[start..i] {
                    *slot = bid;
                }
                start = i;
            }
        }
        let last_bid = blocks.len();
        blocks.push(start..count);
        for slot in &mut block_of[start..count] {
            *slot = last_bid;
        }
        let nblocks = blocks.len();
        let block_succs: Vec<Vec<usize>> = blocks
            .iter()
            .map(|range| self.successors[range.end - 1].iter().map(|&next| block_of[next]).collect())
            .collect();
        let mut input: Vec<Option<State>> = vec![None; nblocks];
        input[0] = Some(State::new());
        let mut queue = VecDeque::from([0usize]);
        let mut queued = vec![false; nblocks];
        queued[0] = true;
        let mut steps = 0usize;
        let limit = count * 64;
        while let Some(b) = queue.pop_front() {
            queued[b] = false;
            steps += blocks[b].len();
            if steps > limit {
                return None;
            }
            let mut state = input[b].clone()?;
            for index in blocks[b].clone() {
                self.transfer(index, &mut state)?;
            }
            for &next_b in &block_succs[b] {
                let mut changed = false;
                if let Some(target) = input[next_b].as_mut() {
                    for (key, value) in target.iter_mut() {
                        if !state.contains_key(key) {
                            changed |= value.insert(EXTERNAL);
                        }
                    }
                    for (key, value) in &state {
                        let into = target.entry(key.clone()).or_insert_with(opaque);
                        let old = into.len();
                        merge(into, value)?;
                        changed |= old != into.len();
                    }
                } else {
                    input[next_b] = Some(state.clone());
                    changed = true;
                }
                if changed && !queued[next_b] {
                    queued[next_b] = true;
                    queue.push_back(next_b);
                }
            }
        }
        Some((blocks, input))
    }
    fn effects(&mut self, blocks: &[Range<usize>], states: &[Option<State>]) -> Option<Vec<Option<Effects>>> {
        let mut effects = vec![None; self.lines.len()];
        for (range, state) in blocks.iter().zip(states) {
            if let Some(mut state) = state.clone() {
                // Record once using the converged input state. Recording during the worklist
                // would mistake an early singleton pointer for a definite final destination.
                for index in range.clone() {
                    self.recording = Some(Effects::default());
                    self.transfer(index, &mut state)?;
                    effects[index] = self.recording.take();
                }
            }
        }
        Some(effects)
    }
    fn direct_uses(&self, text: &str) -> Vec<(String, Range<usize>)> {
        let rhs_start =
            statement_assignment(text).map(|(_, rhs)| rhs.as_ptr() as usize - text.as_ptr() as usize).unwrap_or(0);
        let spans = tokens(text);
        let mut result = Vec::new();
        for (i, span) in spans.iter().enumerate() {
            if span.start < rhs_start || member(text, span) {
                continue;
            }
            if let Some(&(b, cell_index)) = self.refs.get(&text[span.clone()]) {
                result.push((cell(b, cell_index), span.clone()));
            } else if self.buffers.iter().any(|b| b.name == &text[span.clone()])
                && spans.get(i + 1).is_some_and(|s| &text[s.clone()] == "[")
            {
                let mut end = i + 2;
                while end < spans.len() && &text[spans[end].clone()] != "]" {
                    end += 1;
                }
                if let Some(close) = spans.get(end) {
                    if let Some((b, cell_index)) = self.indexed(&text[span.start..close.end]) {
                        result.push((cell(b, cell_index), span.start..close.end));
                    }
                }
            }
        }
        result
    }
    fn cleanup_stack_traffic(&self, mut output: Vec<String>, mut effects: Vec<Option<Effects>>) -> Vec<String> {
        let candidates: HashSet<_> = self
            .buffers
            .iter()
            .enumerate()
            .filter(|(_, b)| b.name == "stack")
            .flat_map(|(b, buffer)| {
                buffer.aliases.keys().filter(move |&&i| self.observed[b][i]).map(move |&i| cell(b, i))
            })
            .collect();
        if candidates.is_empty() {
            return output;
        }
        let immutable = immutable_values(&output);
        let atom = |text: &str| number(text).is_some() || text == "default" || immutable.contains(text);
        let Some(available) = self.available_copies(&output, &effects, &candidates, &immutable) else {
            return output;
        };
        let mut deletable = vec![None; output.len()];
        for (index, line) in output.iter_mut().enumerate() {
            let Some(effect) = &mut effects[index] else {
                continue;
            };
            let ordinary_lhs = statement_assignment(line).is_none_or(|(lhs, _)| self.key(lhs).is_some());
            // A single textual declaration can execute again on a backedge. Never replace a
            // read in that declaration with the variable being (re)initialized.
            let assigned = statement_assignment(line).map(|(lhs, _)| lhs);
            // Memory writes within an expression can precede another argument's read. Keeping
            // that entire line intact avoids assuming an evaluation order for such expressions.
            if effect.memory_writes.is_empty() && ordinary_lhs {
                let mut edits = Vec::new();
                for (key, range) in self.direct_uses(line) {
                    if let Some(value) = available[index].get(&key).filter(|value| assigned != Some(value.as_str())) {
                        edits.push((range, value.clone()));
                        effect.direct_reads.remove(&key);
                    }
                }
                for (range, value) in edits.into_iter().rev() {
                    line.replace_range(range, &value);
                }
            }
            if let Some((lhs, rhs)) = statement_assignment(line) {
                if let Some(key) = self.key(lhs).filter(|key| candidates.contains(key)) {
                    if atom(rhs) {
                        deletable[index] = Some(key);
                    }
                }
            }
        }

        // Only plain copies of immutable VmValues/constants are removable. Memory calls,
        // barriers, address creation, and every potentially effectful RHS stay in place.
        let mut key_ids: HashMap<&str, usize> = HashMap::new();
        fn intern<'a>(key_ids: &mut HashMap<&'a str, usize>, k: &'a str) {
            let next_id = key_ids.len();
            key_ids.entry(k).or_insert(next_id);
        }
        for d in deletable.iter().flatten() {
            intern(&mut key_ids, d.as_str());
        }
        for eff in effects.iter().flatten() {
            for k in &eff.kills {
                intern(&mut key_ids, k.as_str());
            }
            for k in &eff.direct_reads {
                intern(&mut key_ids, k.as_str());
            }
            for k in &eff.memory_reads {
                intern(&mut key_ids, k.as_str());
            }
        }
        let nkeys = key_ids.len();
        let words = nkeys.div_ceil(64).max(1);
        let del_id: Vec<Option<usize>> = deletable.iter().map(|d| d.as_deref().map(|k| key_ids[k])).collect();
        let mut kill_bits = vec![vec![0u64; words]; output.len()];
        let mut read_bits = vec![vec![0u64; words]; output.len()];
        for (i, eff) in effects.iter().enumerate() {
            let Some(eff) = eff else { continue };
            for k in &eff.kills {
                let id = key_ids[k.as_str()];
                kill_bits[i][id / 64] |= 1u64 << (id % 64);
            }
            for k in eff.direct_reads.iter().chain(&eff.memory_reads) {
                let id = key_ids[k.as_str()];
                read_bits[i][id / 64] |= 1u64 << (id % 64);
            }
        }
        let mut predecessors = vec![Vec::new(); output.len()];
        for (index, succs) in self.successors.iter().enumerate() {
            for &succ in succs {
                predecessors[succ].push(index);
            }
        }
        let mut live = vec![vec![0u64; words]; output.len()];
        let mut dead = vec![false; output.len()];
        let mut queue: VecDeque<usize> = (0..output.len()).rev().filter(|&i| effects[i].is_some()).collect();
        let mut queued = vec![false; output.len()];
        for &i in &queue {
            queued[i] = true;
        }
        let mut next_buf = vec![0u64; words];
        let mut pops = 0usize;
        let max_pops = output.len().max(1) * 256;
        while let Some(index) = queue.pop_front() {
            queued[index] = false;
            pops += 1;
            if pops > max_pops {
                // Copy substitution is already valid, but a nonconvergent liveness result
                // must not remove anything.
                return output;
            }
            next_buf.fill(0);
            for &successor in &self.successors[index] {
                for w in 0..words {
                    next_buf[w] |= live[successor][w];
                }
            }
            let is_dead = del_id[index].is_some_and(|id| (next_buf[id / 64] & (1u64 << (id % 64))) == 0);
            dead[index] = is_dead;
            for w in 0..words {
                next_buf[w] &= !kill_bits[index][w];
                if !is_dead {
                    next_buf[w] |= read_bits[index][w];
                }
            }
            if next_buf != live[index] {
                live[index].copy_from_slice(&next_buf);
                for &pred in &predecessors[index] {
                    if effects[pred].is_some() && !queued[pred] {
                        queued[pred] = true;
                        queue.push_back(pred);
                    }
                }
            }
        }
        output.into_iter().enumerate().filter_map(|(i, line)| (!dead[i]).then_some(line)).collect()
    }
    /// Must-copy facts over the already proven CFG. Empty initial facts deliberately lose
    /// loop invariants that cannot be established without assuming the invariant itself.
    /// Rewriting happens only after convergence, never from a provisional predecessor state.
    fn available_copies(
        &self,
        lines: &[String],
        effects: &[Option<Effects>],
        candidates: &HashSet<String>,
        immutable: &HashSet<String>,
    ) -> Option<Vec<HashMap<String, String>>> {
        let mut predecessors = vec![Vec::new(); lines.len()];
        for (index, successors) in self.successors.iter().enumerate() {
            if effects[index].is_some() {
                for &next in successors {
                    predecessors[next].push(index);
                }
            }
        }
        let generated: Vec<_> = lines
            .iter()
            .map(|line| {
                let (lhs, rhs) = statement_assignment(line)?;
                let key = self.key(lhs).filter(|key| candidates.contains(key))?;
                let value = if immutable.contains(rhs) {
                    rhs.to_string()
                } else if number(rhs).is_some() || rhs == "default" {
                    format!("((VmValue){rhs})")
                } else {
                    return None;
                };
                Some((key, value))
            })
            .collect();
        let mut inputs = vec![HashMap::<String, String>::new(); lines.len()];
        let mut outputs = inputs.clone();
        let mut queue: VecDeque<_> = (0..lines.len()).filter(|&i| effects[i].is_some()).collect();
        let mut queued: HashSet<_> = queue.iter().copied().collect();
        let mut iterations = 0;
        while let Some(index) = queue.pop_front() {
            queued.remove(&index);
            iterations += 1;
            if iterations > lines.len().max(1) * 64 {
                return None;
            }
            let effect = effects[index].as_ref()?;
            let mut incoming = HashMap::new();
            if index != 0 {
                if let Some((&first, rest)) = predecessors[index].split_first() {
                    incoming = outputs[first].clone();
                    incoming.retain(|key, value| rest.iter().all(|&p| outputs[p].get(key) == Some(value)));
                }
            }
            inputs[index] = incoming.clone();
            // Scope boundaries are barriers even though braces have no memory effects.
            // This avoids introducing a reference to a source local outside its scope.
            if matches!(lines[index].trim(), "{" | "}") {
                incoming.clear();
            }
            let assigned = statement_assignment(&lines[index]).map(|(lhs, _)| lhs);
            incoming.retain(|key, value| !effect.writes.contains(key) && assigned != Some(value.as_str()));
            if let Some((key, value)) = &generated[index] {
                incoming.insert(key.clone(), value.clone());
            }
            if incoming != outputs[index] {
                outputs[index] = incoming;
                for &next in &self.successors[index] {
                    if effects[next].is_some() && queued.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
        Some(inputs)
    }
    fn rewrite(&self) -> Option<Vec<String>> {
        let mut output = self.lines.to_vec();
        let mut names = HashMap::new();
        for (b, buffer) in self.buffers.iter().enumerate() {
            for (&i, (name, line)) in &buffer.aliases {
                if !self.observed[b][i] {
                    names.insert((b, i), name.clone());
                    let indent = &output[*line][..output[*line].len() - output[*line].trim_start().len()];
                    output[*line] = format!("{indent}VmValue {name} = default;");
                }
            }
        }
        for (index, line) in output.iter_mut().enumerate() {
            if self.buffers.iter().any(|b| b.declaration == index || b.aliases.values().any(|(_, i)| *i == index)) {
                continue;
            }
            let spans = tokens(line);
            let mut edits = Vec::new();
            for (i, r) in spans.iter().enumerate() {
                if member(line, r) {
                    continue;
                }
                if self.buffers.iter().any(|b| b.name == &line[r.clone()])
                    && spans.get(i + 1).is_some_and(|s| &line[s.clone()] == "[")
                {
                    let mut j = i + 2;
                    while j < spans.len() && &line[spans[j].clone()] != "]" {
                        j += 1;
                    }
                    let close = spans.get(j)?;
                    let key = self.indexed(&line[r.start..close.end])?;
                    if let Some(name) = names.get(&key) {
                        edits.push((r.start..close.end, name.clone()));
                    }
                }
            }
            for (range, name) in edits.into_iter().rev() {
                line.replace_range(range, &name);
            }
        }
        Some(output)
    }
}

fn immutable_values(lines: &[String]) -> HashSet<String> {
    let mut counts = HashMap::<String, usize>::new();
    let mut names = HashSet::new();
    for line in lines {
        if let Some((lhs, _)) = statement_assignment(line) {
            if identifier(lhs) {
                *counts.entry(lhs.to_string()).or_default() += 1;
                if line.trim().starts_with("VmValue ") {
                    names.insert(lhs.to_string());
                }
            }
        }
    }
    names.retain(|name| counts.get(name) == Some(&1));
    for line in lines {
        let spans = tokens(line);
        let exposed_or_incremented =
            spans.iter().any(|r| matches!(&line[r.clone()], "ref" | "out" | "in" | "__makeref"))
                || spans
                    .windows(2)
                    .any(|pair| matches!((&line[pair[0].clone()], &line[pair[1].clone()]), ("+", "+") | ("-", "-")));
        let first_equal = spans.iter().find(|r| &line[(*r).clone()] == "=").map(|r| r.start);
        for (i, span) in spans.iter().enumerate() {
            let name = &line[span.clone()];
            if !names.contains(name) || member(line, span) {
                continue;
            }
            let previous = i.checked_sub(1).map(|j| &line[spans[j].clone()]);
            let next = spans.get(i + 1).map(|r| &line[r.clone()]);
            let after = spans.get(i + 2).map(|r| &line[r.clone()]);
            if exposed_or_incremented
                || matches!(previous, Some("ref" | "out" | "in" | "&"))
                || matches!(next, Some("." | "["))
                || (matches!(next, Some("+" | "-" | "*" | "/" | "%" | "&" | "|" | "^"))
                    && matches!(after, Some("=" | "+" | "-")))
                || (matches!(previous, Some("+" | "-")) && i >= 2 && &line[spans[i - 2].clone()] == previous.unwrap())
                || (next == Some("=")
                    && after != Some("=")
                    && statement_assignment(line).is_none_or(|(lhs, _)| lhs != name))
                || (first_equal.is_some_and(|at| span.start < at)
                    && statement_assignment(line).is_none_or(|(lhs, _)| lhs != name))
                || line.contains(").")
            {
                names.remove(name);
            }
        }
    }
    names
}

pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    recover_with_effects(lines, &[])
}

/// Effect summaries must be supplied only for executable-verified wrapper identities. Unknown
/// names/arities retain the same escape behavior as recover(); summaries never change emitted calls.
pub(super) fn recover_with_effects(lines: Vec<String>, native_effects: &[NativeOutputEffect]) -> Vec<String> {
    let Some(mut model) = Model::new(&lines, native_effects) else {
        return lines;
    };
    let Some((blocks, states)) = model.prove() else {
        return lines;
    };
    let Some(effects) = model.effects(&blocks, &states) else {
        return lines;
    };
    let Some(output) = model.rewrite() else {
        return lines;
    };
    model.cleanup_stack_traffic(output, effects)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(body: &str) -> String {
        let mut s = "VmValue[] locals = new VmValue[6];\nVmValue[] stack = new VmValue[8];\n".to_owned();
        for i in 0..6 {
            s.push_str(&format!("ref VmValue local_{i} = ref locals[{i}];\n"));
        }
        for i in 0..8 {
            s.push_str(&format!("ref VmValue slot_{i} = ref stack[{i}];\n"));
        }
        s.push_str(body);
        s
    }
    fn run(s: &str) -> String {
        recover(s.lines().map(str::to_owned).collect()).join("\n")
    }
    const CONSTRUCT:&str="locals[0] = n;\nstack[0] = n;\nstack[1] = 0x1122334455667788UL;\nArray.Copy(stack, 1, stack, 1 + 2, 1);\nArray.Clear(stack, 1, 1);\nstack[2] = Vm.Address(stack, 1);\nlocals[2] = stack[2];\nstore_ref(locals[2], 0, stack[3]);\nlocals[1] = stack[1];\nreturn as_u64(locals[0]) + as_u64(locals[1]);";
    const FRAME_SPILL:&str="locals[0] = n;\nstack[1] = Vm.Address(locals, 2);\nVm.Intrinsic(\"clear_bytes\", 0, stack[1], 16);\nVmValue v_0 = stack[1];\nstore_i32(v_0, 8, Effect(locals[0]));\nreturn as_u64(locals[0]) + as_u64(locals[3]);";
    const MIXED_ESCAPE:&str="VmValue[] external = new VmValue[3];\nlocals[0] = n;\nlocals[1] = 1;\nstack[2] = Vm.Address(locals, 0);\nVmValue v_0 = 0;\nif (n >= 0) goto L_private;\nv_0 = Vm.Address(external, 0);\ngoto L_join;\nL_private:\nv_0 = Vm.Address(stack, 2);\nL_join:\nstore_ref(v_0, 0, 0);\nif (n >= 0) goto L_done;\nNativeNeighbor(stack[2]);\nL_done:\nreturn locals[1];";
    #[test]
    fn preserves_constructor_barrier_and_exact_observed_cells() {
        let code = source(CONSTRUCT);
        let out = run(&code);
        assert!(out.contains("VmValue slot_2 = default;"), "{out}");
        assert!(out.contains("VmValue local_2 = default;"));
        assert!(out.contains("ref VmValue slot_1 = ref stack[1];"));
        assert!(out.contains("ref VmValue slot_3 = ref stack[3];"));
        assert!(out.contains("Array.Copy(stack, 1, stack, 1 + 2, 1);"));
        assert!(out.contains("store_ref(local_2, 0, stack[3]);"));
    }
    #[test]
    fn tracks_private_pointer_spills_across_both_arrays() {
        let out = run(&source(FRAME_SPILL));
        assert!(out.contains("VmValue slot_1 = default;"));
        assert!(out.contains("VmValue local_0 = default;"));
        assert!(out.contains("ref VmValue local_2 = ref locals[2];"));
        assert!(out.contains("ref VmValue local_3 = ref locals[3];"));
    }
    #[test]
    fn mixed_private_external_alias_does_not_kill_maybe_live_pointer() {
        let code = source(MIXED_ESCAPE);
        assert_eq!(run(&code), code);
    }
    #[test]
    fn escaping_pointers_unknown_arithmetic_refs_and_dynamic_accesses_refuse() {
        for body in [
            "stack[0] = Vm.Address(locals, 1);\nNativeNeighbor(stack[0]);\nreturn 0;",
            "stack[0] = Vm.Address(stack, 1);\nreturn stack[0];",
            "stack[0] = Vm.Address(locals, 1);\nstore_ref(other,0,stack[0]);\nreturn 0;",
            "stack[0] = Vm.Address(locals, 1);\nVm.Intrinsic(\"copy_bytes\",0,other,Vm.Address(stack,0),8);\nreturn 0;",
            "stack[0] = Vm.Address(stack, 1);\nstack[1] = as_u64(stack[0]) + 8UL;\nreturn 0;",
            "store_i32(Vm.Address(stack,1),n,1);\nreturn 0;",
            "NativeNeighbor(&local_0);\nreturn 0;",
            "NativeNeighbor(ref (locals[0]));\nreturn 0;",
            "ref VmValue outside = ref other[0];\noutside = Vm.Address(stack,0);\nreturn 0;",
            "VmValue v_0 = stack[n];\nreturn v_0;",
            "Unresolved(1);\nreturn 0;",
            "VmValue[] clone = locals.Clone();\nNativeValue(clone[0]);\nreturn 0;",
            "locals.CopyTo(other,0);\nreturn 0;",
            "slot_0.SomeMethod();\nreturn 0;",
            "stack[0].SomeMethod();\nreturn 0;",
            "(slot_0).SomeMethod();\nreturn 0;",
            "stack[0] = Vm.Address(locals,0);\nstack[0].SomeMethod();\nreturn 0;",
            "VmValue p = Vm.Address(locals,0);\np.SomeMethod();\nreturn 0;",
            "VmValue p = Vm.Address(locals,0);\nVmValue q = byte_offset(other,p);\nreturn 0;",
        ] {
            let code = source(body);
            assert_eq!(run(&code), code, "{body}");
        }
    }
    #[test]
    fn array_copy_of_a_pointer_keeps_its_origin_and_escape_detection() {
        let code=source("stack[0] = Vm.Address(locals, 1);\nArray.Copy(stack,0,stack,2,1);\nNativeNeighbor(stack[2]);\nreturn locals[2];");
        assert_eq!(run(&code), code);
        let code=source("stack[0] = Vm.Address(locals, 1);\nArray.Copy(stack,0,stack,2,1);\nstore_ref(stack[2],0,3);\nreturn locals[1];");
        let out = run(&code);
        assert!(out.contains("ref VmValue local_1"));
        assert!(out.contains("VmValue local_0 = default;"));
    }
    #[test]
    fn mixed_destination_cannot_leak_a_private_pointer_through_the_external_arm() {
        let code=source("VmValue[] heap = new VmValue[1];\nVmValue destination = default;\nlocals[1] = 11;\nVmValue v_frame = Vm.Address(locals,0);\nif (n >= 0) goto L_private;\ndestination = Vm.Address(heap,0);\ngoto L_join;\nL_private:\ndestination = Vm.Address(stack,0);\nL_join:\nstore_ref(destination,0,v_frame);\nNativeNeighbor(heap[0]);\nreturn locals[1];");
        assert_eq!(run(&code), code);
    }
    #[test]
    fn partial_and_misaligned_pointer_representations_refuse() {
        for use_site in [
            "VmValue v_0 = load_i32(Vm.Address(stack,0),0);\nstore_ref(v_0,0,7);",
            "VmValue v_0 = load_u64(Vm.Address(stack,0),1);\nstore_ref(v_0,0,7);",
            "store_i8(Vm.Address(stack,0),0,8);\nstore_ref(stack[0],0,7);",
            "store_i32(Vm.Address(stack,2),0,stack[0]);",
            "stack[1] = 8;\nVm.Intrinsic(\"copy_bytes\",0,Vm.Address(stack,0),Vm.Address(stack,1),1);\nstore_ref(stack[0],0,7);",
        ] { let code=source(&format!("stack[0] = Vm.Address(locals,0);\n{use_site}\nreturn locals[1];"));assert_eq!(run(&code),code,"{use_site}"); }
    }
    fn traffic_cases() -> Vec<&'static str> {
        vec![
            "VmValue value = Effect(n);\nstack[1] = value;\nVmValue saved = stack[1];\nstore_u64(Vm.Address(stack,1),0,23);\nreturn as_u64(saved) + as_u64(stack[1]);",
            "VmValue value = Effect(n);\nstack[1] = value;\nstore_i8(Vm.Address(stack,1),3,0);\nreturn stack[1];",
            "VmValue value = Effect(n);\nstack[1] = value;\nstack[2] = 0x8877665544332211UL;\nstore_i16(byte_offset(Vm.Address(stack,1),7),0,19);\nreturn as_u64(stack[1]) ^ as_u64(stack[2]);",
            "VmValue value = Effect(n);\nstack[1] = value;\nstore_ref(Vm.Address(stack,1),0,13);\nVmValue after = stack[1];\nreturn after;",
            "VmValue value = Effect(n);\nstack[1] = value;\nstack[2] = 17;\nVmValue destination = default;\nif (n < 0) goto L_second;\ndestination = Vm.Address(stack,1);\ngoto L_join;\nL_second:\ndestination = Vm.Address(stack,2);\nL_join:\nstore_ref(destination,0,23);\nreturn as_u64(stack[1]) ^ as_u64(stack[2]);",
            "VmValue[] heap = new VmValue[1];\nVmValue value = Effect(n);\nstack[1] = value;\nVmValue destination = default;\nif (n < 0) goto L_external;\ndestination = Vm.Address(stack,1);\ngoto L_join;\nL_external:\ndestination = Vm.Address(heap,0);\nL_join:\nstore_ref(destination,0,23);\nreturn as_u64(stack[1]) ^ as_u64(heap[0]);",
            "VmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_join;\nstack[1] = 11;\nL_join:\nreturn load_u64(Vm.Address(stack,1),0);",
            "stack[1] = 1;\nlocals[0] = 0;\nL_loop:\nVmValue current = load_u64(Vm.Address(stack,1),0);\nNativeValue(current);\nVmValue next = as_u64(current) + 1UL;\nstack[1] = next;\nlocals[0] = as_u64(locals[0]) + 1UL;\nif (as_u64(locals[0]) < 3UL) goto L_loop;\nreturn stack[1];",
            "VmValue value = Effect(n);\nstack[1] = value;\nstack[2] = 13;\nArray.Copy(stack,1,stack,2,2);\nreturn as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]);",
            "VmValue value = Effect(n);\nstack[1] = value;\nVmValue before = stack[1];\nArray.Clear(stack,1,1);\nreturn as_u64(before) + as_u64(stack[1]);",
            "stack[1] = Effect(n);\nstore_ref(Vm.Address(stack,1),0,17);\nreturn stack[1];",
            "VmValue value = Effect(n);\nstack[1] = value;\nVmValue check = ThrowIfNegative(n);\nstore_ref(Vm.Address(stack,1),0,17);\nreturn as_u64(stack[1]) + as_u64(check);",
            "VmValue value = Effect(n);\nstack[1] = value;\nNativeValue(load_u64(Vm.Address(stack,1),0));\nreturn 0;",
            "VmValue value = 1;\nstack[1] = value;\nVmValue before = stack[1];\nMutate(ref value);\nNativeValue(load_u64(Vm.Address(stack,1),0));\nreturn before;",
            "VmValue value = Effect(n);\nstack[1] = value;\nVmValue combined = Combine(Vm.Intrinsic(\"clear_bytes\",0,Vm.Address(stack,1),8),stack[1]);\nreturn combined;",
            "store_ref(Vm.Address(stack,1),0,0);\nVmValue value = 1;\nstack[1] = value;\nMutate(ref (value));\nreturn stack[1];",
            "VmValue value = Effect(n);\nstack[1] = value;\n(value) = 91;\nreturn load_u64(Vm.Address(stack,1),0);",
            "VmValue value = Effect(n);\nstack[1] = value;\nVmValue cleared = n < 0 ? Vm.Intrinsic(\"clear_bytes\",0,Vm.Address(stack,1),8) : 0;\nreturn stack[1];",
            "VmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_early;\nArray.Clear(stack,1,1);\nreturn stack[1];\nL_early:\nreturn load_u64(Vm.Address(stack,1),0);",
            "store_ref(Vm.Address(stack,1),0,0);\nstack[1] = 7;\nreturn @slot_1;",
            "store_ref(Vm.Address(stack,1),0,0);\nVmValue value = 1;\nstack[1] = value;\n@value = 91;\nreturn stack[1];",
            "store_ref(Vm.Address(stack,1),0,0);\nstack[1] = 7;\nreturn Overloaded(stack[1]);",
            "store_ref(Vm.Address(stack,1),0,0);\nstack[1] = default;\nreturn Overloaded(stack[1]);",
        ]
    }
    #[test]
    fn scoped_values_remove_dead_copies_but_keep_observable_partial_writes() {
        let cases = traffic_cases();
        let replaced = run(&source(cases[0]));
        assert!(!replaced.contains("stack[1] = value;"), "{replaced}");
        assert!(replaced.contains("VmValue saved = value;"));
        assert!(replaced.contains("store_u64(Vm.Address(stack,1),0,23);"));
        let partial = run(&source(cases[1]));
        assert!(partial.contains("stack[1] = value;"), "{partial}");
        assert!(partial.contains("return stack[1];"));
        let mixed = run(&source(cases[4]));
        assert!(mixed.contains("stack[1] = value;"));
        assert!(mixed.contains("stack[2] = 17;"));
        let side_effect = run(&source(cases[10]));
        assert!(side_effect.contains("stack[1] = Effect(n);"));
        let by_ref = run(&source(cases[13]));
        assert!(by_ref.contains("VmValue before = stack[1];"));
        let nested = run(&source(cases[14]));
        assert!(nested.contains("Combine(Vm.Intrinsic(\"clear_bytes\",0,Vm.Address(stack,1),8),stack[1])"));
        assert!(
            run(&source(cases[3])).contains("stack[1] = value;"),
            "Reference barriers retain previous destination bits"
        );
        assert!(run(&source(cases[15])).contains("return stack[1];"));
        assert!(run(&source(cases[16])).contains("stack[1] = value;"));
        assert_eq!(run(&source(cases[17])), source(cases[17]));
        assert_eq!(run(&source(cases[19])), source(cases[19]));
        assert_eq!(run(&source(cases[20])), source(cases[20]));
        assert!(run(&source(cases[21])).contains("Overloaded(((VmValue)7))"));
        assert!(run(&source(cases[22])).contains("Overloaded(((VmValue)default))"));
    }
    fn cfg_copy_cases() -> Vec<&'static str> {
        vec![
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_read;\nreturn 17;\nL_read:\nVmValue selected = stack[1];\nreturn selected;",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nif (n < 0) goto L_second;\nstack[1] = value;\ngoto L_join;\nL_second:\nstack[1] = value;\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue left = Effect(n);\nVmValue right = Effect(17);\nif (n < 0) goto L_second;\nstack[1] = left;\ngoto L_join;\nL_second:\nstack[1] = right;\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,19);\nVmValue value = Effect(n);\nif (n < 0) goto L_join;\nstack[1] = value;\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nlocals[0] = 0;\nL_again:\nif (as_u64(locals[0]) == 2UL) goto L_done;\nlocals[0] = as_u64(locals[0])+1UL;\nstack[1] = 17;\ngoto L_again;\nL_done:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nlocals[0] = 0;\nL_again:\nVmValue value = Effect(locals[0]);\nif (as_u64(locals[0]) != 0UL) goto L_done;\nstack[1] = value;\nlocals[0] = 1;\ngoto L_again;\nL_done:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_join;\nstore_i8(Vm.Address(stack,1),0,23);\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nstack[2] = 37;\nif (n < 0) goto L_join;\nArray.Copy(stack,2,stack,1,1);\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nstack[2] = 37;\nif (n < 0) goto L_join;\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(stack,1),Vm.Address(stack,2),8);\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = as_u64(n) ^ 0x8000000100000000UL;\nstack[1] = value;\nif (as_u64(value) > 3UL) goto L_wide;\nreturn Overloaded(stack[1]);\nL_wide:\nreturn Overloaded(stack[1]);",
            "store_u64(Vm.Address(stack,1),0,0);\nif (n < 0) goto L_other;\nstack[1] = 0xFFFFFFFF00000001UL;\ngoto L_join;\nL_other:\nstack[1] = 0xFFFFFFFF00000001UL;\nL_join:\nreturn Overloaded(stack[1]);",
            "store_u64(Vm.Address(stack,1),0,0);\nstack[1] = Effect(n);\nif (n < 0) goto L_join;\nNativeValue(17);\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_sink;\nreturn stack[1];\nL_sink:\nGetSink(n).Value = stack[1];\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\n{\nVmValue inner = Effect(n);\nstack[1] = inner;\n}\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_mutate;\nreturn stack[1];\nL_mutate:\nMutate(ref (value));\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_read;\nreturn stack[1];\nL_read:\nVmValue copy = stack[1];\nNativeValue(load_u64(Vm.Address(stack,1),0));\nreturn copy;",
        ]
    }
    #[test]
    fn cfg_copy_facts_require_identical_predecessors_and_preserve_source_lifetimes() {
        let cases = cfg_copy_cases();
        let single = run(&source(cases[0]));
        assert!(single.contains("VmValue selected = value;"), "{single}");
        assert!(!single.contains("stack[1] = value;"));
        let matching = run(&source(cases[1]));
        assert!(matching.contains("return value;"), "{matching}");
        assert!(!matching.contains("stack[1] = value;"));
        for &i in &[2, 3, 4, 5, 6, 7, 8, 11, 13, 14] {
            assert!(run(&source(cases[i])).contains("return stack[1];"), "case {i}");
        }
        assert!(run(&source(cases[9])).contains("Overloaded(value)"));
        assert!(run(&source(cases[10])).contains("Overloaded(((VmValue)0xFFFFFFFF00000001UL))"));
        assert!(run(&source(cases[12])).contains("GetSink(n).Value = stack[1];"));
        assert!(run(&source(cases[15])).contains("stack[1] = value;"), "memory read keeps stored bits");
    }
    #[test]
    fn cfg_copy_facts_are_invalidated_by_optional_native_writes() {
        let input = source("store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_join;\nNatives.Placement(n,0,Vm.Address(stack,1),Vm.Address(stack,3));\nL_join:\nreturn stack[1];");
        let output = run_native(&input);
        assert!(output.contains("stack[1] = value;"));
        assert!(output.contains("return stack[1];"));
    }
    fn native_effects() -> Vec<NativeOutputEffect> {
        vec![
            NativeOutputEffect::two_optional_16_byte_outputs("Natives.Placement".into(), 4).unwrap(),
            NativeOutputEffect::one_optional_160_byte_output("Natives.Record160".into(), 2).unwrap(),
        ]
    }
    fn run_native(source: &str) -> String {
        recover_with_effects(source.lines().map(str::to_owned).collect(), &native_effects()).join("\n")
    }
    fn native_cases() -> Vec<&'static str> {
        vec![
            "locals[0] = n;\nlocals[1] = 11;\nlocals[2] = 22;\nlocals[3] = 33;\nlocals[4] = 44;\nVmValue success = Natives.Placement(n, 17, Vm.Address(locals,1), Vm.Address(locals,3));\nreturn as_u64(locals[0]) ^ as_u64(locals[1]) ^ as_u64(locals[2]) ^ as_u64(locals[3]) ^ as_u64(locals[4]) ^ as_u64(success);",
            "stack[1] = 11;\nstack[2] = 22;\nstack[3] = 33;\nstack[4] = 44;\nVmValue before = stack[1];\nNatives.Placement(n, 17, Vm.Address(stack,1), Vm.Address(stack,3));\nreturn as_u64(before) ^ as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]) ^ as_u64(stack[4]);",
            "stack[2] = 11;\nstack[3] = 22;\nNatives.Placement(n, 17, Vm.Address(stack,2), Vm.Address(stack,2));\nreturn as_u64(stack[2]) ^ as_u64(stack[3]);",
            "stack[1] = 11;\nstack[2] = 22;\nstack[3] = 33;\nNatives.Placement(n, 17, Vm.Address(stack,1), Vm.Address(stack,2));\nreturn as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]);",
            "stack[0] = 0x1122334455667788UL;\nstack[1] = 0x9988776655443322UL;\nstack[2] = 99;\nstack[3] = 88;\nstack[4] = 77;\nstack[5] = 66;\nNatives.Placement(n, 17, byte_offset(Vm.Address(stack,0),1), byte_offset(Vm.Address(stack,3),7));\nreturn as_u64(stack[0]) ^ as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]) ^ as_u64(stack[4]) ^ as_u64(stack[5]);",
            "locals[1] = 10;\nstack[0] = Vm.Address(locals,1);\nNatives.Placement(n, 17, byte_offset(Vm.Address(stack,0),1), Vm.Address(stack,4));\nreturn as_u64(stack[0]) ^ as_u64(locals[1]);",
            "locals[1] = 10;\nlocals[2] = 20;\nstack[1] = Vm.Address(locals,1);\nNatives.Placement(n, 17, Vm.Address(stack,1), Vm.Address(stack,3));\nNativeNeighbor(stack[1]);\nreturn locals[2];",
            "locals[1] = 10;\nstack[1] = Vm.Address(locals,1);\nNatives.Placement(n, 17, Vm.Address(stack,1), Vm.Address(stack,3));\nstore_ref(stack[1],0,3);\nreturn locals[1];",
            "VmValue[] heap = new VmValue[3];\nVmValue destination = default;\nstack[1] = 11;\nstack[2] = 22;\nheap[0] = 33;\nheap[1] = 44;\nif (n < 0) goto L_external;\ndestination = Vm.Address(stack,1);\ngoto L_call;\nL_external:\ndestination = Vm.Address(heap,0);\nL_call:\nNatives.Placement(n,17,destination,Vm.Address(stack,3));\nreturn as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(heap[0]) ^ as_u64(heap[1]);",
            "VmValue destination = default;\nstack[1] = 11;\nstack[2] = 22;\nstack[3] = 33;\nif (n < 0) goto L_second;\ndestination = Vm.Address(stack,1);\ngoto L_call;\nL_second:\ndestination = Vm.Address(stack,2);\nL_call:\nNatives.Placement(n,17,destination,Vm.Address(stack,4));\nreturn as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]);",
            "locals[0] = 0;\nlocals[2] = 11;\nlocals[3] = 22;\nlocals[4] = 33;\nlocals[5] = 44;\nL_loop:\nVmValue key = as_u64(n) + as_u64(locals[0]);\nNatives.Placement(key,17,Vm.Address(locals,2),Vm.Address(locals,4));\nlocals[0] = as_u64(locals[0]) + 1UL;\nif (as_u64(locals[0]) < 3UL) goto L_loop;\nreturn as_u64(locals[2]) ^ as_u64(locals[3]) ^ as_u64(locals[4]) ^ as_u64(locals[5]);",
            "stack[1] = 11;\nstack[3] = 33;\nNatives.Placement(n,17,Vm.Address(stack,1),Vm.Address(stack,3));\nVmValue saved = stack[1];\nstore_ref(Vm.Address(stack,1),0,55);\nNatives.Placement(as_u64(n)+1UL,17,Vm.Address(stack,3),Vm.Address(stack,1));\nreturn as_u64(saved) ^ as_u64(stack[1]) ^ as_u64(stack[3]);",
            "locals[3] = 11;\nlocals[4] = 22;\nstack[1] = Vm.Address(locals,3);\nNatives.Placement(n,17,Vm.Address(stack,1),stack[1]);\nreturn as_u64(locals[3]) ^ as_u64(locals[4]);",
            "stack[1] = 11;\nstack[3] = 33;\nVmValue combined = Combine(Natives.Placement(n,17,Vm.Address(stack,1),Vm.Address(stack,3)),stack[1]);\nreturn combined;",
            "stack[1] = 11;\nstack[3] = 33;\nNatives.Placement(ThrowIfNegative(n),Effect(17),Vm.Address(stack,1),Vm.Address(stack,3));\nreturn as_u64(stack[1]) ^ as_u64(stack[3]);",
            "locals[1] = n;\nNatives.Placement(Vm.Address(locals,1),17,Vm.Address(stack,1),Vm.Address(stack,3));\nreturn locals[1];",
            "locals[1] = n;\nNatives.Unknown(n,17,Vm.Address(stack,1),Vm.Address(stack,3));\nreturn locals[1];",
            "locals[1] = n;\nNativeNeighbor(Vm.Address(locals,1));\nNatives.Placement(n,17,Vm.Address(stack,1),Vm.Address(stack,3));\nreturn locals[1];",
            "locals[1] = n;\nNatives.Placement(n,17,Vm.Address(locals,5),Vm.Address(stack,3));\nreturn locals[1];",
            "stack[1] = 11;\nstack[3] = 33;\nNatives.Placement(Natives.Placement(n,17,Vm.Address(stack,1),Vm.Address(stack,3)),17,Vm.Address(stack,3),Vm.Address(stack,1));\nreturn as_u64(stack[1]) ^ as_u64(stack[3]);",
            "locals[1] = 11;\nstack[1] = Vm.Address(locals,1);\nNatives.Placement(n,17,Vm.Address(stack,1),Vm.Address(stack,3));\nVmValue[] heap = new VmValue[1];\nstore_ref(Vm.Address(heap,0),0,stack[1]);\nNativeNeighbor(heap[0]);\nreturn locals[1];",
        ]
    }
    #[test]
    fn native_summary_is_opt_in_and_matches_qualified_name_and_arity_only() {
        let code = source(native_cases()[0]);
        assert_eq!(run(&code), code);
        let clean = run_native(&code);
        assert!(clean.contains("VmValue local_0 = default;"));
        assert!(clean.contains("ref VmValue local_1 = ref locals[1];"));
        assert!(clean.contains("ref VmValue local_4 = ref locals[4];"));
        assert!(clean.contains("VmValue local_5 = default;"));
        assert!(clean.contains("Natives.Placement(n, 17, Vm.Address(locals,1), Vm.Address(locals,3))"));
        for bad in ["Placement", "Other.Placement", "Natives.Placement.Nested", "Natives.@Placement"] {
            assert!(NativeOutputEffect::two_optional_16_byte_outputs(bad.into(), 4).is_none());
        }
        for arity in [0, 3, 5] {
            assert!(NativeOutputEffect::two_optional_16_byte_outputs("Natives.Placement".into(), arity).is_none());
        }
        for changed in [code.replace("Natives.Placement", "Natives.Placement2"), code.replace("n, 17,", "n, 17, 21,")] {
            assert_eq!(run_native(&changed), changed);
        }
    }
    #[test]
    fn large_output_summary_covers_exactly_twenty_optional_cells() {
        let code = source("locals[3] = 11;\nlocals[4] = 22;\nlocals[23] = 33;\nlocals[24] = 44;\nNatives.Record160(n, Vm.Address(locals,4));\nreturn as_u64(locals[3]) ^ as_u64(locals[4]) ^ as_u64(locals[23]) ^ as_u64(locals[24]);").replace("new VmValue[6]", "new VmValue[32]");
        assert_eq!(run(&code), code);
        let lines: Vec<_> = code.lines().map(str::to_owned).collect();
        let summaries = native_effects();
        let mut model = Model::new(&lines, &summaries).unwrap();
        let (blocks, states) = model.prove().unwrap();
        let effects = model.effects(&blocks, &states).unwrap();
        let call = lines.iter().position(|line| line.starts_with("Natives.Record160(")).unwrap();
        let effect = effects[call].as_ref().unwrap();
        assert_eq!(effect.memory_writes.len(), 20);
        assert!(effect.kills.is_empty() && effect.memory_reads.is_empty());
        for index in 4..24 {
            assert!(effect.memory_writes.contains(&cell(0, index)));
        }
        for index in [3, 24] {
            assert!(!effect.memory_writes.contains(&cell(0, index)));
        }
        for arity in [0, 1, 3, 4] {
            assert!(NativeOutputEffect::one_optional_160_byte_output("Natives.Record160".into(), arity).is_none());
        }
        let wrong_key = code.replace("Record160(n,", "Record160(Vm.Address(locals,0),");
        assert_eq!(run_native(&wrong_key), wrong_key);
        let out_of_bounds = code.replace("Vm.Address(locals,4)", "Vm.Address(locals,20)");
        assert_eq!(run_native(&out_of_bounds), out_of_bounds);
    }

    #[test]
    fn private_memmove_is_bounded_overlap_safe_and_remains_observable() {
        let code = source("stack[1] = 11;\nstack[2] = 22;\nstack[3] = 33;\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(stack,2),Vm.Address(stack,1),16);\nreturn as_u64(stack[2]) ^ as_u64(stack[3]);");
        let clean = run(&code);
        assert_ne!(clean, code);
        assert!(clean.contains("Vm.Intrinsic(\"move_bytes\""));
        let out_of_bounds = code.replace(",16);", ",64);");
        assert_eq!(run(&out_of_bounds), out_of_bounds);
        let escaped = code.replace("Vm.Address(stack,2)", "externalPointer");
        // Moving scalar cells to external storage is supported; a private pointer must refuse.
        let escaped = escaped.replace("stack[1] = 11;", "stack[1] = Vm.Address(locals,0);");
        assert_eq!(run(&escaped), escaped);
    }
    #[test]
    fn optional_native_writes_preserve_old_values_and_never_record_kills() {
        let code = source(native_cases()[1]);
        let clean = run_native(&code);
        assert!(clean.contains("stack[1] = 11;"), "{clean}");
        assert!(clean.contains("stack[2] = 22;"));
        assert!(clean.contains("as_u64(stack[1])"));
        let lines: Vec<_> = code.lines().map(str::to_owned).collect();
        let summaries = native_effects();
        let mut model = Model::new(&lines, &summaries).unwrap();
        let (blocks, states) = model.prove().unwrap();
        let effects = model.effects(&blocks, &states).unwrap();
        let call = lines.iter().position(|l| l.starts_with("Natives.Placement")).unwrap();
        let effect = effects[call].as_ref().unwrap();
        assert_eq!(effect.memory_writes.len(), 4);
        assert!(effect.kills.is_empty() && effect.memory_reads.is_empty());
        let old_pointer = source(native_cases()[7]);
        let lines: Vec<_> = old_pointer.lines().map(str::to_owned).collect();
        let mut model = Model::new(&lines, &summaries).unwrap();
        let (blocks, states) = model.prove().unwrap();
        let after = lines.iter().position(|l| l.starts_with("store_ref(stack[1]")).unwrap();
        let block_idx = blocks.iter().position(|r| r.contains(&after)).unwrap();
        let mut state = states[block_idx].clone().unwrap();
        for index in blocks[block_idx].start..after {
            model.transfer(index, &mut state).unwrap();
        }
        let value = state.get(&cell(1, 1)).unwrap();
        assert!(value.contains(&EXTERNAL));
        assert!(value.contains(&Address { buffer: 0, offset: 8 }));
    }
    #[test]
    fn optional_native_outputs_keep_partial_pointer_and_escape_refusals() {
        let cases = native_cases();
        for index in [5, 6, 15, 16, 17, 18, 20] {
            let code = source(cases[index]);
            assert_eq!(run_native(&code), code, "case{index}");
        }
        let unaligned = run_native(&source(cases[4]));
        for index in 0..6 {
            assert!(unaligned.contains(&format!("ref VmValue slot_{index} = ref stack[{index}];")));
        }
        assert!(unaligned.contains("VmValue slot_6 = default;"));
        // A full optional overwrite cannot justify partially reading a possible old pointer.
        let code=source("stack[1] = Vm.Address(locals,1);\nNatives.Placement(n,17,Vm.Address(stack,1),Vm.Address(stack,3));\nreturn load_i32(Vm.Address(stack,1),0);");
        assert_eq!(run_native(&code), code);
    }

    #[test]
    fn compiled_regression_export() {
        let Ok(dir) = std::env::var("SC_STACK_STORAGE_TEST_DIR") else {
            return;
        };
        let mut cases=vec![CONSTRUCT.to_owned(),FRAME_SPILL.to_owned(),MIXED_ESCAPE.to_owned(),
   "locals[0] = n;\nlocals[1] = 0;\nstack[0] = Vm.Address(locals, 2);\nL_loop:\nstore_ref(stack[0],0,Effect(locals[0]));\nlocals[1] = as_u64(locals[1]) + 1UL;\nif (as_u64(locals[1]) < 3UL) goto L_loop;\nreturn as_u64(locals[1]) + as_u64(locals[2]);".into(),
   "locals[0] = n;\nlocals[1] = 1;\nstack[0] = Vm.Address(locals, 0);\nArray.Copy(stack,0,stack,2,1);\nNativeNeighbor(stack[2]);\nreturn locals[1];".into(),
   "locals[0] = n;\nstack[0] = Vm.Address(locals, 1);\nArray.Copy(stack,0,stack,2,1);\nstore_ref(stack[2],0,Effect(locals[0]));\nreturn locals[1];".into(),
   "locals[0] = n;\nstack[0] = 0x1122334455667788UL;\nstack[1] = 0x9988776655443322UL;\nVm.Intrinsic(\"copy_bytes\",0,byte_offset(Vm.Address(stack,0),4),Vm.Address(stack,0),12);\nreturn as_u64(locals[0]) ^ as_u64(stack[0]) ^ as_u64(stack[1]);".into(),
   "locals[0] = n;\nstack[0] = Vm.Address(locals, 1);\nVm.Intrinsic(\"copy_bytes\",0,Vm.Address(stack,2),Vm.Address(stack,0),8);\nstore_ref(stack[2],0,Effect(locals[0]));\nreturn locals[1];".into(),
   "locals[0] = n;\nstack[0] = Vm.Address(locals, 1);\nstack[1] = Vm.Address(locals, 2);\nVmValue v_0 = 0;\nif (n < 0) goto L_second;\nv_0 = stack[0];\ngoto L_join;\nL_second:\nv_0 = stack[1];\nL_join:\nstore_ref(v_0,0,Effect(locals[0]));\nreturn as_u64(locals[1]) ^ as_u64(locals[2]);".into(),
   "stack[0] = Vm.Address(locals, 0);\nArray.Clear(stack,0,1);\nNativeValue(stack[0]);\nreturn n;".into(),
   "stack[0] = Vm.Address(locals, 0);\nlocals[0] = n;\nArray.Copy(locals,0,stack,0,1);\nNativeValue(stack[0]);\nreturn n;".into(),
   "locals[0] = n;\nstack[0] = Vm.Address(locals, 1);\nstore_i16(byte_offset(stack[0],7),0,n);\nreturn as_u64(locals[0]) ^ as_u64(locals[1]) ^ as_u64(locals[2]);".into(),
   "VmValue[] heap = new VmValue[1];\nVmValue destination = default;\nlocals[1] = 11;\nVmValue v_frame = Vm.Address(locals,0);\nif (n >= 0) goto L_private;\ndestination = Vm.Address(heap,0);\ngoto L_join;\nL_private:\ndestination = Vm.Address(stack,0);\nL_join:\nstore_ref(destination,0,v_frame);\nif (n >= 0) goto L_done;\nNativeNeighbor(heap[0]);\nL_done:\nreturn locals[1];".into(),
   "locals[1] = n;\nstack[0] = Vm.Address(locals,0);\nstore_i8(Vm.Address(stack,0),0,8);\nstore_ref(stack[0],0,23);\nreturn locals[1];".into(),
   "locals[1] = n;\nstack[0] = Vm.Address(locals,0);\nstack[1] = 8;\nVm.Intrinsic(\"copy_bytes\",0,Vm.Address(stack,0),Vm.Address(stack,1),1);\nstore_ref(stack[0],0,23);\nreturn locals[1];".into(),
  ];
        cases.extend(traffic_cases().into_iter().map(str::to_string));
        cases.extend(cfg_copy_cases().into_iter().map(str::to_string));
        let without_native_effects = cases.len();
        cases.extend(native_cases().into_iter().map(str::to_owned));
        cases.extend([
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nif (n < 0) goto L_join;\nNatives.Placement(n,0,Vm.Address(stack,1),Vm.Address(stack,3));\nL_join:\nreturn stack[1];",
            "store_u64(Vm.Address(stack,1),0,0);\nVmValue value = Effect(n);\nstack[1] = value;\nVmValue destination = default;\nif (n < 0) goto L_second;\ndestination = Vm.Address(stack,1);\ngoto L_call;\nL_second:\ndestination = Vm.Address(stack,2);\nL_call:\nNatives.Placement(n,0,destination,Vm.Address(stack,4));\nreturn stack[1];",
        ].into_iter().map(str::to_owned));
        let large_native_start = cases.len();
        cases.extend([
            "stack[1] = 11;\nstack[2] = 22;\nstack[3] = 33;\nstack[4] = 44;\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(stack,2),Vm.Address(stack,1),24);\nreturn as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]) ^ as_u64(stack[4]);",
            "stack[1] = 11;\nstack[2] = 22;\nstack[3] = 33;\nstack[4] = 44;\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(stack,1),Vm.Address(stack,2),24);\nreturn as_u64(stack[1]) ^ as_u64(stack[2]) ^ as_u64(stack[3]) ^ as_u64(stack[4]);",
            "stack[1] = 11;\nstack[2] = 22;\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(stack,1),byte_offset(Vm.Address(stack,1),0),16);\nreturn as_u64(stack[1]) ^ as_u64(stack[2]);",
            "locals[1] = 11;\nstack[1] = Vm.Address(locals,1);\nstack[2] = 22;\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(stack,2),Vm.Address(stack,1),8);\nstore_ref(stack[2],0,33);\nreturn locals[1];",
            "locals[1] = 11;\nstack[1] = Vm.Address(locals,1);\nVmValue[] heap = new VmValue[2];\nVm.Intrinsic(\"move_bytes\",0,Vm.Address(heap,0),Vm.Address(stack,1),8);\nNativeNeighbor(heap[0]);\nreturn locals[2];",
            "locals[3] = 11;\nlocals[4] = 22;\nlocals[23] = 33;\nlocals[24] = 44;\nVmValue success = Natives.Record160(n,Vm.Address(locals,4));\nreturn as_u64(locals[3]) ^ as_u64(locals[4]) ^ as_u64(locals[23]) ^ as_u64(locals[24]) ^ as_u64(success);",
            "locals[1] = 10;\nlocals[2] = 20;\nstack[4] = Vm.Address(locals,1);\nNatives.Record160(n,Vm.Address(stack,4));\nNativeNeighbor(stack[4]);\nreturn locals[2];",
            "locals[1] = 10;\nstack[4] = Vm.Address(locals,1);\nNatives.Record160(n,byte_offset(Vm.Address(stack,4),1));\nreturn as_u64(stack[4]) ^ as_u64(locals[1]);",
            "stack[4] = 11;\nstack[5] = 22;\nstack[24] = 33;\nVmValue output = default;\nif (n < 0) goto L_second;\noutput = Vm.Address(stack,4);\ngoto L_call;\nL_second:\noutput = Vm.Address(stack,5);\nL_call:\nNatives.Record160(n,output);\nreturn as_u64(stack[4]) ^ as_u64(stack[5]) ^ as_u64(stack[24]);",
            "locals[1] = 10;\nlocals[2] = 20;\nstack[4] = Vm.Address(locals,1);\nNatives.Record160(n,Vm.Address(stack,4));\nVmValue[] heap = new VmValue[1];\nstore_ref(Vm.Address(heap,0),0,stack[4]);\nNativeNeighbor(heap[0]);\nreturn locals[2];",
            "stack[4] = 11;\nstack[23] = 33;\nNatives.Record160(ThrowIfNegative(n),Vm.Address(stack,4));\nreturn as_u64(stack[4]) ^ as_u64(stack[23]);",
            "locals[4] = 11;\nlocals[23] = 33;\nVmValue before = locals[4];\nNatives.Record160(Effect(n),Vm.Address(locals,4));\nreturn as_u64(before) ^ as_u64(locals[4]) ^ as_u64(locals[23]);",
            "locals[4] = 11;\nlocals[23] = 33;\nlocals[0] = 0;\nL_again:\nNatives.Record160(as_u64(n)+as_u64(locals[0]),Vm.Address(locals,4));\nlocals[0] = as_u64(locals[0])+1UL;\nif (as_u64(locals[0]) < 3UL) goto L_again;\nreturn as_u64(locals[4]) ^ as_u64(locals[23]);",
        ].into_iter().map(str::to_owned));
        let directory = std::path::Path::new(&dir);
        std::fs::create_dir_all(directory).unwrap();
        let mut code = String::from(
            r#"using System;
using System.Collections.Generic;
using static Vm;
public struct VmValue {
 public ulong Bits;
 public static implicit operator VmValue(int x)=>new(){Bits=unchecked((ulong)(long)x)};
 public static implicit operator VmValue(uint x)=>new(){Bits=x};
 public static implicit operator VmValue(ulong x)=>new(){Bits=x};
}
public sealed class Sink {public VmValue Value {set{Trace.Add($"sink:{value.Bits}");}}}
public static class Vm {
 public static List<string> Trace=new();
 static Dictionary<VmValue[],ulong> Addresses=new();
 public static void Reset(){Trace.Clear();Addresses.Clear();}
 public static ulong as_u64(VmValue x)=>x.Bits;
 public static VmValue Address(VmValue[] array,int index){if(!Addresses.TryGetValue(array,out ulong p)){p=(ulong)(Addresses.Count+1)<<24;Addresses.Add(array,p);}Trace.Add($"address:{p}:{index}");return p+(ulong)index*8;}
 public static VmValue byte_offset(VmValue p,int offset)=>p.Bits+(ulong)offset;
 static (VmValue[],int) Locate(ulong pointer){foreach(var pair in Addresses){if(pointer>=pair.Value&&pointer<pair.Value+(ulong)pair.Key.Length*8)return(pair.Key,(int)(pointer-pair.Value));}throw new InvalidOperationException($"invalid pointer {pointer}");}
 static byte Read(ulong p){var(a,i)=Locate(p);return(byte)(a[i/8].Bits>>((i%8)*8));}
 static void Write(ulong p,byte v){var(a,i)=Locate(p);int shift=(i%8)*8;ref var s=ref a[i/8];s.Bits=(s.Bits&~(255UL<<shift))|((ulong)v<<shift);}
 static void Store(VmValue p,int offset,VmValue v,int count){Trace.Add($"store:{p.Bits+ (ulong)offset}:{count}:{v.Bits}");for(int i=0;i<count;i++)Write(p.Bits+(ulong)(offset+i),(byte)(v.Bits>>(8*i)));}
 public static void store_ref(VmValue p,int offset,VmValue v){ulong old=0;for(int i=0;i<8;i++)old|=(ulong)Read(p.Bits+(ulong)(offset+i))<<(8*i);Trace.Add($"barrier-old:{old}");Store(p,offset,v,8);}
 public static void store_u64(VmValue p,int offset,VmValue v)=>Store(p,offset,v,8);
 public static void store_i8(VmValue p,int offset,VmValue v)=>Store(p,offset,v,1);
 public static void store_i32(VmValue p,int offset,VmValue v)=>Store(p,offset,v,4);
 public static void store_i16(VmValue p,int offset,VmValue v)=>Store(p,offset,v,2);
 public static VmValue load_u64(VmValue p,int offset){Trace.Add($"load:{p.Bits+(ulong)offset}");ulong v=0;for(int i=0;i<8;i++)v|=(ulong)Read(p.Bits+(ulong)(offset+i))<<(8*i);return v;}
 public static VmValue Intrinsic(string name,int returns,params VmValue[] args){int n=(int)args[^1].Bits;Trace.Add($"{name}:{n}");if(name=="clear_bytes"){for(int i=0;i<n;i++)Write(args[0].Bits+(ulong)i,0);}else if(name=="copy_bytes"||name=="move_bytes"){byte[] bytes=new byte[n];for(int i=0;i<n;i++)bytes[i]=Read(args[1].Bits+(ulong)i);for(int i=0;i<n;i++)Write(args[0].Bits+(ulong)i,bytes[i]);}else throw new Exception(name);return default;}
 public static VmValue Effect(VmValue v){Trace.Add($"effect:{v.Bits}");return v.Bits+7;}
 public static VmValue ThrowIfNegative(int n){Trace.Add($"check:{n}");if(n<0)throw new InvalidOperationException("negative");return n;}
 public static void Mutate(ref VmValue value){Trace.Add($"mutate:{value.Bits}");value=91;}
 public static VmValue Combine(VmValue a,VmValue b){Trace.Add($"combine:{a.Bits}:{b.Bits}");return a.Bits+b.Bits;}
 public static VmValue Overloaded(VmValue v){Trace.Add($"overload:VmValue:{v.Bits}");return v;}
 public static VmValue Overloaded(int v){Trace.Add($"overload:int:{v}");return 91;}
 public static void NativeNeighbor(VmValue p){Trace.Add("neighbor");store_ref(p,8,as_u64(load_u64(p,8))+11);}
 public static void NativeValue(VmValue v){Trace.Add($"native:{v.Bits}");}
 public static Sink GetSink(int n){Trace.Add($"receiver:{n}");if(n<0)throw new InvalidOperationException("receiver");return new Sink();}
 public static VmValue OptionalOutput(VmValue key,VmValue group,VmValue first,VmValue second){
  uint k=(uint)key.Bits,g=(uint)group.Bits;Trace.Add($"placement:{k}:{g}:{first.Bits}:{second.Bits}");
  uint mode=k&7U;if(mode==0)return 0;if(mode==1)return 1;if(mode==5)throw new InvalidOperationException("native-before");
  Store(first,0,0x1122334455667788UL,8);Store(first,8,0x99AABBCCDDEEFF00UL,8);
  if(mode==6)throw new InvalidOperationException("native-after-first");
  if(mode==7){Store(second,0,0x1020304050607080UL,4);throw new InvalidOperationException("native-partial-second");}
  if(mode==2){Store(second,0,0x123456789ABCDEF0UL,8);Store(second,8,0x0FEDCBA987654321UL,8);}
  else{Intrinsic("clear_bytes",0,second,16);if(mode==3)Store(second,8,0x3F800000U,4);}
  return 1;
 }
 public static VmValue RecordOutput(VmValue key,VmValue output){
  uint mode=(uint)key.Bits&7U;Trace.Add($"record160:{key.Bits}:{output.Bits}");
  if(mode==0)return 0;if(mode==1)return 1;if(mode==5)throw new InvalidOperationException("record-before");
  for(int i=0;i<160;i+=8){Store(output,i,0x1122334455667788UL+(ulong)i,8);if(mode==6&&i==64)throw new InvalidOperationException("record-partial");}
  return 1;
 }
}
public static class Natives {
 public static VmValue Placement(VmValue a,VmValue b,VmValue c,VmValue d)=>Vm.OptionalOutput(a,b,c,d);
 public static VmValue Unknown(VmValue a,VmValue b,VmValue c,VmValue d)=>Vm.OptionalOutput(a,b,c,d);
 public static VmValue Record160(VmValue a,VmValue b)=>Vm.RecordOutput(a,b);
}
public static class Program {
static string Outcome(Func<int,VmValue> run,int n){try{return "value:"+run(n).Bits;}catch(Exception e){return "exception:"+e.GetType().FullName+":"+e.Message;}}
"#,
        );
        for (i, body) in cases.iter().enumerate() {
            let raw = if i >= large_native_start {
                source(body).replace("new VmValue[6]", "new VmValue[32]").replace("new VmValue[8]", "new VmValue[32]")
            } else {
                source(body)
            };
            let clean = if i < without_native_effects { run(&raw) } else { run_native(&raw) };
            code.push_str(&format!(
                "static VmValue Raw{i}(int n){{\n{raw}\n}}\nstatic VmValue Clean{i}(int n){{\n{clean}\n}}\n"
            ));
        }
        code.push_str("public static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            let inputs = if i < without_native_effects {
                "0,1,7,255,32767,-1,int.MinValue,int.MaxValue"
            } else {
                "-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,int.MinValue,int.MaxValue"
            };
            code.push_str(&format!("foreach(int n in new[]{{{inputs}}}){{Reset();string a=Outcome(Raw{i},n);string first=string.Join(\"|\",Trace);Reset();string b=Outcome(Clean{i},n);string second=string.Join(\"|\",Trace);if(a!=b||first!=second)throw new Exception($\"case{i} input{{n}} differs: {{a}} vs {{b}}; {{first}} vs {{second}}\");count++;}}\n"));
        }
        code.push_str(
            "Console.WriteLine($\"{count} stack/local pointer-flow value/effect/barrier comparisons matched.\");}}\n",
        );
        std::fs::write(directory.join("Program.cs"), code).unwrap();
        std::fs::write(directory.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>enable</Nullable><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
}
