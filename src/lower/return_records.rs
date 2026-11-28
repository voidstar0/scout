//! Frame-backed return records with an immutable snapshot and explicitly live mutable cells.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Field {
    kind: String,
    offset: usize,
}
impl Field {
    fn name(&self) -> String {
        format!("{}_{:02X}", self.kind.to_ascii_uppercase(), self.offset)
    }
    fn binding(&self) -> String {
        format!("{}Field", self.kind.to_ascii_uppercase())
    }
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Layout {
    bytes: usize,
    mutable: Vec<usize>,
}
struct RecordDefinition {
    source_name: String,
    result_name: String,
    source_fields: BTreeSet<Field>,
    result_fields: BTreeSet<Field>,
    source_labels: BTreeMap<String, Field>,
    result_labels: BTreeMap<String, Field>,
}
#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    records: BTreeMap<Layout, RecordDefinition>,
}
impl Definitions {
    /// Names-only enrichment. The caller must establish the compound-load role independently;
    /// a matching byte layout alone is not evidence for these field meanings.
    pub(crate) fn label_compound_load_fields(&mut self, lines: Vec<String>) -> Vec<String> {
        let Some(helper) = &self.name else {
            return lines;
        };
        if lines.iter().any(|line| !line.is_ascii()) {
            return lines;
        }
        let mut views: HashMap<String, (Layout, bool)> = HashMap::new();
        for line in &lines {
            let Some((lhs, rhs)) = assignment(line) else {
                continue;
            };
            let Some(name) = lhs.strip_prefix("var ").filter(|name| identifier(name)) else {
                continue;
            };
            if let Some((layout, _)) = self.records.iter().find(|(layout, record)| {
                layout.bytes == 72
                    && call(rhs, &format!("{helper}.{}.ClearAt", record.source_name), false)
                        .is_some_and(|args| args.len() == 2 && identifier(args[0]) && literal(args[1]).is_some())
            }) {
                views.insert(name.to_string(), (layout.clone(), false));
                continue;
            }
            let source = views.iter().find_map(|(receiver, (layout, result))| {
                (!result
                    && call(rhs, &format!("{receiver}.SnapshotTo"), false)
                        .is_some_and(|args| args.len() == 1 && literal(args[0]).is_some()))
                .then(|| layout.clone())
            });
            if let Some(layout) = source {
                views.insert(name.to_string(), (layout, true));
            }
        }
        lines
            .into_iter()
            .map(|line| {
                let text = line.trim_start();
                for (receiver, (layout, result)) in &views {
                    let record = self.records.get_mut(layout).unwrap();
                    let (fields, labels) = if *result {
                        (&record.result_fields, &mut record.result_labels)
                    } else {
                        (&record.source_fields, &mut record.source_labels)
                    };
                    for field in fields {
                        if field.kind != "i32" {
                            continue;
                        }
                        let Some(label) = compound_load_label(field.offset) else {
                            continue;
                        };
                        let original = format!("{receiver}.{}.Store", field.name());
                        if call(text, &original, true).is_some_and(|args| args.len() == 1) {
                            labels.insert(label.to_string(), field.clone());
                            return format!(
                                "{}{}.{}.Store{}",
                                &line[..line.len() - text.len()],
                                receiver,
                                label,
                                &text[original.len()..]
                            );
                        }
                    }
                }
                line
            })
            .collect()
    }

    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else {
            return Ok(());
        };
        writeln!(out, "    // Return records retain immutable snapshots and live cells in the original frame.")?;
        writeln!(out, "    private static class {name}\n    {{")?;
        for (layout, record) in &self.records {
            write_record(out, layout, record)?;
        }
        let kinds: BTreeSet<_> = self
            .records
            .values()
            .flat_map(|r| r.source_fields.iter().chain(&r.result_fields))
            .map(|f| f.kind.clone())
            .collect();
        for kind in kinds {
            let name = format!("{}Field", kind.to_ascii_uppercase());
            writeln!(out,"        public readonly struct {name}\n        {{\n            private readonly VmValue address;\n            private readonly ulong offset;\n            public {name}(VmValue address, ulong offset) {{ this.address = address; this.offset = offset; }}\n            public void Store(VmValue value) => store_{kind}(address, offset, value);\n        }}")?;
        }
        writeln!(out, "    }}\n")
    }
}
fn compound_load_label(offset: usize) -> Option<&'static str> {
    match offset {
        0x00 => Some("ContextKey"),
        0x04 => Some("ProgramKey"),
        0x08 => Some("PrimarySection"),
        0x0C => Some("CleanupGroup"),
        0x10 => Some("AdditionalSection0"),
        0x14 => Some("AdditionalSection1"),
        0x18 => Some("AdditionalSection2"),
        0x1C => Some("AdditionalSection3"),
        0x20 => Some("AdditionalSection4"),
        0x24 => Some("AdditionalSection5"),
        0x28 => Some("MapStateOverride"),
        0x2C => Some("LootConfigOverride"),
        _ => None,
    }
}
fn labels(out: &mut dyn Write, labels: &BTreeMap<String, Field>) -> io::Result<()> {
    for (label, field) in labels {
        writeln!(out, "            public {} {label} => {};", field.binding(), field.name())?;
    }
    Ok(())
}
fn fields(out: &mut dyn Write, fields: &BTreeSet<Field>) -> io::Result<()> {
    for field in fields {
        writeln!(
            out,
            "            public {} {} => new {}(Vm.Address(storage, start), 0x{:X}UL);",
            field.binding(),
            field.name(),
            field.binding(),
            field.offset
        )?;
    }
    Ok(())
}
fn write_record(out: &mut dyn Write, layout: &Layout, record: &RecordDefinition) -> io::Result<()> {
    let count = layout.bytes / 8;
    let immutable: Vec<_> = (0..count).filter(|i| !layout.mutable.contains(i)).collect();
    writeln!(out,"        public readonly struct {}\n        {{\n            private readonly VmValue[] storage;\n            private readonly int start;",record.source_name)?;
    writeln!(
        out,
        "            private {}(VmValue[] storage, int start) {{ this.storage = storage; this.start = start; }}",
        record.source_name
    )?;
    writeln!(out,"            public static {} ClearAt(VmValue[] storage, int start)\n            {{\n                Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(storage, start), {});\n                return new {}(storage, start);\n            }}",record.source_name,layout.bytes,record.source_name)?;
    fields(out, &record.source_fields)?;
    labels(out, &record.source_labels)?;
    writeln!(out, "            public {} SnapshotTo(int destination)\n            {{", record.result_name)?;
    for i in 0..count {
        writeln!(out, "                VmValue cell{i} = storage[start + {i}];")?;
    }
    for &i in &layout.mutable {
        writeln!(out, "                storage[destination + {i}] = cell{i};")?;
    }
    let captured = immutable.iter().map(|i| format!(", cell{i}")).collect::<String>();
    writeln!(
        out,
        "                return new {}(storage, destination{captured});\n            }}\n        }}",
        record.result_name
    )?;
    writeln!(out,"        public readonly struct {}\n        {{\n            private readonly VmValue[] storage;\n            private readonly int start;",record.result_name)?;
    for &i in &immutable {
        writeln!(out, "            private readonly VmValue cell{i};")?;
    }
    let parameters = immutable.iter().map(|i| format!(", VmValue cell{i}")).collect::<String>();
    writeln!(out,"            public {}(VmValue[] storage, int start{parameters})\n            {{\n                this.storage = storage; this.start = start;",record.result_name)?;
    for &i in &immutable {
        writeln!(out, "                this.cell{i} = cell{i};")?;
    }
    writeln!(out, "            }}")?;
    fields(out, &record.result_fields)?;
    labels(out, &record.result_labels)?;
    writeln!(out, "            public VmValues ToValues()\n            {{")?;
    for &i in &layout.mutable {
        writeln!(out, "                VmValue current{i} = storage[start + {i}];")?;
    }
    let values = (0..count)
        .map(|i| if layout.mutable.contains(&i) { format!("current{i}") } else { format!("cell{i}") })
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(out, "                return new VmValues({values});\n            }}\n        }}")
}

struct Snapshot {
    begin: usize,
    end: usize,
    names: Vec<String>,
    destination: usize,
    mutable: Vec<usize>,
}
struct Store {
    begin: usize,
    end: usize,
    start: usize,
    field: Field,
    value: String,
    pointer: Option<String>,
    temporary: Option<String>,
}
struct Return {
    begin: usize,
    end: usize,
    names: Vec<String>,
}
struct Model {
    size: usize,
    frame_line: usize,
    alias_lines: HashSet<usize>,
    clear_line: usize,
    start: usize,
    bytes: usize,
    snapshot: Snapshot,
    stores: Vec<Store>,
    returns: Vec<Return>,
}

/// Late pass after scalar/aggregate scratch recovery. The entire frame must be accounted for.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    // This small generated-source recognizer uses ASCII identifier rules. Preserve other
    // spellings verbatim instead of slicing a multi-byte identifier at a byte boundary.
    if lines.iter().any(|line| !line.is_ascii())
        || !lines.iter().any(|line| line.contains("clear_bytes"))
        || !lines.iter().any(|line| line.contains("return new VmValues("))
    {
        return lines;
    }
    let Some(model) = (0..lines.len()).find_map(|i| Model::new(&lines, i)) else {
        return lines;
    };
    let identifiers: HashSet<_> =
        lines.iter().flat_map(|l| tokens(l).into_iter().map(|r| l[r].trim_start_matches('@').to_string())).collect();
    if definitions.name.as_ref().is_some_and(|n| identifiers.contains(n)) {
        return lines;
    }
    let helper = definitions.name.get_or_insert_with(|| available("ReturnRecords", &identifiers)).clone();
    let layout = Layout { bytes: model.bytes, mutable: model.snapshot.mutable.clone() };
    if !definitions.records.contains_key(&layout) {
        let used: HashSet<_> =
            definitions.records.values().flat_map(|r| [r.source_name.clone(), r.result_name.clone()]).collect();
        definitions.records.insert(
            layout.clone(),
            RecordDefinition {
                source_name: available(&format!("Record{}", model.bytes), &used),
                result_name: available(&format!("Result{}", model.bytes), &used),
                source_fields: BTreeSet::new(),
                result_fields: BTreeSet::new(),
                source_labels: BTreeMap::new(),
                result_labels: BTreeMap::new(),
            },
        );
    }
    let definition = definitions.records.get_mut(&layout).unwrap();
    let mut reserved = identifiers;
    reserved.insert(helper.clone());
    let storage = available("recordStorage", &reserved);
    reserved.insert(storage.clone());
    let source = available("record", &reserved);
    reserved.insert(source.clone());
    let result = available("result", &reserved);
    let mut output = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let indent = &line[..line.len() - line.trim_start().len()];
        if i == model.frame_line {
            output.push(format!("{indent}VmValue[] {storage} = new VmValue[{}];", model.size));
        } else if model.alias_lines.contains(&i) {
            continue;
        } else if i == model.clear_line {
            output.push(format!(
                "{indent}var {source} = {helper}.{}.ClearAt({storage}, {});",
                definition.source_name, model.start
            ));
        } else if i == model.snapshot.begin {
            output.push(format!("{indent}var {result} = {source}.SnapshotTo({});", model.snapshot.destination));
        } else if (model.snapshot.begin..model.snapshot.end).contains(&i) {
            continue;
        } else if let Some(store) = model.stores.iter().find(|s| s.begin == i) {
            let receiver = if store.start == model.start {
                definition.source_fields.insert(store.field.clone());
                &source
            } else {
                definition.result_fields.insert(store.field.clone());
                &result
            };
            output.push(format!("{indent}{receiver}.{}.Store({});", store.field.name(), store.value));
        } else if model.stores.iter().any(|s| (s.begin..s.end).contains(&i)) {
            continue;
        } else if model.returns.iter().any(|r| r.begin == i) {
            output.push(format!("{indent}return {result}.ToValues();"));
        } else if model.returns.iter().any(|r| (r.begin..r.end).contains(&i)) {
            continue;
        } else {
            output.push(line.clone());
        }
    }
    output
}
impl Model {
    fn new(lines: &[String], clear_line: usize) -> Option<Self> {
        let clear = call(lines.get(clear_line)?, "Vm.Intrinsic", true)?;
        if clear.len() != 4 || clear[0] != "\"clear_bytes\"" || literal(clear[1])? != 0 {
            return None;
        }
        let bytes = literal(clear[3])?;
        if bytes == 0 || bytes % 8 != 0 || bytes > 256 {
            return None;
        }
        let address = call(clear[2], "Vm.Address", false)?;
        if address.len() != 2 || !identifier(address[0]) {
            return None;
        }
        let frame = address[0].to_string();
        let start = literal(address[1])?;
        let frames: Vec<_> =
            lines.iter().enumerate().filter_map(|(i, l)| array(l, &frame).map(|size| (i, size))).collect();
        let &(frame_line, size) = frames.first()?;
        if frames.len() != 1 || frame_line >= clear_line || size > 1_048_576 || start.checked_add(bytes / 8)? > size {
            return None;
        }
        let mut aliases = HashMap::new();
        let mut alias_lines = HashSet::new();
        let mut seen = HashSet::new();
        for (i, line) in lines.iter().enumerate() {
            if let Some((name, index)) = alias(line, &frame) {
                if index >= size
                    || i <= frame_line
                    || i >= clear_line
                    || !seen.insert(index)
                    || aliases.insert(name.to_string(), index).is_some()
                {
                    return None;
                }
                alias_lines.insert(i);
            }
        }
        let snapshot =
            (clear_line + 1..lines.len()).find_map(|i| snapshot(lines, i, &frame, start, bytes / 8, &aliases))?;
        // The new source/result view declarations must dominate their uses. A straight-line
        // construction prefix also excludes jumps that could enter after either declaration.
        if lines[..snapshot.end].iter().any(|line| {
            line.trim().ends_with(':')
                || tokens(line).iter().any(|r| {
                    matches!(
                        &line[r.clone()],
                        "goto"
                            | "if"
                            | "else"
                            | "switch"
                            | "case"
                            | "default"
                            | "for"
                            | "foreach"
                            | "while"
                            | "do"
                            | "try"
                            | "catch"
                            | "finally"
                            | "return"
                            | "throw"
                    )
                })
        }) || lines[frame_line + 1..snapshot.begin]
            .iter()
            .any(|line| tokens(line).iter().any(|r| matches!(&line[r.clone()], "{" | "}")))
        {
            return None;
        }
        if snapshot.destination.checked_add(bytes / 8)? > size || snapshot.destination == start {
            return None;
        }
        let stores: Vec<_> = (clear_line + 1..lines.len()).filter_map(|i| store(lines, i, &frame)).collect();
        for s in &stores {
            if s.start != start && s.start != snapshot.destination {
                return None;
            }
            if s.field.offset.checked_add(width(&s.field.kind)?)? > bytes {
                return None;
            }
            if s.start == snapshot.destination {
                if s.begin < snapshot.end {
                    return None;
                }
                let last = (s.field.offset + width(&s.field.kind)? - 1) / 8;
                if !(s.field.offset / 8..=last).all(|i| snapshot.mutable.contains(&i)) {
                    return None;
                }
            }
        }
        if stores.windows(2).any(|p| p[0].end > p[1].begin) {
            return None;
        }
        let returns: Vec<_> =
            (snapshot.end..lines.len()).filter_map(|i| returned(lines, i, &frame, &snapshot, &aliases)).collect();
        if returns.is_empty() || returns.windows(2).any(|p| p[0].end > p[1].begin) {
            return None;
        }
        let mut controlled: HashSet<_> = aliases.keys().cloned().collect();
        controlled.insert(frame.clone());
        controlled.extend(snapshot.names.iter().cloned());
        for s in &stores {
            controlled.extend(s.pointer.iter().cloned());
            controlled.extend(s.temporary.iter().cloned());
        }
        for r in &returns {
            controlled.extend(r.names.iter().cloned());
        }
        for (i, line) in lines.iter().enumerate() {
            if unsafe_tokens(line, &controlled) {
                return None;
            }
            if i == frame_line
                || i == clear_line
                || alias_lines.contains(&i)
                || (snapshot.begin..snapshot.end).contains(&i)
            {
                continue;
            }
            if let Some(s) = stores.iter().find(|s| (s.begin..s.end).contains(&i)) {
                if uses(&s.value, &controlled) {
                    return None;
                }
                continue;
            }
            if returns.iter().any(|r| (r.begin..r.end).contains(&i)) {
                continue;
            }
            if uses(line, &controlled) {
                return None;
            }
        }
        Some(Self { size, frame_line, alias_lines, clear_line, start, bytes, snapshot, stores, returns })
    }
}
fn snapshot(
    lines: &[String],
    begin: usize,
    frame: &str,
    start: usize,
    count: usize,
    aliases: &HashMap<String, usize>,
) -> Option<Snapshot> {
    let mut names = Vec::new();
    for i in 0..count {
        let (name, rhs) = assignment(lines.get(begin + i)?)?;
        let name = name.strip_prefix("VmValue ")?;
        if !identifier(name)
            || cell(rhs, frame, aliases)? != start + i
            || names.iter().any(|n| n == name)
            || aliases.contains_key(name)
        {
            return None;
        }
        names.push(name.to_string());
    }
    let mut mutable = Vec::new();
    let mut destination = None;
    let mut end = begin + count;
    while let Some((lhs, rhs)) = lines.get(end).and_then(|l| assignment(l)) {
        let Some(index) = cell(lhs, frame, aliases) else {
            break;
        };
        let Some(position) = names.iter().position(|n| n == rhs) else {
            break;
        };
        if mutable.last().is_some_and(|last| *last >= position) {
            return None;
        }
        let base = index.checked_sub(position)?;
        if destination.is_some_and(|d| d != base) {
            return None;
        }
        destination = Some(base);
        mutable.push(position);
        end += 1;
    }
    Some(Snapshot { begin, end, names, destination: destination?, mutable })
}
fn returned(
    lines: &[String],
    begin: usize,
    frame: &str,
    snapshot: &Snapshot,
    aliases: &HashMap<String, usize>,
) -> Option<Return> {
    let mut names = Vec::new();
    for (i, &position) in snapshot.mutable.iter().enumerate() {
        let (name, rhs) = assignment(lines.get(begin + i)?)?;
        let name = name.strip_prefix("VmValue ")?;
        if !identifier(name)
            || cell(rhs, frame, aliases)? != snapshot.destination + position
            || names.iter().any(|n| n == name)
            || aliases.contains_key(name)
        {
            return None;
        }
        names.push(name.to_string());
    }
    let line = lines.get(begin + names.len())?.trim().strip_prefix("return ")?.strip_suffix(';')?;
    let values = call(line, "new VmValues", false)?;
    if values.len() != snapshot.names.len() {
        return None;
    }
    for (i, value) in values.iter().enumerate() {
        let expected = if let Some(position) = snapshot.mutable.iter().position(|p| *p == i) {
            &names[position]
        } else {
            &snapshot.names[i]
        };
        if *value != expected {
            return None;
        }
    }
    Some(Return { begin, end: begin + names.len() + 1, names })
}
fn store(lines: &[String], begin: usize, frame: &str) -> Option<Store> {
    let first = lines.get(begin)?;
    if let Some((name, expr)) = assignment(first) {
        let name = name.strip_prefix("VmValue ")?;
        if !identifier(name) {
            return None;
        }
        let address = call(expr, "Vm.Address", false)?;
        if address.len() != 2 || address[0] != frame {
            return None;
        }
        let start = literal(address[1])?;
        if let Some((kind, offset, value)) = store_call(lines.get(begin + 1)?, name) {
            return Some(Store {
                begin,
                end: begin + 2,
                start,
                field: Field { kind, offset },
                value: value.to_string(),
                pointer: Some(name.to_string()),
                temporary: None,
            });
        }
        let (temp, value) = assignment(lines.get(begin + 1)?)?;
        let temp = temp.strip_prefix("VmValue ")?;
        if !identifier(temp) || temp == name {
            return None;
        }
        let (kind, offset, stored) = store_call(lines.get(begin + 2)?, name)?;
        if stored != temp {
            return None;
        }
        Some(Store {
            begin,
            end: begin + 3,
            start,
            field: Field { kind, offset },
            value: value.to_string(),
            pointer: Some(name.to_string()),
            temporary: Some(temp.to_string()),
        })
    } else {
        let text = first.trim();
        let spans = tokens(text);
        let name = &text[spans.first()?.clone()];
        let kind = name.strip_prefix("store_")?;
        width(kind)?;
        let args = call(text, name, true)?;
        if args.len() != 3 {
            return None;
        }
        let address = call(args[0], "Vm.Address", false)?;
        if address.len() != 2 || address[0] != frame {
            return None;
        }
        Some(Store {
            begin,
            end: begin + 1,
            start: literal(address[1])?,
            field: Field { kind: kind.to_string(), offset: literal(args[1])? },
            value: args[2].to_string(),
            pointer: None,
            temporary: None,
        })
    }
}
fn store_call<'a>(line: &'a str, address: &str) -> Option<(String, usize, &'a str)> {
    let text = line.trim();
    let name = &text[tokens(text).first()?.clone()];
    let kind = name.strip_prefix("store_")?;
    width(kind)?;
    let args = call(text, name, true)?;
    if args.len() != 3 || args[0] != address {
        return None;
    }
    Some((kind.to_string(), literal(args[1])?, args[2]))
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
fn array(line: &str, name: &str) -> Option<usize> {
    literal(line.trim().strip_prefix(&format!("VmValue[] {name} = new VmValue["))?.strip_suffix("];")?)
}
fn alias<'a>(line: &'a str, frame: &str) -> Option<(&'a str, usize)> {
    let (name, rhs) = line.trim().strip_prefix("ref VmValue ")?.strip_suffix(';')?.split_once(" = ref ")?;
    identifier(name).then_some(())?;
    Some((name, indexed(rhs, frame)?))
}
fn indexed(text: &str, frame: &str) -> Option<usize> {
    literal(text.trim().strip_prefix(&format!("{frame}["))?.strip_suffix(']')?)
}
fn cell(text: &str, frame: &str, aliases: &HashMap<String, usize>) -> Option<usize> {
    aliases.get(text).copied().or_else(|| indexed(text, frame))
}
fn assignment(text: &str) -> Option<(&str, &str)> {
    let (a, b) = text.trim().strip_suffix(';')?.split_once(" = ")?;
    Some((a.trim(), b.trim()))
}
fn literal(text: &str) -> Option<usize> {
    let text = text.trim();
    if let Some(hex) = text.strip_prefix("0x") {
        usize::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}
fn identifier(text: &str) -> bool {
    text.as_bytes().first().is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn available(base: &str, names: &HashSet<String>) -> String {
    let mut n = base.to_string();
    let mut i = 2;
    while names.contains(&n) {
        n = format!("{base}{i}");
        i += 1;
    }
    n
}
fn uses(text: &str, names: &HashSet<String>) -> bool {
    tokens(text).iter().any(|r| names.contains(text[r.clone()].trim_start_matches('@')))
}
fn unsafe_tokens(text: &str, names: &HashSet<String>) -> bool {
    text.contains("\"\"\"")
        || tokens(text).iter().any(|r| {
            let t = &text[r.clone()];
            matches!(t, "@" | "$" | "\\") || (t.starts_with('@') && names.contains(t.trim_start_matches('@')))
        })
}
fn call<'a>(text: &'a str, name: &str, statement: bool) -> Option<Vec<&'a str>> {
    let text = if statement { text.trim().strip_suffix(';')?.trim() } else { text.trim() };
    let body = text.strip_prefix(name)?.trim_start().strip_prefix('(')?;
    let begin = text.len() - body.len();
    let mut end = vec![")"];
    let mut start = begin;
    let mut args = Vec::new();
    for r in tokens(text).into_iter().filter(|r| r.start >= begin) {
        match &text[r.clone()] {
            "(" => end.push(")"),
            "[" => end.push("]"),
            "{" => end.push("}"),
            t @ (")" | "]" | "}") => {
                if end.pop()? != t {
                    return None;
                }
                if end.is_empty() {
                    if r.end != text.len() {
                        return None;
                    }
                    if !text[start..r.start].trim().is_empty() {
                        args.push(text[start..r.start].trim());
                    }
                    return Some(args);
                }
            }
            "," if end.len() == 1 => {
                args.push(text[start..r.start].trim());
                start = r.end;
            }
            _ => {}
        }
    }
    None
}
fn tokens(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let mut out = Vec::new();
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
            let q = b[i];
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i] == q {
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
        out.push(start..i);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn body(count: usize, start: usize, destination: usize, mutable: &[usize], kind: &str, offset: usize) -> String {
        let mut text = String::from("VmValue[] locals = new VmValue[80];\n");
        for i in 0..80 {
            text.push_str(&format!("ref VmValue local_{i} = ref locals[{i}];\n"));
        }
        text.push_str(&format!("Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, {start}), {});\n", count * 8));
        for i in 0..count {
            text.push_str(&format!("VmValue pointer{i} = Vm.Address(locals, {start});\nVmValue value{i} = Effect(n + {i});\nstore_u64(pointer{i}, {}, value{i});\n", i * 8));
        }
        for i in 0..count {
            text.push_str(&format!("VmValue captured{i} = local_{};\n", start + i));
        }
        for &i in mutable {
            text.push_str(&format!("local_{} = captured{i};\n", destination + i));
        }
        text.push_str(&format!("store_u16(Vm.Address(locals, {start}), 1, Effect(n));\nint repetitions = 0;\nL_again:\nif ((n & 1) != 0)\n{{\nVmValue update = Vm.Address(locals, {destination});\nVmValue updatedValue = Effect(n);\nstore_{kind}(update, {offset}, updatedValue);\n}}\nif (++repetitions < 2) goto L_again;\nif ((n & 2) == 0)\n{{\n"));
        text.push_str(&returned_text(count, destination, mutable, "first"));
        text.push_str("}\n");
        text.push_str(&format!("VmValue lastPointer = Vm.Address(locals, {destination});\nstore_{kind}(lastPointer, {offset}, Effect(n));\n"));
        text.push_str(&returned_text(count, destination, mutable, "last"));
        text
    }
    fn returned_text(count: usize, destination: usize, mutable: &[usize], tag: &str) -> String {
        let mut text = String::new();
        for &i in mutable {
            text.push_str(&format!("VmValue {tag}{i} = local_{};\n", destination + i));
        }
        let arguments = (0..count)
            .map(|i| if mutable.contains(&i) { format!("{tag}{i}") } else { format!("captured{i}") })
            .collect::<Vec<_>>()
            .join(", ");
        text.push_str(&format!("return new VmValues({arguments});\n"));
        text
    }
    fn run(input: &str) -> (String, String) {
        let mut definitions = Definitions::default();
        let output = recover(input.lines().map(str::to_owned).collect(), &mut definitions).join("\n");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        (output, String::from_utf8(helpers).unwrap())
    }
    #[test]
    fn captures_immutable_cells_and_transfers_only_live_cells() {
        let (output, helpers) = run(&body(9, 9, 0, &[2, 5], "i32", 16));
        assert!(output.contains("ReturnRecords.Record72.ClearAt(recordStorage, 9)"));
        assert!(output.contains("var result = record.SnapshotTo(0);"));
        assert!(output.contains("result.I32_10.Store(Effect(n));"));
        assert!(!output.contains("ref VmValue"));
        assert_eq!(output.matches("result.ToValues()").count(), 2);
        assert_eq!(helpers.matches("storage[destination +").count(), 2);
        assert!(helpers
            .contains("return new VmValues(cell0, cell1, current2, cell3, cell4, current5, cell6, cell7, cell8)"));
        assert!(helpers.contains("private readonly ulong offset"));
    }
    #[test]
    fn overlapping_regions_capture_all_cells_before_any_transfer() {
        let (output, helpers) = run(&body(4, 8, 9, &[0, 1, 2, 3], "i64", 7));
        assert!(output.contains("SnapshotTo(9)"));
        assert!(
            helpers.find("VmValue cell3 = storage[start + 3]").unwrap()
                < helpers.find("storage[destination + 0] = cell0").unwrap()
        );
        assert!(!helpers.contains("private readonly VmValue cell"));
    }
    #[test]
    fn refuses_incomplete_alias_and_snapshot_proofs() {
        let baseline = body(9, 9, 0, &[2, 5], "i32", 16);
        let variants = [
            baseline.replace("int repetitions = 0;", "Leak(Vm.Address(locals, 0));\nint repetitions = 0;"),
            baseline.replace("int repetitions = 0;", "local_2 = ref external[0];\nint repetitions = 0;"),
            baseline.replace("local_2 = captured2;", "local_2 = captured2;\nOther();"),
            baseline.replace("VmValue captured3 = local_12;", "VmValue captured3 = local_11;"),
            baseline.replace("local_2 = captured2;", "local_2 = captured3;"),
            baseline.replace(
                "store_i32(update, 16, updatedValue);",
                "store_i32(update, 20, updatedValue);\nObserve(update);",
            ),
            baseline.replace("store_i32(update, 16, updatedValue);", "store_u64(update, 20, updatedValue);"),
            baseline.replace("first2, captured3", "captured2, captured3"),
            baseline.replace("VmValue first2 = local_2;", "VmValue first2 = @local_2;"),
            baseline.replace(
                "VmValue[] locals = new VmValue[80];",
                "VmValue[] locals = new VmValue[80];\nif (n == 0) goto L_again;",
            ),
            baseline
                .replace("Vm.Intrinsic(\"clear_bytes\"", "if (n != 0)\n{\nVm.Intrinsic(\"clear_bytes\"")
                .replace("VmValue pointer0", "}\nVmValue pointer0"),
            baseline.replace("int repetitions = 0;", "locals = new VmValue[80];\nint repetitions = 0;"),
            baseline.replace("VmValue captured0", "L_snapshot:\nVmValue captured0"),
            baseline.replace("VmValue captured0", "VmValue captured0_unused = local_9;\nVmValue captured0"),
            baseline.replace("int repetitions = 0;", "VmValue café = 1;\nint repetitions = 0;"),
        ];
        for (i, input) in variants.iter().enumerate() {
            assert_eq!(run(input).0, input.trim_end(), "unexpected acceptance: {i}");
        }
    }
    #[test]
    fn generated_identifiers_reserve_escaped_spellings() {
        let input = body(3, 8, 0, &[1], "i32", 8).replace("int repetitions = 0;", "VmValue @recordStorage = 1;\nVmValue @record = 2;\nVmValue @result = 3;\nVmValue @ReturnRecords = 4;\nint repetitions = 0;");
        let (output, _) = run(&input);
        assert!(output.contains("VmValue[] recordStorage2"));
        assert!(output.contains("var record2 = ReturnRecords2.Record24"));
        assert!(output.contains("var result2 = record2.SnapshotTo(0)"));
    }
    #[test]
    fn shares_layout_definitions_and_distinguishes_mutability_masks() {
        let mut definitions = Definitions::default();
        for mask in [&[0][..], &[1][..], &[0][..]] {
            let input = body(3, 8, 0, mask, "i32", mask[0] * 8);
            assert_ne!(
                recover(input.lines().map(str::to_owned).collect(), &mut definitions).join("\n"),
                input.trim_end()
            );
        }
        let mut output = Vec::new();
        definitions.write(&mut output).unwrap();
        let output = String::from_utf8(output).unwrap();
        assert_eq!(output.matches("struct Record24").count(), 2);
        assert_eq!(output.matches("struct I32Field").count(), 1);
    }
    #[test]
    fn explicit_role_labels_only_registered_receiver_fields() {
        let input = body(9, 9, 0, &[2, 5], "i32", 16).replace("store_u64(pointer", "store_i32(pointer");
        let mut definitions = Definitions::default();
        let neutral = recover(input.lines().map(str::to_owned).collect(), &mut definitions);
        assert!(neutral.iter().any(|line| line.contains("record.I32_00.Store")));
        let named = definitions.label_compound_load_fields(neutral.clone());
        assert!(named.iter().any(|line| line.contains("record.ContextKey.Store")));
        assert!(named.iter().any(|line| line.contains("result.AdditionalSection0.Store")));
        assert_eq!(definitions.label_compound_load_fields(named.clone()), named);
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(helpers.contains("public I32Field ContextKey => I32_00;"));
        assert!(helpers.contains("public I32Field AdditionalSection0 => I32_10;"));
        // Another function can reuse the layout without opting into semantic names.
        assert_eq!(recover(input.lines().map(str::to_owned).collect(), &mut definitions), neutral);
        let unrelated = vec!["other.I32_00.Store(value);".to_string()];
        assert_eq!(definitions.label_compound_load_fields(unrelated.clone()), unrelated);
    }
    #[test]
    fn export_compiled_comparisons() {
        let Ok(directory) = std::env::var("SC_RETURN_RECORDS_TEST_DIR") else {
            return;
        };
        let mut cases = Vec::new();
        for kind in ["i8", "u8", "i16", "u16", "i32", "u32", "f32", "i64", "u64", "f64", "ref"] {
            cases.push(body(9, 9, 0, &[2, 5], kind, 16));
            cases.push(body(4, 8, 9, &[0, 1, 2, 3], kind, 7));
        }
        cases.push(body(3, 0, 1, &[0, 1], "u64", 7));
        cases.push(body(32, 0, 1, &[0, 1, 31], "ref", 248));
        cases.push(body(3, 8, 0, &[1], "i32", 8).replace(
            "int repetitions = 0;",
            "VmValue @recordStorage = 1;\nVmValue @record = 2;\nVmValue @result = 3;\nint repetitions = 0;",
        ));
        // Ref rebinding is valid C# and must preserve the original source, as must external array aliases.
        cases.push(body(9, 9, 0, &[2, 5], "i32", 16).replace(
            "int repetitions = 0;",
            "VmValue[] external = new VmValue[80];\nlocal_2 = ref external[0];\nint repetitions = 0;",
        ));
        cases.push(
            body(9, 9, 0, &[2, 5], "i32", 16).replace(
                "int repetitions = 0;",
                "VmValue[] duplicate = locals;\nduplicate[2] = n;\nint repetitions = 0;",
            ),
        );
        let mut definitions = Definitions::default();
        let mut methods = String::new();
        for (i, original) in cases.iter().enumerate() {
            let transformed = recover(original.lines().map(str::to_owned).collect(), &mut definitions);
            let transformed =
                if i % 2 == 0 { definitions.label_compound_load_fields(transformed) } else { transformed }.join("\n");
            methods.push_str(&format!("static VmValues Raw{i}(int n) {{\n{original}\n}}\nstatic VmValues Clean{i}(int n) {{\n{transformed}\n}}\n"));
        }
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let mut code = String::from(RUNTIME);
        code.push_str("public static class Program {\n");
        code.push_str(&methods);
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static string Outcome(Func<int,VmValues> f,int n){try{return \"value:\"+string.Join(\",\",f(n).Cells.Select(x=>x.Bits));}catch(Exception e){return \"exception:\"+e.GetType().FullName+\":\"+e.Message;}}\npublic static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            code.push_str(&format!("foreach(int n in new[]{{0,1,2,3,-1,int.MinValue,int.MaxValue}})for(int mode=0;mode<24;mode++){{Reset(mode);string a=Outcome(Raw{i},n),ta=string.Join(\"|\",Trace),ma=Memory();Reset(mode);string b=Outcome(Clean{i},n),tb=string.Join(\"|\",Trace),mb=Memory();if(a!=b||ta!=tb||ma!=mb)throw new Exception($\"case{i} mode{{mode}} n{{n}} differs: {{a}}/{{b}}; {{ta}}/{{tb}}; {{ma}}/{{mb}}\");count++;}}\n"));
        }
        code.push_str("Console.WriteLine($\"{count} return-record comparisons matched: snapshots, live cells, complete memory, identity, effects, partial widths, barriers, backedges and exceptions.\");}}\n");
        let directory = std::path::Path::new(&directory);
        std::fs::create_dir_all(directory).unwrap();
        std::fs::write(directory.join("Program.cs"), code).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>enable</Nullable><NoWarn>0162;0164;0219</NoWarn><EnableDefaultCompileItems>false</EnableDefaultCompileItems></PropertyGroup><ItemGroup><Compile Include=\"Program.cs\" /></ItemGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
    const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using System.Linq;
using static Vm;
public struct VmValue {
 public ulong Bits;
 public static implicit operator VmValue(int n)=>new(){Bits=unchecked((ulong)(long)n)};
 public static implicit operator VmValue(uint n)=>new(){Bits=n};
 public static implicit operator VmValue(ulong n)=>new(){Bits=n};
}
public sealed class VmValues {
 public readonly VmValue[] Cells;
 public VmValues(params VmValue[] cells){Trace.Add("values:"+string.Join(",",cells.Select(x=>x.Bits)));Fail(22);Cells=cells;Id(cells);Fail(23);}
}
public static class Vm {
 public static List<string> Trace=new();public static int Mode;
 static Dictionary<VmValue[],int> ids=new();
 public static void Reset(int mode){Trace.Clear();ids.Clear();Mode=mode;}
 public static void Fail(int mode){if(Mode==mode){Trace.Add($"throw:{mode}");throw new InvalidOperationException($"phase:{mode}");}}
 public static int Id(VmValue[] array){if(!ids.TryGetValue(array,out int id)){id=ids.Count+1;ids.Add(array,id);Trace.Add($"array:{id}:{array.Length}");}return id;}
 public static string Memory()=>string.Join(";",ids.OrderBy(p=>p.Value).Select(p=>$"{p.Value}:"+string.Join(",",p.Key.Select(x=>x.Bits))));
 public static VmValue Address(VmValue[] array,int at){Trace.Add($"address:{Id(array)}:{at}");Fail(1);if(Mode==2)array[at]=0xABABABABABABABABUL;if(Mode==3)array[at+1]=0x123456789ABCDEF0UL;Fail(4);return((ulong)Id(array)<<24)+(ulong)at*8;}
 static (VmValue[],int) Locate(ulong p){foreach(var pair in ids){ulong start=(ulong)pair.Value<<24;if(p>=start&&p<start+(ulong)pair.Key.Length*8)return(pair.Key,(int)(p-start));}throw new InvalidOperationException("invalid pointer");}
 static byte Read(ulong p){var(a,i)=Locate(p);return(byte)(a[i/8].Bits>>((i%8)*8));}
 static void Write(ulong p,byte v){var(a,i)=Locate(p);int shift=(i%8)*8;a[i/8].Bits=(a[i/8].Bits&~(255UL<<shift))|((ulong)v<<shift);}
 public static VmValue Intrinsic(string name,int results,params VmValue[] args){int size=(int)args[^1].Bits;Trace.Add($"{name}:{args[0].Bits}:{size}");Fail(5);for(int i=0;i<size;i++){Write(args[0].Bits+(ulong)i,0);if(i==1)Fail(6);}Fail(7);return default;}
 static void Store(string kind,VmValue address,ulong offset,VmValue value,int count){Trace.Add($"store:{kind}:{address.Bits}:{offset}:{value.Bits}");Fail(8);for(int i=0;i<count;i++){Write(address.Bits+offset+(ulong)i,(byte)(value.Bits>>(8*i)));if(i==0)Fail(9);}if(Mode==10)Write(address.Bits+offset,0x77);Fail(11);}
 public static void store_i8(VmValue a,ulong o,VmValue v)=>Store("i8",a,o,v,1);
 public static void store_u8(VmValue a,ulong o,VmValue v)=>Store("u8",a,o,v,1);
 public static void store_i16(VmValue a,ulong o,VmValue v)=>Store("i16",a,o,v,2);
 public static void store_u16(VmValue a,ulong o,VmValue v)=>Store("u16",a,o,v,2);
 public static void store_i32(VmValue a,ulong o,VmValue v)=>Store("i32",a,o,v,4);
 public static void store_u32(VmValue a,ulong o,VmValue v)=>Store("u32",a,o,v,4);
 public static void store_f32(VmValue a,ulong o,VmValue v)=>Store("f32",a,o,v,4);
 public static void store_i64(VmValue a,ulong o,VmValue v)=>Store("i64",a,o,v,8);
 public static void store_u64(VmValue a,ulong o,VmValue v)=>Store("u64",a,o,v,8);
 public static void store_f64(VmValue a,ulong o,VmValue v)=>Store("f64",a,o,v,8);
 public static void store_ref(VmValue a,ulong o,VmValue v){ulong old=0;for(int i=0;i<8;i++)old|=(ulong)Read(a.Bits+o+(ulong)i)<<(8*i);Trace.Add($"barrier:{a.Bits}:{o}:{old}");Fail(12);Store("ref",a,o,v,8);Fail(13);}
 public static VmValue Effect(VmValue value){Trace.Add($"effect:{value.Bits}");Fail(14);if(Mode==15)foreach(var pair in ids)for(int i=0;i<pair.Key.Length;i++)pair.Key[i].Bits^=unchecked(0xC0FFEE0000000011UL*(ulong)(i+1));Fail(16);return value.Bits^0xFEDCBA9876543210UL;}
}
"#;
}
