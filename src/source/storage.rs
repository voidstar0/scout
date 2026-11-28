//! Source spellings for private frame copies and generated record transactions.

use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

use regex::Regex;

use super::fold::{args_of, name_uses, parse_number_expr, scratch_address};
use super::listing::{Function, Listing};
use super::rewrite::Context;
use super::signatures::Hints;
use super::syntax::{call, member, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

pub(super) struct Helpers {
    pairs: bool,
    pair_capture: bool,
    pair_bind: bool,
    scalar: bool,
    fixed: Vec<String>,
    aggregates: Vec<String>,
    events: HashMap<String, EventLayout>,
    records: HashMap<String, RecordLayouts>,
    buffer16: HashSet<String>,
    returns: HashMap<String, RecordLayouts>,
}

impl Helpers {
    pub(super) fn new(listing: &Listing) -> Self {
        let mut helpers = Self {
            pairs: false,
            pair_capture: false,
            pair_bind: false,
            scalar: false,
            fixed: super::fixed::helpers(listing),
            aggregates: super::aggregate::helpers(listing),
            events: HashMap::new(),
            records: HashMap::new(),
            buffer16: HashSet::new(),
            returns: HashMap::new(),
        };
        for helper in &listing.helpers {
            let text = helper.lines.join("\n");
            if text.contains("Borrowed event views; each access performs the original VM load without caching.") {
                for (view, layout) in event_layouts(&text) {
                    helpers.events.insert(format!("{}.{view}", helper.name), layout);
                }
            }
            if helper.name == "PairValues" {
                helpers.pairs = text.contains("public Pair16 CopyFrom(VmValue source)")
                    && text.contains("Vm.Intrinsic(\"copy_bytes\", 0, address, source, 16);")
                    && text.contains("return Capture(values);");
                helpers.pair_capture = text.contains("public static Pair16 Capture(VmValues values)")
                    && text.contains("VmValue word0 = values[0];")
                    && text.contains("VmValue word1 = values[1];")
                    && text.contains("return new Pair16(word0, word1);");
                helpers.pair_bind = text.contains("return new FramePair16(storage, start);")
                    && text.contains("public ref VmValue Word0 => ref storage[start];")
                    && text.contains("public ref VmValue Word1 => ref storage[start + 1];")
                    && text.contains("Word0 = value.Word0;")
                    && text.contains("Word1 = value.Word1;");
            }
            if helper.name.starts_with("ScalarValueWorkspace") {
                helpers.scalar |= text.contains("public VmValue Int32At(int cell, VmValue value)")
                    && text.contains("store_i32(address, 0x0UL, storage[cell + 2]);")
                    && text.contains("Array.Copy(storage, cell, storage, cell + 2, 1);")
                    && text.contains("Array.Clear(storage, cell, 1);")
                    && text.contains("return storage[cell];");
            }
            if text.contains("Frame-backed records; field labels describe observed byte offsets.") {
                helpers.records.insert(helper.name.clone(), record_layouts(&text));
                if text.contains("Snapshot16 ReadFrom(VmValue source)")
                    && text.contains("Vm.Intrinsic(\"copy_bytes\", 0, address, source, 16);")
                    && text.contains("return new Snapshot16(cell0, cell1);")
                    && text.contains(
                        "Vm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues(cell0, cell1), 0), 16);",
                    )
                {
                    helpers.buffer16.insert(format!("{}.Buffer16", helper.name));
                }
            }
            if text.contains("Return records retain immutable snapshots and live cells in the original frame.") {
                helpers.returns.insert(helper.name.clone(), record_layouts(&text));
            }
        }
        helpers
    }

    pub(super) fn pair_returns(&self, body: &mut Vec<Stmt>, tables: &super::listing::Tables) {
        if !self.pair_capture || !self.pair_bind {
            return;
        }
        let mut pairs = HashSet::new();
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Local { name, init: Some(init), by_ref: false, .. } = stmt {
                    if args_of::<2>(init, "PairValues.Bind16").is_some() {
                        pairs.insert(name.clone());
                    }
                }
            }
        });
        if pairs.is_empty() {
            return;
        }
        walk_exprs_mut(body, &mut |expr| {
            let Expr::Call(callee, args) = expr else { return };
            let Expr::Member(receiver, method) = &**callee else { return };
            let Expr::Name(pair) = &**receiver else { return };
            let [value] = args.as_mut_slice() else { return };
            if method != "Store" || !pairs.contains(pair) {
                return;
            }
            let Some([source]) = args_of(value, "PairValues.Capture") else { return };
            let Some((callee, _)) = source.as_call() else { return };
            if callee
                .strip_prefix("Natives.")
                .and_then(|name| tables.natives.get(name))
                .is_some_and(|info| info.cells == Some(2))
            {
                *value = source.clone();
            }
        });
    }

    pub(super) fn buffer_copies(&self, ctx: &mut Context, body: &mut Vec<Stmt>) {
        if self.buffer16.is_empty() {
            return;
        }
        let blocked = super::cleanup::rebound_names(body);
        let span = |expr: &Expr, ctx: &Context| {
            let Expr::Member(base, field) = expr else { return None };
            let Expr::Name(local) = &**base else { return None };
            if blocked.contains(local) {
                return None;
            }
            Some(((**base).clone(), ctx.object_span(base, field, 16)?))
        };
        walk_exprs_mut(body, &mut |expr| {
            let Expr::Call(callee, args) = expr else { return };
            let Expr::Member(snapshot, copy) = &**callee else { return };
            let [destination] = args.as_slice() else { return };
            let Expr::Call(read, inputs) = &**snapshot else { return };
            let Expr::Member(buffer, from) = &**read else { return };
            let [source] = inputs.as_slice() else { return };
            let Some((allocator, [])) = buffer.as_call() else { return };
            if copy != "CopyTo" || from != "ReadFrom" || !self.buffer16.contains(&allocator) {
                return;
            }
            if let (Some((target, offset)), Some((source, source_offset))) = (span(destination, ctx), span(source, ctx))
            {
                let target = ctx.field(target, offset, None);
                let source = ctx.field(source, source_offset, None);
                *expr = Expr::Assign("=".into(), Box::new(target), Box::new(source));
            }
        });
    }

    pub(super) fn rewrite(&self, body: &mut Vec<Stmt>) {
        let uses = name_uses(body);
        let mut indexes: HashMap<String, (usize, u64)> = HashMap::new();
        let mut escaped = HashSet::new();
        let mut written_indices = HashSet::new();
        walk_exprs(body, &mut |expr| {
            if let Expr::Unary(op, target) = expr {
                if matches!(op.as_str(), "ref" | "out" | "&") {
                    target.walk(&mut |operand| {
                        if let Expr::Name(name) = operand {
                            escaped.insert(name.clone());
                        }
                    });
                }
            }
            let write = match expr {
                Expr::Assign(_, target, _) => Some(target),
                Expr::Postfix(target, op) | Expr::Unary(op, target) if matches!(op.as_str(), "++" | "--") => {
                    Some(target)
                }
                _ => None,
            };
            if let Some(Expr::Index(base, _)) = write.map(Box::as_ref) {
                if let Expr::Name(name) = &**base {
                    written_indices.insert(name.clone());
                }
            }
            if let Expr::Index(base, operands) = expr {
                if let (Expr::Name(local), [index]) = (&**base, operands.as_slice()) {
                    if let Some(index) = parse_number_expr(index) {
                        let (count, largest) = indexes.entry(local.clone()).or_default();
                        *count += 1;
                        *largest = (*largest).max(index);
                    }
                }
            }
        });
        // A ref local binds to its initializer even though the AST omits the
        // second `ref` token from that initializer.
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Local { by_ref: true, init: Some(init), .. } = stmt {
                    init.walk(&mut |operand| {
                        if let Expr::Name(name) = operand {
                            escaped.insert(name.clone());
                        }
                    });
                }
            }
        });
        let mut scalars = HashSet::new();
        walk_blocks_mut(body, &mut |block| {
            let mut i = 0;
            while i < block.len() {
                if let Some((local, ty, width, source)) =
                    short_copy(block.get(i..i + 2), &uses, &indexes, &escaped, &written_indices)
                {
                    let Stmt::Local { ty: declared, init, .. } = &mut block[i] else { unreachable!() };
                    *declared = ty.into();
                    *init = Some(call(name(&format!("load_u{}", width * 8)), vec![source, Expr::Num("0".into())]));
                    scalars.insert(local);
                    block.remove(i + 1);
                } else if let Some((size, source)) = private_copy(block.get(i..i + 2), &uses, &indexes, &escaped) {
                    let Stmt::Local { ty, init, .. } = &mut block[i] else { unreachable!() };
                    *ty = format!("Struct{size}");
                    *init = Some(read_struct(ty, source));
                    block.remove(i + 1);
                }
                if self.pairs {
                    if let Stmt::Local { ty, init: Some(init), by_ref: false, .. } = &mut block[i] {
                        if ty == "var" && pair_source(init).is_some() {
                            *ty = "Handle16".into();
                        }
                    }
                }
                i += 1;
            }
        });
        if !scalars.is_empty() {
            walk_exprs_mut(body, &mut |expr| {
                let Expr::Index(base, _) = expr else { return };
                if let Expr::Name(variable) = &**base {
                    if scalars.contains(variable) {
                        *expr = name(variable);
                    }
                }
            });
        }
        if self.pairs {
            walk_exprs_mut(body, &mut |expr| {
                if let Some(source) = pair_source(expr) {
                    *expr = read_struct("Handle16", source.clone());
                }
            });
        }
        if self.pair_bind {
            lower_private_pairs(body, &uses, &escaped);
        }
        super::aggregate::lower(body, &self.aggregates);
        super::fixed::lower(body, &self.fixed);
        if self.scalar {
            lower_scalars(body);
        }
        if !self.records.is_empty() || !self.returns.is_empty() {
            self.lower_records(body);
        }
        whole_struct_copies(body);
        lower_single_cell_refs(body);
    }

    pub(super) fn borrowed_event(&self, body: &mut Vec<Stmt>, function: &Function, index: usize, hints: &mut Hints) {
        let Some(Stmt::Local {
            ty,
            name: borrowed,
            init: Some(Expr::New { ty: view, args, array: false, init: None }),
            by_ref: false,
        }) = body.first()
        else {
            return;
        };
        if ty != "var" {
            return;
        }
        let Some(layout) = self.events.get(view) else { return };
        let [Expr::Name(param)] = args.as_slice() else { return };
        if !function.params.iter().any(|p| p.name == *param && p.ty == "VmValue") {
            return;
        }
        let member_name = |expr: &Expr| {
            let Expr::Member(receiver, field) = expr else { return None };
            receiver.is_name(borrowed).then(|| layout.fields.get(field)).flatten()
        };
        let mut matched = 0;
        let mut count = 0;
        walk_exprs(&body[1..], &mut |expr| {
            count += usize::from(expr.is_name(borrowed));
            matched += usize::from(member_name(expr).is_some());
        });
        if matched == 0 || matched != count || super::recover::reassigned(body, param) {
            return;
        }
        hints.parameters.insert((index, param.clone()), layout.ty.into());
        let borrowed = borrowed.clone();
        let param = param.clone();
        if self.pairs && layout.first_read >= 16 {
            walk_blocks_mut(body, &mut |block| {
                for stmt in block {
                    let Stmt::Local { ty, init: Some(init), by_ref: false, .. } = stmt else { continue };
                    if ty == "var"
                        && pair_source(init)
                            .and_then(|source| args_of(source, "byte_offset"))
                            .is_some_and(|[base, offset]| base.is_name(&param) && parse_number_expr(offset) == Some(0))
                    {
                        *ty = "Handle16".into();
                        *init = member(name(&param), "field_00");
                    }
                }
            });
        }
        walk_exprs_mut(&mut body[1..], &mut |expr| {
            if let Expr::Member(receiver, field) = expr {
                if receiver.is_name(&borrowed) {
                    *expr = member(name(&param), &layout.fields[field]);
                }
            }
        });
        body.remove(0);
    }

    fn lower_records(&self, body: &mut Vec<Stmt>) {
        let uses = name_uses(body);
        let shared = self.shared_record_frames(body, &uses);
        let mut frames = HashSet::new();
        walk_blocks_mut(body, &mut |block| {
            let mut i = 0;
            while i + 1 < block.len() {
                let Some(plan) = record_plan(self, block, i, &uses, &shared) else {
                    i += 1;
                    continue;
                };
                let Stmt::Local { ty, init, .. } = &mut block[i] else { unreachable!() };
                *ty = ty_name(plan.bytes);
                *init = Some(name("default"));
                if let Some((snapshot, result)) = plan.snapshot {
                    let Stmt::Local { ty: result_ty, init, .. } = &mut block[snapshot] else { unreachable!() };
                    *result_ty = ty_name(plan.bytes);
                    *init = Some(name(&plan.record));
                    lower_record_stores(&mut block[snapshot + 1..], &result, &plan.fields);
                    // `ToValues` only repackages the same cells for the VM return.
                    walk_exprs_mut(&mut block[snapshot + 1..], &mut |expr| {
                        if method(expr, &result, "ToValues", 0).is_some() {
                            *expr = name(&result);
                        }
                    });
                    lower_record_stores(&mut block[i + 1..snapshot], &plan.record, &plan.fields);
                } else {
                    let end = plan.copy.expect("copy plan");
                    let Stmt::Expr(expr) = &block[end] else { unreachable!() };
                    let destination = record_destination(expr, &plan.record).unwrap();
                    block[end] =
                        Stmt::Expr(Expr::Assign("=".into(), Box::new(destination), Box::new(name(&plan.record))));
                    lower_record_stores(&mut block[i + 1..end], &plan.record, &plan.fields);
                }
                frames.insert(plan.frame);
                i += 1;
            }
        });
        if !frames.is_empty() {
            let remaining = name_uses(body);
            walk_blocks_mut(body, &mut |block| {
                block.retain(|stmt| {
                    !matches!(stmt,
                        Stmt::Local { name, ty, by_ref: false, init: Some(array) }
                            if ty == "Value[]" && array_length(array).is_some()
                            && frames.contains(name) && !remaining.contains_key(name)
                    )
                });
            });
        }
    }

    fn shared_record_frames(&self, body: &[Stmt], uses: &HashMap<String, usize>) -> HashMap<String, u64> {
        let mut frames: HashMap<_, _> = body
            .iter()
            .filter_map(|stmt| {
                let Stmt::Local { ty, name, init: Some(array), by_ref: false } = stmt else { return None };
                (ty == "Value[]").then(|| Some((name.clone(), (array_length(array)?, Vec::new())))).flatten()
            })
            .collect();
        if frames.is_empty() {
            return HashMap::new();
        }
        walk_exprs(body, &mut |expr| {
            let Some((callee, [Expr::Name(frame), start])) = expr.as_call() else { return };
            let Some((_, ranges)) = frames.get_mut(frame) else { return };
            let Some((helper, shape)) = callee.strip_suffix(".ClearAt").and_then(|callee| callee.split_once(".Record"))
            else {
                return;
            };
            let Ok(bytes) = shape.parse::<u64>() else { return };
            let Some(start) = parse_number_expr(start) else { return };
            if bytes != 0
                && bytes % 8 == 0
                && self.records.get(helper).is_some_and(|layouts| layouts.contains_key(&bytes))
            {
                if let Some(end) = start.checked_add(bytes / 8) {
                    ranges.push((start, end));
                }
            }
        });
        frames
            .into_iter()
            .filter_map(|(name, (length, mut ranges))| {
                ranges.sort_unstable();
                (ranges.len() > 1
                    && uses.get(&name) == Some(&ranges.len())
                    && ranges.iter().all(|range| range.1 <= length)
                    && ranges.windows(2).all(|pair| pair[0].1 <= pair[1].0))
                .then_some((name, length))
            })
            .collect()
    }
}

struct EventLayout {
    ty: &'static str,
    fields: HashMap<String, String>,
    first_read: u64,
}

static EVENT_FIELD: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^public VmValue (\w+) => load_(?:i32|u8)\(address, 0x([0-9A-Fa-f]+)UL\);$").expect("regex")
});

fn event_layouts(text: &str) -> HashMap<&str, EventLayout> {
    let mut layouts = HashMap::new();
    let mut ty = None;
    for line in text.lines().map(str::trim) {
        if let Some(view) = line.strip_prefix("public readonly struct ") {
            ty = match view {
                "MembershipEventView" => Some((view, "MembershipEvent")),
                "NamedResourceView" => Some((view, "NamedResourceEvent")),
                _ => None,
            };
        }
        if let (Some((view, ty)), Some(field)) = (ty, EVENT_FIELD.captures(line)) {
            let offset = u64::from_str_radix(&field[2], 16).unwrap_or(0);
            let layout =
                layouts.entry(view).or_insert_with(|| EventLayout { ty, fields: HashMap::new(), first_read: offset });
            layout.first_read = layout.first_read.min(offset);
            layout.fields.insert(field[1].to_string(), super::derived::camel(&field[1]));
        }
    }
    layouts
}

pub(super) fn ty_name(bytes: u64) -> String {
    format!("Struct{bytes}")
}

pub(super) fn read_struct(ty: &str, source: Expr) -> Expr {
    if let Some([Expr::New { ty: values, args, array: false, init: None }, offset]) = args_of(&source, "Vm.Address") {
        let bytes = if ty == "Handle16" { Some(16) } else { ty.strip_prefix("Struct").and_then(|n| n.parse().ok()) };
        if values == "Values" && parse_number_expr(offset) == Some(0) && bytes == args.len().checked_mul(8) {
            return Expr::New { ty: ty.to_string(), args: args.clone(), array: false, init: None };
        }
    }
    call(name(&format!("ReadStruct<{ty}>")), vec![source])
}

fn pair_source(expr: &Expr) -> Option<&Expr> {
    let Expr::Call(callee, args) = expr else { return None };
    let Expr::Member(buffer, member) = &**callee else { return None };
    let [source] = args.as_slice() else { return None };
    if member == "CopyFrom" && args_of::<0>(buffer, "PairValues.Allocate16").is_some() {
        Some(source)
    } else {
        None
    }
}

fn private_copy(
    sequence: Option<&[Stmt]>,
    uses: &HashMap<String, usize>,
    indexes: &HashMap<String, (usize, u64)>,
    escaped: &HashSet<String>,
) -> Option<(u64, Expr)> {
    let [Stmt::Local { ty, name: local, init: Some(init), by_ref: false }, Stmt::Expr(copy)] = sequence? else {
        return None;
    };
    let [cells] = args_of(init, "zero_slots")?;
    let [target, source, length] = args_of(copy, "Intrinsics.copy_bytes")?;
    let cells = parse_number_expr(cells)?;
    let bytes = parse_number_expr(length)?;
    let &(count, largest) = indexes.get(local)?;
    if ty != "Values"
        || bytes == 0
        || escaped.contains(local)
        || cells.checked_mul(8)? != bytes
        || largest >= cells
        || uses.get(local) != Some(&(count + 1))
        || !scratch_address(target, local)
    {
        return None;
    }
    let mut reads_destination = false;
    source.walk(&mut |expr| reads_destination |= expr.is_name(local));
    (!reads_destination).then(|| (bytes, source.clone()))
}

fn method<'a>(expr: &'a Expr, receiver: &str, method: &str, arity: usize) -> Option<&'a [Expr]> {
    let Expr::Call(callee, args) = expr else { return None };
    let Expr::Member(base, field) = &**callee else { return None };
    (args.len() == arity && field == method && base.is_name(receiver)).then_some(args)
}

pub(super) fn array_length(expr: &Expr) -> Option<u64> {
    let Expr::New { ty, args, array: true, init: None } = expr else { return None };
    let [size] = args.as_slice() else { return None };
    (ty == "Value").then(|| parse_number_expr(size)).flatten()
}

fn lower_scalars(body: &mut Vec<Stmt>) {
    let uses = name_uses(body);
    walk_blocks_mut(body, &mut |block| {
        let mut i = 0;
        while i < block.len() {
            let workspace = match &block[i] {
                Stmt::Local {
                    ty,
                    name,
                    by_ref: false,
                    init: Some(Expr::New { ty: init, args, array: false, init: None }),
                } if ty == "var" && init.starts_with("ScalarValueWorkspace") => {
                    if let [array] = args.as_slice() {
                        array_length(array).map(|size| (name.clone(), size))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some((workspace, size)) = workspace else {
                i += 1;
                continue;
            };
            let valid = |expr: &Expr| {
                method(expr, &workspace, "Int32At", 2)
                    .and_then(|args| parse_number_expr(&args[0]))
                    .and_then(|index| index.checked_add(2))
                    .is_some_and(|last| last < size)
            };
            let mut matched = 0;
            walk_exprs(&block[i + 1..], &mut |expr| matched += usize::from(valid(expr)));
            if uses.get(&workspace).copied().unwrap_or(0) != matched {
                i += 1;
                continue;
            }
            walk_exprs_mut(&mut block[i + 1..], &mut |expr| {
                if valid(expr) {
                    let Expr::Call(_, args) = expr else { unreachable!() };
                    *expr = Expr::Cast("uint".into(), Box::new(args.pop().unwrap()));
                }
            });
            block.remove(i);
        }
    });
}

struct RecordPlan {
    frame: String,
    record: String,
    bytes: u64,
    fields: RecordFields,
    /// Index of the snapshot, followed by the result variable.
    snapshot: Option<(usize, String)>,
    copy: Option<usize>,
}

fn record_store<'a>(expr: &'a Expr, record: &str) -> Option<(&'a str, &'a Expr)> {
    let Expr::Call(callee, args) = expr else { return None };
    let Expr::Member(field, store) = &**callee else { return None };
    let Expr::Member(base, field) = &**field else { return None };
    let [value] = args.as_slice() else { return None };
    (store == "Store" && base.is_name(record)).then_some((field, value))
}

fn lower_record_stores(body: &mut [Stmt], record: &str, fields: &RecordFields) {
    walk_exprs_mut(body, &mut |expr| {
        if let Some((field, value)) = record_store(expr, record) {
            let (label, range) = fields.get(field).expect("checked store");
            let mut value = value.clone();
            // A four-byte destination already commits only the low 32 bits.
            if range.end - range.start == 4 {
                if let Expr::Cast(width, inner) = &value {
                    if matches!(width.as_str(), "int" | "uint") {
                        value = (**inner).clone();
                    }
                }
            }
            *expr = Expr::Assign("=".into(), Box::new(member(name(record), label)), Box::new(value));
        }
    });
}

type RecordFields = HashMap<String, (String, std::ops::Range<u64>)>;
type RecordLayouts = HashMap<u64, RecordFields>;

static RECORD_STRUCT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^public readonly struct (?:Record|Result)(\d+)$").expect("regex"));
static FIELD: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^public (I8|U8|I16|U16|I32|U32|I64|U64|F32|F64|Ref)Field (\w+) => new \w+Field\(Vm\.Address\(storage, start\), 0x([0-9A-Fa-f]+)(?:UL)?\);$").expect("regex")
});
static FIELD_ALIAS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^public \w+Field (\w+) => (\w+);$").expect("regex"));

fn record_layouts(text: &str) -> RecordLayouts {
    let mut result = RecordLayouts::new();
    let mut size = None;
    let mut aliases = Vec::new();
    let mut kinds = HashMap::new();
    let mut conflicts = HashSet::new();
    for line in text.lines().map(str::trim) {
        if line.starts_with("public readonly struct ") {
            size = RECORD_STRUCT.captures(line).and_then(|c| c[1].parse::<u64>().ok());
        }
        let Some(size) = size else { continue };
        if let Some(field) = FIELD.captures(line) {
            let width = match &field[1] {
                "I8" | "U8" => 1,
                "I16" | "U16" => 2,
                "I32" | "U32" | "F32" => 4,
                _ => 8,
            };
            let Ok(at) = u64::from_str_radix(&field[3], 16) else { continue };
            let Some(end) = at.checked_add(width).filter(|end| *end <= size) else { continue };
            let kind = field[1].to_string();
            if kinds.insert((size, at, end), kind.clone()).is_some_and(|old| old != kind) {
                conflicts.insert((size, at, end));
            }
            let label = format!("field_{at:02X}");
            let fields = result.entry(size).or_default();
            fields.insert(field[2].to_string(), (label.clone(), at..end));
            // The ordinary member pass may already have removed the width spelling.
            fields
                .entry(label.clone())
                .and_modify(|(_, old)| {
                    if *old != (at..end) {
                        *old = 0..0; // ambiguous
                    }
                })
                .or_insert((label, at..end));
        }
        if let Some(alias) = FIELD_ALIAS.captures(line) {
            aliases.push((size, alias[1].to_string(), alias[2].to_string()));
        }
    }
    for (size, label, source) in aliases {
        let Some(fields) = result.get_mut(&size) else { continue };
        if let Some((_, range)) = fields.get(&source).cloned() {
            let mut chars = label.chars();
            let preferred = chars.next().unwrap().to_ascii_lowercase().to_string() + chars.as_str();
            for (name, current) in fields.values_mut() {
                if *current == range {
                    *name = preferred.clone();
                }
            }
            fields.insert(label, (preferred, range));
        }
    }
    for (size, fields) in &mut result {
        fields.retain(|_, (_, range)| !conflicts.contains(&(*size, range.start, range.end)));
    }
    result
}

fn record_destination(expr: &Expr, record: &str) -> Option<Expr> {
    let Expr::Call(callee, args) = expr else { return None };
    let Expr::Member(snapshot, copy) = &**callee else { return None };
    let [Expr::Member(object, field)] = args.as_slice() else { return None };
    let offset = field.strip_prefix("Address_")?;
    if copy != "CopyTo"
        || !matches!(&**object, Expr::Name(_))
        || u64::from_str_radix(offset, 16).is_err()
        || method(snapshot, record, "Snapshot", 0).is_none()
    {
        return None;
    }
    Some(member((**object).clone(), &format!("field_{offset}")))
}

fn record_plan(
    helpers: &Helpers,
    block: &[Stmt],
    at: usize,
    uses: &HashMap<String, usize>,
    shared: &HashMap<String, u64>,
) -> Option<RecordPlan> {
    let Stmt::Local { ty, name: record, init: Some(clear), by_ref: false } = &block[at] else { return None };
    if ty != "var" {
        return None;
    }
    let (callee, [Expr::Name(frame), start]) = clear.as_call()? else { return None };
    let (helper, shape) = callee.strip_suffix(".ClearAt")?.split_once(".Record")?;
    let bytes: u64 = shape.parse().ok()?;
    let returns = helpers.returns.contains_key(helper);
    let fields = helpers.records.get(helper).or_else(|| helpers.returns.get(helper))?.get(&bytes)?;
    let size = if let Some(&size) = shared.get(frame).filter(|_| !returns) {
        size
    } else {
        if uses.get(frame) != Some(&1) {
            return None;
        }
        let prior = block[..at].iter().rfind(
            |stmt| matches!(stmt, Stmt::Local { ty, name, by_ref: false, .. } if ty == "Value[]" && name == frame),
        )?;
        let Stmt::Local { init: Some(array), .. } = prior else { return None };
        array_length(array)?
    };
    let cells = bytes / 8;
    let start = parse_number_expr(start)?;
    if bytes == 0 || bytes % 8 != 0 || start.checked_add(cells)? > size {
        return None;
    }
    let rest = &block[at + 1..];
    let stores =
        rest.iter().take_while(|stmt| matches!(stmt, Stmt::Expr(expr) if record_store(expr, record).is_some())).count();
    if uses.get(record) != Some(&(stores + 1)) {
        return None;
    }
    let mut ranges: Vec<std::ops::Range<u64>> = Vec::new();
    let mut valid_field = |field: &str| {
        let Some((_, range)) = fields.get(field) else { return false };
        if range.is_empty()
            || ranges.iter().any(|other| other != range && other.start < range.end && range.start < other.end)
        {
            return false;
        }
        if !ranges.contains(range) {
            ranges.push(range.clone());
        }
        true
    };
    for stmt in &rest[..stores] {
        let Stmt::Expr(expr) = stmt else { unreachable!() };
        if !valid_field(record_store(expr, record).unwrap().0) {
            return None;
        }
    }
    let mut plan = RecordPlan {
        frame: frame.clone(),
        record: record.clone(),
        bytes,
        fields: fields.clone(),
        snapshot: None,
        copy: None,
    };
    let end_at = at + stores + 1;
    match block.get(end_at)? {
        Stmt::Expr(expr) if !returns => {
            let Expr::Member(object, field) = record_destination(expr, record)? else { return None };
            let copy_start = super::rewrite::field_offset(&field)?;
            let copy_end = copy_start.checked_add(bytes)?;
            let mut overlapping = false;
            walk_exprs(block, &mut |expr| {
                if let Expr::Member(base, field) = expr {
                    if **base == *object {
                        if let Some(at) = super::rewrite::field_offset(field) {
                            overlapping |= at < copy_end && at.checked_add(8).is_some_and(|end| end > copy_start);
                        }
                    }
                }
            });
            if overlapping {
                return None;
            }
            plan.copy = Some(end_at);
        }
        Stmt::Local { ty, name: result, init: Some(snapshot), by_ref: false } if ty == "var" && returns => {
            let [destination] = method(snapshot, record, "SnapshotTo", 1)? else { return None };
            let destination = parse_number_expr(destination)?;
            let end = destination.checked_add(cells)?;
            if end > size || (destination < start + cells && start < end) {
                return None;
            }
            let mut matched = 0;
            let mut valid = true;
            walk_exprs(&block[end_at + 1..], &mut |expr| {
                if let Some((field, _)) = record_store(expr, result) {
                    valid &= valid_field(field);
                    matched += 1;
                } else if method(expr, result, "ToValues", 0).is_some() {
                    matched += 1;
                }
            });
            if !valid || matched == 0 || uses.get(result) != Some(&matched) {
                return None;
            }
            plan.snapshot = Some((end_at, result.clone()));
        }
        _ => return None,
    }
    Some(plan)
}

/// Apply the constant pool's whole-array byte copy to a fresh fixed array of
/// blittable integer/enum elements. The descriptor size must exactly fill it.
pub(super) fn constant_arrays(program: &crate::program::Program, ctx: &Context, body: &mut Vec<Stmt>) {
    walk_blocks_mut(body, &mut |block| {
        let mut at = 0;
        while at + 1 < block.len() {
            if let Some(elements) = constant_elements(program, ctx, &block[at], &block[at + 1]) {
                let Stmt::Local { init: Some(Expr::New { args, init, .. }), .. } = &mut block[at] else {
                    unreachable!()
                };
                args.clear();
                *init = Some(elements);
                block.remove(at + 1);
            }
            at += 1;
        }
    });
}

fn constant_elements(
    program: &crate::program::Program,
    ctx: &Context,
    declaration: &Stmt,
    copy: &Stmt,
) -> Option<Vec<(Option<String>, Expr)>> {
    let Stmt::Local { name, by_ref: false, init: Some(Expr::New { ty, args, array: true, init: None }), .. } =
        declaration
    else {
        return None;
    };
    let [size] = args.as_slice() else { return None };
    let Stmt::Expr(copy) = copy else { return None };
    let [array, descriptor] = args_of(copy, "Intrinsics.initialize_from_constant")?;
    if !array.is_name(name) {
        return None;
    }
    let count = usize::try_from(parse_number_expr(size)?).ok()?;
    let element = ctx.model.meta(ctx.allocation_type(ty)?)?;
    // 41 is System.Enum in the builtin table (hex 41).
    if element.parent != crate::roles::TypeRef::Builtin(41) || !matches!(element.size, 1 | 2 | 4 | 8) {
        return None;
    }
    let width = usize::from(element.size);
    let bytes = program.array_initializer(parse_number_expr(descriptor)?)?;
    if count == 0 || count > 256 || bytes.len() != count.checked_mul(width)? {
        return None;
    }
    Some(
        bytes
            .chunks_exact(width)
            .map(|cell| {
                let mut value = [0; 8];
                value[..width].copy_from_slice(cell);
                (None, Expr::Num(format!("0x{:0digits$X}", u64::from_le_bytes(value), digits = width * 2)))
            })
            .collect(),
    )
}

fn lower_private_pairs(body: &mut Vec<Stmt>, uses: &HashMap<String, usize>, escaped: &HashSet<String>) {
    let mut indexed = HashMap::<String, Vec<u64>>::new();
    let mut members = HashMap::<String, usize>::new();
    walk_exprs(body, &mut |expr| match expr {
        Expr::Index(base, args) => {
            if let (Expr::Name(frame), [cell]) = (&**base, args.as_slice()) {
                if let Some(cell) = parse_number_expr(cell) {
                    indexed.entry(frame.clone()).or_default().push(cell);
                }
            }
        }
        Expr::Member(object, _) => {
            if let Expr::Name(object) = &**object {
                *members.entry(object.clone()).or_default() += 1;
            }
        }
        _ => {}
    });
    let mut lowered = HashSet::new();
    walk_blocks_mut(body, &mut |block| {
        let mut arrays = HashMap::new();
        for stmt in block.iter_mut() {
            let Stmt::Local { ty, name, init: Some(init), by_ref: false } = stmt else { continue };
            if ty == "Value[]" {
                if let Some(length) = array_length(init) {
                    arrays.insert(name.clone(), length);
                }
                continue;
            }
            let Some([Expr::Name(frame), first]) = args_of(init, "PairValues.Bind16") else { continue };
            let (Some(first), Some(length)) = (parse_number_expr(first), arrays.get(frame)) else { continue };
            let Some(end) = first.checked_add(2) else { continue };
            let cells = indexed.get(frame).map(Vec::as_slice).unwrap_or_default();
            if ty != "var"
                || end > *length
                || cells.iter().any(|cell| (first..end).contains(cell) || cell >= length)
                || uses.get(frame) != Some(&(cells.len() + 1))
                || escaped.contains(frame)
                || members.get(name) != uses.get(name)
                || escaped.contains(name)
            {
                continue;
            }
            *ty = "Handle16".into();
            *init = Expr::Name("default".into());
            lowered.insert(name.clone());
        }
    });
    if lowered.is_empty() {
        return;
    }
    walk_exprs_mut(body, &mut |expr| {
        let Expr::Call(callee, args) = expr else { return };
        let Expr::Member(receiver, method) = &**callee else { return };
        let Expr::Name(local) = &**receiver else { return };
        if !lowered.contains(local) {
            return;
        }
        match (method.as_str(), args.as_slice()) {
            ("Read", []) => *expr = name(local),
            ("Store", [value]) => *expr = Expr::Assign("=".into(), Box::new(name(local)), Box::new(value.clone())),
            _ => {}
        }
    });
}

fn short_copy(
    sequence: Option<&[Stmt]>,
    uses: &HashMap<String, usize>,
    indexes: &HashMap<String, (usize, u64)>,
    escaped: &HashSet<String>,
    written: &HashSet<String>,
) -> Option<(String, &'static str, u64, Expr)> {
    let [Stmt::Local { ty, name: local, init: Some(init), by_ref: false }, Stmt::Expr(copy)] = sequence? else {
        return None;
    };
    let [cells] = args_of(init, "zero_slots")?;
    let [target, source, length] = args_of(copy, "Intrinsics.copy_bytes")?;
    let width = parse_number_expr(length)?;
    let ty = if ty == "Values" && parse_number_expr(cells) == Some(1) {
        match width {
            1 => "byte",
            2 => "ushort",
            4 => "uint",
            _ => return None,
        }
    } else {
        return None;
    };
    let &(count, largest) = indexes.get(local)?;
    if largest != 0
        || uses.get(local) != Some(&(count + 1))
        || escaped.contains(local)
        || written.contains(local)
        || !scratch_address(target, local)
    {
        return None;
    }
    let source = match args_of(source, "byte_offset") {
        Some([address, offset]) if parse_number_expr(offset) == Some(0) => address,
        _ => source,
    };
    let mut aliases_destination = false;
    source.walk(&mut |expr| aliases_destination |= expr.is_name(local));
    (!aliases_destination).then(|| (local.clone(), ty, width, source.clone()))
}

fn whole_struct_copies(body: &mut Vec<Stmt>) {
    let mut locals = HashMap::new();
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let Stmt::Local { ty, name, by_ref, .. } = stmt else { continue };
            let size = if *by_ref { None } else { ty.strip_prefix("Struct").and_then(|size| size.parse::<u64>().ok()) };
            locals.entry(name.clone()).and_modify(|prior| *prior = None).or_insert(size);
        }
    });
    if !locals.values().any(Option::is_some) {
        return;
    }
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let Stmt::Expr(expr) = stmt else { continue };
            let Some([dst, src, length]) = args_of(expr, "Intrinsics.copy_bytes") else { continue };
            let Some(length) = parse_number_expr(length).filter(|length| *length != 0) else { continue };
            let whole = |address: &Expr| {
                let [Expr::Name(local), index] = args_of(address, "Vm.Address")? else { return None };
                (parse_number_expr(index) == Some(0) && locals.get(local) == Some(&Some(length))).then(|| name(local))
            };
            if let (Some(dst), Some(src)) = (whole(dst), whole(src)) {
                *expr = Expr::Assign("=".into(), Box::new(dst), Box::new(src));
            }
        }
    });
}

fn is_low_level_address_callee(name: &str) -> bool {
    name.starts_with("load_")
        || name.starts_with("store_")
        || name.starts_with("Intrinsics.")
        || name.starts_with("Array.")
        || name.starts_with("PairValues.")
        || matches!(name, "byte_offset" | "Vm.Intrinsic" | "Vm.Address")
}

fn single_cell_locals_arg(expr: &Expr) -> Option<u64> {
    if let Some([base, index]) = args_of(expr, "Vm.Address") {
        if base.is_name("locals") {
            return parse_number_expr(index);
        }
    }
    if let Expr::Unary(op, inner) = expr {
        if op == "ref" {
            if let Expr::Index(base, indices) = &**inner {
                if base.is_name("locals") && indices.len() == 1 {
                    return parse_number_expr(&indices[0]);
                }
            }
        }
    }
    None
}

fn stmt_mentions(stmt: &Stmt, target: &str) -> bool {
    let mut found = false;
    let slice = std::slice::from_ref(stmt);
    walk_exprs(slice, &mut |expr| {
        if expr.is_name(target) {
            found = true;
        }
    });
    found
}

/// In source view, when `Value[] locals = new Value[N];` survives only because individual
/// standalone locals are passed by address to calls (e.g. `Vm.Address(locals, 29)`),
/// replace the backing array and `ref` aliases with plain locals passed by `ref local_N`.
fn lower_single_cell_refs(body: &mut Vec<Stmt>) {
    let Some(array_decl_idx) = body.iter().position(|stmt| {
        matches!(
            stmt,
            Stmt::Local {
                ty,
                name,
                init: Some(Expr::New { array: true, init: None, .. }),
                by_ref: false,
            } if name == "locals" && matches!(ty.as_str(), "VmValue[]" | "Value[]")
        )
    }) else {
        return;
    };
    let mut aliases: HashMap<u64, (usize, String, String)> = HashMap::new();
    let mut alias_lines: HashSet<usize> = HashSet::new();
    for (idx, stmt) in body.iter().enumerate() {
        if let Stmt::Local { ty, name: alias, init: Some(Expr::Index(base, indices)), by_ref: true } = stmt {
            if base.is_name("locals") && indices.len() == 1 {
                if let Some(slot) = parse_number_expr(&indices[0]) {
                    if aliases.insert(slot, (idx, ty.clone(), alias.clone())).is_some() {
                        return;
                    }
                    alias_lines.insert(idx);
                }
            }
        }
    }
    if aliases.is_empty() {
        return;
    }
    let mut total_mentions = 0usize;
    let mut safe_mentions = 0usize;
    let mut addressed_slots: HashSet<u64> = HashSet::new();
    for (idx, stmt) in body.iter().enumerate() {
        if idx == array_decl_idx || alias_lines.contains(&idx) {
            continue;
        }
        walk_exprs(std::slice::from_ref(stmt), &mut |expr| {
            if expr.is_name("locals") {
                total_mentions += 1;
            }
            if let Expr::Call(callee, args) = expr {
                let callee_name = callee.dotted().unwrap_or_default();
                if !is_low_level_address_callee(&callee_name) {
                    for arg in args {
                        if let Some(slot) = single_cell_locals_arg(arg) {
                            if aliases.contains_key(&slot) {
                                safe_mentions += 1;
                                addressed_slots.insert(slot);
                            }
                        }
                    }
                }
            }
        });
    }
    if total_mentions == 0 || total_mentions != safe_mentions {
        return;
    }
    // Keep array form if an addressed slot has an adjacent kept alias without its own address
    // (indicating a multi-cell struct whose trailing slot lives at slot + 1).
    for &slot in &addressed_slots {
        if aliases.contains_key(&(slot + 1)) && !addressed_slots.contains(&(slot + 1)) {
            return;
        }
    }
    // Rewrite safe call arguments to `ref <alias>`.
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::Call(callee, args) = expr {
            let callee_name = callee.dotted().unwrap_or_default();
            if !is_low_level_address_callee(&callee_name) {
                for arg in args.iter_mut() {
                    if let Some(slot) = single_cell_locals_arg(arg) {
                        if let Some((_, _, alias_name)) = aliases.get(&slot) {
                            *arg = Expr::Unary("ref".into(), Box::new(name(alias_name)));
                        }
                    }
                }
            }
        }
    });
    // Convert `ref Value local_N = ref locals[N];` into `Value local_N = default;`
    // and remember converted names so we can sink declarations to their first top-level init.
    let mut converted: Vec<(String, String)> = Vec::new();
    for (&slot, (idx, ty, alias_name)) in &aliases {
        let _ = slot;
        body[*idx] = Stmt::Local {
            ty: ty.clone(),
            name: alias_name.clone(),
            init: Some(name("default")),
            by_ref: false,
        };
        converted.push((alias_name.clone(), ty.clone()));
    }
    body.remove(array_decl_idx);
    // Sink `Value local_N = default;` into its first top-level assignment `local_N = rhs;`
    // when nothing mentions `local_N` before that assignment.
    for (alias_name, ty) in converted {
        let Some(decl_pos) = body.iter().position(|stmt| {
            matches!(stmt, Stmt::Local { name: n, init: Some(init), by_ref: false, .. } if n == &alias_name && init.is_name("default"))
        }) else {
            continue;
        };
        let mut sink_at = None;
        for (i, stmt) in body.iter().enumerate().skip(decl_pos + 1) {
            if let Stmt::Expr(Expr::Assign(op, target, rhs)) = stmt {
                if op == "=" && target.is_name(&alias_name) {
                    let mut rhs_uses = false;
                    rhs.walk(&mut |e| {
                        if e.is_name(&alias_name) {
                            rhs_uses = true;
                        }
                    });
                    if !rhs_uses {
                        sink_at = Some(i);
                    }
                    break;
                }
            }
            if stmt_mentions(stmt, &alias_name) {
                break;
            }
        }
        if let Some(assign_pos) = sink_at {
            if let Stmt::Expr(Expr::Assign(_, _, rhs)) = &body[assign_pos] {
                body[assign_pos] = Stmt::Local {
                    ty,
                    name: alias_name,
                    init: Some((**rhs).clone()),
                    by_ref: false,
                };
                body.remove(decl_pos);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn body(text: &str) -> Vec<Stmt> {
        super::super::syntax::parse_body(text).unwrap()
    }

    fn printed(body: &[Stmt]) -> String {
        let mut lines = Vec::new();
        super::super::syntax::print_stmts(body, 0, &mut lines);
        lines.join("\n")
    }

    #[test]
    fn pair_store_accepts_two_cell_calls_without_breaking_local_pair_recovery() {
        use super::super::listing::{NativeInfo, Tables};
        let mut helpers = Helpers::new(&Listing::default());
        helpers.pair_capture = true;
        helpers.pair_bind = true;
        let mut tables = Tables::default();
        for (name, cells) in [("Two", 2), ("Three", 3)] {
            tables.natives.insert(
                name.into(),
                NativeInfo { arity: None, scalar: false, cells: Some(cells), hash: String::new(), rva: String::new() },
            );
        }
        let mut body = body(
            "var snapshot = PairValues.Capture(Natives.Two());\n             var frame = PairValues.Bind16(locals, 0);\n             frame.Store(PairValues.Capture(Natives.Two()));\n             frame.Store(PairValues.Capture(Natives.Three()));"
        );
        helpers.pair_returns(&mut body, &tables);
        let output = printed(&body);
        assert!(output.contains("snapshot = PairValues.Capture(Natives.Two());"), "{output}");
        assert!(output.contains("frame.Store(Natives.Two());"), "{output}");
        assert!(output.contains("frame.Store(PairValues.Capture(Natives.Three()));"), "{output}");
    }

    #[test]
    fn short_copies_read_only_private_zero_filled_cells() {
        let storage = Helpers::new(&Listing::default());
        let input = "Values scratch = zero_slots(1);\n            Intrinsics.copy_bytes(Vm.Address(scratch, 0), byte_offset(source, 0), 4);\n            Use(scratch[0]);";
        let mut valid = body(input);
        storage.rewrite(&mut valid);
        assert_eq!(printed(&valid), "uint scratch = load_u32(source, 0);\nUse(scratch);");
        for suffix in ["\nscratch[0] = other;", "\nref Value alias = ref scratch[0];", "\nUse(Vm.Address(scratch, 0));"]
        {
            let mut invalid = body(&format!("{input}{suffix}"));
            storage.rewrite(&mut invalid);
            assert!(printed(&invalid).contains("Intrinsics.copy_bytes"), "{invalid:?}");
        }
    }

    #[test]
    fn copies_need_two_whole_structs_of_the_same_width() {
        let mut body = body(
            "Struct16 dst = default;\nStruct16 src = default;\n            Intrinsics.copy_bytes(Vm.Address(dst, 0), Vm.Address(src, 0), 16);\n            Intrinsics.copy_bytes(Vm.Address(dst, 0), Vm.Address(src, 0), 8);"
        );
        whole_struct_copies(&mut body);
        let output = printed(&body);
        assert!(output.contains("dst = src;"), "{output}");
        assert!(output.contains("Intrinsics.copy_bytes(Vm.Address(dst, 0), Vm.Address(src, 0), 8);"), "{output}");
    }

    #[test]
    fn single_cell_refs_collapse_standalone_locals_to_ref_arguments() {
        let mut stmts = body(
            "Value[] locals = new Value[4];\n\
             ref Value local_2 = ref locals[2];\n\
             local_2 = 13;\n\
             Send(Vm.Address(locals, 2));\n\
             return local_2;",
        );
        lower_single_cell_refs(&mut stmts);
        assert_eq!(
            printed(&stmts),
            "Value local_2 = 13;\nSend(ref local_2);\nreturn local_2;"
        );
    }

    #[test]
    fn single_cell_refs_preserve_multi_cell_structs_and_low_level_uses() {
        // Adjacent un-addressed alias (local_3) beside addressed local_2 looks like a multi-cell struct.
        let struct_case = "Value[] locals = new Value[4];\n\
             ref Value local_2 = ref locals[2];\n\
             ref Value local_3 = ref locals[3];\n\
             local_2 = 1;\n\
             Send(Vm.Address(locals, 2));\n\
             return local_3;";
        let mut stmts = body(struct_case);
        lower_single_cell_refs(&mut stmts);
        assert!(printed(&stmts).contains("Value[] locals = new Value[4];"), "{}", printed(&stmts));

        // Low-level memory ops or pointer escapes keep the array.
        for kept in [
            "Value[] locals = new Value[2];\nref Value local_0 = ref locals[0];\nValue p = Vm.Address(locals, 0);\nSend(p);",
            "Value[] locals = new Value[2];\nref Value local_0 = ref locals[0];\nValue x = load_i32(Vm.Address(locals, 0), 0);\nreturn x;",
        ] {
            let mut stmts = body(kept);
            lower_single_cell_refs(&mut stmts);
            assert!(printed(&stmts).contains("Value[] locals = new Value[2];"), "{}", printed(&stmts));
        }
    }
}
