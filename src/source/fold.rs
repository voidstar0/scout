//! Exact source-view idioms matched on the VM listing's syntax tree.

use std::collections::{HashMap, HashSet};

use super::listing::Tables;
use super::rewrite::parse_number;
use super::syntax::{call, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

pub(super) fn name_uses(body: &[Stmt]) -> HashMap<String, usize> {
    let mut uses = HashMap::new();
    walk_exprs(body, &mut |expr| {
        if let Expr::Name(text) = expr {
            *uses.entry(text.clone()).or_insert(0) += 1;
        }
    });
    uses
}

pub(super) fn number(expr: &Expr, value: u64) -> bool {
    matches!(expr, Expr::Num(text) if parse_number(text) == Some(value))
}

pub(super) fn args_of<'a, const N: usize>(expr: &'a Expr, callee: &str) -> Option<&'a [Expr; N]> {
    let (name, args) = expr.as_call()?;
    (name == callee).then(|| args.try_into().ok()).flatten()
}

pub(super) fn local_value(stmt: &Stmt) -> Option<(&str, &Expr)> {
    match stmt {
        Stmt::Local { ty, name, init: Some(init), by_ref: false } if ty == "VmValue" => Some((name, init)),
        _ => None,
    }
}

pub(super) fn assignment(stmt: &Stmt) -> Option<(&Expr, &Expr)> {
    match stmt {
        Stmt::Expr(Expr::Assign(op, target, value)) if op == "=" => Some((target, value)),
        _ => None,
    }
}

pub(super) fn scratch_address(expr: &Expr, array: &str) -> bool {
    args_of(expr, "Vm.Address").is_some_and(|[base, index]| base.is_name(array) && number(index, 0))
}

fn zero_load(expr: &Expr, base: &str) -> bool {
    args_of(expr, "load_u64").is_some_and(|[object, offset]| object.is_name(base) && number(offset, 0))
}

/// The compiler zeroes a scratch slot, so the reference-receiver branch always takes it.
/// The scratch slot receives the struct's first field and the virtual call reads it back.
/// Preserve the read at its original position relative to the other argument's evaluation.
pub fn generic_receivers(body: &mut Vec<Stmt>, receiver: &str, tables: &Tables) {
    let [Stmt::Local {
        ty,
        name: array,
        init: Some(Expr::New { ty: cell, args, array: true, init: None }),
        by_ref: false,
    }, Stmt::Local { ty: alias_ty, name: scratch, init: Some(Expr::Index(base, indices)), by_ref: true }, rest @ ..] =
        body.as_slice()
    else {
        return;
    };
    if ty != "VmValue[]"
        || cell != "VmValue"
        || alias_ty != "VmValue"
        || !matches!(args.as_slice(), [size] if parse_number_expr(size).is_some_and(|value| value > 0))
        || !base.is_name(array)
        || !matches!(indices.as_slice(), [index] if number(index, 0))
    {
        return;
    }
    let slots: HashSet<_> = rest
        .iter()
        .map_while(|stmt| {
            let (slot, initial) = local_value(stmt)?;
            initial.is_name("default").then_some(slot)
        })
        .collect();
    if slots.is_empty() {
        return;
    }

    let uses = name_uses(body);
    let mut folded = rest.to_vec();
    let mut removed = HashSet::new();
    let mut declarations = HashSet::from([array.clone(), scratch.clone(), receiver.to_string()]);
    let mut unsafe_scope = declarations.len() != 3;
    walk_blocks_mut(&mut folded, &mut |block| {
        for stmt in block.iter() {
            let declaration = match stmt {
                Stmt::Label(_) | Stmt::Goto(_) => {
                    unsafe_scope = true;
                    None
                }
                Stmt::Local { name, .. } => Some(name.as_str()),
                Stmt::For { init: Some(init), .. } => match &**init {
                    Stmt::Local { name, .. } => Some(name.as_str()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(declaration) = declaration {
                unsafe_scope |= !declarations.insert(declaration.to_string());
            }
        }
    });
    if unsafe_scope {
        return;
    }

    walk_blocks_mut(&mut folded, &mut |block| {
        let mut start = 0;
        while start < block.len() {
            let Some((slot, read, invoke)) = generic_receiver_site(&block[start..], receiver, array, scratch, tables)
            else {
                start += 1;
                continue;
            };
            let (address, _) = local_value(&block[start]).expect("matched address");
            let (snapshot, _) = local_value(&block[start + 2]).expect("matched snapshot");
            if !slots.contains(slot)
                || uses.get(slot) != Some(&3)
                || uses.get(address) != Some(&2)
                || uses.get(snapshot) != Some(&1)
            {
                start += 1;
                continue;
            }
            removed.insert(slot.to_string());
            let argument = block[start + 5].clone();
            block.splice(start..start + 7, [read, argument, invoke]);
            start += 3;
        }
    });
    if removed.is_empty() {
        return;
    }

    // Other reads or addresses of this scratch frame would observe a removed write.
    let mut remaining = false;
    walk_exprs(&folded, &mut |expr| remaining |= expr.is_name(array) || expr.is_name(scratch));
    if !remaining {
        folded.retain(|stmt| !matches!(stmt, Stmt::Local { name, .. } if removed.contains(name)));
        *body = folded;
    }
}

pub(super) fn parse_number_expr(expr: &Expr) -> Option<u64> {
    let Expr::Num(text) = expr else { return None };
    parse_number(text)
}

fn generic_receiver_site<'a>(
    stmts: &'a [Stmt],
    receiver: &str,
    array: &str,
    scratch: &str,
    tables: &Tables,
) -> Option<(&'a str, Stmt, Stmt)> {
    let [address, Stmt::Expr(zero), snapshot, set_slot, Stmt::If { cond, then, otherwise: None }, arg, invoke, ..] =
        stmts
    else {
        return None;
    };
    let (address, offset_call) = local_value(address)?;
    let [base, offset] = args_of(offset_call, "byte_offset")?;
    let [place, zero_offset, zero_value] = args_of(zero, "store_ref")?;
    let (snapshot, read_scratch) = local_value(snapshot)?;
    let (Expr::Name(slot), set_address) = assignment(set_slot)? else { return None };
    let Expr::Binary(compare, left, right) = cond else { return None };
    let [tested] = args_of(left, "as_u64")?;
    let [write_scratch, use_scratch] = then.as_slice() else { return None };
    let (write_target, write_value) = assignment(write_scratch)?;
    let (set_target, set_value) = assignment(use_scratch)?;
    if !base.is_name(receiver)
        || !number(offset, 0)
        || !scratch_address(place, array)
        || !number(zero_offset, 0)
        || !number(zero_value, 0)
        || !read_scratch.is_name(scratch)
        || !set_address.is_name(address)
        || compare != "=="
        || !tested.is_name(snapshot)
        || !number(right, 0)
        || !write_target.is_name(scratch)
        || !zero_load(write_value, address)
        || !set_target.is_name(slot)
        || !scratch_address(set_value, array)
    {
        return None;
    }
    let (argument, _) = local_value(arg)?;
    if [array, scratch, receiver, address, snapshot, slot].contains(&argument) {
        return None;
    }
    let mut invoke = invoke.clone();
    let expr = match &mut invoke {
        Stmt::Expr(expr) => expr,
        Stmt::Local { ty, init: Some(expr), by_ref: false, .. } if ty == "VmValue" => expr,
        _ => return None,
    };
    let Expr::Call(callee, args) = expr else { return None };
    let [object, value] = args.as_mut_slice() else { return None };
    if !tables.virtuals.contains_key(&callee.dotted()?) || !zero_load(object, slot) || !value.is_name(argument) {
        return None;
    }
    *object = name(address);
    let read = Stmt::Local {
        ty: "VmValue".to_string(),
        name: address.to_string(),
        init: Some(call(name("load_u64"), vec![base.clone(), offset.clone()])),
        by_ref: false,
    };
    Some((slot, read, invoke))
}

/// Turn writes to a single, initially known stack cell into a value initializer.
/// An intermediate cell must be a private local whose only read is the next write.
pub fn packed_values(body: &mut Vec<Stmt>) {
    let uses = name_uses(body);
    let mut declarations = HashMap::new();
    let mut jumps = false;
    walk_blocks_mut(body, &mut |block| {
        for stmt in block.iter() {
            match stmt {
                Stmt::Local { name, .. } => *declarations.entry(name.clone()).or_insert(0) += 1,
                Stmt::For { init: Some(init), .. } => {
                    if let Stmt::Local { name, .. } = &**init {
                        *declarations.entry(name.clone()).or_insert(0) += 1;
                    }
                }
                Stmt::Goto(_) | Stmt::Label(_) => jumps = true,
                _ => {}
            }
        }
    });
    if jumps {
        return;
    }

    let defaults: HashSet<_> = body
        .iter()
        .map_while(local_value)
        .take_while(|(_, initial)| initial.is_name("default"))
        .filter(|(slot, _)| declarations.get(*slot) == Some(&1))
        .map(|(slot, _)| slot.to_string())
        .collect();
    let mut removed = HashSet::new();
    walk_blocks_mut(body, &mut |block| {
        let mut start = 0;
        while start < block.len() {
            let Some((last, value)) = packed_site(&block[start..], &defaults, &uses) else {
                start += 1;
                continue;
            };
            for stmt in &block[start..start + last] {
                if let Some((Expr::Name(target), _)) = assignment(stmt) {
                    removed.insert(target.clone());
                }
            }
            let (_, original) = assignment(&block[start + last]).expect("matched write");
            let mut replacement = block[start + last].clone();
            let Stmt::Expr(Expr::Assign(_, _, rhs)) = &mut replacement else { unreachable!() };
            debug_assert_eq!(**rhs, *original);
            **rhs = value;
            block.splice(start..=start + last, [replacement]);
            start += 1;
        }
    });
    body.retain(|stmt| !matches!(stmt, Stmt::Local { name, .. } if removed.contains(name)));
}

struct PackedWrite<'a> {
    target: &'a str,
    base: &'a Expr,
    value: &'a Expr,
    offset: u32,
    width: u32,
    field: String,
}

fn packed_write<'a>(stmt: &'a Stmt, defaults: &HashSet<String>) -> Option<PackedWrite<'a>> {
    let (Expr::Name(target), rhs) = assignment(stmt)? else { return None };
    if !defaults.contains(target) {
        return None;
    }
    let (callee, args) = rhs.as_call()?;
    let [base, offset, value] = args else { return None };
    let offset = u32::try_from(parse_number_expr(offset)?).ok()?;
    let (width, field) = match (callee.as_str(), offset) {
        ("ValueBytes.WithI8", 0..=7) => (1, format!("byte_{offset:X}")),
        ("ValueBytes.WithI32", 0 | 4) => (4, format!("field_{offset:02X}")),
        ("ValueBytes.WithREF", 0) => (8, "ref_00".to_string()),
        _ => return None,
    };
    Some(PackedWrite { target, base, value, offset, width, field })
}

fn packed_site(stmts: &[Stmt], defaults: &HashSet<String>, uses: &HashMap<String, usize>) -> Option<(usize, Expr)> {
    let mut write = packed_write(stmts.first()?, defaults)?;
    let initial = parse_number_expr(write.base)?;
    let (mut bits, mut fields) = if initial == 0 {
        (0, Vec::new())
    } else if write.offset == 4 && write.width == 4 && u32::try_from(initial).is_ok() {
        // The literal supplies exactly the untouched low half of this cell.
        (0b1111, vec![(Some("field_00".to_string()), write.base.clone())])
    } else {
        return None;
    };
    let mut last = 0;
    loop {
        let mask = ((1 << write.width) - 1) << write.offset;
        if bits & mask != 0 {
            return None;
        }
        bits |= mask;
        fields.push((Some(write.field), write.value.clone()));
        let Some(next) = stmts.get(last + 1).and_then(|stmt| packed_write(stmt, defaults)) else { break };
        if !next.base.is_name(write.target) {
            break;
        }
        if next.target == write.target || uses.get(write.target) != Some(&2) {
            return None;
        }
        write = next;
        last += 1;
    }
    let value = Expr::New { ty: "Struct8".to_string(), args: vec![], array: false, init: Some(fields) };
    Some((last, value))
}

/// A fixed-size object array filled once, in index order, from private boxed integers.
/// Evaluate the unboxed operands in their original positions and box them in the initializer.
pub fn boxed_arrays(body: &mut Vec<Stmt>, tables: &Tables) {
    let uses = name_uses(body);
    walk_blocks_mut(body, &mut |block| {
        let mut start = 0;
        while start < block.len() {
            let Some((size, elements)) = boxed_array_site(&block[start..], &uses, tables) else {
                start += 1;
                continue;
            };
            for stmt in &mut block[start..start + size] {
                let Stmt::Local { ty, init: Some(init), .. } = stmt else { unreachable!() };
                let [value] = args_of(init, "Box.System_Int32").expect("matched box");
                *ty = "int".to_string();
                *init = Expr::Cast("int".to_string(), Box::new(value.clone()));
            }
            let array = start + size;
            let Stmt::Local { init, .. } = &mut block[array] else { unreachable!() };
            *init = Some(Expr::New { ty: "object".to_string(), args: vec![], array: true, init: Some(elements) });
            block.drain(array + 1..array + 1 + size);
            start = array + 1;
        }
    });
}

fn boxed_array_site(
    stmts: &[Stmt],
    uses: &HashMap<String, usize>,
    tables: &Tables,
) -> Option<(usize, Vec<(Option<String>, Expr)>)> {
    let boxes: Vec<_> = stmts
        .iter()
        .map_while(|stmt| {
            let (variable, init) = local_value(stmt)?;
            args_of::<1>(init, "Box.System_Int32")?;
            (uses.get(variable) == Some(&1)).then_some(variable)
        })
        .collect();
    if boxes.is_empty() {
        return None;
    }
    let (array, init) = local_value(stmts.get(boxes.len())?)?;
    let size = if let Some((callee, [size])) = init.as_call() {
        (callee.starts_with("NewArray.") && tables.allocations.get(&callee).is_some_and(|ty| ty == "System.Object"))
            .then(|| parse_number_expr(size))
            .flatten()?
    } else if let Expr::New { ty, args, array: true, init: None } = init {
        let [size] = args.as_slice() else { return None };
        if ty != "System.Object" {
            return None;
        }
        parse_number_expr(size)?
    } else {
        return None;
    };
    if size != boxes.len() as u64 || boxes.contains(&array) {
        return None;
    }
    let mut fields = Vec::with_capacity(boxes.len());
    for (index, (boxed, stmt)) in boxes.iter().zip(stmts.get(boxes.len() + 1..)?.get(..boxes.len())?).enumerate() {
        let Stmt::Expr(set) = stmt else { return None };
        let [target, position, value] = args_of(set, "Arrays.SetReference")?;
        if !target.is_name(array) || !number(position, index as u64) || !value.is_name(boxed) {
            return None;
        }
        fields.push((None, name(boxed)));
    }
    Some((boxes.len(), fields))
}

/// A private, one-cell copy of a return value can be passed as a reference to the
/// original cell when the callee only reads that cell and cannot observe the address.
pub fn result_addresses(body: &mut Vec<Stmt>, single_cell_read: &dyn Fn(&str, usize, usize) -> bool) {
    let uses = name_uses(body);
    walk_blocks_mut(body, &mut |block| {
        let mut start = 0;
        while start < block.len() {
            let Some((first, buffer, invoke, replacement)) =
                result_address_site(&block[start..], &uses, single_cell_read)
            else {
                start += 1;
                continue;
            };
            block[start + invoke] = replacement;
            block.remove(start + buffer);
            if first {
                block.remove(start + 1);
            }
            start += invoke - usize::from(first);
        }
    });
}

fn cell_index(expr: &Expr, result: &str) -> Option<u64> {
    let Expr::Index(base, indices) = expr else { return None };
    let [index] = indices.as_slice() else { return None };
    if !base.is_name(result) {
        return None;
    }
    parse_number_expr(index)
}

fn result_address_site(
    stmts: &[Stmt],
    uses: &HashMap<String, usize>,
    single_cell_read: &dyn Fn(&str, usize, usize) -> bool,
) -> Option<(bool, usize, usize, Stmt)> {
    let Stmt::Local { ty, name: result, init: Some(Expr::Call(..)), by_ref: false } = stmts.first()? else {
        return None;
    };
    if ty != "VmValues" {
        return None;
    }
    let first =
        local_value(stmts.get(1)?).filter(|(_, init)| cell_index(init, result) == Some(0)).map(|(name, _)| name);
    let mut buffer_index = 1 + usize::from(first.is_some());
    let mut discarded = 0;
    while let Some((target, value)) = stmts.get(buffer_index).and_then(assignment) {
        if !target.is_name("_") || cell_index(value, result) != Some(discarded as u64 + 1) {
            break;
        }
        discarded += 1;
        buffer_index += 1;
    }

    let Stmt::Local {
        ty,
        name: buffer,
        init: Some(Expr::New { ty: constructed, args, array: false, init: None }),
        by_ref: false,
    } = stmts.get(buffer_index)?
    else {
        return None;
    };
    let [value] = args.as_slice() else { return None };
    if ty != "VmValues"
        || constructed != "VmValues"
        || result == buffer
        || uses.get(buffer) != Some(&1)
        || uses.get(result) != Some(&(discarded + 1))
    {
        return None;
    }
    if let Some(first) = first {
        if !value.is_name(first) || uses.get(first) != Some(&1) || first == buffer || first == result {
            return None;
        }
    } else if cell_index(value, result) != Some(0) {
        return None;
    }

    let invoke = buffer_index + 1;
    let mut replacement = stmts.get(invoke)?.clone();
    let expr = match &mut replacement {
        Stmt::Local { init: Some(expr), by_ref: false, .. } => expr,
        Stmt::Expr(Expr::Assign(op, target, value)) if op == "=" && target.is_name("_") => &mut **value,
        Stmt::Expr(expr) => expr,
        _ => return None,
    };
    let Expr::Call(callee, args) = expr else { return None };
    let index = args.iter().position(|expr| scratch_address(expr, buffer))?;
    if !single_cell_read(&callee.dotted()?, index, args.len()) {
        return None;
    }
    args[index] = Expr::Unary("ref".to_string(), Box::new(super::syntax::member(name(result), "field_00")));
    Some((first.is_some(), buffer_index, invoke, replacement))
}

/// Preserve the VM's full-width null check, together with the order in which the
/// returned and fallback references are evaluated.
pub fn reference_fallbacks(body: &mut Vec<Stmt>, receiver: &str) {
    let uses = name_uses(body);
    let defaults: HashSet<_> = body
        .iter()
        .filter_map(local_value)
        .filter_map(|(name, value)| value.is_name("default").then(|| name.to_string()))
        .collect();
    let mut removed = HashSet::new();
    walk_blocks_mut(body, &mut |block| {
        let mut index = 0;
        while index + 3 < block.len() {
            if let Some((scratch, replacement)) =
                reference_fallback_site(&block[index..index + 4], receiver, &uses, &defaults)
            {
                removed.insert(scratch);
                block.splice(index + 1..index + 4, [replacement]);
            }
            index += 1;
        }
    });
    body.retain(|stmt| {
        !local_value(stmt).is_some_and(|(name, value)| value.is_name("default") && removed.contains(name))
    });
}

fn reference_fallback_site(
    stmts: &[Stmt],
    receiver: &str,
    uses: &HashMap<String, usize>,
    defaults: &HashSet<String>,
) -> Option<(String, Stmt)> {
    let [local, assign, Stmt::If { cond, then, otherwise: None }, Stmt::Expr(store)] = stmts else { return None };
    let (local, _) = local_value(local)?;
    let (Expr::Name(scratch), copied) = assignment(assign)? else { return None };
    let Expr::Binary(op, lhs, rhs) = cond else { return None };
    let [test] = args_of(lhs, "as_u64")?;
    let [fallback] = then.as_slice() else { return None };
    let (target, fallback) = assignment(fallback)?;
    let [base, offset, assigned] = args_of(store, "store_ref")?;
    if op != "=="
        || !number(rhs, 0)
        || !test.is_name(local)
        || !copied.is_name(local)
        || !target.is_name(scratch)
        || !assigned.is_name(scratch)
        || !base.is_name(receiver)
        || parse_number_expr(offset).is_none()
        || !defaults.contains(scratch)
        || uses.get(scratch) != Some(&3)
    {
        return None;
    }
    let copy_prop = Expr::Binary("??".into(), Box::new(name(local)), Box::new(fallback.clone()));
    Some((scratch.clone(), Stmt::Expr(call(name("store_ref"), vec![base.clone(), offset.clone(), copy_prop]))))
}

/// A virtual wrapper encodes the complete result width. Recombine a complete
/// sequence of one-use snapshots passed together to a single call.
pub fn forwarded_results(body: &mut Vec<Stmt>, tables: &Tables) {
    let uses = name_uses(body);
    walk_blocks_mut(body, &mut |block| {
        let mut at = 0;
        while at < block.len() {
            if let Some((cells, end, start)) = forwarded_result_site(&block[at..], tables, &uses) {
                let Stmt::Local { ty, name: result, .. } = &mut block[at] else { unreachable!() };
                *ty = format!("Struct{}", cells * 8);
                let result = result.clone();
                let Stmt::Expr(Expr::Call(_, args)) = &mut block[at + end] else { unreachable!() };
                args.splice(start..start + cells, [name(&result)]);
                block.drain(at + 1..at + cells + 1);
            }
            at += 1;
        }
    });
}

fn forwarded_result_site(
    stmts: &[Stmt],
    tables: &Tables,
    uses: &HashMap<String, usize>,
) -> Option<(usize, usize, usize)> {
    let Stmt::Local { ty, name, init: Some(init), by_ref: false } = stmts.first()? else { return None };
    let (callee, _) = init.as_call()?;
    let cells = tables.virtuals.get(&callee)?.cells;
    if ty != "VmValues" || cells < 2 || cells >= stmts.len() || uses.get(name) != Some(&cells) {
        return None;
    }
    let mut aliases = Vec::new();
    for (index, alias) in stmts[1..=cells].iter().enumerate() {
        let (alias, Expr::Index(base, indices)) = local_value(alias)? else { return None };
        if !base.is_name(name)
            || !matches!(indices.as_slice(), [value] if number(value, index as u64))
            || uses.get(alias) != Some(&1)
            || aliases.contains(&alias)
        {
            return None;
        }
        aliases.push(alias);
    }
    let (_, tail) = stmts.split_at(cells + 1);
    for (index, stmt) in tail.iter().enumerate() {
        if matches!(stmt, Stmt::Goto(_) | Stmt::Label(_)) {
            return None;
        }
        let Stmt::Expr(Expr::Call(_, args)) = stmt else { continue };
        if let Some(start) =
            args.windows(cells).position(|args| args.iter().zip(&aliases).all(|(arg, alias)| arg.is_name(alias)))
        {
            return Some((cells, cells + 1 + index, start));
        }
    }
    None
}

/// A box wrapper names the struct and the exact slot order. Only fold prepared
/// reference lanes whose source expressions are still evaluated in that order.
pub fn boxed_structs(body: &mut Vec<Stmt>, model: &super::model::Model, tables: &Tables, receiver: &str) {
    let uses = name_uses(body);
    let defaults: HashSet<_> = body
        .iter()
        .filter_map(local_value)
        .filter_map(|(name, value)| value.is_name("default").then(|| name.to_string()))
        .collect();
    let mut removed = HashSet::new();
    walk_blocks_mut(body, &mut |block| {
        let Some((start, expr, slots)) = boxed_struct_site(block, model, tables, receiver, &uses, &defaults) else {
            return;
        };
        removed.extend(slots);
        block.truncate(start);
        block.push(Stmt::Return(Some(expr)));
    });
    body.retain(|stmt| {
        !local_value(stmt).is_some_and(|(name, value)| value.is_name("default") && removed.contains(name))
    });
}

fn boxed_struct_site(
    block: &[Stmt],
    model: &super::model::Model,
    tables: &Tables,
    receiver: &str,
    uses: &HashMap<String, usize>,
    defaults: &HashSet<String>,
) -> Option<(usize, Expr, Vec<String>)> {
    let Stmt::Return(Some(boxed)) = block.last()? else { return None };
    let (callee, args) = boxed.as_call()?;
    let (ty, count) = tables.boxes.get(&callee)?;
    let id = model.type_named(ty)?;
    let meta = model.meta(id)?;
    if args.len() != *count
        || usize::from(meta.size) != count.checked_mul(8)?
        || !matches!(meta.parent, crate::roles::TypeRef::Builtin(index) if index != 0)
    {
        return None;
    }
    let writes = args.iter().filter(|arg| !number(arg, 0)).count();
    let start = block.len().checked_sub(writes + 1)?;
    let mut previous = block[start..block.len() - 1].iter();
    let mut fields = Vec::new();
    let mut slots = Vec::new();
    for (index, arg) in args.iter().enumerate() {
        if number(arg, 0) {
            continue;
        }
        let Expr::Name(slot) = arg else { return None };
        let (target, packed) = assignment(previous.next()?)?;
        let [zero, at, value] = args_of(packed, "ValueBytes.WithREF")?;
        let is_unaliased = |expr: &Expr| {
            expr.is_name(receiver)
                || matches!(expr,
            Expr::Member(base, field) if base.is_name("Globals_ThisProgram")
                && field.strip_prefix("Slot").is_some_and(|slot| slot.parse::<u32>().is_ok()))
        };
        if !target.is_name(slot)
            || !defaults.contains(slot)
            || uses.get(slot) != Some(&2)
            || !number(zero, 0)
            || !number(at, 0)
            || !is_unaliased(value)
        {
            return None;
        }
        let offset = index as u64 * 8;
        let field = model.field_name(id, offset).map(str::to_string).unwrap_or_else(|| format!("field_{offset:02X}"));
        fields.push((Some(field), value.clone()));
        slots.push(slot.clone());
    }
    if fields.is_empty() {
        return None;
    }
    Some((start, Expr::New { ty: model.label(id), args: vec![], array: false, init: Some(fields) }, slots))
}

/// Spell a literal address of an in-bounds cell as a reference when the direct
/// callee cannot observe the pointer or reach outside the cell.
pub(super) fn bounded_frame_arguments(
    body: &mut Vec<Stmt>,
    modref: &dyn Fn(&str, usize, usize) -> Option<crate::lower::modref::Use>,
) {
    use crate::lower::modref::Use;

    let mut lengths = HashMap::new();
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let Stmt::Local { ty, name, init, by_ref } = stmt else { continue };
            let length = (!*by_ref)
                .then(|| match (ty.as_str(), init.as_ref()?) {
                    ("VmValue[]", Expr::New { ty, array: true, args, init: None }) if ty == "VmValue" => {
                        let [size] = args.as_slice() else { return None };
                        parse_number_expr(size)
                    }
                    ("VmValues", Expr::New { ty, array: false, args, init: None }) if ty == "VmValues" => {
                        Some(args.len() as u64)
                    }
                    ("VmValues", expr) => {
                        let [size] = args_of(expr, "zero_slots")?;
                        parse_number_expr(size)
                    }
                    _ => None,
                })
                .flatten();
            lengths.entry(name.clone()).and_modify(|prior| *prior = None).or_insert(length);
        }
    });
    if !lengths.values().any(Option::is_some) {
        return;
    }
    let blocked = super::cleanup::rebound_names(body);
    walk_exprs_mut(body, &mut |expr| {
        let Expr::Call(callee, args) = expr else { return };
        let arity = args.len();
        for (index, arg) in args.iter_mut().enumerate() {
            let Some([Expr::Name(storage), cell]) = args_of(arg, "Vm.Address") else { continue };
            let Some(length) = lengths.get(storage).copied().flatten() else { continue };
            if blocked.contains(storage) || parse_number_expr(cell).is_none_or(|cell| cell >= length) {
                continue;
            }
            let Some(callee) = callee.dotted() else { continue };
            if matches!(modref(&callee, index, arity), Some(Use::Bounded { lo, hi, .. }) if lo >= 0 && hi <= 8) {
                *arg = Expr::Unary("ref".into(), Box::new(Expr::Index(Box::new(name(storage)), vec![cell.clone()])));
            }
        }
    });
}
