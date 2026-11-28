//! Recover by-value event parameters from verified delegate bindings.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::roles::{TypeId, TypeRef};

use super::fold::{args_of, name_uses, number, parse_number_expr};
use super::listing::{Function, Tables};
use super::model::{Model, Role};
use super::rewrite::imported_id;
use super::subscription::Binding;
use super::syntax::{member, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

pub struct EventParam {
    pub ty: TypeId,
    pub name: String,
}

type Slot = (TypeId, u32);

pub fn group(
    bindings: &[Binding],
    functions: &[Function],
    model: &Model,
    tables: &Tables,
    bodies: &mut [Option<Vec<Stmt>>],
) -> Vec<Option<EventParam>> {
    let mut result: Vec<Option<EventParam>> = (0..functions.len()).map(|_| None).collect();
    if bindings.is_empty() || bodies.iter().any(|body| body.as_deref().is_none_or(super::has_raw)) {
        return result;
    }
    let mut bound = BTreeMap::<u32, Vec<TypeId>>::new();
    for binding in bindings {
        bound.entry(binding.handler).or_default().push(binding.event);
    }
    let direct = |callee: &str| {
        model.by_name.get(callee).map(|index| functions[*index].pc).or_else(|| {
            let (program, pc) = imported_id(callee)?;
            (program == model.program).then_some(pc)
        })
    };
    let mut handles = HashMap::new();
    let mut directly_called = HashSet::new();
    for body in bodies.iter().flatten() {
        walk_exprs(body, &mut |expr| {
            let Some((callee, args)) = expr.as_call() else { return };
            if let Some(pc) = direct(&callee) {
                directly_called.insert(pc);
            } else if let Some(pc) = bound_function(&callee, args, tables, model.program) {
                *handles.entry(pc).or_insert(0) += 1;
            }
        });
    }

    for (pc, events) in bound {
        let index = model.by_pc[&pc];
        if model.methods[index].role == Role::Instance
            && handles.get(&pc) == Some(&events.len())
            && !directly_called.contains(&pc)
            && events.iter().all(|event| *event == events[0])
        {
            result[index] = proposal(events[0], &functions[index], model, bodies[index].as_mut().expect("readable"));
        }
    }

    let slot_of_map: HashMap<&str, Slot> = tables
        .virtuals
        .iter()
        .filter_map(|(callee, info)| {
            let receiver = model.type_named(&info.type_name)?;
            Some((callee.as_str(), (model.slot_declaring(receiver, info.slot)?, info.slot)))
        })
        .collect();
    let slot_of = |callee: &str| -> Option<Slot> { slot_of_map.get(callee).copied() };
    let mut forwarded = BTreeMap::<Slot, TypeId>::new();
    let mut conflict = HashSet::new();
    for (index, event) in result.iter().enumerate() {
        let Some(event) = event else { continue };
        let Some(body) = &bodies[index] else { continue };
        walk_exprs(body, &mut |expr| {
            let Some((callee, args)) = expr.as_call() else { return };
            let Some(slot) = slot_of(&callee) else { return };
            if complete_forward(args, &functions[index]) {
                if forwarded.insert(slot, event.ty).is_some_and(|prior| prior != event.ty) {
                    conflict.insert(slot);
                }
            }
        });
    }
    if !forwarded.is_empty() {
        for (index, body) in bodies.iter().enumerate() {
            let Some(body) = body else { continue };
            walk_exprs(body, &mut |expr| {
                let Some((callee, args)) = expr.as_call() else { return };
                let Some(slot) = slot_of(&callee) else { return };
                let Some(event) = forwarded.get(&slot) else { return };
                if result[index].as_ref().is_none_or(|param| param.ty != *event)
                    || !complete_forward(args, &functions[index])
                {
                    conflict.insert(slot);
                }
            });
        }
    }
    forwarded.retain(|slot, _| !conflict.contains(slot));
    forwarded.retain(|slot, event| {
        let Some(implementations) = implementations(*slot, model) else { return false };
        let proposed: Option<Vec<_>> = implementations
            .iter()
            .map(|index| {
                let function = &functions[*index];
                if directly_called.contains(&function.pc) || handles.contains_key(&function.pc) {
                    return None;
                }
                let body = bodies[*index].as_mut()?;
                proposal(*event, function, model, body).map(|param| (*index, param))
            })
            .collect();
        if let Some(proposed) = proposed {
            for (index, param) in proposed {
                result[index] = Some(param);
            }
            true
        } else {
            false
        }
    });

    for (index, param) in result.iter().enumerate() {
        let Some(param) = param else { continue };
        let body = bodies[index].as_mut().expect("readable body");
        let function = &functions[index];
        walk_exprs_mut(body, &mut |expr| {
            let Expr::Call(callee, args) = expr else { return };
            if let Some(event) = callee.dotted().as_deref().and_then(&slot_of).and_then(|slot| forwarded.get(&slot)) {
                if *event == param.ty && complete_forward(args, function) {
                    args.truncate(1);
                    args.push(name(&param.name));
                    return;
                }
            }
            if let Some([value, shift]) = args_of(expr, "ValueBytes.I32") {
                if let (Some(slot), Some(shift)) = (parameter_slot(value, function), parse_number_expr(shift)) {
                    if shift <= 4 {
                        *expr = event_field(param, slot as u64 * 8 + shift);
                    }
                }
            }
        });
        walk_exprs_mut(body, &mut |expr| {
            if let Some(slot) = parameter_slot(expr, function) {
                *expr = event_field(param, slot as u64 * 8);
            }
        });
    }
    result
}

pub(super) fn bound_function(callee: &str, args: &[Expr], tables: &Tables, program: u32) -> Option<u32> {
    if let Some(&(id, pc)) = tables.bindings.get(callee) {
        return (id == program).then_some(pc);
    }
    let [id, pc] = args else { return None };
    if callee == "Vm.Function" && number(id, u64::from(program)) {
        return u32::try_from(parse_number_expr(pc)?).ok();
    }
    None
}

pub(super) fn implementations((ty, slot): Slot, model: &Model) -> Option<HashSet<usize>> {
    if model.is_interface(ty) || model.class_of(ty).is_none() {
        return None;
    }
    let mut found = HashSet::new();
    let local = model.classes.iter().map(|class| class.id);
    let external = model.roles.receiver_types(ty).filter(|id| id.program != model.program);
    for holder in local.chain(external).filter(|id| model.derives(*id, ty)) {
        let holder = model.meta(holder)?;
        if holder.interfaces.iter().any(|mapping| {
            let TypeRef::Script(interface) = mapping.interface else { return false };
            let Some(index) = slot.checked_sub(mapping.slot_offset) else { return false };
            model.is_interface(interface) && model.meta(interface).is_some_and(|ty| (index as usize) < ty.methods.len())
        }) {
            return None;
        }
        let entry = holder.methods.get(slot as usize)?;
        if entry.is_abstract() {
            continue;
        }
        let target = entry.target?;
        if target.program != model.program || entry.flags > 1 {
            return None;
        }
        let index = *model.by_pc.get(&target.pc)?;
        let method = &model.methods[index];
        match method.role {
            Role::Virtual { slot: number } | Role::Override { slot: number }
                if number == slot && method.also.is_empty() => {}
            _ => return None,
        }
        found.insert(index);
    }
    (!found.is_empty()).then_some(found)
}

fn complete_forward(args: &[Expr], function: &Function) -> bool {
    args.len() == function.params.len()
        && args.iter().zip(&function.params).all(|(arg, param)| arg.is_name(&param.name))
}

fn parameter_slot(value: &Expr, function: &Function) -> Option<usize> {
    if let Expr::Name(variable) = value {
        function.params.iter().skip(1).position(|param| &param.name == variable)
    } else {
        None
    }
}

fn event_field(param: &EventParam, offset: u64) -> Expr {
    member(name(&param.name), &format!("field_{offset:02X}"))
}

fn proposal(ty: TypeId, function: &Function, model: &Model, body: &mut Vec<Stmt>) -> Option<EventParam> {
    let event = model.meta(ty)?;
    let count = usize::from(event.size).div_ceil(8);
    if !matches!(event.parent, TypeRef::Builtin(index) if index != 0)
        || count == 0
        || function.params.len() != count + 1
        || function.params[1..].iter().any(|param| param.ty != "VmValue")
    {
        return None;
    }
    let mut mutable = false;
    walk_exprs(body, &mut |expr| match expr {
        Expr::Assign(_, target, _) | Expr::Postfix(target, _) => mutable |= parameter_slot(target, function).is_some(),
        Expr::Unary(op, target) if matches!(op.as_str(), "ref" | "out" | "++" | "--") => {
            mutable |= parameter_slot(target, function).is_some();
        }
        _ => {}
    });
    if mutable {
        return None;
    }
    let mut taken = name_uses(body);
    for param in &function.params {
        taken.insert(param.name.clone(), 0);
    }
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            if let Stmt::Local { name, .. } = stmt {
                taken.insert(name.clone(), 0);
            }
        }
    });
    let mut variable = "e".to_string();
    for suffix in 2.. {
        if !taken.contains_key(&variable) {
            return Some(EventParam { ty, name: variable });
        }
        variable = format!("e{suffix}");
    }
    unreachable!()
}
