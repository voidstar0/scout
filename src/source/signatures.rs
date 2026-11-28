//! Type hints whose proofs include the calls within the linked listing.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::roles::TypeId;

use super::events::{bound_function, implementations};
use super::fold::{name_uses, number, parse_number_expr};
use super::listing::{Function, Tables};
use super::model::{Model, Role};
use super::rewrite::imported_id;
use super::syntax::{name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

#[derive(Default)]
pub struct Hints {
    pub parameters: HashMap<(usize, String), String>,
    pub parameter_names: HashMap<(usize, String), String>,
    pub returns: HashSet<usize>,
    pub result_types: HashMap<usize, String>,
    pub by_ref: HashSet<(usize, String)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Family {
    Function(usize),
    Virtual(TypeId, u32),
    External(TypeId, u32),
    Native(u64),
}

fn family_of(index: usize, model: &Model) -> Option<Family> {
    let method = &model.methods[index];
    if !method.also.is_empty() {
        return None;
    }
    Some(match method.role {
        Role::Static | Role::Instance => Family::Function(index),
        Role::Interface { .. } => return None,
        Role::Virtual { slot } | Role::Override { slot } => {
            let class = model.classes[method.class?].id;
            Family::Virtual(model.slot_declaring(class, slot)?, slot)
        }
    })
}

pub fn infer(functions: &[Function], model: &Model, tables: &Tables, bodies: &mut [Option<Vec<Stmt>>]) -> Hints {
    if bodies.iter().any(|body| body.as_deref().is_none_or(super::has_raw)) {
        return Hints::default();
    }
    let local = |callee: &str| {
        model.by_name.get(callee).copied().or_else(|| {
            let (program, pc) = imported_id(callee)?;
            (program == model.program).then(|| model.by_pc.get(&pc).copied()).flatten()
        })
    };
    let native = |callee: &str| {
        let info = tables.natives.get(callee.strip_prefix("Natives.")?)?;
        let hash = super::names::hex(&info.hash, None)?;
        (hash != 0).then_some((Family::Native(hash), info.scalar))
    };
    // Precompute every ancestor type and implemented interface of all local classes in O(C)
    // so external-wrapper checks run in O(1) per call site instead of scanning `model.classes`.
    let mut local_hierarchy: HashSet<TypeId> = HashSet::new();
    for class in &model.classes {
        let mut cur = class.id;
        for _ in 0..64 {
            if !local_hierarchy.insert(cur) {
                break;
            }
            let Some(meta) = model.meta(cur) else { break };
            let crate::roles::TypeRef::Script(parent) = meta.parent else { break };
            cur = parent;
        }
        if let Some(meta) = model.meta(class.id) {
            for map in &meta.interfaces {
                if let crate::roles::TypeRef::Script(interface) = map.interface {
                    local_hierarchy.insert(interface);
                }
            }
        }
    }
    let method = |callee: &str| {
        if let Some((family, _)) = native(callee) {
            return Some(family);
        }
        if let Some(index) = local(callee) {
            return family_of(index, model);
        }
        let info = tables.virtuals.get(callee)?;
        let receiver = model.type_named(&info.type_name)?;
        let declaring = model.slot_declaring(receiver, info.slot)?;
        if model.class_of(declaring).is_some() {
            return Some(Family::Virtual(declaring, info.slot));
        }
        // A wrapper whose implementation is outside this listing can expose a
        // truth projection, provided no local declaration needs a matching signature.
        if local_hierarchy.contains(&declaring) {
            return None;
        }
        Some(Family::External(declaring, info.slot))
    };

    let mut candidate_returns = HashSet::new();
    let mut tests = HashMap::new();
    let mut calls = HashMap::new();
    let mut widths = HashMap::<Family, HashSet<u8>>::new();
    let mut escaped = HashSet::new();
    let mut arguments: HashMap<usize, Vec<bool>> = HashMap::new();
    for body in bodies.iter().flatten() {
        walk_exprs(body, &mut |expr| {
            if let Some((value, _)) = zero_test(expr) {
                if let Some((callee, _)) = value.as_call() {
                    if let Some(family) = method(&callee) {
                        *tests.entry(family).or_insert(0) += 1;
                        candidate_returns.insert(family);
                        widths.entry(family).or_default().insert(zero_width(expr));
                        let opaque = matches!(family, Family::Native(_) | Family::External(..));
                        if opaque
                            && !(native(&callee).is_some_and(|(_, scalar)| scalar)
                                || tables.virtuals.get(&callee).is_some_and(|info| info.cells == 1))
                        {
                            escaped.insert(family);
                        }
                    }
                }
            }
            let Some((callee, args)) = expr.as_call() else { return };
            if let Some(family) = method(&callee) {
                *calls.entry(family).or_insert(0) += 1;
            }
            if let Some(index) = local(&callee) {
                let expected = functions[index].params.len();
                let allowed = arguments.entry(index).or_insert_with(|| vec![true; expected]);
                for (position, valid) in allowed.iter_mut().enumerate() {
                    *valid &= args.len() == expected && boolean_literal(&args[position]).is_some();
                }
            } else if let Some(pc) = bound_function(&callee, args, tables, model.program) {
                if let Some(&index) = model.by_pc.get(&pc) {
                    if let Some(family) = family_of(index, model) {
                        escaped.insert(family);
                    }
                }
            } else if let Some(ty) = callee.strip_prefix("VirtualFunctionHandle.") {
                if let [_, slot] = args {
                    if let (Some(ty), Some(slot)) = (model.type_named(ty), parse_number_expr(slot)) {
                        if let Ok(slot) = u32::try_from(slot) {
                            if let Some(declaring) = model.slot_declaring(ty, slot) {
                                escaped.insert(Family::Virtual(declaring, slot));
                                escaped.insert(Family::External(declaring, slot));
                            }
                        }
                    }
                }
            }
        });
    }
    let mut hints = Hints::default();
    let mut return_families = HashSet::new();
    for family in candidate_returns {
        if escaped.contains(&family) || calls.get(&family) != tests.get(&family) {
            continue;
        }
        let implementations = match family {
            Family::Native(_) | Family::External(..) => {
                if widths[&family].len() == 1 {
                    return_families.insert(family);
                }
                continue;
            }
            Family::Function(index) => HashSet::from([index]),
            Family::Virtual(ty, slot) => {
                let Some(found) = implementations((ty, slot), model) else { continue };
                found
            }
        };
        if implementations
            .iter()
            .all(|&index| functions[index].ret == "VmValue" && bool_returns(bodies[index].as_mut().expect("readable")))
        {
            return_families.insert(family);
            hints.returns.extend(implementations);
        }
    }

    let mut positions = BTreeMap::<usize, HashSet<usize>>::new();
    for (index, allowed) in arguments {
        let declaration = &model.methods[index];
        if !matches!(declaration.role, Role::Static | Role::Instance)
            || !declaration.also.is_empty()
            || escaped.contains(&Family::Function(index))
        {
            continue;
        }
        let body = bodies[index].as_ref().expect("readable");
        let uses = name_uses(body);
        let mut tested = HashMap::new();
        walk_exprs(body, &mut |expr| {
            if let Some((Expr::Name(variable), _)) = zero_test(expr) {
                *tested.entry(variable.clone()).or_insert(0) += 1;
            }
        });
        let instance = usize::from(declaration.role == Role::Instance);
        for (position, param) in functions[index].params.iter().enumerate().skip(instance) {
            if allowed[position]
                && param.ty == "VmValue"
                && tested.contains_key(&param.name)
                && tested.get(&param.name) == uses.get(&param.name)
            {
                positions.entry(index).or_default().insert(position);
                hints.parameters.insert((index, param.name.clone()), "bool".into());
            }
        }
    }

    for (index, body) in bodies.iter_mut().enumerate() {
        let body = body.as_mut().expect("readable");
        if hints.returns.contains(&index) {
            walk_blocks_mut(body, &mut |block| {
                for stmt in block {
                    if let Stmt::Return(Some(value)) = stmt {
                        *value = bool_expr(boolean_literal(value).expect("checked return"));
                    }
                }
            });
        }
        let mut predicates = Vec::new();
        walk_exprs_mut(body, &mut |expr| {
            if let Expr::Call(callee, args) = expr {
                if let Some(indices) = callee.dotted().as_deref().and_then(&local).and_then(|id| positions.get(&id)) {
                    for position in indices {
                        args[*position] = bool_expr(boolean_literal(&args[*position]).expect("checked argument"));
                    }
                }
            }
            let Some((value, negated)) = zero_test(expr) else { return };
            let known = match value {
                Expr::Name(variable) => hints.parameters.contains_key(&(index, variable.clone())),
                Expr::Call(..) => value
                    .as_call()
                    .and_then(|(callee, _)| method(&callee))
                    .is_some_and(|family| return_families.contains(&family)),
                _ => false,
            };
            if known {
                *expr = truth(value.clone(), negated);
                if hints.returns.contains(&index) {
                    predicates.push(expr.clone());
                }
            }
        });
        if hints.returns.contains(&index) {
            walk_blocks_mut(body, &mut |block| {
                let mut at = 0;
                while at + 1 < block.len() {
                    if let [Stmt::If { cond, then, otherwise: None }, Stmt::Return(Some(after))] = &block[at..at + 2] {
                        if let [Stmt::Return(Some(before))] = then.as_slice() {
                            if predicates.contains(cond)
                                && boolean_literal(before) == boolean_literal(after).map(|b| !b)
                            {
                                let value = match (boolean_literal(before), cond) {
                                    (Some(true), _) => cond.clone(),
                                    (Some(false), Expr::Unary(op, inner)) if op == "!" => *inner.clone(),
                                    _ => truth(cond.clone(), true),
                                };
                                block.splice(at..at + 2, [Stmt::Return(Some(value))]);
                            }
                        }
                    }
                    at += 1;
                }
            });
        }
    }
    hints
}

pub fn boolean_literal(expr: &Expr) -> Option<bool> {
    match expr {
        Expr::Name(text) if text == "true" => Some(true),
        Expr::Name(text) if text == "false" => Some(false),
        _ if number(expr, 0) => Some(false),
        _ if number(expr, 1) => Some(true),
        _ => None,
    }
}

pub fn bool_expr(value: bool) -> Expr {
    name(if value { "true" } else { "false" })
}

pub fn truth(expr: Expr, negated: bool) -> Expr {
    if negated {
        Expr::Unary("!".to_string(), Box::new(expr))
    } else {
        expr
    }
}

fn bool_returns(body: &mut Vec<Stmt>) -> bool {
    let mut seen = false;
    let mut valid = true;
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            if let Stmt::Return(value) = stmt {
                seen = true;
                valid &= value.as_ref().and_then(boolean_literal).is_some();
            }
        }
    });
    seen && valid
}

fn uncast(expr: &Expr) -> &Expr {
    if let Some((callee, [value])) = expr.as_call() {
        if matches!(callee.as_str(), "as_u32" | "as_i32" | "as_u64" | "as_i64") {
            return value;
        }
    }
    expr
}

fn zero_width(expr: &Expr) -> u8 {
    let Expr::Binary(_, lhs, rhs) = expr else { return 0 };
    let operand = if number(uncast(rhs), 0) { lhs } else { rhs };
    match operand.as_call().as_ref().map(|(callee, _)| callee.as_str()) {
        Some("as_u32" | "as_i32") => 32,
        _ => 64,
    }
}

pub fn zero_test(expr: &Expr) -> Option<(&Expr, bool)> {
    let Expr::Binary(op, lhs, rhs) = expr else { return None };
    if !matches!(op.as_str(), "==" | "!=") {
        return None;
    }
    let (lhs, rhs) = (uncast(lhs), uncast(rhs));
    if number(rhs, 0) {
        Some((lhs, op == "=="))
    } else if number(lhs, 0) {
        Some((rhs, op == "=="))
    } else {
        None
    }
}
