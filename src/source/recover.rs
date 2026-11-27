//! Discover repeated, closed statement sequences within a class hierarchy.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::fold::{args_of, parse_number_expr};
use super::listing::{Function, Tables};
use super::model::{ClassKind, Model};
use super::names::Key;
use super::rewrite::{parse_number, view_member_offset};
use super::syntax::{call, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};
use super::this_param;

pub struct Helper {
    pub context: usize,
    pub name: String,
    pub params: String,
    pub ret: String,
    pub sites: Vec<u32>,
    pub body: Vec<Stmt>,
}

struct Site {
    function: usize,
    block: usize,
    start: usize,
    pc: u32,
    constant: i32,
}

pub fn next_name(number: &mut usize, used_names: &mut HashSet<String>) -> String {
    loop {
        *number += 1;
        let name = format!("Inlined_{number}");
        if used_names.insert(name.clone()) {
            return name;
        }
    }
}

const ARGUMENT: &str = "inlinedValue";

/// Recover closed guarded assignments with a varying 32-bit constant.
pub fn setters(
    model: &Model,
    tables: &Tables,
    functions: &[Function],
    bodies: &mut [Option<Vec<Stmt>>],
) -> Vec<Helper> {
    let mut groups = BTreeMap::new();
    for (function, body) in bodies.iter_mut().enumerate() {
        let Some(body) = body else { continue };
        let Some(class) = model.methods[function].class else { continue };
        let Some(receiver) = this_param(&functions[function]) else { continue };
        if model.classes[class].kind != ClassKind::Class || super::has_raw(body) || reassigned(body, receiver) {
            continue;
        }
        let mut block_id = 0;
        walk_blocks_mut(body, &mut |block| {
            let mut end = 0;
            for (start, sequence) in block.windows(3).enumerate() {
                if start < end {
                    continue;
                }
                let Some((owner, offset, key, pc, constant, helper)) =
                    setter_site(sequence, model, tables, class, receiver)
                else {
                    continue;
                };
                end = start + 3;
                let group: &mut Vec<_> = groups.entry((owner, offset, key)).or_default();
                group.push((Site { function, block: block_id, start, pc, constant }, helper));
            }
            block_id += 1;
        });
    }
    let mut used_names: HashSet<_> = model.methods.iter().map(|method| method.name.clone()).collect();
    let mut helpers = Vec::new();
    let mut replacements: HashMap<usize, Vec<(Site, String)>> = HashMap::new();
    let mut number = 0;
    let mut guards = Vec::new();
    for ((owner, offset, _), sites) in groups {
        if sites.len() < 2 || sites.iter().all(|(site, _)| site.constant == sites[0].0.constant) {
            continue;
        }
        // Rewrite the recovered body with an actual method of its declaring class.
        let Some((representative, body)) =
            sites.iter().find(|(site, _)| model.methods[site.function].class == Some(owner))
        else {
            continue;
        };
        let key =
            Key::InlinedSetter(model.meta(model.classes[owner].id).expect("declaring metadata").name_hash, offset);
        if sites.len() == 2 && model.names.get(key).is_none() {
            continue;
        }
        let name = helper_name(model, key, &mut number, &mut used_names);
        let mut addresses: Vec<_> = sites.iter().map(|(site, _)| site.pc).collect();
        addresses.sort_unstable();
        let callers = sites.iter().map(|(site, _)| site.function).collect::<HashSet<_>>();
        guards.push((callers, sites.len(), offset));
        helpers.push(Helper {
            context: representative.function,
            name: name.clone(),
            params: format!("int {ARGUMENT}"),
            ret: "void".to_string(),
            sites: addresses,
            body: body.clone(),
        });
        for (site, _) in sites {
            replacements.entry(site.function).or_default().push((site, name.clone()));
        }
    }

    for (function, mut sites) in replacements {
        sites.sort_by_key(|(site, _)| (site.block, site.start));
        let mut block_id = 0;
        walk_blocks_mut(bodies[function].as_mut().expect("collected sites"), &mut |block| {
            // Descending indices keep positions stable within this block.
            while let Some(at) = sites.iter().rposition(|(site, _)| site.block == block_id) {
                let (site, method) = sites.remove(at);
                let value = if site.constant < 0 {
                    Expr::Unary("-".to_string(), Box::new(Expr::Num(site.constant.unsigned_abs().to_string())))
                } else {
                    Expr::Num(site.constant.to_string())
                };
                let replacement = Stmt::Expr(call(name(&method), vec![value]));
                block.splice(site.start..site.start + 3, [replacement]);
            }
            block_id += 1;
        });
    }
    for (helper, (callers, count, offset)) in helpers.iter_mut().zip(guards) {
        let field = format!("I32_{offset:02X}");
        let mut changed = 0;
        let mut proposals = Vec::new();
        for index in callers {
            let mut body = bodies[index].as_ref().expect("collected site").clone();
            let receiver = this_param(&functions[index]).expect("collected receiver");
            let target = super::syntax::member(name(receiver), &field);
            walk_blocks_mut(&mut body, &mut |block| {
                changed += absorb_guards(block, &helper.name, &target, false);
            });
            if functions[index].ret == "void" {
                changed += absorb_tail(&mut body, &helper.name, &target);
            }
            proposals.push((index, body));
        }
        if changed == count {
            for (index, body) in proposals {
                bodies[index] = Some(body);
            }
            // The guard uses the same low 32 bits as the original sites.
            let target = super::syntax::member(
                name(this_param(&functions[helper.context]).expect("collected receiver")),
                &field,
            );
            helper.body.insert(
                0,
                Stmt::If {
                    cond: Expr::Binary(
                        "==".into(),
                        Box::new(call(name("as_i32"), vec![target])),
                        Box::new(call(name("as_i32"), vec![name(ARGUMENT)])),
                    ),
                    then: vec![Stmt::Return(None)],
                    otherwise: None,
                },
            );
        }
    }
    helpers
}

pub(super) fn helper_name(model: &Model, key: Key, number: &mut usize, used: &mut HashSet<String>) -> String {
    if let Some(label) = model.names.get(key) {
        if used.insert(label.to_string()) {
            return label.to_string();
        }
    }
    next_name(number, used)
}

fn absorb_tail(block: &mut Vec<Stmt>, method: &str, field: &Expr) -> usize {
    let mut changed = absorb_guards(block, method, field, true);
    match block.last_mut() {
        Some(Stmt::If { then, otherwise, .. }) => {
            changed += absorb_tail(then, method, field);
            if let Some(otherwise) = otherwise {
                changed += absorb_tail(otherwise, method, field);
            }
        }
        Some(Stmt::Block(body)) => changed += absorb_tail(body, method, field),
        _ => {}
    }
    changed
}

fn argument(stmt: &Stmt, method: &str) -> Option<u32> {
    let Stmt::Expr(expr) = stmt else { return None };
    let [value] = args_of(expr, method)?;
    let bits = match value {
        Expr::Unary(op, inner) if op == "-" => parse_number_expr(inner)?.wrapping_neg(),
        _ => parse_number_expr(value)?,
    };
    let low = bits as u32;
    (bits == u64::from(low) || bits == i64::from(low as i32) as u64).then_some(low)
}

fn compares(cond: &Expr, op: &str, field: &Expr, value: u32) -> bool {
    let Expr::Binary(test, lhs, rhs) = cond else { return false };
    test == op
        && ["as_i32", "as_u32"].iter().any(|cast| args_of(lhs, cast).is_some_and(|[read]| read == field))
        && parse_number_expr(rhs).is_some_and(|bits| bits == u64::from(value) || bits == i64::from(value as i32) as u64)
}

fn absorb_guards(block: &mut Vec<Stmt>, method: &str, field: &Expr, tail: bool) -> usize {
    let mut changed = 0;
    for i in (0..block.len()).rev() {
        // A conditional call whose only condition is the complementary equality.
        if let Stmt::If { cond, then, otherwise: None } = &block[i] {
            if let [site] = then.as_slice() {
                if argument(site, method).is_some_and(|value| compares(cond, "!=", field, value)) {
                    block[i] = site.clone();
                    changed += 1;
                    continue;
                }
            }
        }
        // An early return may move into the callee only if the caller already exits there.
        if i == 0 || !(matches!(block.get(i + 1), Some(Stmt::Return(None))) || tail && i + 1 == block.len()) {
            continue;
        }
        let Some(value) = argument(&block[i], method) else { continue };
        let Stmt::If { cond, then, otherwise: None } = &mut block[i - 1] else { continue };
        if then.as_slice() != [Stmt::Return(None)] {
            continue;
        }
        if compares(cond, "==", field, value) {
            block.remove(i - 1);
            changed += 1;
        } else if let Expr::Binary(op, left, right) = cond {
            if op == "||" && compares(right, "==", field, value) {
                *cond = *left.clone();
                changed += 1;
            }
        }
    }
    changed
}

pub(super) fn reassigned(body: &[Stmt], receiver: &str) -> bool {
    let mut assigned = false;
    walk_exprs(body, &mut |expr| {
        assigned |= match expr {
            Expr::Assign(_, target, _) | Expr::Postfix(target, _) => target.is_name(receiver),
            Expr::Unary(op, target) => matches!(op.as_str(), "ref" | "out" | "++" | "--") && target.is_name(receiver),
            _ => false,
        }
    });
    assigned
}

fn setter_site(
    sequence: &[Stmt],
    model: &Model,
    tables: &Tables,
    class: usize,
    receiver: &str,
) -> Option<(usize, u64, String, u32, i32, Vec<Stmt>)> {
    let [Stmt::If { cond, then: before, otherwise: None }, Stmt::Expr(Expr::Assign(assign, target, value)), Stmt::If { cond: after_cond, then: after, otherwise: None }] =
        sequence
    else {
        return None;
    };
    let Expr::Member(base, field) = &**target else { return None };
    let offset = u64::from_str_radix(field.strip_prefix("I32_")?, 16).ok()?;
    let class_id = model.classes[class].id;
    let owner_id = model.field_owner(class_id, offset)?;
    let owner = model.class_of(owner_id)?;
    let Expr::Binary(op, lhs, rhs) = cond else { return None };
    let (cast, args) = lhs.as_call()?;
    let [cond_value] = args else { return None };
    if assign != "="
        || !base.is_name(receiver)
        || cond != after_cond
        || op != "!="
        || cast != "as_u32"
        || cond_value != &**target
        || !matches!(&**rhs, Expr::Num(_))
        || before.is_empty()
        || after.is_empty()
    {
        return None;
    }
    let Expr::Num(text) = &**value else { return None };
    let literal = parse_number(text)?;
    let constant = literal as i32;
    if literal != u64::from(constant as u32) && literal != constant as u64 {
        return None;
    }
    let mut locals = HashMap::new();
    let pc = before.iter().find_map(|stmt| match stmt {
        Stmt::Local { name, .. } => {
            let (address, _) = name.strip_prefix("v_")?.split_once('_')?;
            u32::from_str_radix(address, 16).ok()
        }
        _ => None,
    })?;
    for stmt in before.iter().chain(after) {
        let expr = match stmt {
            Stmt::Local { init: Some(expr), by_ref: false, .. } | Stmt::Expr(expr @ Expr::Call(..)) => expr,
            _ => return None,
        };
        if !closed_expr(expr, model, tables, class_id, owner_id, receiver, &locals) {
            return None;
        }
        if let Stmt::Local { name, .. } = stmt {
            let index = locals.len();
            if name == receiver || locals.insert(name.clone(), index).is_some() {
                return None;
            }
        }
    }
    // Branch locals have distinct VM-generated names. They cannot be read in
    // the other branch; conservatively refuse that variant.
    if before.iter().any(|stmt| {
        let Stmt::Local { name, .. } = stmt else { return false };
        let mut read_elsewhere = false;
        walk_exprs(after, &mut |expr| read_elsewhere |= expr.is_name(name));
        read_elsewhere
    }) {
        return None;
    }

    let mut helper = sequence.to_vec();
    let Stmt::Expr(Expr::Assign(_, _, value)) = &mut helper[1] else { unreachable!() };
    **value = name(ARGUMENT);
    let mut canonical = helper.clone();
    for at in [0, 2] {
        let Stmt::If { then, .. } = &mut canonical[at] else { unreachable!() };
        for stmt in then {
            if let Stmt::Local { name, .. } = stmt {
                *name = format!("*{}", locals[name]);
            }
        }
    }
    walk_exprs_mut(&mut canonical, &mut |expr| {
        if let Expr::Name(text) = expr {
            if text == receiver {
                *text = "*self".to_string();
            } else if let Some(local) = locals.get(text) {
                *text = format!("*{local}");
            }
        }
    });
    Some((owner, offset, format!("{canonical:?}"), pc, constant, helper))
}

fn closed_expr(
    expr: &Expr,
    model: &Model,
    tables: &Tables,
    class: crate::roles::TypeId,
    owner: crate::roles::TypeId,
    receiver: &str,
    locals: &HashMap<String, usize>,
) -> bool {
    let same_field = |offset| match model.field_owner(owner, offset) {
        Some(declaring) => model.field_owner(class, offset) == Some(declaring),
        None => false,
    };
    let mut valid = true;
    expr.walk(&mut |expr| {
        valid &= match expr {
            Expr::Name(text) => {
                text == receiver
                    || locals.contains_key(text)
                    || matches!(text.as_str(), "Natives" | "Hashes" | "PairValues" | "as_u32" | "load_u64")
                    || text.starts_with("Virtual_type_")
            }
            Expr::Member(base, field) if base.is_name(receiver) => view_member_offset(field).is_some_and(same_field),
            Expr::Call(callee, args) if args.iter().any(|arg| arg.is_name(receiver)) => {
                match callee.dotted().as_deref() {
                    Some("load_u64") => matches!(args.as_slice(), [base, Expr::Num(offset)]
                        if base.is_name(receiver) && parse_number(offset).is_some_and(same_field)),
                    Some(callee) => {
                        tables
                            .virtuals
                            .get(callee)
                            .and_then(|info| model.type_named(&info.type_name))
                            .is_some_and(|dispatch| model.derives(owner, dispatch))
                            && args.first().is_some_and(|arg| arg.is_name(receiver))
                            && !args[1..].iter().any(|arg| arg.is_name(receiver))
                    }
                    None => false,
                }
            }
            Expr::Raw(..) | Expr::Assign(..) | Expr::Postfix(..) => false,
            Expr::Unary(op, _) if matches!(op.as_str(), "ref" | "out" | "++" | "--") => false,
            _ => true,
        };
    });
    valid
}
