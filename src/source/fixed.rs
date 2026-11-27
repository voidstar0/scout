//! Collapse the private scratch cells used by a generated fixed-buffer prefix copy.

use std::collections::HashSet;

use super::fold::{assignment, name_uses, parse_number_expr};
use super::listing::Listing;
use super::storage::{array_length, read_struct, ty_name};
use super::syntax::{call, member, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

pub(super) fn helpers(listing: &Listing) -> Vec<String> {
    listing
        .helpers
        .iter()
        .filter(|helper| {
            let text = helper.lines.join("\n");
            text.contains("public void CopyFrom(Buffer160 source, Scratch32 workspace)")
                && text.contains("workspace.Cell0 = source.Cell0;")
                && text.contains("workspace.Cell1 = source.Cell1;")
                && text.contains("workspace.Cell2 = source.Cell2;")
                && text.contains("workspace.Cell3 = source.Cell3;")
                && text.contains("workspace.MoveToSelf();")
                && text.contains("Vm.Intrinsic(\"move_bytes\", 0, Vm.Address(storage, start), byte_offset(Vm.Address(storage, start), 0UL), 32);")
                && text.contains("Vm.Intrinsic(\"copy_bytes\", 0, destination, Vm.Address(new VmValues(workspace.Cell0, workspace.Cell1, workspace.Cell2, workspace.Cell3), 0), 32);")
                && text.contains("public VmValue Value { get => storage[valueIndex]; set => storage[valueIndex] = value; }")
                && text.contains("public VmValue I32_04 => load_i32(Vm.Address(storage, valueIndex), 0x4UL);")
                && (!text.contains("SlotAsHeaderFactoryKind") || text.contains("public VmValue SlotAsHeaderFactoryKind => I32_04;"))
                && ["SlotAsValidPrefix", "SlotAsHeader", "SlotAsFactory"].iter().all(|alias| {
                    !text.contains(alias) || text.contains(&format!("public VmValue {alias} {{ get => Value; set => Value = value; }}"))
                })
        })
        .map(|helper| helper.name.clone())
        .collect()
}

fn construct<'a>(stmt: &'a Stmt, ty_name: &str, arity: usize) -> Option<(&'a str, &'a [Expr])> {
    let Stmt::Local { ty, name, init: Some(Expr::New { ty: init, args, array: false, init: None }), by_ref: false } =
        stmt
    else {
        return None;
    };
    (ty == "var" && init == ty_name && args.len() == arity).then_some((name, args))
}

fn copy<'a>(expr: &'a Expr, workspace: &str, prefix: &str, output: &str) -> Option<&'a Expr> {
    let Expr::Call(callee, args) = expr else { return None };
    let Expr::Member(receiver, method) = &**callee else { return None };
    let [source, scratch] = args.as_slice() else { return None };
    (method == "CopyFrom" && receiver.is_name(prefix) && source.is_name(output) && scratch.is_name(workspace))
        .then_some(receiver)
}

fn scratch_field<'a>(expr: &'a Expr, workspace: &str) -> Option<&'a str> {
    let Expr::Member(object, property) = expr else { return None };
    (object.is_name(workspace)
        && matches!(
            property.as_str(),
            "SlotAsValidPrefix"
                | "SlotAsHeader"
                | "SlotAsFactory"
                | "SlotAsHeaderFactoryKind"
                | "Value"
                | "I32_04"
                | "field_04"
        ))
    .then_some(property)
}

fn fresh(base: &str, used: &mut HashSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    (2..).map(|n| format!("{base}{n}")).find(|label| used.insert(label.clone())).unwrap()
}

fn local(ty: &str, variable: String, value: Expr) -> Stmt {
    Stmt::Local { ty: ty.to_string(), name: variable, init: Some(value), by_ref: false }
}

pub(super) fn lower(body: &mut Vec<Stmt>, helpers: &[String]) {
    if helpers.is_empty() {
        return;
    }
    let uses = name_uses(body);
    let mut taken: HashSet<_> = uses.keys().cloned().collect();
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            if let Stmt::Local { name, .. } = stmt {
                taken.insert(name.clone());
            }
        }
    });
    walk_blocks_mut(body, &mut |block| {
        for i in 2..block.len() {
            let Some((prefix, output, workspace)) = helpers.iter().find_map(|helper| {
                let (workspace, args) = construct(&block[i], &format!("{helper}.Scratch32"), 3)?;
                let (prefix, _) = construct(&block[i - 2], &format!("{helper}.Buffer32"), 2)?;
                let (output, _) = construct(&block[i - 1], &format!("{helper}.Buffer160"), 2)?;
                let size = array_length(&args[0])?;
                let start = parse_number_expr(&args[1])?;
                let value = parse_number_expr(&args[2])?;
                let end = start.checked_add(4)?;
                (end <= size && value < size && !(start..end).contains(&value))
                    .then(|| (prefix.to_string(), output.to_string(), workspace.to_string()))
            }) else {
                continue;
            };
            let mut matched = 0;
            walk_exprs(&block[i + 1..], &mut |expr| {
                matched += usize::from(
                    scratch_field(expr, &workspace).is_some() || copy(expr, &workspace, &prefix, &output).is_some(),
                );
            });
            if matched == 0 || uses.get(&workspace) != Some(&matched) {
                continue;
            }
            let temporary = fresh("scratchValue", &mut taken);
            lower_factory(&mut block[i + 1..], &workspace, &mut taken);
            block[i] = local("Value", temporary.clone(), name("default"));
            walk_exprs_mut(&mut block[i + 1..], &mut |expr| {
                if let Some(field) = scratch_field(expr, &workspace) {
                    *expr = if matches!(field, "SlotAsHeaderFactoryKind" | "I32_04" | "field_04") {
                        call(name("HighInt32"), vec![name(&temporary)])
                    } else {
                        name(&temporary)
                    };
                } else if copy(expr, &workspace, &prefix, &output).is_some() {
                    *expr = call(
                        name("WriteStruct"),
                        vec![
                            member(name(&prefix), "Address"),
                            read_struct(&ty_name(32), member(name(&output), "Address")),
                        ],
                    );
                }
            });
        }
    });
}

fn lower_factory(body: &mut [Stmt], workspace: &str, taken: &mut HashSet<String>) {
    let Some((at, property, cond, yes, no)) = body.iter().enumerate().find_map(|(at, stmt)| {
        let Stmt::If { cond, then, otherwise: Some(otherwise) } = stmt else { return None };
        let ([yes], [no]) = (then.as_slice(), otherwise.as_slice()) else { return None };
        let (yes_target, yes) = assignment(yes)?;
        let (no_target, no) = assignment(no)?;
        let property = scratch_field(yes_target, workspace)?;
        if yes_target != no_target
            || !matches!(property, "Value" | "SlotAsFactory")
            || ![yes, no]
                .iter()
                .all(|value| matches!(value, Expr::New { args, array: false, init: None, .. } if args.is_empty()))
        {
            return None;
        }
        Some((at, property.to_string(), cond.clone(), yes.clone(), no.clone()))
    }) else {
        return;
    };
    let mut earlier_factory = false;
    walk_exprs(&body[..at], &mut |e| earlier_factory |= scratch_field(e, workspace) == Some("SlotAsFactory"));
    cond.walk(&mut |e| earlier_factory |= scratch_field(e, workspace) == Some("SlotAsFactory"));
    let mut stale_alias = false;
    walk_exprs(&body[at + 1..], &mut |e| {
        stale_alias |= scratch_field(e, workspace).is_some_and(|field| field != property);
    });
    if (property == "SlotAsFactory" && earlier_factory) || stale_alias {
        return;
    }
    let factory = fresh("factory", taken);
    body[at] = local("Value", factory.clone(), Expr::Ternary(Box::new(cond), Box::new(yes), Box::new(no)));
    walk_exprs_mut(&mut body[at + 1..], &mut |expr| {
        if scratch_field(expr, workspace) == Some(property.as_str()) {
            *expr = name(&factory);
        }
    });
}
