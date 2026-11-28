//! Expression and local-variable cleanup of the source view.
//!
//! Width convention of the source view: a comparison or store is made at the width the VM
//! listing states. Where both sides of a comparison are taken at 32 bits, or a value is stored
//! into a 32-bit field, the view does not repeat the width. An unsigned ordered comparison and
//! any other place where signedness or width decides the result keeps an explicit cast.

use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

use regex::Regex;

use super::model::Role;
use super::rewrite::{native_name, parse_number, Context};
use super::syntax::{call, member, name, print_expr, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

static TEMPORARY: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^(v|result)_[0-9A-F]{6}_\d+$|^v_dispatch_key_\d+$").expect("regex"));
static OPAQUE_CALLEE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^(Slot\d+|sub_[0-9A-Fa-f]+|func_[0-9A-Fa-f]+|Method_[0-9A-Fa-f]+)$").expect("regex"));

pub fn run(ctx: &mut Context, body: &mut Vec<Stmt>) -> HashMap<String, String> {
    walk_exprs_mut(body, &mut full_width_bitwise);
    walk_exprs_mut(body, &mut casts_from_wrappers);
    walk_exprs_mut(body, &mut simplify);
    stores(body);
    walk_exprs_mut(body, &mut numbers);
    walk_blocks_mut(body, &mut |block| {
        for stmt in block.iter_mut() {
            let Stmt::Local { ty, init: Some(Expr::Cast(width, inner)), .. } = stmt else { continue };
            if ty == width && matches!(width.as_str(), "int" | "uint" | "long" | "ulong") {
                let mut value = take(inner);
                if matches!(width.as_str(), "long" | "ulong") {
                    value = strip64(value);
                }
                let Stmt::Local { init, .. } = stmt else { unreachable!() };
                *init = Some(value);
            }
        }
    });
    handles(ctx, body);
    walk_exprs_mut(body, &mut |expr| bindings(ctx, expr));
    walk_blocks_mut(body, &mut |block| delegates(ctx, block));
    walk_blocks_mut(body, &mut combine);
    for _ in 0..8 {
        let before = count_statements(body);
        inline_temporaries(body);
        walk_blocks_mut(body, &mut initializers);
        if count_statements(body) == before {
            break;
        }
    }
    walk_exprs_mut(body, &mut simplify);
    aggregates(body);
    switches(ctx, body);
    hash_array_initializers(body);
    walk_blocks_mut(body, &mut late_declarations);
    dead_reads(body);
    compound_assignments(body);
    declare(ctx, body);
    ctx.packed_reads(body);
    let names = if !super::has_raw(body) { rename(ctx, body) } else { HashMap::new() };
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::Call(callee, _) = expr {
            if let Expr::Member(_, method) = &mut **callee {
                if ctx.tables.pair_methods.contains(method) {
                    *method = native_name(ctx.model, ctx.tables, method).to_string();
                }
            }
        }
    });
    names
}

fn count_statements(body: &[Stmt]) -> usize {
    let mut count = 0;
    fn visit(stmts: &[Stmt], count: &mut usize) {
        for stmt in stmts {
            *count += 1;
            match stmt {
                Stmt::If { then, otherwise, .. } => {
                    visit(then, count);
                    if let Some(otherwise) = otherwise {
                        visit(otherwise, count);
                    }
                }
                Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } | Stmt::Block(body) => {
                    visit(body, count)
                }
                Stmt::Switch { sections, .. } => sections.iter().for_each(|s| visit(&s.body, count)),
                _ => {}
            }
        }
    }
    visit(body, &mut count);
    count
}

// ---------------------------------------------------------------------------------------------
// Widths and constants
// ---------------------------------------------------------------------------------------------

fn casts_from_wrappers(expr: &mut Expr) {
    let replacement = match expr {
        Expr::Call(callee, args) if args.len() == 1 => match callee.dotted().as_deref() {
            Some("as_u32") => Some(("uint", args.remove(0))),
            Some("as_i32") => Some(("int", args.remove(0))),
            Some("as_u64") => Some(("ulong", args.remove(0))),
            Some("as_i64") => Some(("long", args.remove(0))),
            _ => None,
        },
        _ => None,
    };
    if let Some((ty, inner)) = replacement {
        *expr = Expr::Cast(ty.to_string(), Box::new(inner));
    } else if let Expr::Unchecked(inner) = expr {
        // Arithmetic in the view wraps, as in the VM.
        *expr = std::mem::replace(&mut **inner, Expr::Num(String::new()));
    }
}

fn is32(expr: &Expr) -> bool {
    matches!(expr, Expr::Cast(ty, _) if ty == "uint" || ty == "int")
}

fn is64(expr: &Expr) -> bool {
    matches!(expr, Expr::Cast(ty, _) if ty == "ulong" || ty == "long")
}

fn constant(expr: &Expr) -> bool {
    match expr {
        Expr::Num(_) | Expr::Text(_) => true,
        Expr::Raw(text, true) => text.starts_with("Hash("),
        Expr::Unary(op, inner) => (op == "-" || op == "~") && matches!(**inner, Expr::Num(_)),
        _ => false,
    }
}

fn number(value: i128) -> Expr {
    if value < 0 {
        Expr::Unary("-".to_string(), Box::new(Expr::Num((-value).to_string())))
    } else if value < 0x10000 {
        Expr::Num(value.to_string())
    } else if value <= 0xFFFF_FFFF {
        Expr::Num(format!("0x{value:08X}"))
    } else {
        Expr::Num(format!("0x{value:016X}"))
    }
}

/// A constant taken at 32 bits: small negative values print as such.
fn number32(text: &str) -> Option<Expr> {
    let low = parse_number(text)? & 0xFFFF_FFFF;
    Some(if low >= 0xFFFF_0000 { number(i128::from(low as u32 as i32)) } else { number(i128::from(low)) })
}

/// Remove 32-bit width markers from an expression whose value is taken at 32 bits: the low
/// 32 bits of `+ - * & | ^ ~ -` depend only on the low 32 bits of the operands.
fn strip32(expr: Expr) -> Expr {
    match expr {
        Expr::Cast(ty, inner) if ty == "uint" || ty == "int" => strip32(*inner),
        Expr::Num(text) => number32(&text).unwrap_or(Expr::Num(text)),
        Expr::Binary(op, left, right) if matches!(op.as_str(), "+" | "-" | "*" | "&" | "|" | "^") => {
            let left = strip32(*left);
            let mut right = strip32(*right);
            if op == "&" {
                // A mask that clears a few bits reads better as the complement.
                if let Some(mask) = constant_value(&right) {
                    let cleared = !(mask as u32);
                    if cleared != 0 && cleared.count_ones() <= 4 && (mask as u32).count_ones() >= 24 {
                        right = Expr::Unary("~".to_string(), Box::new(number(i128::from(cleared))));
                    }
                }
            }
            Expr::Binary(op, Box::new(left), Box::new(right))
        }
        Expr::Unary(op, inner) if op == "-" || op == "~" => Expr::Unary(op, Box::new(strip32(*inner))),
        Expr::Ternary(cond, yes, no) => Expr::Ternary(cond, Box::new(strip32(*yes)), Box::new(strip32(*no))),
        other => other,
    }
}

fn constant_value(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Num(text) => parse_number(text).map(|v| v as i64),
        Expr::Unary(op, inner) if op == "-" => constant_value(inner).map(|v| -v),
        _ => None,
    }
}

fn strip64(expr: Expr) -> Expr {
    match expr {
        Expr::Cast(ty, inner) if ty == "ulong" || ty == "long" => strip64(*inner),
        Expr::Binary(op, left, right) if matches!(op.as_str(), "|" | "&" | "^") => {
            Expr::Binary(op, Box::new(strip64(*left)), Box::new(strip64(*right)))
        }
        other => other,
    }
}

fn negate(cond: Expr) -> Expr {
    match cond {
        Expr::Binary(op, left, right) => {
            let flipped = match op.as_str() {
                "==" => "!=",
                "!=" => "==",
                "<" => ">=",
                ">=" => "<",
                ">" => "<=",
                "<=" => ">",
                _ => return Expr::Unary("!".to_string(), Box::new(Expr::Binary(op, left, right))),
            };
            Expr::Binary(flipped.to_string(), left, right)
        }
        Expr::Unary(op, inner) if op == "!" => *inner,
        other => Expr::Unary("!".to_string(), Box::new(other)),
    }
}

fn is_flag(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Ternary(cond, yes, no)
            if constant_value(yes) == Some(1) && constant_value(no) == Some(0) && comparison(cond) =>
        {
            Some(cond)
        }
        _ => None,
    }
}

fn comparison(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(op, ..) => matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"),
        Expr::Unary(op, inner) => op == "!" && comparison(inner),
        _ => false,
    }
}

fn take(expr: &mut Expr) -> Expr {
    std::mem::replace(expr, Expr::Num(String::new()))
}

/// Bottom-up simplification of width casts.
pub(super) fn simplify(expr: &mut Expr) {
    match expr {
        Expr::Cast(ty, inner) => {
            let ty = ty.clone();
            match (ty.as_str(), &mut **inner) {
                // A constant taken at a width is that constant.
                ("ulong" | "long", Expr::Num(text)) if parse_number(text) == Some(0) => *expr = number(0),
                ("uint" | "int", Expr::Num(text)) => {
                    if let Some(low) = parse_number(text).map(|v| v & 0xFFFF_FFFF) {
                        *expr =
                            if ty == "int" { number(i128::from(low as u32 as i32)) } else { number(i128::from(low)) };
                    }
                }
                ("uint" | "int" | "ulong" | "long", Expr::Text(_)) => *expr = take(inner),
                ("uint" | "int" | "ulong" | "long", Expr::Raw(text, true)) if text.starts_with("Hash(") => {
                    *expr = take(inner)
                }
                // Narrowing twice is narrowing once; widening a 32-bit value changes nothing
                // the view shows.
                ("uint" | "int", Expr::Cast(inner_ty, innermost)) if inner_ty == "uint" || inner_ty == "int" => {
                    let innermost = take(innermost);
                    *expr = Expr::Cast(ty, Box::new(innermost));
                }
                ("ulong", Expr::Cast(inner_ty, _)) if inner_ty == "uint" => {
                    *expr = take(inner);
                }
                ("long", Expr::Cast(inner_ty, _)) if inner_ty == "int" => {
                    *expr = take(inner);
                }
                ("uint" | "int", Expr::Ternary(_, yes, no))
                    if constant_value(yes).is_some_and(|v| (0..=1).contains(&v))
                        && constant_value(no).is_some_and(|v| (0..=1).contains(&v)) =>
                {
                    *expr = strip32(take(inner));
                }
                ("uint" | "int", Expr::Binary(op, ..)) if matches!(op.as_str(), "+" | "-" | "*" | "&" | "|" | "^") => {
                    let inner = strip32(take(inner));
                    *expr = Expr::Cast(ty, Box::new(inner));
                }
                ("uint" | "int", Expr::Binary(op, ..))
                    if matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||") =>
                {
                    *expr = take(inner);
                }
                _ => {}
            }
        }
        Expr::Binary(op, left, right) => {
            let equality = op == "==" || op == "!=";
            let ordered = matches!(op.as_str(), "<" | "<=" | ">" | ">=");
            if equality && ((is32(left) && (is32(right) || constant(right))) || (constant(left) && is32(right))) {
                **left = strip32(take(left));
                **right = strip32(take(right));
            } else if equality && ((is64(left) && (is64(right) || constant(right))) || (constant(left) && is64(right)))
            {
                **left = strip64(take(left));
                **right = strip64(take(right));
            } else if ordered {
                let signed = |e: &Expr| matches!(e, Expr::Cast(ty, _) if ty == "int");
                if (signed(left) && (signed(right) || constant(right))) || (constant(left) && signed(right)) {
                    **left = strip32(take(left));
                    **right = strip32(take(right));
                }
            }
            if equality {
                strip_mask_cast(left);
                strip_mask_cast(right);
            }
            // `(c ? 1 : 0) != 0` is `c`.
            if equality && constant_value(right) == Some(0) {
                if let Some(cond) = is_flag(left) {
                    let cond = cond.clone();
                    *expr = if op == "!=" { cond } else { negate(cond) };
                }
            }
        }
        _ => {}
    }
}

// Only the explicit VM full-cell reads lose their projections in bitwise operations.
pub(super) fn full_width_bitwise(expr: &mut Expr) {
    let Expr::Binary(op, left, right) = expr else { return };
    if matches!(op.as_str(), "&" | "|" | "^") && full_cell_bits(left) && full_cell_bits(right) {
        strip_bit_operand(left);
        strip_bit_operand(right);
    }
}

fn full_cell_bits(expr: &Expr) -> bool {
    if let Expr::Unary(op, inner) = expr {
        return op == "~" && full_cell_bits(inner);
    }
    matches!(super::fold::args_of(expr, "as_u64"), Some([Expr::Name(_) | Expr::Member(..) | Expr::Index(..)]))
}

fn strip_bit_operand(expr: &mut Expr) {
    match expr {
        Expr::Call(_, args) => *expr = args.remove(0),
        Expr::Unary(_, inner) => strip_bit_operand(inner),
        _ => {}
    }
}

/// A low 32-bit mask makes the high bits unobservable even if the original
/// operand is a full VM cell.
fn strip_mask_cast(expr: &mut Expr) {
    let Expr::Binary(op, value, mask) = expr else { return };
    if op != "&" || !matches!(&**mask, Expr::Num(text) if parse_number(text).is_some_and(|n| u32::try_from(n).is_ok()))
    {
        return;
    }
    if let Expr::Cast(ty, inner) = &mut **value {
        if ty == "uint" {
            **value = take(inner);
        }
    }
}

/// A value stored into a narrow field is taken at the field's width.
fn stores(body: &mut [Stmt]) {
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::Assign(op, _, value) = expr {
            if op == "=" {
                if let Expr::Cast(ty, inner) = &mut **value {
                    if matches!(ty.as_str(), "store32" | "store16" | "store8") {
                        **value = strip32(take(inner));
                    }
                }
            }
        }
    });
}

/// Suffixed constants: small values in decimal, all-ones 64-bit as -1, the rest in hex.
fn numbers(expr: &mut Expr) {
    if let Expr::Num(text) = expr {
        let suffixed = text.ends_with(['U', 'L', 'u', 'l']) && !text.contains('.');
        if !suffixed {
            return;
        }
        let Some(value) = parse_number(text) else { return };
        let wide = text.to_ascii_uppercase().ends_with("UL") || text.to_ascii_uppercase().ends_with('L');
        *expr = if wide && value == u64::MAX { number(-1) } else { number(i128::from(value)) };
    }
}

/// A switch compares for equality, so a 32-bit subject needs no width.
fn switches(ctx: &Context, body: &mut Vec<Stmt>) {
    walk_blocks_mut(body, &mut |block| {
        for stmt in block.iter_mut() {
            if let Stmt::Switch { subject, sections } = stmt {
                let constant_labels = sections.iter().all(|s| s.labels.iter().flatten().all(constant));
                if is32(subject) && constant_labels {
                    *subject = strip32(take(subject));
                    let hashes = sections.iter().flat_map(|s| s.labels.iter()).flatten().any(|label| {
                        matches!(label, Expr::Text(text) if text.starts_with('"'))
                            || matches!(label, Expr::Raw(text, true) if text.starts_with("Hash("))
                    });
                    for label in sections.iter_mut().flat_map(|s| s.labels.iter_mut()).flatten() {
                        if hashes {
                            if let Expr::Num(text) = label {
                                if let Some(value) = parse_number(text).and_then(|bits| u32::try_from(bits).ok()) {
                                    if value >= 0x10000 {
                                        *label = ctx.hash_literal(value);
                                        continue;
                                    }
                                }
                            }
                        }
                        *label = strip32(take(label));
                    }
                }
            }
        }
    });
}

/// Replace a tail switch's void returns with exits from the switch. Do not cross
/// a loop or another switch, where a break would have a different destination.
pub fn tail_switch(body: &mut [Stmt]) {
    let Some(last) = body.iter_mut().rev().find(|stmt| !matches!(stmt, Stmt::Comment(_))) else { return };
    match last {
        Stmt::Switch { sections, .. } => {
            let mut has_goto = false;
            for section in sections.iter_mut() {
                walk_blocks_mut(&mut section.body, &mut |block| {
                    has_goto |= block.iter().any(|stmt| matches!(stmt, Stmt::Goto(_)));
                });
            }
            let remove_default = !has_goto && sections.len() > 1 && sections.last().is_some_and(|section| {
                section.labels == [None] && (section.body.as_slice() == [Stmt::Return(None)]
                    || matches!(section.body.as_slice(), [Stmt::Block(inner)] if inner.as_slice() == [Stmt::Return(None)]))
            });
            if remove_default {
                sections.pop();
            }
            for section in sections {
                switch_exits(&mut section.body);
            }
        }
        Stmt::If { then, otherwise, .. } => {
            tail_switch(then);
            if let Some(otherwise) = otherwise {
                tail_switch(otherwise);
            }
        }
        Stmt::Block(body) => tail_switch(body),
        _ => {}
    }
}

fn switch_exits(body: &mut [Stmt]) {
    for stmt in body {
        match stmt {
            Stmt::Return(None) => *stmt = Stmt::Break,
            Stmt::If { then, otherwise, .. } => {
                switch_exits(then);
                if let Some(otherwise) = otherwise {
                    switch_exits(otherwise);
                }
            }
            Stmt::Block(body) => switch_exits(body),
            _ => {}
        }
    }
}

/// The writes must cover a fresh HashString array in order. Only literal hash
/// operands can move into the initializer, so evaluation cannot observe the local.
pub(super) fn hash_array_initializers(body: &mut Vec<Stmt>) {
    walk_blocks_mut(body, &mut |block| {
        let mut index = 0;
        while index < block.len() {
            if let Some(values) = hash_array_values(&block[index..]) {
                let count = values.len();
                let Stmt::Local { ty, init: Some(Expr::New { args, init, .. }), .. } = &mut block[index] else {
                    unreachable!("checked allocation");
                };
                args.clear();
                *init = Some(values);
                *ty = "HashString[]".to_string();
                block.drain(index + 1..index + 1 + count);
            }
            index += 1;
        }
    });
}

fn hash_array_values(block: &[Stmt]) -> Option<Vec<(Option<String>, Expr)>> {
    let Stmt::Local { name, init: Some(Expr::New { ty, args, array: true, init: None }), by_ref: false, .. } =
        block.first()?
    else {
        return None;
    };
    let [length] = args.as_slice() else { return None };
    let length = usize::try_from(constant_value(length)?).ok()?;
    if ty != "HashString" || length == 0 || length >= block.len() {
        return None;
    }
    block[1..=length]
        .iter()
        .enumerate()
        .map(|(slot, statement)| {
            let Stmt::Expr(expr) = statement else { return None };
            let [array, index, value] = super::fold::args_of(expr, "Arrays.SetUInt32")?;
            let literal = matches!(value, Expr::Text(text) if text.starts_with('"'))
                || matches!(value, Expr::Raw(text, true) if text.starts_with("Hash("));
            (array.is_name(name) && constant_value(index) == i64::try_from(slot).ok() && literal)
                .then(|| (None, value.clone()))
        })
        .collect()
}

/// `T x = default; ... x = e;` with no use of `x` before the assignment, both in one statement
/// list: the declaration moves to the assignment.
fn late_declarations(block: &mut Vec<Stmt>) {
    let mut default_decls: HashSet<String> = HashSet::new();
    for stmt in block.iter() {
        if let Stmt::Local { name, init: Some(init), by_ref: false, .. } = stmt {
            if init.is_name("default") {
                default_decls.insert(name.clone());
            }
        }
    }
    if default_decls.is_empty() {
        return;
    }
    let mut uses: HashMap<String, Vec<usize>> = HashMap::with_capacity(default_decls.len());
    for (j, stmt) in block.iter().enumerate() {
        walk_exprs(std::slice::from_ref(stmt), &mut |expr| {
            if let Expr::Name(name) = expr {
                if default_decls.contains(name) {
                    let list = uses.entry(name.clone()).or_default();
                    if list.last() != Some(&j) {
                        list.push(j);
                    }
                }
            }
        });
    }
    let n = block.len();
    let mut dead = vec![false; n];
    let mut replaced_var: Vec<Option<String>> = vec![None; n];
    let mut any_dead = false;
    for i in 0..n {
        if dead[i] {
            continue;
        }
        let variable = match &block[i] {
            Stmt::Local { name, init: Some(init), by_ref: false, .. } if init.is_name("default") => name.clone(),
            _ => continue,
        };
        let first = uses.get(&variable).and_then(|list| {
            let pos = list.partition_point(|&u| u <= i);
            list[pos..]
                .iter()
                .copied()
                .find(|&j| !dead[j] && replaced_var[j].as_deref() != Some(variable.as_str()))
        });
        let assigned = first.and_then(|j| match &block[j] {
            Stmt::Expr(Expr::Assign(op, target, value))
                if op == "=" && target.is_name(&variable) && !mentions(value, &variable) =>
            {
                Some((j, (**value).clone()))
            }
            Stmt::If { cond, then, otherwise: Some(otherwise) } if !mentions(cond, &variable) => {
                let arm = |stmts: &[Stmt]| {
                    let [stmt] = stmts else { return None };
                    let (target, value) = super::fold::assignment(stmt)?;
                    (target.is_name(&variable) && !mentions(value, &variable)).then(|| Box::new(value.clone()))
                };
                Some((j, Expr::Ternary(Box::new(cond.clone()), arm(then)?, arm(otherwise)?)))
            }
            _ => None,
        });
        match (first, assigned) {
            (Some(_), Some((j, value))) => {
                let Stmt::Local { ty, name, .. } = std::mem::replace(&mut block[i], Stmt::Break) else {
                    unreachable!()
                };
                dead[i] = true;
                any_dead = true;
                block[j] = Stmt::Local { ty, name, init: Some(value), by_ref: false };
                replaced_var[j] = Some(variable);
            }
            (None, _) => {
                // Never referred to in this list: nested uses would be found by the walk above.
                dead[i] = true;
                any_dead = true;
            }
            _ => {}
        }
    }
    if any_dead {
        let mut idx = 0;
        block.retain(|_| {
            let keep = !dead[idx];
            idx += 1;
            keep
        });
    }
}

fn compound_assignments(body: &mut [Stmt]) {
    walk_exprs_mut(body, &mut |expr| {
        let Expr::Assign(op, target, value) = expr else { return };
        if op != "=" || effect(target, &HashSet::new()) > Effect::Memory {
            return;
        }
        let Expr::Binary(inner_op, left, right) = &mut **value else { return };
        if !matches!(inner_op.as_str(), "+" | "-" | "|" | "&" | "^") || **left != **target {
            return;
        }
        let new_op = format!("{inner_op}=");
        let right = take(right);
        *op = new_op;
        **value = right;
    });
}

// ---------------------------------------------------------------------------------------------
// Effects and evaluation order
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Effect {
    Constant,
    /// Reads a local variable or parameter.
    Local,
    /// Reads memory another statement could write.
    Memory,
    /// Calls, allocates or writes.
    Impure,
}

fn pure_callee(callee: &str) -> bool {
    callee == "Vm.Function"
        || callee == "Delegate"
        || callee.starts_with("VirtualFunctionHandle.")
        || callee.starts_with("ValueBytes.")
}

fn effect(expr: &Expr, memory_names: &HashSet<String>) -> Effect {
    match expr {
        Expr::Num(_) | Expr::Text(_) => Effect::Constant,
        Expr::Raw(text, atom) => {
            if *atom && (text.starts_with("Hash(") || text.starts_with("default(") || text.starts_with("typeof(")) {
                Effect::Constant
            } else {
                Effect::Impure
            }
        }
        Expr::Name(text) => {
            if text.starts_with("field_") || text.starts_with("global_") || memory_names.contains(text) {
                Effect::Memory
            } else {
                Effect::Local
            }
        }
        Expr::Member(object, _) => effect(object, memory_names).max(Effect::Memory),
        Expr::Index(object, args) => args
            .iter()
            .map(|arg| effect(arg, memory_names))
            .fold(effect(object, memory_names), Effect::max)
            .max(Effect::Memory),
        Expr::Call(callee, args) => match callee.dotted() {
            Some(dotted) if pure_callee(&dotted) => {
                args.iter().map(|arg| effect(arg, memory_names)).fold(Effect::Constant, Effect::max)
            }
            _ => Effect::Impure,
        },
        Expr::Cast(_, inner) | Expr::NamedArg(_, inner) | Expr::Unchecked(inner) => effect(inner, memory_names),
        Expr::Unary(op, inner) => {
            if matches!(op.as_str(), "!" | "~" | "-" | "+") {
                effect(inner, memory_names)
            } else {
                Effect::Impure
            }
        }
        Expr::Binary(_, left, right) => effect(left, memory_names).max(effect(right, memory_names)),
        Expr::Ternary(a, b, c) => effect(a, memory_names).max(effect(b, memory_names)).max(effect(c, memory_names)),
        // A fresh VM-stack buffer is not observable.
        Expr::New { ty, args, init: None, .. } if ty == "Values" || ty == "Value" => {
            args.iter().map(|arg| effect(arg, memory_names)).fold(Effect::Constant, Effect::max)
        }
        Expr::Postfix(..) | Expr::Assign(..) | Expr::New { .. } => Effect::Impure,
    }
}

fn mentions(expr: &Expr, variable: &str) -> bool {
    let mut found = false;
    expr.walk(&mut |e| found |= e.is_name(variable));
    found
}

fn uses_in(body: &[Stmt], variable: &str) -> usize {
    let mut count = 0;
    walk_exprs(body, &mut |expr| count += usize::from(expr.is_name(variable)));
    count
}

enum Search {
    /// The use was reached; the payload is the strongest effect evaluated before it.
    Found(Effect),
    /// Not in this expression; the payload is the strongest effect of evaluating it.
    Passed(Effect),
    /// The use is evaluated conditionally or is a write.
    Blocked,
}

/// Locate the single read of `variable` in evaluation order.
fn search(expr: &Expr, variable: &str, memory: &HashSet<String>, before: Effect) -> Search {
    macro_rules! step {
        ($expr:expr, $before:expr) => {
            match search($expr, variable, memory, $before) {
                Search::Passed(effect) => effect,
                other => return other,
            }
        };
    }
    match expr {
        Expr::Name(text) if text == variable => Search::Found(before),
        Expr::Num(_) | Expr::Text(_) | Expr::Name(_) | Expr::Raw(..) => {
            Search::Passed(before.max(effect(expr, memory)))
        }
        Expr::Member(object, _) => {
            let seen = step!(object, before);
            Search::Passed(seen.max(Effect::Memory))
        }
        Expr::Index(object, args) => {
            let mut seen = step!(object, before);
            for arg in args {
                seen = step!(arg, seen);
            }
            Search::Passed(seen.max(Effect::Memory))
        }
        Expr::Call(callee, args) => {
            let mut seen = before;
            if let Expr::Member(receiver, _) = &**callee {
                // A static class name is not a value.
                if !matches!(&**receiver, Expr::Name(text) if text.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                {
                    seen = step!(receiver, seen);
                }
            } else if !matches!(&**callee, Expr::Name(_)) {
                seen = step!(callee, seen);
            } else if callee.is_name(variable) {
                return Search::Blocked;
            }
            for arg in args {
                seen = step!(arg, seen);
            }
            let own = match callee.dotted() {
                Some(dotted) if pure_callee(&dotted) => Effect::Constant,
                _ => Effect::Impure,
            };
            Search::Passed(seen.max(own))
        }
        Expr::Cast(_, inner) | Expr::NamedArg(_, inner) | Expr::Unchecked(inner) => {
            search(inner, variable, memory, before)
        }
        Expr::Unary(op, inner) => {
            if matches!(op.as_str(), "!" | "~" | "-" | "+") {
                search(inner, variable, memory, before)
            } else if mentions(inner, variable) {
                Search::Blocked
            } else {
                Search::Passed(Effect::Impure)
            }
        }
        Expr::Postfix(inner, _) => {
            if mentions(inner, variable) {
                Search::Blocked
            } else {
                Search::Passed(Effect::Impure)
            }
        }
        Expr::Binary(op, left, right) => {
            let seen = step!(left, before);
            if matches!(op.as_str(), "&&" | "||" | "??") {
                if mentions(right, variable) {
                    return Search::Blocked;
                }
                return Search::Passed(seen.max(effect(right, memory)));
            }
            search(right, variable, memory, seen)
        }
        Expr::Ternary(cond, yes, no) => {
            let seen = step!(cond, before);
            if mentions(yes, variable) || mentions(no, variable) {
                return Search::Blocked;
            }
            Search::Passed(seen.max(effect(yes, memory)).max(effect(no, memory)))
        }
        Expr::Assign(op, target, value) => {
            let mut seen = before;
            match &**target {
                Expr::Name(text) => {
                    if text == variable {
                        return Search::Blocked;
                    }
                }
                Expr::Member(object, _) => seen = step!(object, seen),
                Expr::Index(object, args) => {
                    seen = step!(object, seen);
                    for arg in args {
                        seen = step!(arg, seen);
                    }
                }
                other => {
                    if mentions(other, variable) {
                        return Search::Blocked;
                    }
                    seen = Effect::Impure;
                }
            }
            if op != "=" {
                seen = seen.max(Effect::Memory);
            }
            match search(value, variable, memory, seen) {
                Search::Passed(_) => Search::Passed(Effect::Impure),
                other => other,
            }
        }
        Expr::New { args, init, .. } => {
            let mut seen = before;
            for arg in args {
                seen = step!(arg, seen);
            }
            if let Some(init) = init {
                for (_, value) in init {
                    seen = step!(value, seen);
                }
            }
            Search::Passed(Effect::Impure.max(seen))
        }
    }
}

/// The expression of a statement that is evaluated exactly once when the statement runs.
fn once(stmt: &mut Stmt) -> Option<&mut Expr> {
    match stmt {
        Stmt::Local { init: Some(init), by_ref: false, .. } => Some(init),
        Stmt::Expr(expr) => Some(expr),
        Stmt::If { cond, .. } => Some(cond),
        Stmt::Switch { subject, .. } => Some(subject),
        Stmt::Return(Some(value)) => Some(value),
        _ => None,
    }
}

/// Names that read memory: by-reference locals and locals holding arrays.
fn memory_names(body: &[Stmt]) -> HashSet<String> {
    let mut names = HashSet::new();
    fn visit(stmts: &[Stmt], names: &mut HashSet<String>) {
        for stmt in stmts {
            match stmt {
                Stmt::Local { ty, name, by_ref, .. } => {
                    if *by_ref || ty.ends_with("[]") {
                        names.insert(name.clone());
                    }
                }
                Stmt::If { then, otherwise, .. } => {
                    visit(then, names);
                    if let Some(otherwise) = otherwise {
                        visit(otherwise, names);
                    }
                }
                Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } | Stmt::Block(body) => {
                    visit(body, names)
                }
                Stmt::Switch { sections, .. } => sections.iter().for_each(|s| visit(&s.body, names)),
                _ => {}
            }
        }
    }
    visit(body, &mut names);
    names
}

/// Find assigned names and names exposed through references in one walk.
pub(super) fn addressed_names(body: &[Stmt]) -> HashSet<String> {
    let mut found = HashSet::new();
    let mut collect = |expr: &Expr| {
        if let Expr::Name(text) = expr {
            found.insert(text.clone());
        }
    };
    walk_exprs(body, &mut |expr| match expr {
        Expr::Unary(op, inner) if op == "ref" || op == "out" => inner.walk(&mut collect),
        Expr::Call(callee, args) if callee.dotted().as_deref() == Some("Vm.Address") => {
            for argument in args {
                argument.walk(&mut collect);
            }
        }
        Expr::Assign(_, target, _) if matches!(&**target, Expr::Name(_)) => collect(target),
        _ => {}
    });
    found
}

/// A statement between a temporary and its use that cannot change what the temporary's
/// initializer would read: a declaration or an assignment to a plain local, without calls.
fn inert(stmt: &Stmt, init: &Expr, memory: &HashSet<String>) -> bool {
    match stmt {
        Stmt::Local { init: None, .. } | Stmt::Comment(_) => true,
        Stmt::Local { name, init: Some(value), by_ref: false, .. } => {
            effect(value, memory) <= Effect::Memory && !mentions(init, name)
        }
        Stmt::Expr(Expr::Assign(op, target, value)) => match &**target {
            Expr::Name(text) => {
                op == "="
                    && !memory.contains(text)
                    && !text.starts_with("field_")
                    && !text.starts_with("global_")
                    && effect(value, memory) <= Effect::Memory
                    && !mentions(init, text)
            }
            _ => false,
        },
        _ => false,
    }
}

/// Substitute generated single-use temporaries into the statement that uses them when that
/// cannot change the order of any read relative to a write or call.
fn inline_temporaries(body: &mut Vec<Stmt>) {
    // Count uses once per function; a temporary is declared once.
    let mut counts: HashMap<String, usize> = HashMap::new();
    walk_exprs(body, &mut |expr| {
        if let Expr::Name(text) = expr {
            if TEMPORARY.is_match(text) {
                *counts.entry(text.clone()).or_default() += 1;
            }
        }
    });
    if !counts.values().any(|&c| c == 1) {
        return;
    }
    let memory = memory_names(body);
    let blocked = addressed_names(body);
    walk_blocks_mut(body, &mut |block| {
        let n = block.len();
        if n < 2 {
            return;
        }
        // Index the unique statement using each single-use temporary within this block.
        let mut use_stmt: HashMap<String, usize> = HashMap::new();
        for (k, stmt) in block.iter().enumerate() {
            walk_exprs(std::slice::from_ref(stmt), &mut |expr| {
                if let Expr::Name(text) = expr {
                    if counts.get(text) == Some(&1) && !blocked.contains(text) {
                        use_stmt.insert(text.clone(), k);
                    }
                }
            });
        }
        if use_stmt.is_empty() {
            return;
        }
        let mut prev: Vec<usize> = (0..n).map(|i| if i == 0 { usize::MAX } else { i - 1 }).collect();
        let mut next: Vec<usize> = (0..n).map(|i| if i + 1 < n { i + 1 } else { usize::MAX }).collect();
        let mut dead = vec![false; n];
        let mut any_dead = false;
        let mut cur = 0usize;
        while cur != usize::MAX {
            let candidate = match &block[cur] {
                Stmt::Local { ty, name, init: Some(init), by_ref: false }
                    if counts.get(name) == Some(&1)
                        && !blocked.contains(name)
                        && (matches!(ty.as_str(), "Value" | "Values" | "var")
                            || matches!(init, Expr::Cast(cast, _) if cast == ty)) =>
                {
                    Some((name.clone(), init.clone()))
                }
                _ => None,
            };
            let Some((variable, init)) = candidate else {
                cur = next[cur];
                continue;
            };
            let Some(&j) = use_stmt.get(&variable) else {
                cur = next[cur];
                continue;
            };
            if j <= cur || dead[j] {
                cur = next[cur];
                continue;
            }
            let own = effect(&init, &memory);
            // The use must be in a later statement of this block, reached over inert statements.
            let mut reachable = true;
            let mut k = next[cur];
            while k != usize::MAX && k != j {
                if own == Effect::Impure || !inert(&block[k], &init, &memory) {
                    reachable = false;
                    break;
                }
                k = next[k];
            }
            if !reachable || k != j {
                cur = next[cur];
                continue;
            }
            let allowed = match once(&mut block[j]) {
                Some(expr) => match search(expr, &variable, &memory, Effect::Constant) {
                    Search::Found(before) => match own {
                        Effect::Impure => before <= Effect::Local,
                        _ => before <= Effect::Memory,
                    },
                    _ => false,
                },
                None => false,
            };
            if !allowed {
                cur = next[cur];
                continue;
            }
            // Any single-use temporaries inside `init` now have their unique use in `block[j]`.
            init.walk(&mut |e| {
                if let Expr::Name(n) = e {
                    if let Some(slot) = use_stmt.get_mut(n) {
                        *slot = j;
                    }
                }
            });
            if let Some(expr) = once(&mut block[j]) {
                expr.walk_mut(&mut |e| {
                    if e.is_name(&variable) {
                        *e = init.clone();
                    }
                });
            }
            dead[cur] = true;
            any_dead = true;
            let p = prev[cur];
            let nx = next[cur];
            if p != usize::MAX {
                next[p] = nx;
            }
            if nx != usize::MAX {
                prev[nx] = p;
            }
            // Re-examine from the previous live statement: it may now be inlinable too.
            cur = if p != usize::MAX { p } else { nx };
        }
        if any_dead {
            let mut idx = 0;
            block.retain(|_| {
                let keep = !dead[idx];
                idx += 1;
                keep
            });
        }
    });
}

/// `var x = new T(); x.a = e1; x.b = e2;` -> `var x = new T { a = e1, b = e2 };`
pub(super) fn initializers(block: &mut Vec<Stmt>) {
    let mut i = 0;
    while i < block.len() {
        let (variable, mut occupied) = match &block[i] {
            Stmt::Local { name, init: Some(Expr::New { array: false, args, init, .. }), by_ref: false, .. }
                if args.is_empty() =>
            {
                let mut occupied = HashSet::new();
                if init
                    .iter()
                    .flatten()
                    .any(|(field, _)| field.as_ref().is_none_or(|field| !occupied.insert(field.clone())))
                {
                    i += 1;
                    continue;
                }
                (name.clone(), occupied)
            }
            _ => {
                i += 1;
                continue;
            }
        };
        let mut fields: Vec<(Option<String>, Expr)> = Vec::new();
        let mut end = i + 1;
        while end < block.len() {
            let Stmt::Expr(Expr::Assign(op, target, value)) = &block[end] else { break };
            let Expr::Member(object, field) = &**target else { break };
            if op != "=" || !object.is_name(&variable) || mentions(value, &variable) || !occupied.insert(field.clone())
            {
                break;
            }
            fields.push((Some(field.clone()), (**value).clone()));
            end += 1;
        }
        if !fields.is_empty() {
            block.drain(i + 1..end);
            if let Stmt::Local { init: Some(Expr::New { init, .. }), .. } = &mut block[i] {
                match init {
                    Some(existing) => existing.extend(fields),
                    None => *init = Some(fields),
                }
            }
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------------------------
// Handles, aggregates, delegates
// ---------------------------------------------------------------------------------------------

/// Two-word handles: `PairValues.Capture(x)` is the handle `x`; its two words in adjacent
/// argument positions are the handle itself.
fn handles(ctx: &Context, body: &mut Vec<Stmt>) {
    let mut pairs: HashSet<String> = HashSet::new();
    fn visit(stmts: &mut [Stmt], pairs: &mut HashSet<String>) {
        for stmt in stmts {
            match stmt {
                Stmt::Local { ty, name, init: Some(init), .. } => {
                    let inner = match init.as_call() {
                        Some((callee, args)) if callee == "PairValues.Capture" && args.len() == 1 => {
                            Some(args[0].clone())
                        }
                        _ => None,
                    };
                    if let Some(inner) = inner {
                        *ty = "Handle16".to_string();
                        *init = inner;
                        pairs.insert(name.clone());
                    }
                }
                Stmt::If { then, otherwise, .. } => {
                    visit(then, pairs);
                    if let Some(otherwise) = otherwise {
                        visit(otherwise, pairs);
                    }
                }
                Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } | Stmt::Block(body) => {
                    visit(body, pairs)
                }
                Stmt::Switch { sections, .. } => sections.iter_mut().for_each(|s| visit(&mut s.body, pairs)),
                _ => {}
            }
        }
    }
    visit(body, &mut pairs);
    if pairs.is_empty() {
        return;
    }
    walk_exprs_mut(body, &mut |expr| {
        let Expr::Call(callee, args) = expr else { return };
        // The handle's two words side by side are the handle.
        let mut i = 0;
        while i + 1 < args.len() {
            let pair = match (&args[i], &args[i + 1]) {
                (Expr::Member(a, first), Expr::Member(b, second))
                    if first == "Word0"
                        && second == "Word1"
                        && a == b
                        && matches!(&**a, Expr::Name(n) if pairs.contains(n)) =>
                {
                    Some((**a).clone())
                }
                _ => None,
            };
            if let Some(pair) = pair {
                args[i] = pair;
                args.remove(i + 1);
            }
            i += 1;
        }
        // A native called through the handle takes the handle as its first argument.
        if let Expr::Member(receiver, method) = &**callee {
            if matches!(&**receiver, Expr::Name(n) if pairs.contains(n)) && ctx.tables.pair_methods.contains(method) {
                let mut all = vec![(**receiver).clone()];
                all.append(args);
                *expr = call(member(name("Native"), native_name(ctx.model, ctx.tables, method)), all);
            }
        }
    });
}

/// A multi-slot value whose slots are passed side by side, in order and nowhere else used, is
/// passed as the value.
fn aggregates(body: &mut Vec<Stmt>) {
    let mut candidates: Vec<String> = Vec::new();
    fn visit(stmts: &[Stmt], out: &mut Vec<String>) {
        for stmt in stmts {
            match stmt {
                Stmt::Local { ty, name, init: Some(_), by_ref: false } if ty == "Values" => out.push(name.clone()),
                Stmt::If { then, otherwise, .. } => {
                    visit(then, out);
                    if let Some(otherwise) = otherwise {
                        visit(otherwise, out);
                    }
                }
                Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } | Stmt::Block(body) => {
                    visit(body, out)
                }
                Stmt::Switch { sections, .. } => sections.iter().for_each(|s| visit(&s.body, out)),
                _ => {}
            }
        }
    }
    visit(body, &mut candidates);
    if candidates.is_empty() {
        return;
    }
    let blocked = addressed_names(body);
    let uses = super::fold::name_uses(body);
    let mut totals: HashMap<String, usize> = HashMap::new();
    for variable in candidates {
        let total = uses.get(&variable).copied().unwrap_or(0);
        if total >= 2 && !blocked.contains(&variable) {
            totals.insert(variable, total);
        }
    }
    if totals.is_empty() {
        return;
    }
    // Every use must be `v[k]`, forming one run 0..total in one argument list.
    let mut runs: HashMap<String, usize> = HashMap::new();
    walk_exprs(body, &mut |expr| {
        let Expr::Call(_, args) = expr else { return };
        for start in 0..args.len() {
            let Expr::Index(object, index) = &args[start] else { continue };
            let Expr::Name(variable) = &**object else { continue };
            let Some(&total) = totals.get(variable) else { continue };
            if index.len() != 1 || constant_value(&index[0]) != Some(0) || start + total > args.len() {
                continue;
            }
            let run = (1..total).all(|k| {
                matches!(&args[start + k], Expr::Index(obj, idx)
                    if obj.is_name(variable) && idx.len() == 1 && constant_value(&idx[0]) == Some(k as i64))
            });
            if run {
                *runs.entry(variable.clone()).or_default() += 1;
            }
        }
    });
    totals.retain(|variable, _| runs.get(variable) == Some(&1));
    if totals.is_empty() {
        return;
    }
    walk_exprs_mut(body, &mut |expr| {
        let Expr::Call(_, args) = expr else { return };
        let mut start = 0;
        while start < args.len() {
            let matched = match &args[start] {
                Expr::Index(object, index) => match &**object {
                    Expr::Name(variable) => totals.get(variable).copied().filter(|&total| {
                        index.len() == 1
                            && constant_value(&index[0]) == Some(0)
                            && start + total <= args.len()
                            && (1..total).all(|k| {
                                matches!(&args[start + k], Expr::Index(obj, idx)
                                    if obj.is_name(variable)
                                        && idx.len() == 1
                                        && constant_value(&idx[0]) == Some(k as i64))
                            })
                    }).map(|total| (variable.clone(), total)),
                    _ => None,
                },
                _ => None,
            };
            if let Some((variable, total)) = matched {
                args.drain(start + 1..start + total);
                args[start] = name(&variable);
            }
            start += 1;
        }
    });
}

/// The function a handle expression refers to, as it is written in the view.
fn function_reference(ctx: &Context, handle: &Expr, target: &Expr) -> Option<Expr> {
    let (callee, args) = handle.as_call()?;
    if callee == "Vm.Function" && args.len() == 2 {
        let (Expr::Num(program), Expr::Num(pc)) = (&args[0], &args[1]) else { return None };
        let program = parse_number(program)? as u32;
        let pc = parse_number(pc)? as u32;
        return Some(bound(ctx, program, pc, target));
    }
    if callee.starts_with("VirtualFunctionHandle.") && args.len() == 2 && args[0] == *target {
        let slot = constant_value(&args[1])?;
        // The handle's type must be the receiver's own class chain for the bare slot name.
        let declared = ctx.model.type_named(callee.strip_prefix("VirtualFunctionHandle.")?.trim_start_matches("type_"));
        let own = ctx.model.methods[ctx.index].class.map(|index| ctx.model.classes[index].id);
        let method = declared
            .and_then(|ty| ctx.model.slot_name(ty, u32::try_from(slot).ok()?))
            .map(str::to_string)
            .unwrap_or_else(|| format!("Slot{slot}"));
        return match (target.is_name("this"), declared, own) {
            (true, Some(declared), Some(own)) if ctx.model.derives(own, declared) => Some(name(&method)),
            (false, _, _) => Some(member(target.clone(), &method)),
            _ => None,
        };
    }
    None
}

fn bound(ctx: &Context, program: u32, pc: u32, target: &Expr) -> Expr {
    if program == ctx.model.program {
        if let Some(&index) = ctx.model.by_pc.get(&pc) {
            let method = &ctx.model.methods[index];
            if method.role != Role::Static {
                return if target.is_name("this") { name(&method.name) } else { member(target.clone(), &method.name) };
            }
            let function = if ctx.model.methods[ctx.index].class.is_some() {
                member(name("Program"), &method.name)
            } else {
                name(&method.name)
            };
            return call(name("Delegate"), vec![target.clone(), function]);
        }
    }
    let function = member(name(&super::model::program_scope(program)), &ctx.model.imported_function_name(program, pc));
    call(name("Delegate"), vec![target.clone(), function])
}

/// `Callbacks.Bind_X(target)` -> `Delegate(target, X)`.
fn bindings(ctx: &Context, expr: &mut Expr) {
    let replacement = match expr.as_call() {
        Some((callee, args)) if args.len() == 1 => {
            ctx.tables.bindings.get(&callee).map(|&(program, pc)| bound(ctx, program, pc, &args[0]))
        }
        _ => None,
    };
    if let Some(replacement) = replacement {
        *expr = replacement;
    }
}

/// `d = new System.Delegate(); Ctor(d, target, handle);` -> `d = <method group>`.
fn delegates(ctx: &Context, block: &mut Vec<Stmt>) {
    let mut i = 0;
    while i + 1 < block.len() {
        let variable = match &block[i] {
            Stmt::Local { name, init: Some(Expr::New { ty, args, array: false, init: None }), .. }
                if ty == "System.Delegate" && args.is_empty() =>
            {
                name.clone()
            }
            _ => {
                i += 1;
                continue;
            }
        };
        let group = match &block[i + 1] {
            Stmt::Expr(expr) => match expr.as_call() {
                Some((callee, args))
                    if callee == "Builtin_System_Delegate.Ctor" && args.len() == 3 && args[0].is_name(&variable) =>
                {
                    let handle = match &args[2] {
                        Expr::Name(handle) => block[..i].iter().rev().find_map(|stmt| match stmt {
                            Stmt::Local { name, init: Some(init), .. } if name == handle => Some(init.clone()),
                            _ => None,
                        }),
                        other => Some(other.clone()),
                    };
                    handle.and_then(|handle| function_reference(ctx, &handle, &args[1]))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(group) = group {
            if let Stmt::Local { init, .. } = &mut block[i] {
                *init = Some(group);
            }
            block.remove(i + 1);
        }
        i += 1;
    }
}

/// `old = T; ...; T = Combine(old, d);` -> `T += d;` (and `Remove` -> `-=`).
fn combine(block: &mut Vec<Stmt>) {
    let memory = HashSet::new();
    let mut i = 0;
    while i < block.len() {
        let found = match &block[i] {
            Stmt::Expr(Expr::Assign(op, target, value)) if op == "=" => match value.as_call() {
                Some((callee, args)) if args.len() == 2 => {
                    let operator = match callee.as_str() {
                        "Builtin_System_Delegate.Combine" => Some("+="),
                        "Builtin_System_Delegate.Remove" => Some("-="),
                        _ => None,
                    };
                    match (operator, &args[0]) {
                        (Some(operator), Expr::Name(old)) => {
                            Some((operator, old.clone(), (**target).clone(), args[1].clone()))
                        }
                        _ => None,
                    }
                }
                _ => None,
            },
            _ => None,
        };
        let Some((operator, old, target, addend)) = found else {
            i += 1;
            continue;
        };
        // The old value must be this field, read earlier with nothing but declarations between.
        let declared = (0..i).rev().find(|&k| matches!(&block[k], Stmt::Local { name, .. } if *name == old));
        let ok = declared.is_some_and(|k| {
            matches!(&block[k], Stmt::Local { init: Some(init), .. } if *init == target)
                && block[k + 1..i].iter().all(|stmt| match stmt {
                    Stmt::Local { init: Some(init), .. } => effect(init, &memory) <= Effect::Memory,
                    Stmt::Local { init: None, .. } => true,
                    _ => false,
                })
                && uses_in(block, &old) == 1
        });
        if ok {
            block[i] = Stmt::Expr(Expr::Assign(operator.to_string(), Box::new(target), Box::new(addend)));
            let k = declared.unwrap_or(0);
            block.remove(k);
            continue;
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------------------------
// Dead reads, declarations, names
// ---------------------------------------------------------------------------------------------

/// Only original empty blocks with a local or constant test can disappear.
pub(super) fn drop_empty_original(body: &mut Vec<Stmt>) {
    let memory = memory_names(body);
    walk_blocks_mut(body, &mut |block| {
        block.retain(|stmt| {
            let Stmt::If { cond, then, otherwise: None } = stmt else { return true };
            if !then.is_empty() {
                return true;
            }
            let mut normalized = cond.clone();
            normalized.walk_mut(&mut casts_from_wrappers);
            effect(&normalized, &memory) > Effect::Local
        });
    });
}

/// Unused local reads may disappear. Preserve discarded memory reads and side effects.
fn dead_reads(body: &mut Vec<Stmt>) {
    let memory = memory_names(body);
    walk_blocks_mut(body, &mut |block| {
        block.retain_mut(|stmt| {
            if let Stmt::Expr(Expr::Assign(op, target, value)) = stmt {
                if op == "=" && target.is_name("_") {
                    match effect(value, &memory) {
                        Effect::Constant | Effect::Local => return false,
                        Effect::Memory => return true,
                        Effect::Impure => {}
                    }
                    let value = take(value);
                    *stmt = Stmt::Expr(value);
                }
            }
            true
        });
    });
    // Generated temporaries that are never read and whose initializer is local or constant.
    loop {
        let mut unused: Vec<String> = Vec::new();
        fn visit(stmts: &[Stmt], out: &mut Vec<String>, memory: &HashSet<String>) {
            for stmt in stmts {
                match stmt {
                    Stmt::Local { name, init: Some(init), by_ref: false, .. }
                        if TEMPORARY.is_match(name) && effect(init, memory) <= Effect::Local =>
                    {
                        out.push(name.clone())
                    }
                    Stmt::If { then, otherwise, .. } => {
                        visit(then, out, memory);
                        if let Some(otherwise) = otherwise {
                            visit(otherwise, out, memory);
                        }
                    }
                    Stmt::While { body, .. }
                    | Stmt::DoWhile { body, .. }
                    | Stmt::For { body, .. }
                    | Stmt::Block(body) => visit(body, out, memory),
                    Stmt::Switch { sections, .. } => sections.iter().for_each(|s| visit(&s.body, out, memory)),
                    _ => {}
                }
            }
        }
        visit(body, &mut unused, &memory);
        if unused.is_empty() {
            break;
        }
        let uses = super::fold::name_uses(body);
        let unused: HashSet<_> = unused.into_iter().filter(|variable| !uses.contains_key(variable)).collect();
        if unused.is_empty() {
            break;
        }
        walk_blocks_mut(body, &mut |block| {
            block.retain(|stmt| !matches!(stmt, Stmt::Local { name, .. } if unused.contains(name)));
        });
    }
}

fn for_locals(stmts: &mut [Stmt], visit: &mut dyn FnMut(&mut String, &mut String, &Option<Expr>)) {
    for stmt in stmts {
        match stmt {
            Stmt::Local { ty, name, init, .. } => visit(ty, name, init),
            Stmt::If { then, otherwise, .. } => {
                for_locals(then, visit);
                if let Some(otherwise) = otherwise {
                    for_locals(otherwise, visit);
                }
            }
            Stmt::For { init, body, .. } => {
                if let Some(init) = init {
                    for_locals(std::slice::from_mut(&mut **init), visit);
                }
                for_locals(body, visit);
            }
            Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::Block(body) => for_locals(body, visit),
            Stmt::Switch { sections, .. } => sections.iter_mut().for_each(|s| for_locals(&mut s.body, visit)),
            _ => {}
        }
    }
}

/// Declared types: a new object is `var`; a variable used as the receiver of virtual calls
/// through exactly one type is declared with that type.
fn declare(ctx: &Context, body: &mut [Stmt]) {
    let receivers = ctx.receivers.borrow();
    for_locals(body, &mut |ty, name, init| {
        if ty != "Value" {
            return;
        }
        if matches!(init, Some(Expr::New { .. }))
            || matches!(init, Some(Expr::Name(text)) if text.starts_with("Method_") || text.starts_with("Slot"))
        {
            *ty = "var".to_string();
        } else if let Some(types) = receivers.get(name.as_str()) {
            if types.len() == 1 {
                *ty = types.iter().next().cloned().unwrap_or_default();
            }
        }
    });
}

fn lower_camel(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_ascii_lowercase().to_string() + chars.as_str(),
        None => String::new(),
    }
}

const KEYWORDS: [&str; 24] = [
    "object", "string", "int", "uint", "long", "ulong", "bool", "byte", "short", "float", "double", "char", "event",
    "params", "ref", "out", "in", "is", "as", "new", "this", "base", "lock", "default",
];

/// A short name for a generated temporary, from what produces its value.
fn base_name(init: &Option<Expr>, ty: &str) -> String {
    let generic = "v".to_string();
    let Some(init) = init else { return generic };
    let init = match init {
        Expr::Cast(_, inner) => inner,
        other => other,
    };
    match init {
        Expr::New { ty, array, .. } => {
            let ty = super::model::unqualified_label(ty.trim_end_matches("[]"));
            let last = ty.rsplit('.').next().unwrap_or("");
            if last.starts_with("Type_") || last.starts_with("Interface_") || last.is_empty() {
                if *array {
                    "array".to_string()
                } else {
                    "obj".to_string()
                }
            } else if *array {
                format!("{}s", lower_camel(last))
            } else {
                lower_camel(last)
            }
        }
        Expr::Member(_, field)
            if !field.starts_with("field_")
                && field.chars().all(|c| c.is_ascii_alphanumeric())
                && !KEYWORDS.contains(&field.as_str())
                && field.chars().next().is_some_and(|c| c.is_ascii_lowercase()) =>
        {
            field.clone()
        }
        Expr::Call(callee, _) => {
            let Some(dotted) = callee.dotted() else { return generic };
            let last = dotted.rsplit('.').next().unwrap_or("");
            if OPAQUE_CALLEE.is_match(last) || last.is_empty() || dotted.starts_with("Vm.") {
                return generic;
            }
            if last == "Delegate" {
                return "callback".to_string();
            }
            if let Some(label) = super::derived::producer(&dotted, ty == "bool") {
                return label;
            }
            let candidate = if last.contains('_') && last.to_ascii_uppercase() == last {
                last.rsplit('_').next().unwrap_or("").to_ascii_lowercase()
            } else {
                let trimmed = ["Get", "Create", "TryGet", "Find", "New"]
                    .iter()
                    .find_map(|prefix| last.strip_prefix(prefix))
                    .filter(|rest| rest.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                    .unwrap_or(last);
                lower_camel(trimmed)
            };
            if candidate.len() < 3
                || candidate.len() > 24
                || !candidate.chars().all(|c| c.is_ascii_alphanumeric())
                || !candidate.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
                || KEYWORDS.contains(&candidate.as_str())
            {
                generic
            } else {
                candidate
            }
        }
        _ => generic,
    }
}

fn rename(ctx: &Context, body: &mut Vec<Stmt>) -> HashMap<String, String> {
    // Every identifier already in use.
    let mut taken: HashSet<String> = ctx.functions[ctx.index].params.iter().map(|p| p.name.clone()).collect();
    walk_exprs(body, &mut |expr| {
        if let Expr::Name(text) = expr {
            taken.insert(text.clone());
        }
    });
    let arguments = ctx.argument_names.borrow();
    let uses = if arguments.is_empty() { HashMap::new() } else { super::fold::name_uses(body) };
    let mut plan: Vec<(String, String)> = Vec::new();
    let mut planned: HashSet<String> = HashSet::new();
    for_locals(body, &mut |ty, name, init| {
        taken.insert(name.clone());
        let scratch = ["slot_", "local_"].iter().any(|prefix| {
            name.strip_prefix(prefix).is_some_and(|suffix| suffix.chars().next().is_some_and(|c| c.is_ascii_digit()))
        });
        if (TEMPORARY.is_match(name) || scratch && init.as_ref().is_some_and(|v| !v.is_name("default")))
            && !planned.contains(name.as_str())
        {
            let mut base = arguments
                .get(name)
                .and_then(Option::as_ref)
                .filter(|_| uses.get(name) == Some(&1))
                .cloned()
                .unwrap_or_else(|| base_name(init, ty));
            if base == "v" {
                if let Some(rest) =
                    ty.strip_prefix('I').filter(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase()))
                {
                    base = lower_camel(rest);
                }
            }
            if !scratch || base != "v" {
                planned.insert(name.clone());
                plan.push((name.clone(), base));
            }
        }
    });
    if plan.is_empty() {
        return HashMap::new();
    }
    let mut renames: HashMap<String, String> = HashMap::new();
    let mut generic = 0;
    for (old, base) in plan {
        let chosen = if base == "v" {
            loop {
                generic += 1;
                let candidate = format!("v{generic}");
                if !taken.contains(&candidate) {
                    break candidate;
                }
            }
        } else {
            let mut candidate = base.clone();
            let mut n = 1;
            while taken.contains(&candidate) {
                n += 1;
                candidate = format!("{base}{n}");
            }
            candidate
        };
        taken.insert(chosen.clone());
        renames.insert(old, chosen);
    }
    for_locals(body, &mut |_, name, _| {
        if let Some(new) = renames.get(name.as_str()) {
            *name = new.clone();
        }
    });
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::Name(text) = expr {
            if let Some(new) = renames.get(text.as_str()) {
                *text = new.clone();
            }
        }
    });
    // Statements kept as text still mention the old names.
    let _ = print_expr;
    renames
}

/// Names whose bindings may change, including writable ref aliases.
pub(super) fn rebound_names(body: &mut Vec<Stmt>) -> HashSet<String> {
    let mut names = HashSet::new();
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            if let Stmt::Local { by_ref: true, init: Some(Expr::Name(name)), .. } = stmt {
                names.insert(name.clone());
            }
        }
    });
    walk_exprs(body, &mut |expr| {
        let target = match expr {
            Expr::Assign(_, target, _) | Expr::Postfix(target, _) => target,
            Expr::Unary(op, target) if matches!(op.as_str(), "ref" | "out" | "&" | "++" | "--") => target,
            _ => return,
        };
        if let Expr::Name(name) = &**target {
            names.insert(name.clone());
        }
    });
    names
}

/// Remove stable single-cell aliases, including closure captures that were
/// materialized before the original values' whole-method lifetimes were known.
pub(super) fn stable_aliases(body: &mut Vec<Stmt>, function: &super::listing::Function, instance: bool) {
    let mut declarations = HashMap::new();
    for param in &function.params {
        declarations.insert(param.name.clone(), (true, 1));
    }
    if instance {
        declarations.insert("this".into(), (true, 1));
    }
    let mut jumps = false;
    walk_blocks_mut(body, &mut |block| {
        let mut record = |variable: &str, eligible| {
            let entry = declarations.entry(variable.to_string()).or_insert((eligible, 0));
            entry.1 += 1;
        };
        for stmt in block {
            let stmt = match stmt {
                Stmt::For { init: Some(init), .. } => &**init,
                other => other,
            };
            match stmt {
                Stmt::Local { name, by_ref, .. } => record(name, !by_ref),
                Stmt::LambdaLocal { params, name, .. } => {
                    record(name, true);
                    for (_, param) in params {
                        record(param, true);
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
    let plain = |variable: &str| declarations.get(variable) == Some(&(true, 1));
    let mut blocked = rebound_names(body);
    blocked.extend(addressed_names(body));
    let uses = super::fold::name_uses(body);
    let mut aliases = HashMap::new();
    walk_blocks_mut(body, &mut |block| {
        block.retain_mut(|stmt| {
            if matches!(stmt, Stmt::Expr(Expr::Assign(op, target, rhs))
                if op == "=" && target.is_name("_") && matches!(&**rhs, Expr::Name(variable) if plain(variable)))
            {
                return false;
            }
            let Stmt::Local { ty, name, init: Some(init), by_ref: false } = stmt else { return true };
            if ty != "Value" || !plain(name) || blocked.contains(name) {
                return true;
            }
            let copy = match init {
                Expr::Name(source) => source != name && plain(source) && !blocked.contains(source),
                Expr::Num(_) | Expr::Text(_) => uses.get(name) == Some(&1),
                Expr::Cast(cast, inner) if matches!(cast.as_str(), "uint" | "int") => {
                    uses.get(name) == Some(&1)
                        && matches!(&**inner, Expr::Num(value) if parse_number(value).is_some_and(|n| n <= i32::MAX as u64))
                }
                _ => false,
            };
            if copy {
                let value = match init {
                    Expr::Cast(_, inner) => (**inner).clone(),
                    other => other.clone(),
                };
                aliases.insert(name.clone(), value);
            }
            true
        });
    });
    if aliases.is_empty() {
        return;
    }
    // A declaration's own initializer can only refer to an already-bound
    // variable. The distinct names above exclude shadowed declarations.
    let mut resolved = HashMap::new();
    'resolve: for (alias, init) in &aliases {
        let mut value = init;
        let mut chain = Vec::new();
        while let Expr::Name(source) = value {
            if let Some(cached) = resolved.get(source) {
                value = cached;
                break;
            }
            let Some(next) = aliases.get(source) else { break };
            if chain.len() == aliases.len() {
                continue 'resolve;
            }
            chain.push(source.clone());
            value = next;
        }
        let value = value.clone();
        for source in chain {
            resolved.insert(source, value.clone());
        }
        resolved.insert(alias.clone(), value);
    }
    walk_blocks_mut(body, &mut |block| {
        block.retain(|stmt| !matches!(stmt, Stmt::Local { name, .. } if resolved.contains_key(name)));
    });
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::Name(name) = expr {
            if let Some(value) = resolved.get(name) {
                *expr = value.clone();
            }
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn copying_a_mechanical_symbol_does_not_generate_a_new_method_or_offset_name() {
        for source in ["Method_0027AB", "Address_40", "Slot12"] {
            assert_eq!(base_name(&Some(name(source)), "var"), "v");
        }
    }
}
