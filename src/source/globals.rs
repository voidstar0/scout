//! A narrow view of global slots accessed through a generated address property.

use std::collections::{BTreeMap, BTreeSet};

use super::listing::Tables;
use super::rewrite::parse_number;
use super::syntax::{walk_exprs, Expr, Stmt};

pub type Slot = (u32, u32);
pub type Widths = BTreeMap<Slot, u8>;

pub enum Access<'a> {
    Read,
    ReadSigned32,
    Write(&'a Expr),
}

fn literal(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Num(value) => parse_number(value),
        _ => None,
    }
}

pub fn access<'a>(callee: &str, args: &'a [Expr], tables: &Tables) -> Option<(Slot, u8, Access<'a>)> {
    let (address, width, access) = match (callee, args) {
        ("Intrinsics.load_partial_slot", [address, offset, width]) if literal(offset) == Some(0) => {
            (address, literal(width)?, Access::Read)
        }
        ("load_i32", [address, offset]) if literal(offset) == Some(0) => (address, 4, Access::ReadSigned32),
        ("Intrinsics.copy_bytes", [address, source, width]) => {
            let (callee, [value, offset]) = source.as_call()? else { return None };
            let Expr::New { ty, args, array: false, init: None } = value else { return None };
            let [value] = args.as_slice() else { return None };
            if callee != "Vm.Address" || literal(offset) != Some(0) || !matches!(ty.as_str(), "VmValues" | "Values") {
                return None;
            }
            (address, literal(width)?, Access::Write(value))
        }
        _ => return None,
    };
    if !(1..=8).contains(&width) {
        return None;
    }
    Some((*tables.global_addresses.get(&address.dotted()?)?, width as u8, access))
}

/// Use one low-byte view per slot. If a slot already has a full accessor or
/// several low widths, keep the intrinsics, since one field cannot name them all.
pub fn widths(bodies: &[Option<Vec<Stmt>>], tables: &Tables) -> Widths {
    let mut widths = Widths::new();
    let mut conflicted = BTreeSet::new();
    let mut signed = BTreeSet::new();
    let mut addressed = BTreeMap::<Slot, usize>::new();
    let mut matched = BTreeMap::<Slot, usize>::new();
    let mut higher_reads = BTreeMap::<Slot, Vec<u64>>::new();
    for body in bodies.iter().flatten() {
        walk_exprs(body, &mut |expr| {
            if let Some(slot) = expr.dotted().as_ref().and_then(|member| tables.global_addresses.get(member)) {
                *addressed.entry(*slot).or_default() += 1;
            }
            let Some((callee, args)) = expr.as_call() else { return };
            let Some((slot, width, access)) = access(&callee, args, tables) else {
                if let ("Intrinsics.load_partial_slot", [address, offset, size]) = (callee.as_str(), args) {
                    if let (Some(offset), Some(size)) = (literal(offset), literal(size)) {
                        if offset != 0 && size != 0 && offset.checked_add(size).is_some_and(|end| end <= 8) {
                            if let Some(slot) =
                                address.dotted().as_ref().and_then(|member| tables.global_addresses.get(member))
                            {
                                higher_reads.entry(*slot).or_default().push(offset);
                            }
                        }
                    }
                }
                return;
            };
            *matched.entry(slot).or_default() += 1;
            if matches!(access, Access::ReadSigned32) {
                signed.insert(slot);
            } else if widths.insert(slot, width).is_some_and(|old| old != width) {
                conflicted.insert(slot);
            }
        });
    }
    widths.retain(|slot, width| {
        let disjoint =
            higher_reads.get(slot).into_iter().flatten().filter(|offset| **offset >= u64::from(*width)).count();
        !conflicted.contains(slot)
            && addressed.get(slot).copied() == matched.get(slot).map(|count| count + disjoint)
            && (!signed.contains(slot) || *width == 4)
            && (*width == 8 || !tables.full_globals.contains(slot))
    });
    widths
}

pub fn field_type(width: u8) -> &'static str {
    match width {
        1 => "byte",
        2 => "ushort",
        4 => "uint",
        _ => "Value",
    }
}
