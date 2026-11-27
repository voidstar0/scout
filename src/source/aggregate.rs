//! Give a nonescaping six-cell aggregate construction its own struct local.

use std::collections::HashMap;

use super::fold::{name_uses, parse_number_expr};
use super::listing::Listing;
use super::storage::{array_length, read_struct};
use super::syntax::{member, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

pub(super) fn helpers(listing: &Listing) -> Vec<String> {
    listing.helpers.iter().filter(|helper| {
        let text = helper.lines.join("\n");
        text.contains("Observed layout: two 16-byte blocks, a 32-bit tag, and a six-cell result.")
            && text.contains("Array.Copy(storage, start, storage, start + 7, 5);")
            && text.contains("Array.Clear(storage, start, 6);")
            && text.contains("store_i32(address, 0x20UL, tag);")
            && text.contains("public VmValues ToValues() => new VmValues(storage[start], storage[start + 1], storage[start + 2], storage[start + 3], storage[start + 4], storage[start + 5]);")
    }).map(|helper| helper.name.clone()).collect()
}

const FIELDS: [&str; 6] = ["Block0Low", "Block0High", "Block16Low", "Block16High", "TagBits", "TailBits"];

enum Operation<'a> {
    Clear,
    Construct,
    CopyFrom(&'a str),
    SetBlocks(&'a str, &'a str),
    ToValues,
}

fn operation<'a>(expr: &'a Expr, record: &str, views: &HashMap<String, u64>) -> Option<Operation<'a>> {
    let Expr::Call(callee, args) = expr else { return None };
    let Expr::Member(base, method) = &**callee else { return None };
    if !base.is_name(record) {
        return None;
    }
    Some(match (method.as_str(), args.as_slice()) {
        ("Clear", []) => Operation::Clear,
        ("Construct", []) => Operation::Construct,
        ("ToValues", []) => Operation::ToValues,
        ("CopyFrom", [Expr::Name(source)]) if views.get(source) == Some(&48) => Operation::CopyFrom(source),
        ("SetBlocks", [Expr::Name(first), Expr::Name(second)])
            if views.get(first) == Some(&16) && views.get(second) == Some(&16) =>
        {
            Operation::SetBlocks(first, second)
        }
        _ => return None,
    })
}

fn view<'a>(statement: &'a Stmt, helper: &str) -> Option<(&'a str, u64, &'a Expr, u64)> {
    let Stmt::Local { ty, name, by_ref: false, init: Some(Expr::New { ty: view, args, array: false, init: None }) } =
        statement
    else {
        return None;
    };
    let [storage, start] = args.as_slice() else { return None };
    let (scope, kind) = view.split_once('.')?;
    if scope != helper || ty != "var" {
        return None;
    }
    let bytes = match kind {
        "Record48" => 48,
        "Block16" => 16,
        _ => return None,
    };
    Some((name, bytes, storage, parse_number_expr(start)?))
}

fn assignment(target: Expr, value: Expr) -> Stmt {
    Stmt::Expr(Expr::Assign("=".into(), Box::new(target), Box::new(value)))
}

fn field(record: &str, member_name: &str) -> Expr {
    member(name(record), &super::derived::camel(member_name))
}

pub(super) fn lower(body: &mut Vec<Stmt>, helpers: &[String]) {
    if helpers.is_empty() {
        return;
    }
    let uses = name_uses(body);
    let mut related = HashMap::new();
    walk_blocks_mut(body, &mut |block| {
        for statement in block {
            for helper in helpers {
                if let Some((label, bytes, Expr::Name(_), _)) = view(statement, helper) {
                    related.entry(label.to_string()).and_modify(|old| *old = 0).or_insert(bytes);
                }
            }
        }
    });
    walk_blocks_mut(body, &mut |block| {
        let mut at = 0;
        while at < block.len() {
            let found = helpers.iter().find_map(|helper| view(&block[at], helper));
            let Some((record, 48, storage, start)) = found else {
                at += 1;
                continue;
            };
            // Construct uses the six result cells and a separate five-cell temporary starting
            // seven cells later. This array has no owner outside this local.
            if array_length(storage).is_none_or(|size| start.checked_add(12).is_none_or(|end| end > size)) {
                at += 1;
                continue;
            }
            let record = record.to_string();
            let mut matched = 0;
            walk_blocks_mut(block, &mut |nested| {
                for stmt in nested {
                    if matches!(stmt, Stmt::Expr(expr) if matches!(operation(expr, &record, &related),
                        Some(Operation::Clear | Operation::Construct | Operation::CopyFrom(_) | Operation::SetBlocks(..))))
                    {
                        matched += 1;
                    }
                    if matches!(stmt, Stmt::Return(Some(expr)) if matches!(operation(expr, &record, &related), Some(Operation::ToValues)))
                    {
                        matched += 1;
                    }
                }
            });
            walk_exprs(&block[at + 1..], &mut |expr| {
                matched += usize::from(
                    matches!(expr, Expr::Member(base, member) if base.is_name(&record) && FIELDS.contains(&member.as_str())),
                );
            });
            if matched == 0 || uses.get(&record) != Some(&matched) {
                at += 1;
                continue;
            }
            let Stmt::Local { ty, init, .. } = &mut block[at] else { unreachable!() };
            *ty = "Struct48".into();
            *init = Some(name("default"));
            let slot = || name(&record);
            walk_blocks_mut(block, &mut |nested| {
                let mut i = 0;
                while i < nested.len() {
                    let replacement = match &nested[i] {
                        Stmt::Return(Some(expr))
                            if matches!(operation(expr, &record, &related), Some(Operation::ToValues)) =>
                        {
                            vec![Stmt::Return(Some(slot()))]
                        }
                        Stmt::Expr(expr) => match operation(expr, &record, &related) {
                            Some(Operation::Clear) => vec![assignment(slot(), name("default"))],
                            Some(Operation::Construct) => vec![
                                assignment(
                                    field(&record, "TagBits"),
                                    Expr::Cast("uint".into(), Box::new(field(&record, "TagBits"))),
                                ),
                                assignment(field(&record, "TailBits"), Expr::Num("0".into())),
                            ],
                            Some(Operation::CopyFrom(source)) => {
                                vec![assignment(slot(), read_struct("Struct48", member(name(source), "Address")))]
                            }
                            Some(Operation::SetBlocks(first, second)) => {
                                [(first, "Low"), (first, "High"), (second, "Low"), (second, "High")]
                                    .into_iter()
                                    .zip(FIELDS)
                                    .map(|((source, lane), destination)| {
                                        assignment(field(&record, destination), member(name(source), lane))
                                    })
                                    .collect()
                            }
                            _ => Vec::new(),
                        },
                        _ => Vec::new(),
                    };
                    if replacement.is_empty() {
                        i += 1;
                    } else {
                        let next = i + replacement.len();
                        nested.splice(i..i + 1, replacement);
                        i = next;
                    }
                }
            });
            walk_exprs_mut(block, &mut |expr| {
                if let Expr::Member(base, member) = expr {
                    if base.is_name(&record) && FIELDS.contains(&member.as_str()) {
                        *member = super::derived::camel(member);
                    }
                }
            });
            at += 1;
        }
    });
}
