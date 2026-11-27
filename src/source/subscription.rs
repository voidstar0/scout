//! Recover a repeated type-specialized subscription builder.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::roles::{TypeId, TypeRef};

use super::fold::{args_of, assignment, local_value, name_uses, number, parse_number_expr, scratch_address};
use super::listing::{Function, Tables};
use super::model::Model;
use super::names::Key;
use super::recover::{helper_name, Helper};
use super::rewrite::{imported_id, view_type};
use super::syntax::{call, name, parse_body, walk_blocks_mut, walk_exprs_mut, Expr, Stmt};
use super::this_param;

const HANDLER: &str = "inlinedHandler";
const GROUP: &str = "inlinedGroup";

#[derive(Clone)]
struct Variant {
    handler_pc: u32,
    record: TypeId,
    wrapper: TypeId,
    hash: Expr,
    statements: Vec<Stmt>,
}

impl Variant {
    fn agrees(&self, other: &Self) -> bool {
        self.handler_pc == other.handler_pc
            && self.record == other.record
            && self.wrapper == other.wrapper
            && self.hash == other.hash
    }
}

pub struct Binding {
    pub handler: u32,
    pub event: TypeId,
}

struct Site {
    event: TypeId,
    address: u32,
    function: usize,
    block: usize,
    start: usize,
    consumer: Stmt,
    handler: String,
    scratch: [String; 3],
    variant: Variant,
}

pub fn recover(
    model: &Model,
    tables: &Tables,
    functions: &[Function],
    bodies: &mut [Option<Vec<Stmt>>],
    helpers: &mut Vec<Helper>,
) -> Vec<Binding> {
    let mut groups: BTreeMap<(usize, String, u64), Vec<Site>> = BTreeMap::new();
    for (function, body) in bodies.iter_mut().enumerate() {
        let Some(body) = body else { continue };
        let Some(class) = model.methods[function].class else { continue };
        let Some(receiver) = this_param(&functions[function]) else { continue };
        if super::has_raw(body) || super::recover::reassigned(body, receiver) {
            continue;
        }
        let defaults: HashSet<_> = body
            .iter()
            .map_while(local_value)
            .take_while(|(_, init)| init.is_name("default"))
            .map(|(name, _)| name.to_string())
            .collect();
        if defaults.is_empty() {
            continue;
        }
        let uses = name_uses(body);
        let mut block = 0;
        walk_blocks_mut(body, &mut |statements| {
            let mut end = 0;
            for (start, sequence) in statements.windows(10).enumerate() {
                if start < end {
                    continue;
                }
                if let Some((factory, threshold, mut site)) =
                    match_site(sequence, receiver, model, tables, &uses, &defaults)
                {
                    site.function = function;
                    site.block = block;
                    site.start = start;
                    end = start + 10;
                    groups.entry((class, factory, threshold)).or_default().push(site);
                }
            }
            block += 1;
        });
    }

    let mut bindings = Vec::new();
    let mut name_number = 0;
    let mut replacements: HashMap<usize, Vec<(Site, String)>> = HashMap::new();
    for ((class, factory, _), sites) in groups {
        let Some((parent, variants)) = common_variants(model, &sites) else { continue };
        let Some((program, pc)) = imported_id(&factory) else { continue };
        let Some(meta) = model.meta(model.classes[class].id) else { continue };
        let related = |owner: Option<usize>| {
            owner.is_some_and(|owner| {
                let current = model.classes[class].id;
                let owner = model.classes[owner].id;
                model.derives(current, owner) || model.derives(owner, current)
            })
        };
        let mut reserved: HashSet<_> = model
            .methods
            .iter()
            .filter(|method| related(method.class))
            .map(|method| method.name.clone())
            .chain(
                helpers
                    .iter()
                    .filter(|helper| related(model.methods[helper.context].class))
                    .map(|helper| helper.name.trim_end_matches("<T>").to_string()),
            )
            .collect();
        let method =
            helper_name(model, Key::InlinedSubscription(meta.name_hash, program, pc), &mut name_number, &mut reserved);
        let mut addresses: Vec<_> = sites.iter().map(|site| site.address).collect();
        addresses.sort_unstable();
        let mut body = parse_body(&format!(
            "VmValue inlinedScratch = default;\n\
             VmValues inlinedBuffer = new VmValues(inlinedScratch);\n\
             VmValue inlinedOk = {factory}(typeof(T), Vm.Address(inlinedBuffer, 0));\n\
             VmValue {GROUP} = inlinedBuffer[0];\n\
             if (as_u32(inlinedOk) == 0) return 0;"
        ))
        .expect("fixed helper prefix");
        body.push(Stmt::Comment(
            "// The following types are the instantiations present in the VM listing.".to_string(),
        ));
        for (event, variant) in variants {
            let check = |ty: &str| call(name("typeof"), vec![name(ty)]);
            let cond = Expr::Binary("==".to_string(), Box::new(check("T")), Box::new(check(&model.label(event))));
            body.push(Stmt::If { cond, then: variant.statements, otherwise: None });
        }
        body.extend(parse_body("throw new System.InvalidOperationException();").expect("fixed helper terminator"));
        helpers.push(Helper {
            context: sites[0].function,
            name: format!("{method}<T>"),
            params: format!("Value {HANDLER}"),
            ret: model.label(parent),
            sites: addresses,
            body,
        });
        for site in sites {
            bindings.push(Binding { handler: site.variant.handler_pc, event: site.event });
            replacements.entry(site.function).or_default().push((site, method.clone()));
        }
    }
    for (function, mut sites) in replacements {
        let body = bodies[function].as_mut().expect("collected sites");
        let scratch: HashSet<_> = sites.iter().flat_map(|(site, _)| site.scratch.iter().cloned()).collect();
        sites.sort_by_key(|(site, _)| (site.block, site.start));
        let mut block = 0;
        walk_blocks_mut(body, &mut |statements| {
            while let Some(at) = sites.iter().rposition(|(site, _)| site.block == block) {
                let (mut site, method) = sites.remove(at);
                let Stmt::Expr(Expr::Call(_, ref mut args)) = site.consumer else { unreachable!() };
                let generic = format!("{method}<{}>", model.label(site.event));
                args[1] = call(name(&generic), vec![name(&site.handler)]);
                // Keep the receiver and delegate binding where the VM evaluated them.
                statements.splice(site.start + 4..site.start + 10, [site.consumer]);
            }
            block += 1;
        });
        body.retain(|stmt| !matches!(stmt, Stmt::Local { name, .. } if scratch.contains(name)));
    }
    bindings
}

fn common_variants(model: &Model, sites: &[Site]) -> Option<(TypeId, BTreeMap<TypeId, Variant>)> {
    let mut variants = BTreeMap::new();
    let mut counts = HashMap::new();
    let mut parent_type = None;
    for site in sites {
        let TypeRef::Script(parent) = model.meta(site.variant.record)?.parent else { return None };
        if parent_type.replace(parent).is_some_and(|old| old != parent) {
            return None;
        }
        if let Some(previous) = variants.insert(site.event, site.variant.clone()) {
            if !site.variant.agrees(&previous) {
                return None;
            }
        }
        *counts.entry(site.event).or_insert(0) += 1;
    }
    // Require repeated observations of each specialization, not a coincidental one-off constructor.
    if variants.len() < 2 || counts.values().any(|count| *count < 2) {
        return None;
    }
    Some((parent_type?, variants))
}

fn match_site(
    sequence: &[Stmt],
    receiver: &str,
    model: &Model,
    tables: &Tables,
    uses: &HashMap<String, usize>,
    defaults: &HashSet<String>,
) -> Option<(String, u64, Site)> {
    let [target, handle, delegate, Stmt::Expr(bind), event, buffer, lookup, group, branch, consumer] = sequence else {
        return None;
    };
    let (target, _) = local_value(target)?;
    let (handle, handle_init) = local_value(handle)?;
    let (delegate, delegate_init) = local_value(delegate)?;
    let [program, handler_pc] = args_of(handle_init, "Vm.Function")?;
    let handler_pc = u32::try_from(parse_number_expr(handler_pc)?).ok()?;
    let (delegate_factory, delegate_args) = delegate_init.as_call()?;
    let [object, bound_receiver, function] = args_of(bind, "Builtin_System_Delegate.Ctor")?;
    if !number(program, u64::from(model.program))
        || !model.by_pc.contains_key(&handler_pc)
        || !delegate_args.is_empty()
        || !tables.allocations.get(&delegate_factory).is_some_and(|ty| ty == "System.Delegate")
        || !object.is_name(delegate)
        || !bound_receiver.is_name(receiver)
        || !function.is_name(handle)
    {
        return None;
    }
    let address = u32::from_str_radix(handle.strip_prefix("v_")?.split_once('_')?.0, 16).ok()?;
    let (event_handle, event_init) = local_value(event)?;
    let [index] = args_of(event_init, "Builtin_System_Type.GetTypeFromHandle")?;
    let event = model.resolve_index(u32::try_from(parse_number_expr(index)?).ok()?)?;
    let Stmt::Local {
        ty,
        name: buffer,
        init: Some(Expr::New { ty: allocated, args, array: false, init: None }),
        by_ref: false,
    } = buffer
    else {
        return None;
    };
    let [Expr::Name(scratch)] = args.as_slice() else { return None };
    let (found, lookup) = local_value(lookup)?;
    let (factory, [type_arg, address_arg]) = lookup.as_call()? else { return None };
    let (Expr::Name(group), read_back) = assignment(group)? else { return None };
    let Expr::Index(object, indices) = read_back else { return None };
    if ty != "VmValues"
        || allocated != "VmValues"
        || imported_id(&factory).is_none()
        || !type_arg.is_name(event_handle)
        || !scratch_address(address_arg, buffer)
        || !object.is_name(buffer)
        || !matches!(indices.as_slice(), [index] if number(index, 0))
    {
        return None;
    }

    let Stmt::If { cond, then, otherwise: Some(record_body) } = branch else { return None };
    let Expr::Binary(op, lhs, rhs) = cond else { return None };
    let [tested] = args_of(lhs, "as_u32")?;
    let [null] = then.as_slice() else { return None };
    let (Expr::Name(slot), zero) = assignment(null)? else { return None };
    if op != "==" || !tested.is_name(found) || !number(rhs, 0) || !number(zero, 0) {
        return None;
    }
    let (threshold, variant) = match_record(record_body, slot, group, delegate, handler_pc, model, tables)?;
    let Stmt::Expr(call) = consumer else { return None };
    let (callee, [receiver, argument]) = call.as_call()? else { return None };
    if !tables.virtuals.contains_key(&callee) || !receiver.is_name(target) || !argument.is_name(slot) {
        return None;
    }
    for (variable, count) in [
        (target, 1),
        (handle, 1),
        (delegate, 2),
        (event_handle, 1),
        (buffer, 2),
        (scratch.as_str(), 1),
        (found, 1),
        (group.as_str(), 3),
        (slot.as_str(), 3),
    ] {
        if uses.get(variable) != Some(&count) {
            return None;
        }
    }
    let scratch = [scratch.clone(), group.clone(), slot.clone()];
    if scratch.iter().any(|name| !defaults.contains(name))
        || scratch[0] == scratch[1]
        || scratch[1] == scratch[2]
        || scratch[0] == scratch[2]
    {
        return None;
    }
    Some((
        factory,
        threshold,
        Site {
            event,
            address,
            function: 0,
            block: 0,
            start: 0,
            consumer: consumer.clone(),
            handler: delegate.to_string(),
            scratch,
            variant,
        },
    ))
}

fn allocated_view<'a>(stmt: &'a Stmt, model: &Model, tables: &Tables) -> Option<(&'a str, TypeId)> {
    let Stmt::Local { ty, name, init: Some(init), by_ref: false } = stmt else { return None };
    let (callee, args) = init.as_call()?;
    if ty != "var" || !args.is_empty() {
        return None;
    }
    Some((name, view_type(model, tables, callee.strip_suffix(".Create")?)?))
}

fn match_record(
    body: &[Stmt],
    slot: &str,
    group: &str,
    handler: &str,
    handler_pc: u32,
    model: &Model,
    tables: &Tables,
) -> Option<(u64, Variant)> {
    let [new_record, assign_slot, store_hash, Stmt::If { cond, then, otherwise: None }, new_wrapper, store_handler, store_wrapper] =
        body
    else {
        return None;
    };
    let (record_name, record) = allocated_view(new_record, model, tables)?;
    let (wrapper_name, wrapper) = allocated_view(new_wrapper, model, tables)?;
    let (target, value) = assignment(assign_slot)?;
    if !target.is_name(slot) || !value.is_name(record_name) || record_name == wrapper_name {
        return None;
    }
    let hash = field_write(store_hash, record_name, "I32_08")?;
    if !matches!(hash, Expr::Num(_)) && !matches!(hash, Expr::Member(base, _) if base.is_name("Hashes")) {
        return None;
    }
    let Expr::Binary(op, lhs, rhs) = cond else { return None };
    let threshold = parse_number_expr(rhs)?;
    let [tested] = args_of(lhs, "as_i32")?;
    let [store_group] = then.as_slice() else { return None };
    if op != "<"
        || !tested.is_name(group)
        || !field_write(store_group, record_name, "I32_0C")?.is_name(group)
        || !field_write(store_handler, wrapper_name, "REF_08")?.is_name(handler)
        || !field_write(store_wrapper, record_name, "REF_10")?.is_name(wrapper_name)
    {
        return None;
    }
    if [group, handler, slot].contains(&record_name) || [group, handler, slot].contains(&wrapper_name) {
        return None;
    }
    let mut statements = body.to_vec();
    statements.remove(1);
    walk_exprs_mut(&mut statements, &mut |expr| {
        if expr.is_name(group) {
            *expr = name(GROUP);
        } else if expr.is_name(handler) {
            *expr = name(HANDLER);
        }
    });
    statements.push(Stmt::Return(Some(name(record_name))));
    Some((threshold, Variant { handler_pc, record, wrapper, hash: hash.clone(), statements }))
}

fn field_write<'a>(stmt: &'a Stmt, owner: &str, field: &str) -> Option<&'a Expr> {
    let (Expr::Member(base, member), value) = assignment(stmt)? else { return None };
    (base.is_name(owner) && member == field).then_some(value)
}
