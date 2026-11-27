//! Local and field type hints from the operations still present in the source view.

use std::collections::{HashMap, HashSet};

use super::listing::{Function, Width};
use super::model::{Model, Role};
use super::recover::Helper;
use super::signatures::{bool_expr, boolean_literal, truth, zero_test, Hints};
use super::syntax::{walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct FieldKey(usize, u64);

#[derive(Default)]
struct Facts {
    reads: usize,
    allowed: usize,
    tested: bool,
    writes: bool,
    unknown_write: bool,
    hash: bool,
    numeric_operation: bool,
    links: HashSet<usize>,
}

#[derive(Default)]
struct Scope {
    class: Option<usize>,
    variables: HashMap<String, Option<usize>>,
    types: HashMap<String, usize>,
}

struct Catalog {
    labels: HashMap<String, usize>,
    fields: Vec<HashMap<String, usize>>,
    slots: Vec<(FieldKey, usize)>,
}

impl Scope {
    fn storage(&self, expr: &Expr, catalog: &Catalog) -> Option<usize> {
        let field = |class: Option<usize>, field: &str| catalog.fields.get(class?)?.get(field).copied();
        match expr {
            Expr::Name(name) => self.variables.get(name).copied().unwrap_or_else(|| field(self.class, name)),
            Expr::Member(base, member) => {
                let owner = match &**base {
                    Expr::Name(name) if name == "this" => self.class,
                    Expr::Name(name) => self.types.get(name).copied(),
                    Expr::Cast(ty, _) => catalog.labels.get(ty).copied(),
                    _ => None,
                };
                field(owner, member)
            }
            _ => None,
        }
    }
}

fn fact(facts: &mut Vec<Facts>) -> usize {
    let index = facts.len();
    facts.push(Facts::default());
    index
}

fn catalog(model: &Model, facts: &mut Vec<Facts>) -> Catalog {
    let labels = model.classes.iter().enumerate().map(|(i, class)| (class.label.clone(), i)).collect();
    let mut slots = Vec::new();
    let mut fields = vec![HashMap::new(); model.classes.len()];
    for (owner, class) in model.classes.iter().enumerate() {
        for (&offset, field) in &class.fields {
            if !field.types.is_empty()
                || field.widths.is_empty()
                || field.widths.iter().any(|w| matches!(w, Width::Ref | Width::F32 | Width::F64))
            {
                continue;
            }
            let index = fact(facts);
            slots.push((FieldKey(owner, offset), index));
            let name =
                model.field_name(class.id, offset).map(str::to_string).unwrap_or_else(|| format!("field_{offset:02X}"));
            for (holder, child) in model.classes.iter().enumerate() {
                if model.derives(child.id, class.id) {
                    fields[holder].insert(name.clone(), index);
                }
            }
        }
    }
    Catalog { labels, fields, slots }
}

fn scalar(ty: &str) -> bool {
    matches!(
        ty,
        "Value" | "VmValue" | "byte" | "ushort" | "short" | "int" | "uint" | "long" | "ulong" | "bool" | "HashString"
    )
}

fn declare(scope: &mut Scope, name: &str, ty: &str, by_ref: bool, catalog: &Catalog, facts: &mut Vec<Facts>) {
    match scope.variables.entry(name.to_string()) {
        std::collections::hash_map::Entry::Vacant(entry) => {
            entry.insert((!by_ref && scalar(ty)).then(|| fact(facts)));
            if let Some(class) = catalog.labels.get(ty) {
                scope.types.insert(name.to_string(), *class);
            }
        }
        std::collections::hash_map::Entry::Occupied(mut entry) => {
            *entry.get_mut() = None;
            scope.types.remove(name);
        }
    }
}

fn scope_for(
    body: &mut Vec<Stmt>,
    function: Option<&Function>,
    class: Option<usize>,
    catalog: &Catalog,
    facts: &mut Vec<Facts>,
) -> Scope {
    let mut scope = Scope { class, ..Scope::default() };
    if let Some(function) = function {
        for param in function.params.iter().skip(usize::from(class.is_some())) {
            declare(&mut scope, &param.name, &param.ty, false, catalog, facts);
        }
    }
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &**init } else { stmt };
            if let Stmt::Local { ty, name, by_ref, .. } = stmt {
                declare(&mut scope, name, ty, *by_ref, catalog, facts);
            }
        }
    });
    scope
}

fn explicit_hash(expr: &Expr) -> bool {
    matches!(expr, Expr::Text(text) if text.starts_with('"'))
        || matches!(expr, Expr::Raw(text, true) if text.starts_with("Hash("))
}

fn copy(target: usize, value: &Expr, scope: &Scope, catalog: &Catalog, facts: &mut [Facts]) {
    if let Some(source) = scope.storage(value, catalog) {
        facts[source].allowed += 1;
        facts[source].links.insert(target);
        facts[target].links.insert(source);
    } else if boolean_literal(value).is_some() || value.is_name("default") {
        facts[target].writes = true;
    } else {
        facts[target].hash |= explicit_hash(value);
        facts[target].unknown_write = true;
    }
}

fn observe(body: &mut Vec<Stmt>, scope: &Scope, catalog: &Catalog, facts: &mut [Facts]) {
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &**init } else { stmt };
            if let Stmt::Local { name, init: Some(value), .. } = stmt {
                if let Some(Some(target)) = scope.variables.get(name) {
                    copy(*target, value, scope, catalog, facts);
                }
            }
        }
    });
    walk_exprs(body, &mut |expr| {
        if let Some(storage) = scope.storage(expr, catalog) {
            facts[storage].reads += 1;
        }
        if let Some((value, _)) = zero_test(expr) {
            if let Some(storage) = scope.storage(value, catalog) {
                facts[storage].allowed += 1;
                facts[storage].tested = true;
            }
        }
        match expr {
            Expr::New { ty, array: false, init: Some(fields), .. } => {
                if let Some(class) = catalog.labels.get(ty) {
                    for (field, value) in fields {
                        if let Some(slot) = field.as_ref().and_then(|field| catalog.fields[*class].get(field)) {
                            copy(*slot, value, scope, catalog, facts);
                        }
                    }
                }
            }
            Expr::Assign(op, lhs, rhs) => {
                if let Some(storage) = scope.storage(lhs, catalog) {
                    if op == "=" {
                        facts[storage].allowed += 1;
                        copy(storage, rhs, scope, catalog, facts);
                    } else {
                        facts[storage].numeric_operation = true;
                    }
                }
            }
            Expr::Binary(op, lhs, rhs) => {
                for (value, other) in [(&**lhs, &**rhs), (&**rhs, &**lhs)] {
                    if let Some(storage) = scope.storage(value, catalog) {
                        if matches!(op.as_str(), "==" | "!=") {
                            facts[storage].hash |= explicit_hash(other);
                        } else {
                            facts[storage].numeric_operation = true;
                        }
                    }
                }
            }
            Expr::Unary(op, value) if !matches!(op.as_str(), "!" | "ref" | "out") => {
                if let Some(storage) = scope.storage(value, catalog) {
                    facts[storage].numeric_operation = true;
                }
            }
            _ => {}
        }
    });
}

fn types(facts: &[Facts], parameter_types: &HashSet<usize>) -> Vec<Option<&'static str>> {
    let mut inferred = vec![None; facts.len()];
    let mut visited = HashSet::new();
    for index in 0..facts.len() {
        if !visited.insert(index) {
            continue;
        }
        let mut connected = vec![index];
        let mut i = 0;
        while i < connected.len() {
            for link in &facts[connected[i]].links {
                if visited.insert(*link) {
                    connected.push(*link);
                }
            }
            i += 1;
        }
        let group = || connected.iter().map(|index| &facts[*index]);
        let ty = if group().any(|fact| fact.hash) && !group().any(|fact| fact.numeric_operation) {
            Some("HashString")
        } else if group().any(|fact| fact.tested)
            && group().any(|fact| fact.writes)
            && group().all(|fact| !fact.unknown_write && fact.reads == fact.allowed)
            && connected.iter().all(|index| !parameter_types.contains(index))
        {
            Some("bool")
        } else {
            None
        };
        for index in connected {
            inferred[index] = ty;
        }
    }
    inferred
}

fn direct_scalar(value: &Expr) -> Option<&'static str> {
    match value {
        Expr::Num(text) if text.strip_suffix('f').is_some_and(|number| number.parse::<f32>().is_ok()) => Some("float"),
        Expr::Name(text) if matches!(text.as_str(), "true" | "false") => Some("bool"),
        Expr::Cast(ty, _) => match ty.as_str() {
            "byte" => Some("byte"),
            "short" => Some("short"),
            "ushort" => Some("ushort"),
            "int" => Some("int"),
            "uint" => Some("uint"),
            "long" => Some("long"),
            "ulong" => Some("ulong"),
            "float" => Some("float"),
            "double" => Some("double"),
            "bool" => Some("bool"),
            _ => None,
        },
        _ if explicit_hash(value) => Some("HashString"),
        _ => None,
    }
}

pub(super) fn direct_locals(body: &mut Vec<Stmt>) {
    let mut rebound = super::cleanup::rebound_names(body);
    rebound.extend(super::cleanup::addressed_names(body));
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let Stmt::Local { ty, name, init: Some(init), by_ref: false } = stmt else { continue };
            if ty == "Value" && !rebound.contains(name) {
                if let Some(kind) = direct_scalar(init) {
                    *ty = kind.to_string();
                }
            }
        }
    });
}

fn apply(body: &mut Vec<Stmt>, scope: &Scope, catalog: &Catalog, inferred: &[Option<&str>]) {
    let is_bool = |expr: &Expr| scope.storage(expr, catalog).is_some_and(|slot| inferred[slot] == Some("bool"));
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &mut **init } else { stmt };
            if let Stmt::Local { ty, name, init, by_ref: false } = stmt {
                if let Some(kind) = scope.variables.get(name).and_then(|slot| inferred[slot.as_ref().copied()?]) {
                    *ty = kind.to_string();
                    if kind == "bool" {
                        if let Some(value) = init {
                            if let Some(boolean) = boolean_literal(value) {
                                *value = bool_expr(boolean);
                            }
                        }
                    }
                }
            }
        }
    });
    walk_exprs_mut(body, &mut |expr| {
        if let Some((value, negated)) = zero_test(expr) {
            if is_bool(value) {
                *expr = truth(value.clone(), negated);
                return;
            }
        }
        if let Expr::New { ty, array: false, init: Some(fields), .. } = expr {
            if let Some(class) = catalog.labels.get(ty) {
                for (field, value) in fields {
                    let slot = field.as_ref().and_then(|field| catalog.fields[*class].get(field));
                    if slot.is_some_and(|slot| inferred[*slot] == Some("bool")) {
                        if let Some(boolean) = boolean_literal(value) {
                            *value = bool_expr(boolean);
                        }
                    }
                }
            }
        }
        if let Expr::Assign(op, target, value) = expr {
            if op == "=" && is_bool(target) {
                if let Some(boolean) = boolean_literal(value) {
                    **value = bool_expr(boolean);
                }
            }
        }
    });
}

pub fn infer(
    model: &mut Model,
    functions: &[Function],
    bodies: &mut [Option<Vec<Stmt>>],
    helpers: &mut [Helper],
    hints: &mut Hints,
) {
    if bodies.iter().any(|body| body.as_deref().is_none_or(super::has_raw)) {
        return;
    }

    let mut facts = Vec::new();
    let catalog = catalog(model, &mut facts);
    let mut scopes = Vec::new();
    let mut parameters = HashSet::new();
    for (index, (function, body)) in functions.iter().zip(bodies.iter_mut().flatten()).enumerate() {
        let scope = scope_for(body, Some(function), model.methods[index].class, &catalog, &mut facts);
        for param in &function.params {
            if let Some(Some(storage)) = scope.variables.get(&param.name) {
                parameters.insert(*storage);
            }
        }
        observe(body, &scope, &catalog, &mut facts);
        scopes.push(scope);
    }
    let helper_scopes: Vec<_> = helpers
        .iter_mut()
        .map(|helper| {
            let scope = scope_for(&mut helper.body, None, model.methods[helper.context].class, &catalog, &mut facts);
            observe(&mut helper.body, &scope, &catalog, &mut facts);
            scope
        })
        .collect();
    let inferred = types(&facts, &parameters);
    for (FieldKey(class, offset), slot) in &catalog.slots {
        if let Some(kind) = inferred[*slot] {
            model.classes[*class].fields.get_mut(offset).expect("catalogue entry").inferred = Some(kind);
        }
    }
    for (((index, function), body), scope) in functions.iter().enumerate().zip(bodies.iter_mut().flatten()).zip(scopes)
    {
        let eligible = match model.methods[index].role {
            Role::Static | Role::Instance => true,
            Role::Interface { interface, method, .. } => {
                model.class_of(interface).is_some()
                    && model.implementers(interface).get(&method) == Some(&index)
                    && model.methods.iter().filter(|candidate|
                        matches!(candidate.role, Role::Interface { interface: ty, method: slot, .. } if ty == interface && slot == method)
                    ).count() == 1
            }
            _ => false,
        };
        if eligible {
            for param in &function.params {
                if let Some(Some(storage)) = scope.variables.get(&param.name) {
                    if inferred[*storage] == Some("HashString") {
                        hints.parameters.entry((index, param.name.clone())).or_insert_with(|| "HashString".into());
                    }
                }
            }
        }
        apply(body, &scope, &catalog, &inferred);
    }
    for (helper, scope) in helpers.iter_mut().zip(helper_scopes) {
        apply(&mut helper.body, &scope, &catalog, &inferred);
    }
}

/// A direct, unique field assignment can name a private method parameter.
pub fn name_private_parameters(
    model: &Model,
    function: &Function,
    index: usize,
    body: &mut Vec<Stmt>,
    hints: &mut Hints,
) {
    let method = &model.methods[index];
    if method.role != Role::Instance || super::has_raw(body) || !method.also.is_empty() {
        return;
    }
    let Some(class) = method.class else { return };
    let class = &model.classes[class];
    let fields: HashMap<_, _> = model
        .classes
        .iter()
        .filter(|owner| model.derives(class.id, owner.id))
        .flat_map(|owner| {
            owner.fields.iter().filter_map(|(offset, field)| {
                let label = model.field_name(owner.id, *offset)?;
                (model.field_owner(class.id, *offset) == Some(owner.id)).then_some((label, field))
            })
        })
        .collect();
    if fields.is_empty() {
        return;
    }
    let mut reserved: HashSet<_> = function.params.iter().map(|param| param.name.clone()).collect();
    walk_blocks_mut(body, &mut |block| {
        for statement in block {
            let statement = match statement {
                Stmt::For { init: Some(init), .. } => &**init,
                other => other,
            };
            match statement {
                Stmt::Local { name, .. } => {
                    reserved.insert(name.clone());
                }
                Stmt::LambdaLocal { name, params, .. } => {
                    reserved.insert(name.clone());
                    reserved.extend(params.iter().map(|(_, param)| param.clone()));
                }
                _ => {}
            }
        }
    });
    let uses = super::fold::name_uses(body);
    for param in function.params.iter().skip(1).filter(|param| {
        param
            .name
            .strip_prefix("arg")
            .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
    }) {
        let mut writes = HashSet::new();
        walk_exprs(body, &mut |expr| {
            let Expr::Assign(op, target, value) = expr else { return };
            if op != "=" || !value.is_name(&param.name) {
                return;
            }
            let label = match &**target {
                Expr::Name(label) => label,
                Expr::Member(base, label) if base.is_name("this") => label,
                _ => return,
            };
            if fields.contains_key(label.as_str()) {
                writes.insert(label.clone());
            }
        });
        if writes.len() != 1 || super::recover::reassigned(body, &param.name) {
            continue;
        }
        let label = writes.into_iter().next().expect("one destination");
        if !reserved.insert(label.clone()) {
            continue;
        }
        if param.ty == "VmValue" && uses.get(&param.name) == Some(&1) {
            let ty = match super::field_type(fields[label.as_str()]).as_str() {
                "HashString" => Some("HashString"),
                "int" => Some("int"),
                "short" => Some("short"),
                "byte" => Some("byte"),
                _ => None,
            };
            if let Some(ty) = ty {
                hints.parameters.entry((index, param.name.clone())).or_insert_with(|| ty.into());
            }
        }
        hints.parameter_names.insert((index, param.name.clone()), label.clone());
        walk_exprs_mut(body, &mut |expr| {
            if expr.is_name(&label) {
                *expr = super::syntax::member(super::syntax::name("this"), &label);
            } else if expr.is_name(&param.name) {
                *expr = super::syntax::name(&label);
            }
        });
    }
}

pub(super) fn table_parameters<'a>(model: &Model<'a>, function: &Function, index: usize) -> Option<&'a [String]> {
    use super::names::Key;

    let method = &model.methods[index];
    let params = match method.role {
        Role::Interface { interface, method, .. } => model.slot_parameters(interface, method),
        Role::Virtual { slot } | Role::Override { slot } => {
            model.slot_parameters(model.classes[method.class?].id, slot)
        }
        Role::Static | Role::Instance => model.names.parameters(Key::Function(model.program, function.pc)),
    }?;
    let count = function.params.len().checked_sub(usize::from(method.role != Role::Static))?;
    (params.len() == count).then_some(params)
}

pub(super) fn apply_table_parameters(
    model: &Model,
    functions: &[Function],
    bodies: &mut [Option<Vec<Stmt>>],
    events: &[Option<super::events::EventParam>],
    hints: &mut Hints,
) {
    use crate::roles::TypeId;

    fn proposal(
        body: &mut Vec<Stmt>,
        params: &[super::listing::Param],
        names: &[String],
        index: usize,
        hints: &Hints,
    ) -> Option<HashMap<String, String>> {
        if super::has_raw(body) {
            return None;
        }
        let original: HashSet<_> = params
            .iter()
            .map(|param| hints.parameter_names.get(&(index, param.name.clone())).unwrap_or(&param.name).clone())
            .collect();
        let mut occupied = HashSet::new();
        walk_exprs(body, &mut |expr| {
            if let Expr::Name(name) = expr {
                if !original.contains(name) {
                    occupied.insert(name.clone());
                }
            }
        });
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let stmt = match stmt {
                    Stmt::For { init: Some(init), .. } => &**init,
                    other => other,
                };
                match stmt {
                    Stmt::Local { name, .. } => {
                        occupied.insert(name.clone());
                    }
                    Stmt::LambdaLocal { name, params, .. } => {
                        occupied.insert(name.clone());
                        occupied.extend(params.iter().map(|(_, name)| name.clone()));
                    }
                    _ => {}
                }
            }
        });
        if names.iter().any(|name| occupied.contains(name)) {
            return None;
        }
        Some(
            params
                .iter()
                .zip(names)
                .map(|(param, name)| {
                    let original = hints.parameter_names.get(&(index, param.name.clone())).unwrap_or(&param.name);
                    (original.clone(), name.clone())
                })
                .collect(),
        )
    }

    let mut families = HashMap::<(Option<TypeId>, u32), Vec<usize>>::new();
    for (index, method) in model.methods.iter().enumerate() {
        let key = match method.role {
            Role::Interface { interface, method, .. } => (Some(interface), method),
            Role::Virtual { slot } | Role::Override { slot } => {
                let Some(owner) = method.class.and_then(|class| model.slot_declaring(model.classes[class].id, slot))
                else {
                    continue;
                };
                (Some(owner), slot)
            }
            _ => (None, functions[index].pc),
        };
        families.entry(key).or_default().push(index);
    }
    for family in families.values() {
        let plans: Option<Vec<_>> = family
            .iter()
            .map(|&index| {
                if events[index].is_some() || !model.methods[index].also.is_empty() {
                    return None;
                }
                let function = &functions[index];
                let names = table_parameters(model, function, index)?;
                let params = &function.params[usize::from(model.methods[index].role != Role::Static)..];
                let renames = proposal(bodies[index].as_mut()?, params, names, index, hints)?;
                Some((index, params, names, renames))
            })
            .collect();
        let Some(plans) = plans else { continue };
        for (index, params, names, renames) in plans {
            walk_exprs_mut(bodies[index].as_mut().expect("checked body"), &mut |expr| {
                if let Expr::Name(old) = expr {
                    if let Some(new) = renames.get(old) {
                        *old = new.clone();
                    }
                }
            });
            for (param, name) in params.iter().zip(names) {
                hints.parameter_names.insert((index, param.name.clone()), name.clone());
            }
        }
    }
}

/// Use a verified native key position or an explicit HashString declaration
/// to render other equalities and switch cases for the same stable read.
pub(super) fn hash_contexts(
    model: &Model,
    tables: &super::listing::Tables,
    bodies: &mut [Option<Vec<Stmt>>],
    functions: &[Function],
    hints: &Hints,
) {
    use super::names::{hex, quoted, Key};
    use super::rewrite::{hash_position, native_name};
    use super::syntax::name;

    let mut positions = HashMap::new();
    for (native, info) in &tables.natives {
        let position = hex(&info.hash, Some(16)).and_then(hash_position);
        positions
            .entry(native_name(model, tables, native))
            .and_modify(|old| {
                if *old != position {
                    *old = None;
                }
            })
            .or_insert(position);
    }
    positions.retain(|_, position| position.is_some());
    for (index, (body, function)) in bodies.iter_mut().zip(functions).enumerate() {
        let Some(body) = body.as_mut().filter(|body| !super::has_raw(body)) else { continue };
        let mut known = HashSet::new();
        let mut blocked = super::cleanup::rebound_names(body);
        blocked.extend(super::cleanup::addressed_names(body));
        let key = |expr: &Expr| {
            let dotted = expr.dotted()?;
            let base = dotted.split('.').next()?;
            (!blocked.contains(base) && !base.starts_with("global_") && !dotted.starts_with("Program"))
                .then_some(dotted)
        };
        for param in &function.params {
            if param.ty == "HashString"
                || hints.parameters.get(&(index, param.name.clone())).is_some_and(|ty| ty == "HashString")
            {
                known.extend(key(&name(&param.name)));
            }
        }
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Local { ty, name: local, .. } = stmt {
                    if ty == "HashString" {
                        known.extend(key(&name(local)));
                    }
                }
            }
        });
        if !positions.is_empty() {
            walk_exprs(body, &mut |expr| {
                let Expr::Call(callee, args) = expr else { return };
                let Expr::Member(receiver, method) = &**callee else { return };
                if receiver.is_name("Native") {
                    if let Some(Some(position)) = positions.get(method.as_str()) {
                        known.extend(args.get(*position).and_then(key));
                    }
                }
            });
        }
        if known.is_empty() {
            continue;
        }
        let format = |value: &mut Expr| {
            let Some(n) = super::fold::parse_number_expr(value).and_then(|n| u32::try_from(n).ok()) else { return };
            if n != 0 {
                *value = model
                    .names
                    .get(Key::Hash(n))
                    .map(|text| Expr::Text(quoted(text)))
                    .unwrap_or_else(|| Expr::Raw(format!("Hash(0x{n:08X})"), true));
            }
        };
        walk_exprs_mut(body, &mut |expr| {
            if let Expr::Binary(op, left, right) = expr {
                if matches!(op.as_str(), "==" | "!=") {
                    if key(left).is_some_and(|k| known.contains(&k)) {
                        format(right);
                    }
                    if key(right).is_some_and(|k| known.contains(&k)) {
                        format(left);
                    }
                }
            }
        });
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Switch { subject, sections } = stmt {
                    if key(subject).is_some_and(|k| known.contains(&k)) {
                        for label in sections.iter_mut().flat_map(|section| section.labels.iter_mut().flatten()) {
                            format(label);
                        }
                    }
                }
            }
        });
    }
}

/// Direct return sites supply evidence for visible signatures. A virtual
/// family is considered only when every implementation's body is available.
pub(super) fn direct_results(
    model: &Model,
    tables: &super::listing::Tables,
    functions: &[Function],
    bodies: &mut [Option<Vec<Stmt>>],
    hints: &mut Hints,
) {
    use super::fold::number;
    use crate::roles::TypeId;

    fn expression_type(value: &Expr, locals: &HashMap<String, Option<String>>) -> Option<String> {
        direct_scalar(value).map(str::to_string).or_else(|| match value {
            Expr::Name(local) => locals.get(local)?.clone(),
            Expr::New { ty, array, .. } if !matches!(ty.as_str(), "Value" | "Values") => {
                Some(if *array { format!("{ty}[]") } else { ty.clone() })
            }
            Expr::Call(callee, _) if callee.is_name("Float32Bits") => Some("float".into()),
            _ => None,
        })
    }

    let mut candidates = HashMap::new();
    for (index, (function, body)) in functions.iter().zip(bodies.iter_mut()).enumerate() {
        let Some(body) = body.as_mut().filter(|body| !super::has_raw(body)) else { continue };
        let method = &model.methods[index];
        if function.ret != "VmValue" || hints.returns.contains(&index) || !method.also.is_empty() {
            continue;
        }
        let rebound = super::cleanup::rebound_names(body);
        let mut locals = HashMap::new();
        for param in &function.params {
            let ty = super::param_type(model, tables, hints, index, param);
            locals.insert(param.name.clone(), (!matches!(ty.as_str(), "Value" | "Values")).then_some(ty));
        }
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let Stmt::Local { ty, name, init, by_ref: false } = stmt else { continue };
                let kind = if rebound.contains(name) {
                    None
                } else if ty == "var" || ty == "Value" {
                    init.as_ref().and_then(|expr| expression_type(expr, &locals))
                } else {
                    Some(ty.clone())
                };
                locals.entry(name.clone()).and_modify(|old| *old = None).or_insert(kind);
            }
        });
        let mut kind = None;
        let mut conflict = false;
        let mut has_zero = false;
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                match stmt {
                    Stmt::Return(Some(value)) if number(value, 0) => has_zero = true,
                    Stmt::Return(Some(value)) => match expression_type(value, &locals) {
                        Some(ty) if kind.as_ref().is_none_or(|old| old == &ty) => kind = Some(ty),
                        _ => conflict = true,
                    },
                    Stmt::Return(None) => conflict = true,
                    _ => {}
                }
            }
        });
        if let Some(kind) = kind.filter(|kind| !conflict && (!has_zero || kind == "HashString")) {
            candidates.insert(index, kind);
        }
    }
    let mut visited = HashSet::<(TypeId, u32)>::new();
    for (&index, kind) in &candidates {
        match model.methods[index].role {
            Role::Static | Role::Instance => {
                hints.result_types.insert(index, kind.clone());
            }
            Role::Virtual { slot } | Role::Override { slot } => {
                let Some(class) = model.methods[index].class else { continue };
                let Some(owner) = model.slot_declaring(model.classes[class].id, slot) else { continue };
                if !visited.insert((owner, slot)) {
                    continue;
                }
                let Some(implementations) = super::events::implementations((owner, slot), model) else { continue };
                if implementations.iter().all(|index| candidates.get(index) == Some(kind)) {
                    hints.result_types.extend(implementations.into_iter().map(|index| (index, kind.clone())));
                }
            }
            Role::Interface { .. } => {}
        }
    }

    let mut static_calls: HashMap<&str, HashMap<usize, Option<usize>>> = HashMap::new();
    let mut known_results = vec![None; functions.len()];
    let mut typed_parameters = vec![Vec::new(); functions.len()];
    for (index, (method, function)) in model.methods.iter().zip(functions).enumerate() {
        if method.role == Role::Static {
            let ty = super::result_type(model, tables, hints, index, function);
            known_results[index] = (!matches!(ty.as_str(), "void" | "Value" | "Values")).then_some(ty);
            typed_parameters[index] = function
                .params
                .iter()
                .map(|param| {
                    let ty = super::param_type(model, tables, hints, index, param);
                    (!matches!(ty.as_str(), "Value" | "Values")).then_some(ty)
                })
                .collect();
            static_calls
                .entry(method.name.as_str())
                .or_default()
                .entry(function.params.len())
                .and_modify(|old| *old = None)
                .or_insert(Some(index));
        }
    }
    for (index, body) in bodies.iter_mut().enumerate() {
        let Some(body) = body.as_mut().filter(|body| !super::has_raw(body)) else { continue };
        let instance = model.methods[index].role != Role::Static;
        let rebound = super::cleanup::rebound_names(body);
        let mut locals: HashSet<_> = functions[index].params.iter().map(|param| param.name.clone()).collect();
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Local { name, .. } = stmt {
                    locals.insert(name.clone());
                }
            }
        });
        let callee_index = |value: &Expr| {
            let Expr::Call(callee, args) = value else { return None };
            let name = match &**callee {
                Expr::Name(name) if !instance && !locals.contains(name) => name,
                Expr::Member(program, name) if program.is_name("Program") && !locals.contains("Program") => name,
                _ => return None,
            };
            static_calls.get(name.as_str())?.get(&args.len()).copied().flatten()
        };
        let result = |value: &Expr| known_results[callee_index(value)?].as_deref();
        let mut required = HashMap::<String, (&str, usize, bool)>::new();
        walk_exprs(body, &mut |expr| {
            let Some(callee) = callee_index(expr) else { return };
            let Expr::Call(_, args) = expr else { return };
            for (arg, ty) in args.iter().zip(&typed_parameters[callee]) {
                if let (Expr::Name(variable), Some(ty)) = (arg, ty.as_deref()) {
                    if locals.contains(variable) && !rebound.contains(variable) {
                        let evidence = required.entry(variable.clone()).or_insert((ty, 0, false));
                        evidence.1 += 1;
                        evidence.2 |= evidence.0 != ty;
                    }
                }
            }
        });
        let uses = if required.is_empty() { HashMap::new() } else { super::fold::name_uses(body) };
        let required_type = |variable: &str| {
            let &(ty, typed_uses, conflict) = required.get(variable)?;
            (!conflict && uses.get(variable) == Some(&typed_uses)).then_some(ty)
        };
        if matches!(model.methods[index].role, Role::Static | Role::Instance) && model.methods[index].also.is_empty() {
            for param in &functions[index].params {
                if param.ty == "VmValue" {
                    if let Some(kind) = required_type(&param.name) {
                        hints.parameters.entry((index, param.name.clone())).or_insert_with(|| kind.into());
                    }
                }
            }
        }
        walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Local { ty, name, init: Some(init), by_ref: false } = stmt {
                    if ty == "Value" && !rebound.contains(name) {
                        if let Some(kind) = result(init).or_else(|| required_type(name)) {
                            *ty = kind.to_string();
                        }
                    }
                }
            }
        });
        walk_exprs_mut(body, &mut |expr| {
            if let Expr::Cast(ty, inner) = expr {
                if matches!(ty.as_str(), "int" | "uint" | "long" | "ulong") && result(inner) == Some(ty.as_str()) {
                    *expr = (**inner).clone();
                }
            }
        });
    }
}
