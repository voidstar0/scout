//! Derive source names from consistent, directly observed producers and types.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::roles::TypeId;

use super::listing::{Function, Tables, Width};
use super::model::{Model, Role};
use super::recover::Helper;
use super::rewrite::{field_labels, field_offset, view_type};
use super::signatures::Hints;
use super::syntax::{member, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

pub(super) fn camel(text: &str) -> String {
    let mut chars = text.chars();
    chars.next().map_or_else(String::new, |first| first.to_ascii_lowercase().to_string() + chars.as_str())
}

pub(super) fn sensible(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 40
        && name.as_bytes()[0].is_ascii_alphabetic()
        && name.bytes().all(|b| b.is_ascii_alphanumeric())
        && !matches!(
            name,
            "base"
                | "bool"
                | "byte"
                | "char"
                | "class"
                | "default"
                | "double"
                | "event"
                | "false"
                | "float"
                | "global"
                | "in"
                | "int"
                | "interface"
                | "is"
                | "as"
                | "lock"
                | "long"
                | "namespace"
                | "new"
                | "null"
                | "object"
                | "out"
                | "params"
                | "ref"
                | "short"
                | "string"
                | "struct"
                | "this"
                | "true"
                | "uint"
                | "ulong"
                | "value"
                | "var"
                | "void"
        )
}

pub(super) fn producer(callee: &str, predicate: bool) -> Option<String> {
    let method = callee.rsplit('.').next()?;
    if callee.starts_with("Native.") {
        let predicate_call = ["IS_", "HAS_", "DOES_", "CAN_"].iter().any(|prefix| method.starts_with(prefix));
        let noun = if predicate_call && predicate {
            method
        } else {
            ["GET_SCRIPT_NAMED_", "GET_", "CREATE_", "FIND_"].iter().find_map(|prefix| method.strip_prefix(prefix))?
        };
        let noun = if predicate_call {
            noun
        } else {
            noun.split_once("_BY_").or_else(|| noun.split_once("_FROM_")).map_or(noun, |(head, _)| head)
        };
        let mut words = noun.split('_').map(str::to_ascii_lowercase);
        let mut label = words.next()?;
        for word in words {
            let mut chars = word.chars();
            let first = chars.next()?;
            label.push(first.to_ascii_uppercase());
            label.push_str(chars.as_str());
        }
        return sensible(&label).then_some(label);
    }
    let word = ["Get", "Create", "Find", "New"].iter().find_map(|prefix| {
        method.strip_prefix(prefix).filter(|rest| rest.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
    });
    let word = word.or_else(|| {
        (predicate
            && ["Is", "Has", "Can", "Does"].iter().any(|prefix| {
                method
                    .strip_prefix(prefix)
                    .is_some_and(|rest| rest.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
            }))
        .then_some(method)
    })?;
    let label = camel(word);
    sensible(&label).then_some(label)
}

fn generated_parameter(name: &str) -> bool {
    name.strip_prefix("arg").is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

type Key = (TypeId, u64);
pub(super) type Names = BTreeMap<Key, String>;

#[derive(Default)]
struct Scope {
    this: Option<TypeId>,
    variables: HashMap<String, Option<TypeId>>,
}

struct Layout<'a, 'b> {
    model: &'a Model<'b>,
    labels: HashMap<String, Option<TypeId>>,
    reverse: HashMap<TypeId, HashMap<String, u64>>,
}

fn each_local(body: &mut Vec<Stmt>, mut visit: impl FnMut(&str, &str, Option<&Expr>, bool)) {
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let stmt = match stmt {
                Stmt::For { init: Some(init), .. } => &**init,
                stmt => stmt,
            };
            match stmt {
                Stmt::Local { ty, name, init, by_ref } => visit(name, ty, init.as_ref(), *by_ref),
                Stmt::LambdaLocal { name, params, .. } => {
                    visit(name, "", None, false);
                    for (ty, name) in params {
                        visit(name, ty, None, false);
                    }
                }
                _ => {}
            }
        }
    });
}

impl Layout<'_, '_> {
    fn scope(&self, body: &mut Vec<Stmt>, index: usize, function: Option<&Function>, tables: &Tables) -> Scope {
        let mut scope = Scope {
            this: self.model.methods[index].class.map(|class| self.model.classes[class].id),
            ..Scope::default()
        };
        if let Some(function) = function {
            for param in &function.params {
                scope.variables.insert(param.name.clone(), view_type(self.model, tables, &param.ty));
            }
        }
        let mut reassigned = HashSet::new();
        walk_exprs(body, &mut |expr| {
            if let Some(Expr::Name(local)) = write_target(expr) {
                reassigned.insert(local.clone());
            }
        });
        for local in &reassigned {
            if let Some(ty) = scope.variables.get_mut(local) {
                *ty = None;
            }
        }
        each_local(body, |name, ty, init, by_ref| {
            let ty = if by_ref || reassigned.contains(name) {
                None
            } else {
                self.labels.get(ty).copied().flatten().or_else(|| match init {
                    Some(Expr::New { ty, array: false, .. }) => self.labels.get(ty).copied().flatten(),
                    _ => None,
                })
            };
            scope.variables.entry(name.to_string()).and_modify(|old| *old = None).or_insert(ty);
        });
        scope
    }

    fn identify(&self, expr: &Expr, scope: &Scope) -> Option<Key> {
        match expr {
            Expr::Name(field) if !scope.variables.contains_key(field) => self.member(scope.this?, field),
            Expr::Member(base, field) => self.member(self.type_of(base, scope)?, field),
            _ => None,
        }
    }

    fn member(&self, receiver: TypeId, field: &str) -> Option<Key> {
        if let Some(offset) = field_offset(field) {
            return Some((self.model.field_owner(receiver, offset)?, offset));
        }
        // Only needed for a nested receiver reached through a named field.
        let mut current = receiver;
        for _ in 0..64 {
            let meta = self.model.meta(current)?;
            if let Some(offset) = self.reverse.get(&current).and_then(|fields| fields.get(field)) {
                return Some((current, *offset));
            }
            let crate::roles::TypeRef::Script(parent) = meta.parent else { break };
            current = parent;
        }
        None
    }

    fn type_of(&self, expr: &Expr, scope: &Scope) -> Option<TypeId> {
        match expr {
            Expr::Name(local) if local == "this" => scope.this,
            Expr::Name(local) if scope.variables.contains_key(local) => scope.variables.get(local).copied().flatten(),
            Expr::Cast(ty, _) | Expr::New { ty, array: false, .. } => self.labels.get(ty).copied().flatten(),
            _ => {
                let (owner, offset) = self.identify(expr, scope)?;
                let field = self.model.classes[self.model.class_of(owner)?].fields.get(&offset)?;
                if field.types.len() != 1 {
                    return None;
                }
                self.labels.get(field.types.first()?).copied().flatten()
            }
        }
    }
}

fn write_target(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Assign(_, target, _) => Some(target),
        Expr::Postfix(target, op) if matches!(op.as_str(), "++" | "--") => Some(target),
        Expr::Unary(op, target) if matches!(op.as_str(), "ref" | "out" | "++" | "--") => Some(target),
        _ => None,
    }
}

#[derive(Default)]
struct Evidence {
    producer: Option<String>,
    conflict: bool,
    used: usize,
    written: usize,
    passed: usize,
    parameter: Option<String>,
    parameter_conflict: bool,
}

fn record(writes: &mut HashMap<Key, Evidence>, key: Key, value: Option<&Expr>, layout: &Layout) {
    if layout.model.field_name(key.0, key.1).is_some() {
        return;
    }
    let evidence = writes.entry(key).or_default();
    evidence.written += 1;
    let predicate = layout
        .model
        .class_of(key.0)
        .and_then(|i| layout.model.classes[i].fields.get(&key.1))
        .is_some_and(|field| field.inferred == Some("bool"));
    let label = value.and_then(|value| {
        let Expr::Call(callee, _) = value else { return None };
        producer(&callee.dotted()?, predicate)
    });
    match label {
        Some(label) if evidence.producer.as_ref().is_none_or(|old| old == &label) => evidence.producer = Some(label),
        _ => evidence.conflict = true,
    }
}

fn observe(
    body: &[Stmt],
    scope: &Scope,
    layout: &Layout,
    writes: &mut HashMap<Key, Evidence>,
    static_parameters: &HashMap<String, Option<Vec<String>>>,
) {
    walk_exprs(body, &mut |expr| {
        if matches!(expr, Expr::Name(field) | Expr::Member(_, field) if field.starts_with("field_")) {
            if let Some(key) = layout.identify(expr, scope) {
                writes.entry(key).or_default().used += 1;
            }
        }
        if let Expr::Call(callee, args) = expr {
            if let Expr::Member(base, label) = &**callee {
                if base.is_name("Program") {
                    if let Some(Some(params)) = static_parameters
                        .get(label)
                        .filter(|entry| entry.as_ref().is_some_and(|params| params.len() == args.len()))
                    {
                        for (arg, param) in args.iter().zip(params) {
                            if let Some(key) = layout.identify(arg, scope) {
                                let evidence = writes.entry(key).or_default();
                                if generated_parameter(param)
                                    || !sensible(param)
                                    || evidence.parameter.as_ref().is_some_and(|old| old != param)
                                {
                                    evidence.parameter_conflict = true;
                                } else {
                                    evidence.parameter = Some(param.clone());
                                    evidence.passed += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(key) = write_target(expr).and_then(|target| layout.identify(target, scope)) {
            let value = match expr {
                Expr::Assign(op, _, value) if op == "=" => Some(&**value),
                _ => None,
            };
            record(writes, key, value, layout);
        }
        if let Expr::New { ty, array: false, init: Some(fields), .. } = expr {
            let Some(owner) = layout.labels.get(ty).copied().flatten() else { return };
            for (field, value) in fields {
                if let Some(key) = field.as_ref().and_then(|field| layout.member(owner, field)) {
                    record(writes, key, Some(value), layout);
                    writes.entry(key).or_default().used += 1;
                }
            }
        }
    });
}

fn apply(body: &mut Vec<Stmt>, scope: &Scope, layout: &Layout, names: &Names) {
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::New { ty, array: false, init: Some(fields), .. } = expr {
            let Some(owner) = layout.labels.get(ty).copied().flatten() else { return };
            for (field, _) in fields {
                let Some(key) = field.as_ref().and_then(|field| layout.member(owner, field)) else { continue };
                if let Some(label) = names.get(&key) {
                    *field = Some(label.clone());
                }
            }
            return;
        }
        if !matches!(expr, Expr::Name(field) | Expr::Member(_, field) if field.starts_with("field_")) {
            return;
        }
        let Some(key) = layout.identify(expr, scope) else { return };
        let Some(label) = names.get(&key) else { return };
        match expr {
            Expr::Name(_) if scope.variables.contains_key(label) => *expr = member(name("this"), label),
            Expr::Name(name) | Expr::Member(_, name) => *name = label.clone(),
            _ => {}
        }
    });
}

fn apply_table_fields(body: &mut [Stmt], scope: &Scope, layout: &Layout) {
    let rename = |field: &mut String, owner: TypeId| {
        let Some(offset) = field_offset(field) else { return };
        let Some(declaring) = layout.model.field_owner(owner, offset) else { return };
        if let Some(label) = layout.model.field_name(declaring, offset) {
            *field = label.to_string();
        }
    };
    walk_exprs_mut(body, &mut |expr| match expr {
        Expr::New { ty, array: false, init: Some(fields), .. } => {
            let Some(owner) = layout.labels.get(ty).copied().flatten() else { return };
            for (field, _) in fields {
                if let Some(field) = field {
                    rename(field, owner);
                }
            }
        }
        Expr::Member(base, field) if field.starts_with("field_") => {
            if let Some(owner) = layout.type_of(base, scope) {
                rename(field, owner);
            }
        }
        Expr::Name(field) if field.starts_with("field_") && !scope.variables.contains_key(field) => {
            let Some(owner) = scope.this else { return };
            let original = field.clone();
            rename(field, owner);
            if *field != original && scope.variables.contains_key(field) {
                *expr = member(name("this"), field);
            }
        }
        _ => {}
    });
}

pub(super) fn fields(
    model: &Model,
    functions: &[Function],
    tables: &Tables,
    bodies: &mut [Option<Vec<Stmt>>],
    helpers: &mut [Helper],
) -> Names {
    if bodies.iter().any(|body| body.as_deref().is_none_or(super::has_raw)) {
        return Names::default();
    }
    let mut names = Names::default();
    let reverse = model
        .classes
        .iter()
        .map(|class| {
            let fields = class
                .fields
                .keys()
                .filter_map(|&offset| model.field_name(class.id, offset).map(|label| (label.to_string(), offset)))
                .collect();
            (class.id, fields)
        })
        .collect();
    let mut labels = field_labels(model);
    for ty in tables.allocations.values().chain(tables.views.values().filter_map(|view| view.type_name.as_ref())) {
        if let Some(id) = model.type_named(ty) {
            labels
                .entry(model.label(id))
                .and_modify(|old| {
                    if *old != Some(id) {
                        *old = None;
                    }
                })
                .or_insert(Some(id));
        }
    }
    let mut layout = Layout { model, labels, reverse };
    let mut static_parameters = HashMap::new();
    for (method, function) in model.methods.iter().zip(functions) {
        if method.role == Role::Static && !method.name.starts_with("func_") && !method.name.starts_with("Callback_") {
            let index = model.by_pc[&function.pc];
            let params = super::typing::table_parameters(model, function, index)
                .map(<[String]>::to_vec)
                .unwrap_or_else(|| function.params.iter().map(|param| param.name.clone()).collect());
            static_parameters.entry(method.name.clone()).and_modify(|prior| *prior = None).or_insert(Some(params));
        }
    }
    let mut writes = HashMap::new();
    for (index, (body, function)) in bodies.iter_mut().zip(functions).enumerate() {
        let body = body.as_mut().expect("complete body");
        let scope = layout.scope(body, index, Some(function), tables);
        apply_table_fields(body, &scope, &layout);
        observe(body, &scope, &layout, &mut writes, &static_parameters);
    }
    for helper in &mut *helpers {
        let scope = layout.scope(&mut helper.body, helper.context, None, tables);
        apply_table_fields(&mut helper.body, &scope, &layout);
        observe(&helper.body, &scope, &layout, &mut writes, &static_parameters);
    }

    let mut candidates = BTreeMap::new();
    for class in &model.classes {
        for (&offset, field) in &class.fields {
            if model.field_name(class.id, offset).is_some() {
                continue;
            }
            let key = (class.id, offset);
            let producer =
                writes.get(&key).filter(|writes| !writes.conflict).and_then(|writes| writes.producer.clone());
            let ty = if field.types.len() == 1 && field.widths.iter().all(|w| matches!(w, Width::Ref | Width::W64)) {
                field
                    .types
                    .first()
                    .map(|ty| {
                        let label = ty
                            .strip_prefix('I')
                            .filter(|text| {
                                text.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
                                    && text.as_bytes().get(1).is_some_and(u8::is_ascii_lowercase)
                            })
                            .unwrap_or(ty);
                        camel(label)
                    })
                    .filter(|label| sensible(label))
            } else {
                None
            };
            let parameter = writes
                .get(&key)
                .filter(|evidence| {
                    !evidence.parameter_conflict
                        && evidence.passed != 0
                        && evidence.passed + evidence.written == evidence.used
                })
                .and_then(|evidence| evidence.parameter.clone());
            if let Some(candidate) = producer.or(ty).or(parameter) {
                // TypeId is hashable but does not designate output order.
                candidates.insert((class.id.index, offset), (key, candidate));
            }
        }
    }
    if candidates.is_empty() {
        return names;
    }
    let mut reserved = HashMap::<String, Vec<TypeId>>::new();
    for class in &model.classes {
        for (offset, _) in &class.fields {
            if let Some(label) = model.field_name(class.id, *offset) {
                reserved.entry(label.to_string()).or_default().push(class.id);
            }
        }
    }
    for method in &model.methods {
        if let Some(class) = method.class {
            reserved.entry(method.name.clone()).or_default().push(model.classes[class].id);
        }
    }
    for (_, (key, base)) in candidates {
        let mut label = base.clone();
        let mut n = 1;
        while reserved.get(&label).is_some_and(|owners| {
            owners.iter().any(|&owner| model.derives(key.0, owner) || model.derives(owner, key.0))
        }) {
            n += 1;
            label = format!("{base}{n}");
        }
        reserved.entry(label.clone()).or_default().push(key.0);
        names.insert(key, label);
    }
    for (&(owner, offset), label) in &names {
        layout.reverse.entry(owner).or_default().insert(label.clone(), offset);
    }
    for (index, (body, function)) in bodies.iter_mut().zip(functions).enumerate() {
        let body = body.as_mut().expect("complete body");
        let scope = layout.scope(body, index, Some(function), tables);
        apply(body, &scope, &layout, &names);
    }
    for helper in helpers {
        let scope = layout.scope(&mut helper.body, helper.context, None, tables);
        apply(&mut helper.body, &scope, &layout, &names);
    }
    names
}

/// Give an override family one parameter spelling only when all direct stores agree.
pub(super) fn virtual_parameters(
    model: &Model,
    functions: &[Function],
    bodies: &mut [Option<Vec<Stmt>>],
    events: &[Option<super::events::EventParam>],
    derived: &Names,
    hints: &mut Hints,
) {
    let mut families: BTreeMap<(TypeId, u32), Vec<usize>> = BTreeMap::new();
    for (index, method) in model.methods.iter().enumerate() {
        let Some(class) = method.class else { continue };
        let family = match method.role {
            Role::Virtual { slot } | Role::Override { slot } => {
                model.slot_declaring(model.classes[class].id, slot).map(|owner| (owner, slot))
            }
            Role::Interface { interface, method, .. } => Some((interface, method)),
            _ => None,
        };
        if let Some(family) = family {
            families.entry(family).or_default().push(index);
        }
    }
    for (_, indices) in families {
        let arity = functions[indices[0]].params.len();
        if arity < 2
            || indices.iter().any(|&index| {
                functions[index].params.len() != arity
                    || events[index].is_some()
                    || bodies[index].as_deref().is_none_or(super::has_raw)
                    || !model.methods[index].also.is_empty()
            })
        {
            continue;
        }
        let mut reserved = HashMap::new();
        let mut votes: HashMap<usize, HashSet<String>> = HashMap::new();
        for &index in &indices {
            let owner = model.classes[model.methods[index].class.unwrap()].id;
            let function = &functions[index];
            let body = bodies[index].as_mut().unwrap();
            let mut local_names: HashSet<_> = function.params.iter().map(|p| p.name.clone()).collect();
            each_local(body, |name, _, _, _| {
                local_names.insert(name.to_string());
            });
            let visible: HashSet<_> = model
                .classes
                .iter()
                .filter(|class| model.derives(owner, class.id))
                .flat_map(|class| {
                    class.fields.keys().filter_map(|offset| {
                        model
                            .field_name(class.id, *offset)
                            .map(str::to_string)
                            .or_else(|| derived.get(&(class.id, *offset)).cloned())
                    })
                })
                .collect();
            walk_exprs(body, &mut |expr| {
                let Expr::Assign(op, target, value) = expr else { return };
                let Expr::Name(argument) = &**value else { return };
                if op != "=" {
                    return;
                }
                let Some(position) = function.params.iter().position(|param| &param.name == argument) else { return };
                let field = match &**target {
                    Expr::Name(label) if !local_names.contains(label) => label,
                    Expr::Member(base, label) if base.is_name("this") => label,
                    _ => return,
                };
                if position > 0 && visible.contains(field) {
                    votes.entry(position).or_default().insert(field.clone());
                }
            });
            reserved.insert(index, local_names);
        }
        for position in 1..arity {
            let Some(proposals) = votes.get(&position).filter(|proposals| proposals.len() == 1) else { continue };
            let proposal = proposals.iter().next().unwrap();
            if indices.iter().any(|&index| {
                let param = &functions[index].params[position].name;
                param != proposal
                    && (!generated_parameter(param)
                        || reserved[&index].contains(proposal)
                        || super::recover::reassigned(bodies[index].as_deref().unwrap(), param))
            }) {
                continue;
            }
            if indices.iter().any(|&index| {
                let body = bodies[index].as_deref().unwrap();
                let mut ambiguous = false;
                walk_exprs(body, &mut |expr| {
                    ambiguous |= matches!(expr, Expr::Call(callee, _) if callee.is_name(proposal));
                });
                ambiguous
            }) {
                continue;
            }
            for &index in &indices {
                let param = &functions[index].params[position].name;
                if param == proposal {
                    continue;
                }
                let body = bodies[index].as_mut().unwrap();
                walk_exprs_mut(body, &mut |expr| {
                    if expr.is_name(proposal) {
                        *expr = member(name("this"), proposal);
                    } else if expr.is_name(param) {
                        *expr = name(proposal);
                    }
                });
                hints.parameter_names.insert((index, param.clone()), proposal.clone());
                reserved.get_mut(&index).unwrap().insert(proposal.clone());
            }
        }
    }
}
