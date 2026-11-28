//! Recover lambdas whose display classes or caches have fully accounted-for uses.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::fold::{assignment, name_uses, number};
use super::listing::{Function, Listing, Tables};
use super::model::{ClassKind, Model, Role};
use super::rewrite::{type_text, view_type};
use super::syntax::{call, member, name, walk_blocks_mut, walk_exprs, walk_exprs_mut, Expr, Stmt};

#[derive(Default)]
pub struct Recovered {
    pub functions: HashSet<usize>,
    pub classes: HashSet<usize>,
    pub globals: HashSet<u32>,
}

struct Capture {
    value: Expr,
    bytes: Option<u64>,
    range: std::ops::Range<u64>,
}

#[derive(Default)]
struct BodyFacts {
    refs: HashMap<String, usize>,
    allocs: HashMap<String, usize>,
    /// Delegate(target, method) sites in this body: method -> (target_var)
    bindings: HashMap<String, Vec<String>>,
}

struct BindingIndex {
    unique_static_methods: HashSet<String>,
    per_body: Vec<BodyFacts>,
    total_refs: HashMap<String, usize>,
    total_allocs: HashMap<String, usize>,
    /// method_name -> map of body_index -> last target variable seen in that body
    bindings_by_method: HashMap<String, HashMap<usize, String>>,
    tracked_methods: HashSet<String>,
    tracked_labels: HashSet<String>,
}

impl BindingIndex {
    fn new(
        listing: &Listing,
        model: &Model,
        bodies: &[Option<Vec<Stmt>>],
        helpers: &[super::recover::Helper],
        tracked_labels: HashSet<String>,
    ) -> Self {
        let mut name_counts: HashMap<&str, usize> = HashMap::new();
        for method in &model.methods {
            *name_counts.entry(method.name.as_str()).or_default() += 1;
        }
        let mut unique_static_methods = HashSet::new();
        let mut tracked_methods = HashSet::new();
        for (index, method) in model.methods.iter().enumerate() {
            if method.role == Role::Static
                && name_counts.get(method.name.as_str()) == Some(&1)
                && listing.functions[index].comments.iter().any(|line| line.contains("delegate target only"))
            {
                unique_static_methods.insert(method.name.clone());
                tracked_methods.insert(method.name.clone());
            }
        }
        let mut total_refs: HashMap<String, usize> = HashMap::new();
        for helper in helpers {
            walk_exprs(&helper.body, &mut |expr| {
                if let Some(m) = expr_method_name(expr) {
                    if tracked_methods.contains(m) {
                        *total_refs.entry(m.to_owned()).or_default() += 1;
                    }
                }
            });
        }
        let mut index = Self {
            unique_static_methods,
            per_body: Vec::with_capacity(bodies.len()),
            total_refs,
            total_allocs: HashMap::new(),
            bindings_by_method: HashMap::new(),
            tracked_methods,
            tracked_labels,
        };
        for (i, body) in bodies.iter().enumerate() {
            let facts = body.as_deref().map(|b| index.scan_body(b)).unwrap_or_default();
            index.add_facts(i, &facts);
            index.per_body.push(facts);
        }
        index
    }

    fn scan_body(&self, body: &[Stmt]) -> BodyFacts {
        let mut facts = BodyFacts::default();
        if self.tracked_methods.is_empty() && self.tracked_labels.is_empty() {
            return facts;
        }
        walk_exprs(body, &mut |expr| {
            if let Some(m) = expr_method_name(expr) {
                if self.tracked_methods.contains(m) {
                    *facts.refs.entry(m.to_owned()).or_default() += 1;
                }
            }
            if let Expr::New { ty, array: false, .. } = expr {
                if self.tracked_labels.contains(ty.as_str()) {
                    *facts.allocs.entry(ty.clone()).or_default() += 1;
                }
            }
            if let Some((callee, [Expr::Name(target), function])) = expr.as_call() {
                if callee == "Delegate" {
                    if let Some(m) = expr_method_name(function) {
                        if self.tracked_methods.contains(m) {
                            facts.bindings.entry(m.to_owned()).or_default().push(target.clone());
                        }
                    }
                }
            }
        });
        facts
    }

    fn add_facts(&mut self, body_index: usize, facts: &BodyFacts) {
        for (m, &c) in &facts.refs {
            *self.total_refs.entry(m.clone()).or_default() += c;
        }
        for (l, &c) in &facts.allocs {
            *self.total_allocs.entry(l.clone()).or_default() += c;
        }
        for (m, targets) in &facts.bindings {
            if let Some(last) = targets.last() {
                self.bindings_by_method.entry(m.clone()).or_default().insert(body_index, last.clone());
            }
        }
    }

    fn remove_facts(&mut self, body_index: usize) {
        let old = std::mem::take(&mut self.per_body[body_index]);
        for (m, c) in old.refs {
            if let Some(v) = self.total_refs.get_mut(&m) {
                *v -= c;
            }
        }
        for (l, c) in old.allocs {
            if let Some(v) = self.total_allocs.get_mut(&l) {
                *v -= c;
            }
        }
        for (m, _) in old.bindings {
            if let Some(map) = self.bindings_by_method.get_mut(&m) {
                map.remove(&body_index);
            }
        }
    }

    fn update_body(&mut self, body_index: usize, body: &[Stmt]) {
        self.remove_facts(body_index);
        let facts = self.scan_body(body);
        self.add_facts(body_index, &facts);
        self.per_body[body_index] = facts;
    }

    fn lookup(&self, model: &Model, callback: usize, label: &str) -> Option<(usize, String)> {
        let method = &model.methods[callback].name;
        if !self.unique_static_methods.contains(method) {
            return None;
        }
        if self.total_refs.get(method).copied().unwrap_or(0) != 1
            || self.total_allocs.get(label).copied().unwrap_or(0) != 1
        {
            return None;
        }
        let sites = self.bindings_by_method.get(method)?;
        let mut best: Option<(usize, &String)> = None;
        for (&idx, target) in sites {
            if idx != callback && best.is_none_or(|(prev, _)| idx > prev) {
                best = Some((idx, target));
            }
        }
        best.map(|(idx, target)| (idx, target.clone()))
    }
}

fn expr_method_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Name(name) => Some(name.as_str()),
        Expr::Member(base, field) if base.is_name("Program") => Some(field.as_str()),
        _ => None,
    }
}

pub fn fold(
    listing: &Listing,
    tables: &Tables,
    model: &Model,
    bodies: &mut [Option<Vec<Stmt>>],
    helpers: &[super::recover::Helper],
    program: Option<&crate::program::Program>,
) -> Recovered {
    let mut recovered = Recovered::default();
    if bodies.iter().any(|body| body.as_deref().is_none_or(super::has_raw)) {
        return recovered;
    }
    let classes_with_methods: HashSet<usize> = model.methods.iter().filter_map(|m| m.class).collect();
    let tracked_labels: HashSet<String> = listing
        .functions
        .iter()
        .filter_map(|f| closure_parameter(f))
        .filter_map(|p| view_type(model, tables, &p.ty).and_then(|id| model.class_of(id)))
        .map(|class| model.classes[class].label.clone())
        .collect();
    let mut index_map = BindingIndex::new(listing, model, bodies, helpers, tracked_labels);
    let mut by_capture_type: HashMap<crate::roles::TypeId, Vec<usize>> = HashMap::new();
    for (idx, func) in listing.functions.iter().enumerate() {
        if let Some(ty) = closure_parameter(func).and_then(|param| view_type(model, tables, &param.ty)) {
            by_capture_type.entry(ty).or_default().push(idx);
        }
    }
    let helpers_by_name: HashMap<&str, usize> =
        listing.helpers.iter().enumerate().map(|(i, h)| (h.name.as_str(), i)).collect();
    // Inner closures can expose ordinary field reads of an enclosing closure.
    loop {
        let mut changed = false;
        for (index, function) in listing.functions.iter().enumerate() {
            if recovered.functions.contains(&index) || externally_referenced(model, program, function.pc) {
                continue;
            }
            let Some(parameter) = closure_parameter(function) else { continue };
            let Some(class) = view_type(model, tables, &parameter.ty).and_then(|id| model.class_of(id)) else {
                continue;
            };
            let capture_type = &model.classes[class];
            let display_class = model.verified_type_name(capture_type.id).is_some_and(is_display_class);
            if capture_type.kind != ClassKind::Class
                || classes_with_methods.contains(&class)
                || (!display_class && !matches!(function.ret.as_str(), "void" | "VmValue"))
            {
                continue;
            }
            let mut callbacks = HashMap::new();
            let Some((caller, variable)) = index_map.lookup(model, index, &capture_type.label) else {
                continue;
            };
            callbacks.insert(model.methods[index].name.as_str(), index);
            if display_class {
                if let Some(siblings) = by_capture_type.get(&capture_type.id) {
                    for &other in siblings {
                        let candidate = &listing.functions[other];
                        if other == index
                            || other == caller
                            || recovered.functions.contains(&other)
                            || externally_referenced(model, program, candidate.pc)
                        {
                            continue;
                        }
                        if index_map
                            .lookup(model, other, &capture_type.label)
                            .is_some_and(|(site, receiver)| site == caller && receiver == variable)
                        {
                            callbacks.insert(model.methods[other].name.as_str(), other);
                        }
                    }
                }
            }
            let Some(&view_idx) = helpers_by_name.get(parameter.ty.as_str()) else { continue };
            let view = &listing.helpers[view_idx];
            let view = view.lines.join(" ").split_whitespace().collect::<Vec<_>>().join(" ");
            let mut body = bodies[caller].as_ref().expect("readable").clone();
            let outer = &listing.functions[caller];
            let caller_closure = closure_parameter(outer)
                .map(|param| param.name.as_str())
                .filter(|param| !super::recover::reassigned(&body, param));
            let uses = name_uses(&body);
            let declared: Vec<_> = declarations(&mut body).collect();
            if declared.iter().filter(|name| *name == &variable).count() != 1 {
                continue;
            }
            let reserved: HashSet<_> = uses
                .keys()
                .cloned()
                .chain(declared)
                .chain(outer.params.iter().map(|param| param.name.clone()))
                .collect();
            let mut jumps = false;
            walk_blocks_mut(&mut body, &mut |block| {
                jumps |= block.iter().any(|stmt| matches!(stmt, Stmt::Goto(_) | Stmt::Label(_)));
            });
            if jumps {
                continue;
            }
            let mut found = false;
            walk_blocks_mut(&mut body, &mut |block| {
                let bindings: BTreeMap<_, _> = block
                    .iter()
                    .enumerate()
                    .filter_map(|(at, stmt)| {
                        let Stmt::Local { init: Some(init), by_ref: false, .. } = stmt else { return None };
                        callbacks.iter().find_map(|(method, &index)| {
                            (binding_target(init, method) == Some(&variable)).then_some((at, index))
                        })
                    })
                    .collect();
                if bindings.len() != callbacks.len() || name_uses(block).get(&variable) != uses.get(&variable) {
                    return;
                }
                if let Some(replacement) = inline(
                    block,
                    &bindings,
                    bodies,
                    listing,
                    &variable,
                    caller_closure,
                    model.methods[caller].role != Role::Static,
                    &view,
                    reserved.clone(),
                    model,
                    tables,
                    class,
                ) {
                    *block = replacement;
                    found = true;
                }
            });
            if !found {
                continue;
            }
            index_map.update_body(caller, &body);
            for &cb in callbacks.values() {
                index_map.remove_facts(cb);
            }
            bodies[caller] = Some(body);
            recovered.functions.extend(callbacks.values().copied());
            recovered.classes.insert(class);
            changed = true;
        }
        if !changed {
            break;
        }
    }
    if let Some(program) = program {
        fold_caches(program, listing, tables, model, bodies, helpers, &mut recovered);
    }
    recovered
}

struct CacheSite<'a> {
    ty: &'a str,
    loaded: &'a str,
    result: &'a str,
    singleton: u32,
    cache: u32,
    method: &'a str,
}

fn global_slot(expr: &Expr) -> Option<u32> {
    let identifier = match expr {
        Expr::Name(identifier) => identifier,
        Expr::Member(base, identifier) if base.is_name("Program") => identifier,
        _ => return None,
    };
    identifier.strip_prefix("global_")?.parse().ok()
}

fn cache_site(stmts: &[Stmt]) -> Option<CacheSite<'_>> {
    let [Stmt::Local { ty, name: loaded, init: Some(cache), by_ref: false }, Stmt::Local { name: result, init: Some(initial), by_ref: false, .. }, Stmt::If { cond: Expr::Binary(op, left, right), then, otherwise: None }] =
        stmts
    else {
        return None;
    };
    if !matches!(ty.as_str(), "Delegate" | "Value")
        || !initial.is_name(loaded)
        || op != "=="
        || !(left.is_name(loaded)
            || matches!(&**left, Expr::Cast(ty, value) if matches!(ty.as_str(), "long" | "ulong") && value.is_name(loaded)))
        || !(right.is_name("null") || number(right, 0))
        || loaded == result
    {
        return None;
    }
    let [Stmt::Local { name: target, init: Some(singleton), by_ref: false, .. }, Stmt::Local { name: created, init: Some(Expr::Call(bind, args)), by_ref: false, .. }, cache_store, result_store] =
        then.as_slice()
    else {
        return None;
    };
    let [receiver, method] = args.as_slice() else { return None };
    let method = match method {
        Expr::Name(method) => method,
        Expr::Member(scope, method) if scope.is_name("Program") => method,
        _ => return None,
    };
    let (cache_target, cached) = assignment(cache_store)?;
    let (result_target, selected) = assignment(result_store)?;
    let cache = global_slot(cache)?;
    let singleton = global_slot(singleton)?;
    if !bind.is_name("Delegate")
        || !receiver.is_name(target)
        || cache == singleton
        || global_slot(cache_target) != Some(cache)
        || !cached.is_name(created)
        || !result_target.is_name(result)
        || !selected.is_name(created)
        || [loaded, result, target, created].iter().collect::<HashSet<_>>().len() != 4
    {
        return None;
    }
    Some(CacheSite { ty, loaded, result, singleton, cache, method })
}

fn fold_caches(
    program: &crate::program::Program,
    listing: &Listing,
    tables: &Tables,
    model: &Model,
    bodies: &mut [Option<Vec<Stmt>>],
    helpers: &[super::recover::Helper],
    recovered: &mut Recovered,
) {
    let Some(startup) = listing.functions.iter().position(|function| {
        function.comments.iter().any(|line| line == "// Program startup entry from the serialized main-PC field.")
    }) else {
        return;
    };
    let Some(start) = bodies[startup].as_deref() else { return };
    if start.iter().any(|stmt| !matches!(stmt, Stmt::Expr(_) | Stmt::Local { .. } | Stmt::Comment(_))) {
        return;
    }
    // A receiver with no field uses may have an untyped VM signature. Its verified
    // identity comes from the singleton's unique startup allocation.
    let singletons: HashMap<_, _> = start
        .iter()
        .filter_map(|stmt| {
            let (target, Expr::New { ty, args, array: false, init: None }) = assignment(stmt)? else { return None };
            if !args.is_empty() {
                return None;
            }
            let slot = global_slot(target)?;
            let (index, class) = model.classes.iter().enumerate().find(|(_, class)| &class.label == ty)?;
            if !model.verified_type_name(class.id).is_some_and(|full| full.ends_with("+<>c"))
                || class.parent != crate::roles::TypeRef::Builtin(0)
                || !class.fields.is_empty()
                || (class.method_count != 0
                    && model.meta(class.id).is_none_or(|meta| meta.methods.iter().any(|entry| !entry.is_builtin())))
            {
                return None;
            }
            Some((slot, index))
        })
        .collect();
    if singletons.is_empty() {
        return;
    }
    let mut candidates = HashMap::<&str, usize>::new();
    for (index, function) in listing.functions.iter().enumerate() {
        if recovered.functions.contains(&index)
            || externally_referenced(model, Some(program), function.pc)
            || !function
                .comments
                .iter()
                .any(|line| line.starts_with("// Inferred ") && line.contains("delegate target only"))
            || model.methods[index].role != Role::Static
        {
            continue;
        }
        let Some(parameter) = function.params.first() else { continue };
        if bodies[index].as_deref().is_none_or(|body| name_uses(body).contains_key(&parameter.name)) {
            continue;
        }
        let method = model.methods[index].name.as_str();
        if model.methods.iter().filter(|other| other.name == method).count() == 1 {
            candidates.insert(method, index);
        }
    }
    if candidates.is_empty() {
        return;
    }
    let Ok(instructions) = program.instructions() else { return };
    let mut access = crate::roles::GlobalAccess::default();
    access.record(program, &instructions, false);
    let mut folded_singletons = HashMap::<u32, usize>::new();
    let mut references = HashMap::<&str, usize>::new();
    for body in bodies
        .iter()
        .enumerate()
        .filter(|(index, _)| !recovered.functions.contains(index))
        .filter_map(|(_, body)| body.as_deref())
        .chain(helpers.iter().map(|helper| helper.body.as_slice()))
    {
        walk_exprs(body, &mut |expr| {
            let method = match expr {
                Expr::Name(method) => method,
                Expr::Member(scope, method) if scope.is_name("Program") => method,
                _ => return,
            };
            if let Some((&method, _)) = candidates.get_key_value(method.as_str()) {
                *references.entry(method).or_default() += 1;
            }
        });
    }
    for caller in 0..bodies.len() {
        if caller == startup || recovered.functions.contains(&caller) {
            continue;
        }
        let Some(mut body) = bodies[caller].clone() else { continue };
        let uses = name_uses(&body);
        let declarations: Vec<_> = declarations(&mut body).collect();
        let mut reserved: HashSet<_> = declarations
            .iter()
            .cloned()
            .chain(uses.keys().cloned())
            .chain(listing.functions[caller].params.iter().map(|param| param.name.clone()))
            .collect();
        walk_blocks_mut(&mut body, &mut |block| {
            let mut at = 0;
            while at + 3 <= block.len() {
                if let Some((index, class, singleton, cache, lambda)) = (|| {
                    let site = cache_site(&block[at..at + 3])?;
                    let &index = candidates.get(site.method)?;
                    let &class = singletons.get(&site.singleton)?;
                    if references.get(site.method) != Some(&1)
                        || [caller, startup].contains(&index)
                        || recovered.functions.contains(&index)
                        || uses.get(site.loaded) != Some(&2)
                        || declarations.iter().filter(|name| *name == site.loaded).count() != 1
                        || declarations.iter().filter(|name| *name == site.result).count() != 1
                    {
                        return None;
                    }
                    let imports = &model.roles.imported_global_access;
                    if recovered.globals.contains(&site.cache)
                        || access.counts(model.program, site.cache) != Some((1, 1))
                        || imports.counts(model.program, site.cache) != Some((0, 0))
                        || !access
                            .counts(model.program, site.singleton)
                            .is_some_and(|(reads, writes)| reads > 0 && writes == 1)
                        || !imports.counts(model.program, site.singleton).is_some_and(|(_, writes)| writes == 0)
                    {
                        return None;
                    }
                    let function = &listing.functions[index];
                    let (body, params) = callback_body(function, bodies[index].clone()?, &mut reserved, model, tables)?;
                    let lambda = Stmt::LambdaLocal {
                        ty: site.ty.to_string(),
                        name: site.result.to_string(),
                        params,
                        pc: function.pc,
                        cached: true,
                        body,
                    };
                    Some((index, class, site.singleton, site.cache, lambda))
                })() {
                    block.splice(at..at + 3, [lambda]);
                    recovered.functions.insert(index);
                    recovered.classes.insert(class);
                    recovered.globals.insert(cache);
                    *folded_singletons.entry(singleton).or_default() += 1;
                }
                at += 1;
            }
        });
        bodies[caller] = Some(body);
    }
    if let Some(start) = &mut bodies[startup] {
        start.retain(|stmt| {
            let Some(slot) = assignment(stmt).and_then(|(target, _)| global_slot(target)) else {
                return true;
            };
            let Some(&folded) = folded_singletons.get(&slot) else { return true };
            if access.counts(model.program, slot) == Some((folded, 1))
                && model.roles.imported_global_access.counts(model.program, slot) == Some((0, 0))
            {
                recovered.globals.insert(slot);
                return false;
            }
            true
        });
    }
}

fn externally_referenced(model: &Model, program: Option<&crate::program::Program>, pc: u32) -> bool {
    model.roles.imported_functions.contains(&crate::roles::FunctionId { program: model.program, pc })
        || program.is_some_and(|program| program.exports.iter().any(|export| export.pc == pc))
}

fn is_display_class(full: &str) -> bool {
    let Some((_, suffix)) = full.rsplit_once("+<>c__DisplayClass") else { return false };
    let suffix = suffix.split(['`', '<']).next().unwrap_or(suffix);
    suffix
        .split_once('_')
        .is_some_and(|(n, m)| [n, m].iter().all(|part| !part.is_empty() && part.bytes().all(|ch| ch.is_ascii_digit())))
}

fn closure_parameter(function: &Function) -> Option<&super::listing::Param> {
    let first = function.params.first()?;
    let expected =
        format!("// Inferred callback: delegate target only, never called directly; closure is {}.", first.ty);
    let factory = format!("; delegate target only; closure is {}.", first.ty);
    function
        .comments
        .iter()
        .any(|line| line == &expected || (line.starts_with("// Inferred factory: ") && line.ends_with(&factory)))
        .then_some(first)
}

fn method_ref(expr: &Expr, method: &str) -> bool {
    expr.is_name(method) || matches!(expr, Expr::Member(base, field) if field == method && base.is_name("Program"))
}

fn binding_target<'a>(expr: &'a Expr, method: &str) -> Option<&'a String> {
    let (callee, [Expr::Name(target), function]) = expr.as_call()? else { return None };
    (callee == "Delegate" && method_ref(function, method)).then_some(target)
}

fn declarations(body: &mut Vec<Stmt>) -> impl Iterator<Item = String> {
    let mut names = Vec::new();
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            match stmt {
                Stmt::LambdaLocal { name, params, .. } => {
                    names.push(name.clone());
                    names.extend(params.iter().map(|(_, name)| name.clone()));
                }
                Stmt::Local { name, .. } => {
                    names.push(name.clone());
                }
                Stmt::For { init: Some(init), .. } => {
                    if let Stmt::Local { name, .. } = &**init {
                        names.push(name.clone());
                    }
                }
                _ => {}
            }
        }
    });
    names.into_iter()
}

fn fresh(preferred: &str, reserved: &mut HashSet<String>) -> String {
    if reserved.insert(preferred.to_string()) {
        return preferred.to_string();
    }
    for i in 2.. {
        let name = format!("{preferred}{i}");
        if reserved.insert(name.clone()) {
            return name;
        }
    }
    unreachable!()
}

fn rename_locals(body: &mut Vec<Stmt>, renames: &HashMap<String, String>) {
    let rename = |text: &mut String| {
        if let Some(next) = renames.get(text) {
            *text = next.clone();
        }
    };
    walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            match stmt {
                Stmt::LambdaLocal { name, params, .. } => {
                    rename(name);
                    for (_, name) in params {
                        rename(name);
                    }
                }
                Stmt::Local { name, .. } => rename(name),
                Stmt::For { init: Some(init), .. } => {
                    if let Stmt::Local { name, .. } = &mut **init {
                        rename(name);
                    }
                }
                _ => {}
            }
        }
    });
    walk_exprs_mut(body, &mut |expr| {
        if let Expr::Name(text) = expr {
            rename(text);
        }
    });
}

fn callback_body(
    function: &Function,
    mut callback: Vec<Stmt>,
    reserved: &mut HashSet<String>,
    model: &Model,
    tables: &Tables,
) -> Option<(Vec<Stmt>, Vec<(String, String)>)> {
    let receiver = &function.params[0].name;
    let mut locals: Vec<_> = declarations(&mut callback).collect();
    if locals.contains(receiver) {
        return None;
    }
    locals.extend(function.params.iter().skip(1).map(|param| param.name.clone()));
    locals.sort();
    locals.dedup();
    reserved.extend(name_uses(&callback).into_keys().filter(|name| locals.binary_search(name).is_err()));
    walk_exprs_mut(&mut callback, &mut |expr| {
        if let Expr::Name(identifier) = expr {
            if identifier != receiver
                && locals.binary_search(identifier).is_err()
                && (identifier.strip_prefix("global_").is_some_and(|slot| slot.parse::<u32>().is_ok())
                    || model.methods.iter().any(|method| method.role == Role::Static && &method.name == identifier))
            {
                *expr = member(name("Program"), identifier);
            }
        }
    });
    let mut renames = HashMap::new();
    for variable in locals {
        let next = fresh(&variable, reserved);
        if next != variable {
            renames.insert(variable, next);
        }
    }
    rename_locals(&mut callback, &renames);
    let params = function
        .params
        .iter()
        .skip(1)
        .map(|param| {
            let chosen = renames.get(&param.name).unwrap_or(&param.name);
            (type_text(model, tables, &param.ty), chosen.clone())
        })
        .collect();
    Some((callback, params))
}

#[allow(clippy::too_many_arguments)]
fn inline(
    body: &[Stmt],
    bindings: &BTreeMap<usize, usize>,
    bodies: &[Option<Vec<Stmt>>],
    listing: &Listing,
    object: &str,
    parent: Option<&str>,
    instance: bool,
    view: &str,
    mut reserved: HashSet<String>,
    model: &Model,
    tables: &Tables,
    class: usize,
) -> Option<Vec<Stmt>> {
    let (&first_bind, _) = bindings.first_key_value()?;
    let (&last_bind, _) = bindings.last_key_value()?;
    let label = &model.classes[class].label;
    let allocate = body[..first_bind].iter().position(|stmt| {
        matches!(stmt, Stmt::Local { name, init: Some(Expr::New { ty, args, array: false, .. }), by_ref: false, .. }
            if name == object && ty == label && args.is_empty())
    })?;
    let body = body.to_vec();
    let instance = instance && !super::recover::reassigned(&body, "this");
    let parent = parent.filter(|parent| !super::recover::reassigned(&body, parent));

    let mut callbacks = HashMap::new();
    for (&at, &index) in bindings {
        let function = &listing.functions[index];
        let (body, params) = callback_body(function, bodies[index].clone()?, &mut reserved, model, tables)?;
        callbacks.insert(at, (function, body, params));
    }
    let mut captures = HashMap::new();
    let mut result = Vec::new();
    for (i, mut stmt) in body.into_iter().enumerate() {
        if i == allocate {
            let Stmt::Local { init: Some(Expr::New { init, .. }), .. } = stmt else { unreachable!() };
            for (field, value) in init.into_iter().flatten() {
                add_capture(
                    field.as_deref()?,
                    value,
                    parent,
                    instance,
                    object,
                    view,
                    model,
                    class,
                    &mut reserved,
                    &mut captures,
                    &mut result,
                )?;
            }
            continue;
        }
        if let Some((function, mut callback, params)) = callbacks.remove(&i) {
            if !replace_reads(&mut callback, &function.params[0].name, &captures) {
                return None;
            }
            let Stmt::Local { ty, name, .. } = stmt else { unreachable!() };
            result.push(Stmt::LambdaLocal { ty, name, params, pc: function.pc, cached: false, body: callback });
            continue;
        }
        if i > allocate && i < last_bind {
            if let Some((Expr::Member(base, field), value)) = assignment(&stmt) {
                if base.is_name(object) {
                    add_capture(
                        field,
                        value.clone(),
                        parent,
                        instance,
                        object,
                        view,
                        model,
                        class,
                        &mut reserved,
                        &mut captures,
                        &mut result,
                    )?;
                    continue;
                }
            }
        }
        if !replace_reads(std::slice::from_mut(&mut stmt), object, &captures) {
            return None;
        }
        result.push(stmt);
    }
    let aggregate_captures = captures
        .values()
        .filter_map(|capture| {
            let Expr::Name(name) = &capture.value else { return None };
            Some((name.clone(), capture.bytes?))
        })
        .collect();
    capture_copies(&mut result, &aggregate_captures);
    Some(result)
}

#[allow(clippy::too_many_arguments)]
fn add_capture(
    field: &str,
    value: Expr,
    parent: Option<&str>,
    instance: bool,
    object: &str,
    view: &str,
    model: &Model,
    class: usize,
    reserved: &mut HashSet<String>,
    captures: &mut HashMap<String, Capture>,
    out: &mut Vec<Stmt>,
) -> Option<()> {
    let mut self_reference = false;
    value.walk(&mut |expr| self_reference |= expr.is_name(object));
    if self_reference || captures.contains_key(field) {
        return None;
    }
    let class = &model.classes[class];
    let overlaps = |range: &std::ops::Range<u64>| {
        captures.values().any(|capture| capture.range.start < range.end && range.start < capture.range.end)
    };
    if let Some((offset, bytes)) = aggregate(view, field, u64::from(class.size)) {
        let address = format!("Address_{offset:02X}");
        let range = offset..offset + bytes;
        if captures.contains_key(&address) || overlaps(&range) {
            return None;
        }
        let initial = fresh("captureSource", reserved);
        let local = fresh("capture", reserved);
        out.push(local_stmt("Values", &initial, value));
        let cells =
            (0..bytes / 8).map(|i| Expr::Index(Box::new(name(&initial)), vec![Expr::Num(i.to_string())])).collect();
        out.push(local_stmt(
            "Values",
            &local,
            Expr::New { ty: "Values".to_string(), args: cells, array: false, init: None },
        ));
        captures.insert(address, Capture { value: name(&local), bytes: Some(bytes), range });
        return Some(());
    }
    let (offset, found) = class.fields.iter().find(|(offset, _)| {
        model
            .field_name(class.id, **offset)
            .map_or_else(|| format!("field_{offset:02X}") == field, |name| name == field)
    })?;
    use super::listing::Width;
    let bytes = match found.widths.iter().copied().collect::<Vec<_>>().as_slice() {
        [Width::W8] => 1,
        [Width::W16] => 2,
        [Width::W32] | [Width::F32] => 4,
        [Width::W64] | [Width::Ref] | [Width::W64, Width::Ref] | [Width::F64] => 8,
        _ => return None,
    };
    let range = *offset..offset.checked_add(bytes)?;
    if *offset < 8 || range.end > u64::from(class.size) + 8 || overlaps(&range) {
        return None;
    }
    let typed = super::field_type(found);
    let value = if (instance && value.is_name("this")) || parent.is_some_and(|parent| value.is_name(parent)) {
        // Enclosing closure parameter is a stable reference throughout the inner binding.
        value
    } else {
        let local = fresh("capture", reserved);
        out.push(local_stmt(&typed, &local, value));
        name(&local)
    };
    captures.insert(field.to_string(), Capture { value, bytes: None, range });
    Some(())
}

fn local_stmt(ty: &str, variable: &str, init: Expr) -> Stmt {
    Stmt::Local { ty: ty.to_string(), name: variable.to_string(), init: Some(init), by_ref: false }
}

fn aggregate(view: &str, field: &str, size: u64) -> Option<(u64, u64)> {
    let (bytes, offset) = field.strip_prefix("Value")?.split_once('_')?;
    let bytes = bytes.parse::<u64>().ok()?;
    let offset = u64::from_str_radix(offset, 16).ok()?;
    if bytes == 0 || bytes % 8 != 0 || offset < 8 || offset.checked_add(bytes)? > size + 8 {
        return None;
    }
    let address = format!("public VmValue Address_{offset:02X} => byte_offset(handle, 0x{offset:X});");
    let cells: Vec<_> = (0..bytes / 8).map(|i| format!("cell{i}")).collect();
    let locals: Vec<_> = cells.iter().enumerate().map(|(i, name)| format!("VmValue {name} = value[{i}];")).collect();
    let assignment = format!(
        "public VmValues {field} {{ set {{ {} Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(handle, 0x{offset:X}), Vm.Address(new VmValues({}), 0), {bytes}); }} }}",
        locals.join(" "), cells.join(", ")
    );
    (view.contains(&address) && view.contains(&assignment)).then_some((offset, bytes))
}

fn direct_field<'a>(expr: &'a Expr, object: &str) -> Option<&'a str> {
    match expr {
        Expr::Member(base, field) if base.is_name(object) => Some(field),
        _ => None,
    }
}

fn copy_source<'a>(expr: &Expr, object: &str, captures: &'a HashMap<String, Capture>) -> Option<&'a Capture> {
    let (callee, [dest, source, size]) = expr.as_call()? else { return None };
    if callee != "Intrinsics.copy_bytes" {
        return None;
    }
    let (address, [_, at]) = dest.as_call()? else { return None };
    if address != "Vm.Address" || !number(at, 0) {
        return None;
    }
    let capture = captures.get(direct_field(source, object)?)?;
    number(size, capture.bytes?).then_some(capture)
}

fn replace_reads(body: &mut [Stmt], object: &str, captures: &HashMap<String, Capture>) -> bool {
    let mut uses = 0;
    let mut reads = 0;
    let mut writes = false;
    walk_exprs(body, &mut |expr| {
        uses += usize::from(expr.is_name(object));
        reads += usize::from(
            direct_field(expr, object)
                .and_then(|name| captures.get(name))
                .is_some_and(|capture| capture.bytes.is_none()),
        );
        reads += usize::from(copy_source(expr, object, captures).is_some());
        let target = match expr {
            Expr::Assign(_, target, _) | Expr::Postfix(target, _) => Some(&**target),
            Expr::Unary(op, target) if matches!(op.as_str(), "ref" | "out" | "++" | "--") => Some(&**target),
            _ => None,
        };
        writes |= target.is_some_and(|target| target.is_name(object) || direct_field(target, object).is_some());
    });
    if writes || uses != reads {
        return false;
    }
    walk_exprs_mut(body, &mut |expr| {
        if let Some(capture) = direct_field(expr, object).and_then(|name| captures.get(name)) {
            if capture.bytes.is_none() {
                *expr = capture.value.clone();
            }
        } else if let Some(capture) = copy_source(expr, object, captures) {
            let Expr::Call(_, args) = expr else { unreachable!() };
            args[1] = call(member(name("Vm"), "Address"), vec![capture.value.clone(), Expr::Num("0".to_string())]);
        }
    });
    true
}

/// These sources are the private, in-bounds snapshots produced by add_capture.
/// A complete copy into a freshly zeroed buffer has no observable partial state.
pub(super) fn capture_copies(body: &mut Vec<Stmt>, captures: &HashMap<String, u64>) {
    if captures.is_empty() {
        return;
    }
    let uses = name_uses(body);
    walk_blocks_mut(body, &mut |block| {
        let mut at = 0;
        while at + 1 < block.len() {
            if let Some((size, source, dead)) = capture_copy(&block[at..at + 2], captures, &uses) {
                if dead {
                    block.drain(at..at + 2);
                    continue;
                }
                let Stmt::Local { ty, init, .. } = &mut block[at] else { unreachable!() };
                *ty = format!("Struct{size}");
                *init = Some(source);
                block.remove(at + 1);
            }
            at += 1;
        }
    });
}

fn capture_copy(
    sequence: &[Stmt],
    captures: &HashMap<String, u64>,
    uses: &HashMap<String, usize>,
) -> Option<(u64, Expr, bool)> {
    use super::fold::{args_of, parse_number_expr, scratch_address};
    let [Stmt::Local { ty, name, init: Some(init), by_ref: false }, Stmt::Expr(copy)] = sequence else {
        return None;
    };
    let [cells] = args_of(init, "zero_slots")?;
    let [target, source, bytes] = args_of(copy, "Intrinsics.copy_bytes")?;
    let [Expr::Name(source), offset] = args_of(source, "Vm.Address")? else { return None };
    let bytes = parse_number_expr(bytes)?;
    if ty != "Values"
        || !number(offset, 0)
        || !scratch_address(target, name)
        || captures.get(source) != Some(&bytes)
        || parse_number_expr(cells)?.checked_mul(8)? != bytes
    {
        return None;
    }
    Some((bytes, super::syntax::name(source), uses.get(name) == Some(&1)))
}
