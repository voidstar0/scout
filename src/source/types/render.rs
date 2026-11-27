//! Apply storage and callable types after semantic rewrites have preserved their evaluation sites.

use std::collections::{HashMap, HashSet};

use crate::roles::{TypeId, TypeRef};

use super::super::{
    cleanup, derived, fold,
    listing::{Function, Tables},
    model::{Model, Role},
    native_types::{self, Signature},
    rewrite,
    signatures::{self, Hints},
    syntax::{self, Expr, Stmt},
};
use super::{
    collect::{Collector, Views},
    database::{self, BUILTIN},
    graph::{Graph, Key, RESULT},
};

pub(crate) struct Index<'a> {
    model: &'a Model<'a>,
    tables: &'a Tables,
    functions: &'a [Function],
    views: Views,
    native: HashMap<String, Option<(u64, usize, usize)>>,
    scripts: HashMap<(String, usize), Option<(u32, u32)>>,
    statics: HashMap<(&'a str, usize), Option<usize>>,
    virtuals: HashMap<(String, usize), Vec<(TypeId, u32)>>,
    labels: HashMap<String, Option<TypeId>>,
    named_fields: HashMap<TypeId, HashMap<String, Option<u64>>>,
    globals: HashMap<String, Option<(u32, u32)>>,
}

pub(crate) struct LocalTypes {
    pub(crate) labels: HashMap<String, String>,
    pub(crate) layouts: HashMap<String, TypeId>,
}

fn unique<K: std::hash::Hash + Eq, V: Copy + Eq>(table: &mut HashMap<K, Option<V>>, key: K, value: V) {
    table
        .entry(key)
        .and_modify(|old| {
            if *old != Some(value) {
                *old = None;
            }
        })
        .or_insert(Some(value));
}

impl<'a> Index<'a> {
    pub(crate) fn new(model: &'a Model<'a>, tables: &'a Tables, functions: &'a [Function]) -> Self {
        let mut index = Self {
            model,
            tables,
            functions,
            views: Views::new(model, tables),
            native: HashMap::new(),
            scripts: HashMap::new(),
            statics: HashMap::new(),
            virtuals: HashMap::new(),
            labels: rewrite::field_labels(model),
            named_fields: HashMap::new(),
            globals: HashMap::new(),
        };
        for class in &model.classes {
            for &offset in class.fields.keys() {
                if let Some(field) = model.field_name(class.id, offset) {
                    unique(index.named_fields.entry(class.id).or_default(), field.into(), offset);
                }
            }
        }
        for (name, info) in &tables.natives {
            if let (Some(hash), Some(cells), Some(arity)) = (rewrite::parse_number(&info.hash), info.cells, info.arity)
            {
                let rendered = rewrite::native_name(model, tables, name);
                unique(&mut index.native, rendered.into(), (hash, cells, arity));
            }
        }
        for &(program, slot) in &tables.full_globals {
            let field = model.global_name(program, slot);
            if program == model.program {
                unique(&mut index.globals, field.clone(), (program, slot));
                unique(&mut index.globals, format!("Program.{field}"), (program, slot));
            } else {
                unique(
                    &mut index.globals,
                    format!("{}.{field}", super::super::model::program_scope(program)),
                    (program, slot),
                );
            }
        }
        for (name, &(program, pc, arity, _)) in &tables.scripts {
            unique(&mut index.scripts, (name.clone(), arity), (program, pc));
            if name.starts_with("Program_") {
                let rendered = model.imported_function_name(program, pc);
                unique(
                    &mut index.scripts,
                    (format!("{}.{rendered}", super::super::model::program_scope(program)), arity),
                    (program, pc),
                );
            }
        }
        for (i, (function, method)) in functions.iter().zip(&model.methods).enumerate() {
            if method.role == Role::Static {
                unique(&mut index.statics, (method.name.as_str(), function.params.len()), i);
            }
        }
        for (name, wrapper) in &tables.virtuals {
            let Some(receiver) = model.type_named(&wrapper.type_name) else { continue };
            let Some((_, name)) = name.rsplit_once('.') else { continue };
            let rendered = model.slot_name(receiver, wrapper.slot).unwrap_or_else(|| rewrite::clean_name(name));
            let slots = index.virtuals.entry((rendered.to_string(), wrapper.arity - 1)).or_default();
            if !slots.contains(&(receiver, wrapper.slot)) {
                slots.push((receiver, wrapper.slot));
            }
            unique(&mut index.labels, model.label(receiver), receiver);
        }
        for ty in tables.allocations.values() {
            if let Some(id) = model.type_named(ty) {
                unique(&mut index.labels, model.label(id), id);
            }
        }
        index
    }

    pub(crate) fn infer(&self, index: usize, body: &mut Vec<Stmt>) -> LocalTypes {
        let function = &self.functions[index];
        let rebound = cleanup::rebound_names(body);
        let addressed = cleanup::addressed_names(body);
        let mut result = LocalTypes { labels: HashMap::new(), layouts: HashMap::new() };
        let method = &self.model.methods[index];
        if let Some(class) = method.class.map(|class| &self.model.classes[class]) {
            if class.kind == super::super::model::ClassKind::Class && method.also.is_empty() {
                if let Some(receiver) = function.params.first().filter(|param| !rebound.contains(&param.name)) {
                    result.layouts.insert(receiver.name.clone(), class.id);
                }
            }
        }
        // First collect independently identifiable members. A second collection may use a
        // stable receiver proven by that graph to identify additional exact layouts.
        for _ in 0..2 {
            let mut graph = Graph::new();
            let returns = graph.key(database::function_key(self.model, function, RESULT));
            let mut collector =
                Collector::new(&mut graph, self.model, self.tables, self.functions, &self.views, &|_, _, _, _| None);
            collector.seeded_layouts(&result.layouts);
            collector.function(function, body, returns);
            let bindings: Vec<_> = collector.bindings().map(|(name, node)| (name.to_string(), node)).collect();
            BUILTIN.seed(&mut graph, self.model);
            graph.solve();
            let count = result.layouts.len();
            result.labels.clear();
            for (name, node) in bindings {
                let Some(ty) = graph.resolved(node) else { continue };
                if !rebound.contains(&name) && !addressed.contains(&name) {
                    if let Some(id) = database::type_id(self.model, ty).filter(|id| {
                        !self.model.is_interface(*id)
                            && self
                                .model
                                .meta(*id)
                                .is_some_and(|meta| !matches!(meta.parent, TypeRef::Builtin(i) if i != 0))
                    }) {
                        result.layouts.insert(name.clone(), id);
                    }
                }
                result.labels.insert(name, database::label(self.model, ty));
            }
            if count == result.layouts.len() {
                break;
            }
        }
        result
    }

    fn native(&self, callee: &Expr) -> Option<&'static Signature> {
        let Expr::Member(scope, name) = callee else { return None };
        if !scope.is_name("Native") {
            return None;
        }
        let (hash, returns, arity) = self.native.get(name).copied().flatten()?;
        native_types::BUILTIN.get(hash, returns, arity)
    }

    fn callable(&self, callee: &Expr, arity: usize, scope: &Scope) -> Option<(u32, u32)> {
        let name = match callee {
            Expr::Name(label) if scope.receiver.is_none() && !scope.types.contains_key(label) => label,
            Expr::Member(base, label) if base.is_name("Program") && !scope.types.contains_key("Program") => label,
            _ => return self.scripts.get(&(callee.dotted()?, arity)).copied().flatten(),
        };
        let i = self.statics.get(&(name.as_str(), arity)).copied().flatten()?;
        Some((self.model.program, self.functions[i].pc))
    }

    fn slot(&self, callee: &Expr, arity: usize, scope: &Scope) -> Option<(u64, u32)> {
        let Expr::Member(base, field) = callee else { return None };
        let receiver = self.receiver_type(base, scope)?;
        let candidates = self.virtuals.get(&(field.clone(), arity))?;
        let mut compatible = candidates.iter().filter_map(|&(declared, slot)| {
            let meta = self.model.meta(receiver)?;
            let implemented = meta.interfaces.iter().any(|map| map.interface == TypeRef::Script(declared));
            if !self.model.derives(receiver, declared) && !implemented {
                return None;
            }
            let owner = self.model.slot_declaring(declared, slot)?;
            Some((self.model.name_hash(owner)?, slot))
        });
        let first = compatible.next()?;
        compatible.all(|found| found == first).then_some(first)
    }

    fn receiver_type(&self, expr: &Expr, scope: &Scope) -> Option<TypeId> {
        if expr.is_name("this") {
            return scope.receiver;
        }
        let ty = self.expression_type(expr, scope)?;
        self.labels
            .get(&ty)
            .copied()
            .flatten()
            .or_else(|| self.model.type_named(ty.strip_prefix("Type_").or_else(|| ty.strip_prefix("Interface_"))?))
    }

    fn field_type(&self, base: TypeId, field: &str) -> Option<String> {
        let (owner, offset) = if let Some(offset) = rewrite::field_offset(field) {
            (self.model.field_owner(base, offset)?, offset)
        } else {
            let mut current = base;
            let mut found = None;
            for _ in 0..64 {
                let meta = self.model.meta(current)?;
                if let Some(offset) = self.named_fields.get(&current).and_then(|fields| fields.get(field)) {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((current, (*offset)?));
                }
                let TypeRef::Script(parent) = meta.parent else { break };
                current = parent;
            }
            found?
        };
        let observed = self.model.class_of(owner).and_then(|i| self.model.classes[i].fields.get(&offset));
        database::field(self.model, owner, offset, observed.map(|field| &field.widths))
    }

    fn expression_type(&self, expr: &Expr, scope: &Scope) -> Option<String> {
        let from_row =
            |key| BUILTIN.get(key).filter(|row| row.ty != "-").map(|row| database::label(self.model, row.ty));
        match expr {
            Expr::Name(name) if scope.types.contains_key(name) => scope.types.get(name)?.clone(),
            Expr::Name(name) if matches!(name.as_str(), "true" | "false") => Some("bool".into()),
            Expr::Name(name) => scope.receiver.and_then(|owner| self.field_type(owner, name)).or_else(|| {
                let (program, slot) = self.globals.get(name).copied().flatten()?;
                from_row(Key::Global(program, slot))
            }),
            Expr::Member(base, field) => {
                if let Some((program, slot)) = expr.dotted().and_then(|key| self.globals.get(&key).copied().flatten()) {
                    return from_row(Key::Global(program, slot));
                }
                self.receiver_type(base, scope).and_then(|owner| self.field_type(owner, field))
            }
            Expr::Cast(ty, _) => Some(ty.clone()),
            Expr::New { ty, array, .. } => Some(if *array { format!("{ty}[]") } else { ty.clone() }),
            Expr::Call(callee, args) => {
                if let Some(row) = self.native(callee).filter(|row| self.native_arguments(row, args, scope).is_some()) {
                    return (!matches!(row.result.as_str(), "void" | "Value" | "Values")).then(|| row.result.clone());
                }
                if let Some((program, pc)) = self.callable(callee, args.len(), scope) {
                    return from_row(Key::Function(program, pc, args.len(), RESULT));
                }
                let (ty, slot) = self.slot(callee, args.len(), scope)?;
                from_row(Key::Slot(ty, slot, args.len() + 1, RESULT))
            }
            Expr::Unary(op, _) if op == "!" => Some("bool".into()),
            Expr::Binary(op, _, _) if matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||") => {
                Some("bool".into())
            }
            Expr::Unchecked(inner) => self.expression_type(inner, scope),
            _ => None,
        }
    }

    fn native_arguments(&self, row: &Signature, args: &[Expr], scope: &Scope) -> Option<Vec<usize>> {
        let mut layout = Vec::with_capacity(row.parameters.len());
        let mut pos = 0;
        for parameter in &row.parameters {
            let arg = args.get(pos)?;
            let width = if parameter.cells > 1 {
                if self.expression_type(arg, scope).is_some_and(|ty| database::cells_for_type(&ty) == parameter.cells) {
                    1
                } else {
                    parameter.cells
                }
            } else {
                1
            };
            layout.push(width);
            pos += width;
        }
        (pos == args.len()).then_some(layout)
    }

    fn reference(&self, ty: &str) -> bool {
        matches!(ty, "string" | "Delegate" | "object")
            || ty.ends_with("[]")
            || self
                .labels
                .get(ty)
                .copied()
                .flatten()
                .and_then(|id| self.model.meta(id))
                .is_some_and(|meta| !matches!(meta.parent, TypeRef::Builtin(i) if i != 0))
    }

    fn simplify(&self, expr: &mut Expr, scope: &Scope, names: &mut HashMap<String, String>) {
        if let Expr::Cast(ty, inner) = expr {
            if !ty.starts_with("store") && self.expression_type(inner, scope).as_deref() == Some(ty.as_str()) {
                *expr = (**inner).clone();
                return;
            }
        }
        if let Some((value, negated)) = signatures::zero_test(expr) {
            let projection = match value {
                Expr::Cast(cast, inner) if matches!(cast.as_str(), "int" | "uint" | "long" | "ulong") => Some(&**inner),
                _ => None,
            };
            let operand = projection.unwrap_or(value);
            if let Some(ty) = self.expression_type(operand, scope) {
                if ty == "bool" {
                    *expr = signatures::truth(operand.clone(), negated);
                    return;
                }
                let full_width = matches!(&*expr, Expr::Binary(_, left, right)
                    if &**left == value || &**right == value);
                if full_width && projection.is_none() && self.reference(&ty) {
                    *expr = Expr::Binary(
                        if negated { "==" } else { "!=" }.into(),
                        Box::new(value.clone()),
                        Box::new(syntax::name("null")),
                    );
                    return;
                }
            }
        }
        if let Expr::Assign(op, target, value) = expr {
            if op == "=" && self.expression_type(target, scope).as_deref() == Some("bool") {
                if let Some(boolean) = signatures::boolean_literal(value) {
                    **value = signatures::bool_expr(boolean);
                }
            }
        }
        let Expr::Call(callee, args) = expr else { return };
        let Some(row) = self.native(callee) else { return };
        let Some(widths) = self.native_arguments(row, args, scope) else { return };
        let mut offset = 0;
        for (parameter, width) in row.parameters.iter().zip(widths) {
            let arg = &mut args[offset];
            offset += width;
            if width != 1 {
                continue;
            }
            if let Some(mode) = parameter.mode {
                if let Expr::Unary(op, _) = arg {
                    // Existing ref nodes already passed the native Mod/Ref/lifetime checks.
                    if op == "ref" {
                        *op = mode.into();
                    }
                }
            } else if parameter.ty == "bool" {
                if let Some(boolean) = signatures::boolean_literal(arg) {
                    *arg = signatures::bool_expr(boolean);
                }
            }
            let named = match arg {
                Expr::Unary(op, value) if op == "ref" || op == "out" => &**value,
                other => &*other,
            };
            if let Expr::Name(name) = named {
                if !placeholder(&parameter.name) && derived::sensible(&parameter.name) {
                    names.insert(name.clone(), parameter.name.clone());
                }
            }
        }
    }

    fn annotate_mutable(
        &self,
        body: &mut Vec<Stmt>,
        scope: &mut Scope,
        rebound: &HashSet<String>,
        addressed: &HashSet<String>,
    ) {
        #[derive(Default)]
        struct Writes {
            ty: Option<String>,
            unsupported: bool,
            zero: bool,
            one: bool,
        }

        let mut writes: HashMap<String, Writes> = HashMap::new();
        let observe = |target: &mut Writes, value: &Expr| {
            if value.is_name("default") {
                return;
            }
            if let Expr::Num(number) = value {
                match rewrite::parse_number(number) {
                    Some(0) => target.zero = true,
                    Some(1) => target.one = true,
                    _ => target.unsupported = true,
                }
                return;
            }
            let ty = self.expression_type(value, scope).filter(|ty| !untyped(ty) && ty != "void");
            match ty {
                Some(ty) if target.ty.as_ref().is_none_or(|other| *other == ty) => target.ty = Some(ty),
                _ => target.unsupported = true,
            }
        };
        syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &**init } else { stmt };
                let Stmt::Local { name, ty, init, by_ref: false } = stmt else { continue };
                if scope.declarations.get(name) == Some(&1)
                    && untyped(ty)
                    && rebound.contains(name)
                    && !addressed.contains(name)
                    && !scope.lambda_locals.contains(name)
                {
                    let target = writes.entry(name.clone()).or_default();
                    if let Some(init) = init {
                        observe(target, init);
                    }
                }
            }
        });
        if writes.is_empty() {
            return;
        }
        syntax::walk_exprs(body, &mut |expr| {
            if let Expr::Assign(op, target, value) = expr {
                if let Expr::Name(name) = &**target {
                    if let Some(target) = writes.get_mut(name) {
                        if op == "=" {
                            observe(target, value);
                        } else {
                            target.unsupported = true;
                        }
                    }
                }
            }
            match expr {
                Expr::Unary(op, value) if matches!(op.as_str(), "++" | "--" | "ref" | "out") => {
                    if let Expr::Name(name) = &**value {
                        if let Some(target) = writes.get_mut(name) {
                            target.unsupported = true;
                        }
                    }
                }
                Expr::Postfix(value, op) if matches!(op.as_str(), "++" | "--") => {
                    if let Expr::Name(name) = &**value {
                        if let Some(target) = writes.get_mut(name) {
                            target.unsupported = true;
                        }
                    }
                }
                _ => {}
            }
        });
        syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &mut **init } else { stmt };
                let Stmt::Local { name, ty, init, .. } = stmt else { continue };
                let Some(Writes { ty: Some(kind), unsupported: false, zero, one }) = writes.remove(name) else {
                    continue;
                };
                let fits = matches!(
                    (ty.as_str(), database::cells_for_type(&kind)),
                    ("Value", 1) | ("Values", 2..=255) | ("Handle16", 2)
                );
                let compatible_literal = !zero && !one || kind == "bool" || !one && self.reference(&kind);
                if fits && compatible_literal {
                    if kind == "bool" {
                        if let Some(boolean) = init.as_ref().and_then(signatures::boolean_literal) {
                            *init = Some(signatures::bool_expr(boolean));
                        }
                    }
                    *ty = kind.clone();
                    scope.types.insert(name.clone(), Some(kind));
                }
            }
        });
    }

    pub(crate) fn apply(
        &self,
        index: usize,
        body: &mut Vec<Stmt>,
        inferred: LocalTypes,
        hints: &mut Hints,
        events: bool,
        derived: &derived::Names,
    ) {
        let function = &self.functions[index];
        let method = &self.model.methods[index];
        let mut scope = Scope {
            receiver: method.class.map(|i| self.model.classes[i].id),
            types: HashMap::new(),
            declarations: HashMap::new(),
            lambda_parameters: HashSet::new(),
            lambda_locals: HashSet::new(),
        };
        let mut parameters = Vec::new();
        for (pos, parameter) in function.params.iter().enumerate() {
            if pos == 0 && method.role != Role::Static {
                continue;
            }
            let key = (index, parameter.name.clone());
            let shown = hints.parameter_names.get(&key).unwrap_or(&parameter.name);
            let mut ty = super::super::param_type(self.model, self.tables, hints, index, parameter);
            if !events && untyped(&ty) && matches!(method.role, Role::Static | Role::Instance) {
                if let Some(kind) =
                    inferred.labels.get(&parameter.name).filter(|kind| database::cells_for_type(kind) == 1)
                {
                    ty = kind.clone();
                    hints.parameters.insert(key.clone(), ty.clone());
                }
            }
            *scope.declarations.entry(shown.clone()).or_default() += 1;
            scope.types.insert(shown.clone(), (!untyped(&ty) && !ty.starts_with("ref ")).then_some(ty.clone()));
            parameters.push((key, shown.clone(), ty));
        }
        let rebound = cleanup::rebound_names(body);
        let addressed = cleanup::addressed_names(body);
        syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &mut **init } else { stmt };
                match stmt {
                    Stmt::Local { name, ty, .. } => {
                        *scope.declarations.entry(name.clone()).or_default() += 1;
                        scope.types.entry(name.clone()).or_insert_with(|| {
                            (!matches!(ty.as_str(), "Value" | "Values" | "var")).then_some(ty.clone())
                        });
                    }
                    Stmt::LambdaLocal { name, ty, params, pc, body, .. } => {
                        syntax::walk_blocks_mut(body, &mut |block| {
                            for stmt in block {
                                let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &**init } else { stmt };
                                if let Stmt::Local { name, .. } = stmt {
                                    scope.lambda_locals.insert(name.clone());
                                }
                            }
                        });
                        *scope.declarations.entry(name.clone()).or_default() += 1;
                        if untyped(ty) {
                            *ty = "Delegate".into();
                        }
                        scope.types.insert(name.clone(), Some(ty.clone()));
                        let callback = self.model.by_pc.get(pc).and_then(|i| self.functions.get(*i));
                        for (i, (ty, param)) in params.iter_mut().enumerate() {
                            *scope.declarations.entry(param.clone()).or_default() += 1;
                            scope.lambda_parameters.insert(param.clone());
                            if let Some(row) = callback
                                .and_then(|function| BUILTIN.get(database::function_key(self.model, function, i + 1)))
                            {
                                if untyped(ty) && row.ty != "-" && row.pointee == 0 {
                                    *ty = database::label(self.model, row.ty);
                                }
                            }
                            scope.types.entry(param.clone()).or_insert_with(|| (!untyped(ty)).then_some(ty.clone()));
                        }
                    }
                    _ => {}
                }
            }
        });
        for (name, entry) in &mut scope.types {
            if scope.declarations.get(name).copied().unwrap_or(0) > 1 {
                *entry = None;
            }
        }
        for _ in 0..4 {
            let mut known = 0;
            syntax::walk_blocks_mut(body, &mut |block| {
                for stmt in block {
                    let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &mut **init } else { stmt };
                    let Stmt::Local { name, ty, init, by_ref: false } = stmt else { continue };
                    if scope.declarations.get(name) != Some(&1)
                        || scope.lambda_parameters.contains(name)
                        || addressed.contains(name)
                        || rebound.contains(name)
                        || !untyped(ty) && ty != "var"
                    {
                        continue;
                    }
                    let evidence = init.as_ref().and_then(|init| self.expression_type(init, &scope)).or_else(|| {
                        (!scope.lambda_locals.contains(name)).then(|| inferred.labels.get(name).cloned()).flatten()
                    });
                    let Some(kind) = evidence.filter(|kind| !untyped(kind) && kind != "void") else { continue };
                    let compatible = match ty.as_str() {
                        "Value" => database::cells_for_type(&kind) == 1,
                        "Values" => database::cells_for_type(&kind) > 1,
                        "Handle16" => database::cells_for_type(&kind) == 2,
                        "var" => true,
                        _ => false,
                    };
                    if compatible {
                        if scope.types.get(name) != Some(&Some(kind.clone())) {
                            known += 1;
                            scope.types.insert(name.clone(), Some(kind.clone()));
                        }
                        if matches!(init, Some(Expr::New { .. })) {
                            *ty = "var".into();
                        } else if ty != "var" {
                            *ty = kind.clone();
                        }
                        if kind == "bool" {
                            if let Some(boolean) = init.as_ref().and_then(signatures::boolean_literal) {
                                *init = Some(signatures::bool_expr(boolean));
                            }
                        }
                    }
                }
            });
            if known == 0 {
                break;
            }
        }
        self.annotate_mutable(body, &mut scope, &rebound, &addressed);
        let mut native_names = HashMap::new();
        syntax::walk_exprs_mut(body, &mut |expr| self.simplify(expr, &scope, &mut native_names));
        let mut candidates = Vec::new();
        let mut reserved: HashSet<String> = scope.types.keys().cloned().collect();
        syntax::walk_exprs(body, &mut |expr| {
            if let Expr::Name(name) | Expr::Member(_, name) = expr {
                reserved.insert(name.clone());
            }
        });
        if let Some(mut class) = scope.receiver {
            for _ in 0..64 {
                if let Some(i) = self.model.class_of(class) {
                    for &offset in self.model.classes[i].fields.keys() {
                        reserved.extend(
                            self.model
                                .field_name(class, offset)
                                .or_else(|| derived.get(&(class, offset)).map(String::as_str))
                                .map(str::to_string),
                        );
                    }
                }
                let Some(TypeRef::Script(parent)) = self.model.meta(class).map(|meta| meta.parent) else { break };
                class = parent;
            }
        }
        let uses = if native_names.is_empty() { HashMap::new() } else { fold::name_uses(body) };
        syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &mut **init } else { stmt };
                match stmt {
                    Stmt::Local { name, by_ref: false, .. } | Stmt::LambdaLocal { name, .. } if placeholder(name) => {
                        if scope.declarations.get(name) == Some(&1) {
                            let candidate = native_names
                                .get(name)
                                .filter(|_| uses.get(name) == Some(&1))
                                .cloned()
                                .or_else(|| scope.types.get(name)?.as_deref().and_then(type_name));
                            if let Some(ty) = candidate {
                                candidates.push((name.clone(), ty));
                            }
                        }
                    }
                    _ => {}
                }
                if let Stmt::LambdaLocal { params, .. } = stmt {
                    for (ty, name) in params {
                        if placeholder(name) && scope.declarations.get(name) == Some(&1) {
                            if let Some(ty) = type_name(ty) {
                                candidates.push((name.clone(), ty));
                            }
                        }
                    }
                }
            }
        });
        for (_, name, ty) in parameters.iter().filter(|(key, name, _)| {
            !events
                && !hints.parameter_names.contains_key(key)
                && placeholder(name)
                && scope.declarations.get(name) == Some(&1)
        }) {
            if let Some(ty) = type_name(ty) {
                candidates.push((name.clone(), ty));
            }
        }
        let mut renames = HashMap::new();
        for (name, base) in candidates {
            let mut candidate = base.clone();
            for n in 2.. {
                if reserved.insert(candidate.clone()) {
                    break;
                }
                candidate = format!("{base}{n}");
            }
            renames.insert(name, candidate);
        }
        if renames.is_empty() {
            return;
        }
        for (key, name, _) in parameters {
            if let Some(candidate) = renames.get(&name) {
                hints.parameter_names.insert(key, candidate.clone());
            }
        }
        syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &mut **init } else { stmt };
                let rename = |name: &mut String| {
                    if let Some(new) = renames.get(name) {
                        *name = new.clone();
                    }
                };
                match stmt {
                    Stmt::Local { name, .. } => rename(name),
                    Stmt::LambdaLocal { name, params, .. } => {
                        rename(name);
                        for (_, param) in params {
                            rename(param);
                        }
                    }
                    _ => {}
                }
            }
        });
        syntax::walk_exprs_mut(body, &mut |expr| {
            if let Expr::Name(name) = expr {
                if let Some(new) = renames.get(name) {
                    *name = new.clone();
                }
            }
        });
    }
}

struct Scope {
    receiver: Option<TypeId>,
    types: HashMap<String, Option<String>>,
    declarations: HashMap<String, usize>,
    lambda_parameters: HashSet<String>,
    lambda_locals: HashSet<String>,
}

fn untyped(ty: &str) -> bool {
    matches!(ty, "Value" | "Values" | "Handle16")
}

fn placeholder(name: &str) -> bool {
    ["v", "arg", "capture", "local_", "slot_", "pair", "result_"].into_iter().any(|prefix| {
        name.strip_prefix(prefix).is_some_and(|tail| !tail.is_empty() && tail.bytes().all(|b| b.is_ascii_digit()))
    })
}

fn type_name(ty: &str) -> Option<String> {
    let (base, array) = ty.strip_suffix("[]").map_or((ty, false), |base| (base, true));
    let bare = base.rsplit('.').next()?;
    if untyped(bare)
        || bare.starts_with("Type_")
        || bare.starts_with("Interface_")
        || bare.starts_with("Struct")
        || !native_types::identifier(bare)
    {
        return None;
    }
    let bare = bare.strip_prefix('I').filter(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase())).unwrap_or(bare);
    let Some(first) = bare.chars().next().filter(|ch| ch.is_ascii_uppercase()) else { return None };
    let base = format!("{}{}", first.to_ascii_lowercase(), &bare[1..]);
    if matches!(
        base.as_str(),
        "object"
            | "string"
            | "event"
            | "delegate"
            | "params"
            | "ref"
            | "out"
            | "lock"
            | "class"
            | "struct"
            | "interface"
            | "enum"
            | "default"
            | "base"
            | "this"
    ) {
        return (base == "delegate").then(|| "callback".into());
    }
    Some(if array { format!("{base}Array") } else { base })
}

#[cfg(test)]
#[path = "render_tests.rs"]
mod tests;
