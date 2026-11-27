use std::collections::{HashMap, HashSet};
use std::io::{self, Write};

use crate::instruction::Instruction;
use crate::lower::modref::Use;
use crate::roles::{RoleIndex, TypeId, TypeRef};

use super::super::{
    has_raw,
    listing::{Function, Listing, Tables, Width},
    model::Model,
    native_types, rewrite,
    syntax::{self, Expr, Stmt},
    Program, SourceNames,
};
use super::graph::{script_type, Graph, Key, Node, NUMBER, ONE, RESULT, ZERO};

pub(super) fn primitive(ty: &str) -> bool {
    matches!(
        ty,
        "bool"
            | "byte"
            | "sbyte"
            | "ushort"
            | "short"
            | "int"
            | "uint"
            | "long"
            | "ulong"
            | "float"
            | "double"
            | "string"
            | "HashString"
            | "Delegate"
    )
}

pub(super) fn hierarchy(graph: &mut Graph, model: &Model, id: TypeId) {
    let mut current = id;
    for _ in 0..64 {
        let Some(meta) = model.meta(current) else { break };
        let ty = script_type(meta.name_hash);
        for mapping in &meta.interfaces {
            if let TypeRef::Script(interface) = mapping.interface {
                if let Some(hash) = model.name_hash(interface) {
                    graph.interface(&ty, &script_type(hash));
                }
            }
        }
        let TypeRef::Script(parent) = meta.parent else { break };
        let Some(hash) = model.name_hash(parent) else { break };
        graph.base(&ty, &script_type(hash));
        if parent == current {
            break;
        }
        current = parent;
    }
}

pub(super) fn cell_width(ty: Width) -> usize {
    match ty {
        Width::W8 => 1,
        Width::W16 => 2,
        Width::W32 | Width::F32 => 4,
        Width::W64 | Width::Ref | Width::F64 => 8,
    }
}

fn access_type(access: &str) -> Option<&'static str> {
    Some(match access {
        "u8" => "byte",
        "i8" => "sbyte",
        "u16" => "ushort",
        "i16" => "short",
        "u32" | "bits32" => "uint",
        "i32" => "int",
        "i64" => "long",
        "f32" => "float",
        "f64" => "double",
        _ => return None,
    })
}

fn literal(value: &str) -> Option<u32> {
    rewrite::parse_number(value).map(|n| match n {
        0 => ZERO,
        1 => ONE,
        _ => NUMBER,
    })
}

fn hash_operand(expr: &Expr) -> &Expr {
    match expr.as_call() {
        Some((callee, [operand])) if matches!(callee.as_str(), "as_i32" | "as_u32" | "as_i64" | "as_u64") => operand,
        _ => expr,
    }
}

fn declarations(body: &mut Vec<Stmt>, mut visit: impl FnMut(&str, &str, Option<&Expr>, bool)) {
    syntax::walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let stmt = if let Stmt::For { init: Some(init), .. } = stmt { &**init } else { stmt };
            if let Stmt::Local { ty, name, init, by_ref } = stmt {
                visit(name, ty, init.as_ref(), *by_ref);
            }
        }
    });
}

#[derive(Default)]
pub(super) struct Views {
    members: HashMap<TypeId, HashMap<String, Option<(u64, Width)>>>,
    addresses: HashSet<(TypeId, String)>,
}

impl Views {
    pub(super) fn new(model: &Model, tables: &Tables) -> Self {
        let mut views = Self::default();
        for (name, view) in &tables.views {
            let Some(id) = rewrite::view_type(model, tables, name) else { continue };
            let members = views.members.entry(id).or_default();
            for (name, &access) in &view.members {
                members
                    .entry(name.clone())
                    .and_modify(|previous| {
                        if *previous != Some(access) {
                            *previous = None;
                        }
                    })
                    .or_insert(Some(access));
            }
            views.addresses.extend(view.addresses.keys().map(|name| (id, name.clone())));
        }
        views
    }
}

pub(super) struct Collector<'a, 'g> {
    pub(super) graph: &'g mut Graph,
    model: &'a Model<'a>,
    tables: &'a Tables,
    functions: &'a [Function],
    views: &'a Views,
    modref: &'a dyn Fn(u32, u32, usize, usize) -> Option<Use>,
    bindings: HashMap<String, Option<Node>>,
    /// Layouts known independently of this function's value-flow graph.
    layouts: HashMap<String, TypeId>,
    constants: HashMap<String, Node>,
    pairs: HashSet<String>,
}

impl<'a, 'g> Collector<'a, 'g> {
    pub(super) fn new(
        graph: &'g mut Graph,
        model: &'a Model<'a>,
        tables: &'a Tables,
        functions: &'a [Function],
        views: &'a Views,
        modref: &'a dyn Fn(u32, u32, usize, usize) -> Option<Use>,
    ) -> Self {
        Self {
            graph,
            model,
            tables,
            functions,
            views,
            modref,
            bindings: HashMap::new(),
            layouts: HashMap::new(),
            constants: HashMap::new(),
            pairs: HashSet::new(),
        }
    }

    fn new_binding(&mut self, name: &str, node: Node) {
        self.bindings.entry(name.into()).and_modify(|entry| *entry = None).or_insert(Some(node));
    }

    pub(super) fn binding(&self, name: &str) -> Option<Node> {
        self.bindings.get(name).copied().flatten()
    }

    pub(super) fn seeded_layouts(&mut self, layouts: &HashMap<String, TypeId>) {
        self.layouts.extend(layouts.iter().map(|(name, id)| (name.clone(), *id)));
    }

    pub(super) fn bindings(&self) -> impl Iterator<Item = (&str, Node)> + '_ {
        self.bindings.iter().filter_map(|(name, node)| Some((name.as_str(), (*node)?)))
    }

    fn constant(&mut self, ty: &str) -> Node {
        if let Some(&node) = self.constants.get(ty) {
            return node;
        }
        let node = self.graph.node();
        self.graph.observed(node, ty);
        self.constants.insert(ty.into(), node);
        node
    }

    fn hash_type(&mut self, name: &str, array: bool) -> Option<String> {
        let id = self.model.type_named(name);
        if let Some(id) = id {
            hierarchy(self.graph, self.model, id);
        }
        let hash = self.model.full_hash(name).or_else(|| self.model.name_hash(id?))?;
        let ty = script_type(hash);
        Some(if array { format!("{ty}[]") } else { ty })
    }

    fn declared_type(&mut self, ty: &str) -> Option<String> {
        if primitive(ty) {
            return Some(ty.into());
        }
        let id = rewrite::view_type(self.model, self.tables, ty)?;
        hierarchy(self.graph, self.model, id);
        Some(script_type(self.model.name_hash(id)?))
    }

    fn layout(&self, expr: &Expr) -> Option<TypeId> {
        match expr {
            Expr::Name(name) => self.layouts.get(name).copied(),
            Expr::Cast(ty, _) => rewrite::view_type(self.model, self.tables, ty),
            _ => {
                let (callee, _) = expr.as_call()?;
                callee
                    .strip_suffix(".Create")
                    .and_then(|view| rewrite::view_type(self.model, self.tables, view))
                    .or_else(|| {
                        if !callee.starts_with("NewObject.") {
                            return None;
                        }
                        self.model.type_named(self.tables.allocations.get(&callee)?)
                    })
            }
        }
    }

    fn field(&mut self, base: &Expr, offset: u64, width: usize) -> Option<Node> {
        let ty = self.layout(base)?;
        let owner = self.model.field_owner(ty, offset)?;
        if self.model.field_owner(ty, offset.checked_add(width as u64 - 1)?) != Some(owner) {
            return None;
        }
        Some(self.graph.key(Key::Field(self.model.name_hash(owner)?, offset, width)))
    }

    fn member(&mut self, base: &Expr, field: &str) -> Option<Node> {
        let ty = self.layout(base)?;
        let width = field.split_once('_').and_then(|(access, _)| Width::of(access));
        let (offset, width) = width
            .and_then(|width| Some((rewrite::view_member_offset(field)?, width)))
            .or_else(|| self.views.members.get(&ty)?.get(field).copied().flatten())?;
        let node = self.field(base, offset, cell_width(width))?;
        if let Some(ty) = match width {
            Width::F32 => Some("float"),
            Width::F64 => Some("double"),
            _ => None,
        } {
            self.graph.require(node, ty);
        }
        Some(node)
    }

    fn global(&mut self, name: &str, store: bool) -> Option<Node> {
        let (program, slot) = name.strip_prefix("Globals_")?.split_once('.')?;
        let program =
            if program == "ThisProgram" { self.model.program } else { u32::from_str_radix(program, 16).ok()? };
        let slot = if store { slot.strip_prefix("StoreSlot")? } else { slot.strip_prefix("Slot")? };
        let slot = slot.parse().ok()?;
        self.tables.full_globals.contains(&(program, slot)).then(|| self.graph.key(Key::Global(program, slot)))
    }

    fn binding_name(&self, expr: &Expr) -> Option<Node> {
        let Expr::Name(name) = expr else { return None };
        self.binding(name)
    }

    fn place(&mut self, expr: &Expr) -> Option<Node> {
        match expr {
            Expr::Name(name) => self.binding(name),
            Expr::Member(base, field) => self.member(base, field).or_else(|| self.global(&expr.dotted()?, false)),
            _ => None,
        }
    }

    fn addressed(&mut self, expr: &Expr) -> Option<Node> {
        if let Expr::Unary(op, target) = expr {
            return matches!(op.as_str(), "out" | "ref").then(|| self.place(target)).flatten();
        }
        let location = self.tables.global_addresses.get(&expr.dotted()?)?;
        self.tables.full_globals.contains(location).then(|| self.graph.key(Key::Global(location.0, location.1)))
    }

    fn is_address(&self, expr: &Expr) -> bool {
        matches!(expr, Expr::Unary(op, _) if op == "ref" || op == "out")
            || expr.as_call().is_some_and(|(callee, _)| matches!(callee.as_str(), "Vm.Address" | "byte_offset"))
            || expr.dotted().is_some_and(|name| self.tables.global_addresses.contains_key(&name))
            || matches!(expr, Expr::Member(base, field) if self.layout(base).is_some_and(|ty|
                self.views.addresses.contains(&(ty, field.clone()))))
    }

    fn direct(&self, callee: &str, arity: usize) -> Option<(u32, u32, Option<usize>)> {
        if let Some(&index) = self.model.by_name.get(callee) {
            let func = &self.functions[index];
            return (func.params.len() == arity).then_some((self.model.program, func.pc, None));
        }
        let (program, pc, params, cells) = *self.tables.scripts.get(callee)?;
        (params == arity).then_some((program, pc, Some(cells)))
    }

    fn callback(&mut self, program: u32, pc: u32, target: &Expr) {
        let Some(index) = (program == self.model.program).then(|| self.model.by_pc.get(&pc)).flatten() else { return };
        let arity = self.functions[*index].params.len();
        if arity > 0 {
            let receiver = self.graph.key(Key::Function(program, pc, arity, 0));
            self.flow(target, receiver, false);
        }
    }

    fn pair_capture(&self, expr: &Expr) -> Option<()> {
        let (callee, [value]) = expr.as_call()? else { return None };
        if callee != "PairValues.Capture" {
            return None;
        }
        let (callee, args) = value.as_call()?;
        let width = callee
            .strip_prefix("Natives.")
            .and_then(|name| self.tables.natives.get(name)?.cells)
            .or_else(|| {
                self.tables.virtuals.get(&callee).filter(|info| info.arity == args.len()).map(|info| info.cells)
            })
            .or_else(|| self.direct(&callee, args.len())?.2)?;
        (width == 2).then_some(())
    }

    fn pair_words(&self, words: &[Expr]) -> Option<Node> {
        let [Expr::Member(a, first), Expr::Member(b, second)] = words else { return None };
        let Expr::Name(name) = &**a else { return None };
        if a != b || first != "Word0" || second != "Word1" || !self.pairs.contains(name) {
            return None;
        }
        self.binding(name)
    }

    fn call(&mut self, callee: &str, args: &[Expr], effects: bool) -> Option<Node> {
        if let Some(view) = callee.strip_suffix(".Create").filter(|_| args.is_empty()) {
            if let Some(ty) = self.declared_type(view) {
                return Some(self.constant(&ty));
            }
        }
        if let Some(ty) = self.tables.allocations.get(callee) {
            let ty = self.hash_type(ty, callee.starts_with("NewArray."))?;
            return Some(self.constant(&ty));
        }
        if let Some((ty, cells)) = self.tables.boxes.get(callee).filter(|(_, cells)| *cells == args.len()) {
            let _ = cells;
            let ty = self.hash_type(ty, false)?;
            return Some(self.constant(&ty));
        }
        if let Some((program, pc)) = self.tables.bindings.get(callee) {
            if let [target] = args {
                if effects {
                    self.callback(*program, *pc, target);
                }
                return Some(self.constant("Delegate"));
            }
        }
        if let ("Builtin_System_Delegate.Ctor", [_, target, handle]) = (callee, args) {
            if effects {
                if let Some((callee, [Expr::Num(program), Expr::Num(pc)])) = handle.as_call() {
                    if callee == "Vm.Function" {
                        if let Some((program, pc)) = rewrite::parse_number(program).zip(rewrite::parse_number(pc)) {
                            if let (Ok(program), Ok(pc)) = (u32::try_from(program), u32::try_from(pc)) {
                                self.callback(program, pc, target);
                            }
                        }
                    }
                }
            }
            return None;
        }
        if let Some(virtual_info) = self.tables.virtuals.get(callee).filter(|info| info.arity == args.len()) {
            let ty = self.hash_type(&virtual_info.type_name, false)?;
            let declared = self.model.type_named(&virtual_info.type_name);
            let owner = declared
                .and_then(|id| self.model.slot_declaring(id, virtual_info.slot))
                .and_then(|id| self.model.name_hash(id))
                .or_else(|| self.model.full_hash(&virtual_info.type_name))?;
            if effects {
                if let Some(receiver) = self.value(&args[0]) {
                    self.graph.require(receiver, &ty);
                }
                for (i, arg) in args.iter().enumerate().skip(1) {
                    let parameter = self.graph.key(Key::Slot(owner, virtual_info.slot, args.len(), i));
                    self.flow(arg, parameter, false);
                }
            }
            let result = self.graph.key(Key::Slot(owner, virtual_info.slot, args.len(), RESULT));
            self.graph.cells(result, virtual_info.cells);
            return Some(result);
        }
        if let Some((program, pc, returns)) = self.direct(callee, args.len()) {
            if effects {
                for (i, arg) in args.iter().enumerate() {
                    let parameter = self.graph.key(Key::Function(program, pc, args.len(), i));
                    if self.is_address(arg) {
                        if let Some(Use::Bounded { lo: 0, hi, reads: _, writes: _ }) =
                            (self.modref)(program, pc, i, args.len())
                        {
                            if (1..=32).contains(&hi) {
                                self.graph.pointer(parameter, hi as usize);
                            }
                        }
                        // A pointer is a different VM value from its pointee.
                        continue;
                    }
                    self.flow(arg, parameter, false);
                }
            }
            let result = self.graph.key(Key::Function(program, pc, args.len(), RESULT));
            if let Some(returns) = returns {
                self.graph.cells(result, returns);
            }
            return Some(result);
        }
        if let Some(info) = callee.strip_prefix("Natives.").and_then(|name| self.tables.natives.get(name)) {
            let hash = rewrite::parse_number(&info.hash)?;
            let signature = native_types::BUILTIN.get(hash, info.cells?, args.len())?;
            if effects {
                let mut words = args;
                for parameter in &signature.parameters {
                    let (current, remaining) = words.split_at(parameter.cells);
                    words = remaining;
                    if matches!(parameter.ty.as_str(), "Value" | "Values") {
                        continue;
                    }
                    if parameter.mode.is_some() {
                        if let Some(pointee) = self.addressed(&current[0]) {
                            self.graph.require(pointee, &parameter.ty);
                        }
                    } else if let Some(node) =
                        if let [arg] = current { self.value(arg) } else { self.pair_words(current) }
                    {
                        self.graph.require(node, &parameter.ty);
                    }
                }
            }
            if !matches!(signature.result.as_str(), "void" | "Value" | "Values") {
                return Some(self.constant(&signature.result));
            }
        }
        if let Some(access) = callee.strip_prefix("load_").or_else(|| callee.strip_prefix("store_")) {
            if let [base, Expr::Num(offset), value @ ..] = args {
                if effects {
                    if let Expr::Name(name) = base {
                        if let Some(node) = self.binding(name) {
                            self.graph.address(node);
                        }
                    }
                }
                let node = self.field(base, rewrite::parse_number(offset)?, cell_width(Width::of(access)?));
                if let Some(node) = node {
                    if let [value] = value {
                        if effects {
                            self.flow(value, node, true);
                        }
                    }
                    if matches!(access, "f32" | "f64") {
                        self.graph.require(node, access_type(access)?);
                    }
                    return Some(node);
                }
                if value.is_empty() {
                    return access_type(access).map(|ty| self.constant(ty));
                }
            }
        }
        if effects {
            if let [value] = args {
                if let Some(node) = self.global(callee, true) {
                    self.flow(value, node, true);
                }
            }
        }
        if let Some(access) = callee.strip_prefix("as_") {
            if args.len() == 1 {
                return access_type(access).map(|ty| self.constant(ty));
            }
        }
        match callee {
            "Float32Bits" if args.len() == 1 => Some(self.constant("float")),
            "Float64Bits" if args.len() == 1 => Some(self.constant("double")),
            _ => None,
        }
    }

    fn value(&mut self, expr: &Expr) -> Option<Node> {
        if let Some(node) = self.place(expr) {
            return Some(node);
        }
        match expr {
            Expr::Call(_, args) if self.pair_capture(expr).is_some() => self.value(&args[0]),
            Expr::Call(callee, args) => self.call(&callee.dotted()?, args, false),
            Expr::Member(_, _) if self.tables.hashes.contains_key(&expr.dotted()?) => Some(self.constant("HashString")),
            Expr::Name(value) if matches!(value.as_str(), "true" | "false") => Some(self.constant("bool")),
            Expr::Text(value) if value.starts_with('"') => Some(self.constant("string")),
            Expr::Num(value) if literal(value).is_none() && !value.starts_with("0x") && value.ends_with(['f', 'F']) => {
                Some(self.constant("float"))
            }
            Expr::Cast(ty, _) => {
                let ty = self.declared_type(ty)?;
                Some(self.constant(&ty))
            }
            Expr::New { ty, array: false, args, init: None } if ty == "VmValues" => self.pair_words(args),
            Expr::New { ty, array: true, .. } if primitive(ty) => Some(self.constant(&format!("{ty}[]"))),
            Expr::Unchecked(inner) | Expr::NamedArg(_, inner) => self.value(inner),
            Expr::Unary(op, _) if op == "!" => Some(self.constant("bool")),
            Expr::Binary(op, _, _) if matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||") => {
                Some(self.constant("bool"))
            }
            Expr::Binary(op, left, right)
                if matches!(op.as_str(), "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>") =>
            {
                // A projection on an operand determines the expression's type. Bare cell arithmetic has no signedness.
                let projected = |value: &Expr| {
                    let (callee, args) = value.as_call()?;
                    (args.len() == 1).then(|| access_type(callee.strip_prefix("as_")?)).flatten()
                };
                let left_ty = projected(left);
                let right_ty = projected(right);
                let ty = match (left_ty, right_ty) {
                    (Some(a), Some(b)) if a == b => a,
                    (Some(a), None) if matches!(&**right, Expr::Num(n) if literal(n).is_some()) => a,
                    (None, Some(b)) if matches!(&**left, Expr::Num(n) if literal(n).is_some()) => b,
                    _ => return None,
                };
                Some(self.constant(ty))
            }
            _ => None,
        }
    }

    fn flow(&mut self, value: &Expr, target: Node, complete: bool) {
        match value {
            Expr::Num(value) if literal(value).is_some() => self.graph.literal(target, literal(value).unwrap()),
            Expr::Name(value) if value == "null" => self.graph.literal(target, ZERO),
            Expr::Name(value) if value == "default" => {}
            Expr::Unary(op, expr) if op == "-" && matches!(&**expr, Expr::Num(n) if literal(n).is_some()) => {
                self.graph.literal(target, NUMBER)
            }
            Expr::Ternary(_, left, right) => {
                self.flow(left, target, complete);
                self.flow(right, target, complete);
            }
            _ => {
                if let Some(node) = self.value(value) {
                    // Shared literal/typed-expression nodes carry forward evidence only.
                    if self.constants.values().any(|&constant| constant == node) {
                        let ty =
                            self.constants.iter().find_map(|(ty, &constant)| (constant == node).then_some(ty)).unwrap();
                        self.graph.observed(target, ty);
                    } else {
                        self.graph.edge(node, target);
                    }
                } else if complete {
                    self.graph.conflict(target);
                }
            }
        }
    }

    pub(super) fn function(&mut self, function: &Function, body: &mut Vec<Stmt>, returns: Node) {
        let arity = function.params.len();
        for (i, parameter) in function.params.iter().enumerate() {
            let node = self.graph.key(Key::Function(self.model.program, function.pc, arity, i));
            self.new_binding(&parameter.name, node);
            if let Some(ty) = self.declared_type(&parameter.ty) {
                self.graph.observed(node, &ty);
            }
            if let Some(id) = rewrite::view_type(self.model, self.tables, &parameter.ty) {
                self.layouts.insert(parameter.name.clone(), id);
            }
        }
        let rebound = super::super::cleanup::rebound_names(body);
        declarations(body, |name, ty, init, by_ref| {
            let node = self.graph.node();
            self.new_binding(name, node);
            if let Some(id) = rewrite::view_type(self.model, self.tables, ty).or_else(|| self.layout(init?)) {
                if !by_ref && !rebound.contains(name) {
                    self.layouts.insert(name.into(), id);
                }
            }
            if let Some(ty) = self.declared_type(ty) {
                self.graph.observed(node, &ty);
            }
            if by_ref {
                self.graph.conflict(node);
            } else if !rebound.contains(name) && init.is_some_and(|expr| self.pair_capture(expr).is_some()) {
                self.pairs.insert(name.into());
            }
        });
        // Resolve stable view copies independent of declaration order.
        let max_passes = 8;
        for _ in 0..max_passes {
            let count = self.layouts.len();
            declarations(body, |name, _, init, by_ref| {
                if !by_ref
                    && !rebound.contains(name)
                    && self.binding(name).is_some()
                    && !self.layouts.contains_key(name)
                {
                    if let Some(layout) = init.and_then(|init| self.layout(init)) {
                        self.layouts.insert(name.into(), layout);
                    }
                }
            });
            if self.layouts.len() == count {
                break;
            }
        }
        self.layouts.retain(|name, _| self.bindings.get(name).is_some_and(Option::is_some) && !rebound.contains(name));
        for name in &rebound {
            if let Some(node) = self.binding(name) {
                self.graph.block_backward(node);
            }
        }

        declarations(body, |name, _, init, by_ref| {
            if !by_ref {
                if let (Some(node), Some(init)) = (self.binding(name), init) {
                    self.flow(init, node, true);
                }
            }
        });
        syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Return(Some(value)) = stmt {
                    self.flow(value, returns, true);
                } else if let Stmt::Switch { subject, sections } = stmt {
                    let mut hashes = false;
                    let compatible = sections.iter().flat_map(|section| section.labels.iter().flatten()).all(|label| {
                        if label.dotted().is_some_and(|key| self.tables.hashes.contains_key(&key)) {
                            hashes = true;
                            true
                        } else {
                            matches!(label, Expr::Num(value) if literal(value).is_some())
                        }
                    });
                    if compatible && hashes {
                        if let Some(node) = self.place(hash_operand(subject)) {
                            self.graph.require(node, "HashString");
                        }
                    }
                }
            }
        });
        syntax::walk_exprs(body, &mut |expr| {
            if let Some((callee, args)) = expr.as_call() {
                self.call(&callee, args, true);
            }
            if let Expr::Assign(op, target, value) = expr {
                if let Some(target) = self.place(target) {
                    if op == "=" {
                        self.flow(value, target, true);
                    } else {
                        self.graph.conflict(target);
                    }
                }
            }
            if let Expr::Binary(op, left, right) = expr {
                if matches!(op.as_str(), "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^") {
                    for operand in [left, right] {
                        if let Some((callee, [value])) = operand.as_call() {
                            let ty = match callee.as_str() {
                                "as_i32" => "int",
                                "as_u32" => "uint",
                                _ => continue,
                            };
                            if let Some(node) = self.binding_name(value) {
                                self.graph.require(node, ty);
                            }
                        }
                    }
                }
                if matches!(op.as_str(), "==" | "!=") {
                    for (value, hash) in [(left, right), (right, left)] {
                        if hash.dotted().is_some_and(|key| self.tables.hashes.contains_key(&key)) {
                            if let Some(node) = self.place(hash_operand(value)) {
                                self.graph.require(node, "HashString");
                            }
                        }
                    }
                }
            }
        });
        for name in super::super::cleanup::addressed_names(body) {
            if let Some(node) = self.binding(&name) {
                self.graph.conflict(node);
            }
        }
    }
}

fn slots(model: &Model, class: TypeId, slot: u32) -> HashSet<(u64, u32)> {
    let mut found = HashSet::new();
    if let Some(owner) = model.slot_declaring(class, slot).and_then(|id| model.name_hash(id)) {
        found.insert((owner, slot));
    }
    if let Some(meta) = model.meta(class) {
        for map in &meta.interfaces {
            let (TypeRef::Script(interface), Some(relative)) = (map.interface, slot.checked_sub(map.slot_offset))
            else {
                continue;
            };
            if let Some(meta) = model.meta(interface) {
                if relative < meta.methods.len() as u32 {
                    found.insert((meta.name_hash, relative));
                }
            }
        }
    }
    found
}

pub(super) fn program(
    listing: Listing,
    program: &Program,
    roles: &RoleIndex,
    scripts: &HashMap<(u64, u64), crate::analysis::Signature>,
    instructions: &[Instruction],
    modref: &dyn Fn(u32, u32, usize, usize) -> Option<Use>,
    out: &mut impl Write,
) -> io::Result<()> {
    let mut graph = Graph::new();
    let names = SourceNames::default();
    let model = Model::new(program, roles, &listing.functions, &names);
    let tables = super::super::listing::tables(&listing);
    let views = Views::new(&model, &tables);
    let starts = crate::analysis::entry_points(program, instructions);
    let signatures = crate::analysis::signatures(instructions, &starts);
    // Link all local table entries, including imported implementations installed by a local type.
    for class in &model.classes {
        hierarchy(&mut graph, &model, class.id);
        let Some(meta) = model.meta(class.id) else { continue };
        for (slot, handle) in meta.methods.iter().enumerate() {
            let Some(target) = handle.plain_target().filter(|_| !handle.is_builtin() && !handle.is_abstract()) else {
                continue;
            };
            let signature = if target.program == model.program {
                signatures.get(&target.pc).copied()
            } else {
                scripts.get(&(u64::from(target.program), u64::from(target.pc))).copied()
            };
            let Some(signature) = signature else { continue };
            let arity = signature.arguments as usize;
            if arity == 0 || arity >= RESULT {
                continue;
            }
            for (owner, slot) in slots(&model, class.id, slot as u32) {
                for i in (1..arity).chain(std::iter::once(RESULT)) {
                    let concrete = graph.key(Key::Function(target.program, target.pc, arity, i));
                    let family = graph.key(Key::Slot(owner, slot, arity, i));
                    if i == RESULT {
                        graph.cells(family, signature.returns as usize);
                    }
                    graph.edge(concrete, family);
                    graph.edge(family, concrete);
                }
            }
        }
    }
    for (index, function) in listing.functions.iter().enumerate() {
        let arity = function.params.len();
        let returns = graph.key(Key::Function(model.program, function.pc, arity, RESULT));
        graph.declared(returns);
        if let Some(signature) = signatures.get(&function.pc) {
            graph.cells(returns, signature.returns as usize);
        }
        if let Some(class) = model.methods[index].class.map(|index| &model.classes[index]) {
            if class.kind == super::super::model::ClassKind::Class
                && !function.params.is_empty()
                && model.methods[index].also.is_empty()
            {
                if let Some(hash) = model.name_hash(class.id) {
                    let receiver = graph.key(Key::Function(model.program, function.pc, arity, 0));
                    graph.require(receiver, &script_type(hash));
                }
            }
        }
        if let Some(mut body) = syntax::parse_body(&function.body).filter(|body| !has_raw(body)) {
            let mut layouts = HashMap::new();
            for (pos, parameter) in function.params.iter().enumerate() {
                let from_database = || {
                    let row = super::database::BUILTIN.get(super::database::function_key(&model, function, pos))?;
                    if row.pointee > 0 {
                        return None;
                    }
                    super::database::type_id(&model, row.ty)
                };
                let from_role = || {
                    let method = &model.methods[index];
                    (pos == 0 && method.also.is_empty()).then_some(())?;
                    Some(model.classes[method.class?].id)
                };
                if let Some(id) = from_role().or_else(from_database).filter(|id| {
                    model.meta(*id).is_some_and(|meta| !matches!(meta.parent, TypeRef::None | TypeRef::Builtin(1..)))
                }) {
                    layouts.insert(parameter.name.clone(), id);
                }
            }
            let mut collector = Collector::new(&mut graph, &model, &tables, &listing.functions, &views, modref);
            collector.seeded_layouts(&layouts);
            collector.function(function, &mut body, returns);
        } else {
            graph.conflict(returns);
        }
    }
    graph.write_summary(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::listing::{HashInfo, Param};

    #[test]
    fn a_named_hash_switch_types_its_subject_through_the_projection() {
        let roles = RoleIndex::default();
        let names = SourceNames::default();
        let function = Function {
            pc: 0,
            comments: vec![],
            name: "func_000000".into(),
            ret: "void".into(),
            params: vec![Param { ty: "VmValue".into(), name: "arg0".into() }],
            lines: vec![],
            body: String::new(),
        };
        let functions = [function];
        let model = Model::from_parts(1, vec![], vec![], &roles, &functions, &names);
        let mut tables = Tables::default();
        tables.hashes.insert("Hashes.mission".into(), HashInfo { value: 1, text: Some("mission".into()) });
        let views = Views::new(&model, &tables);
        for (other, expected) in [("0xCAFEU", Some("HashString")), ("Other.Type", None)] {
            let mut body = syntax::parse_body(&format!(
                "switch (as_u32(arg0))\n{{\ncase Hashes.mission:\ncase {other}:\nbreak;\n}}\n"
            ))
            .unwrap();
            let mut graph = Graph::new();
            let result = graph.key(Key::Function(1, 0, 1, RESULT));
            Collector::new(&mut graph, &model, &tables, &functions, &views, &|_, _, _, _| None).function(
                &functions[0],
                &mut body,
                result,
            );
            graph.solve();
            let arg = graph.key(Key::Function(1, 0, 1, 0));
            assert_eq!(graph.resolved(arg), expected);
        }
    }
}
