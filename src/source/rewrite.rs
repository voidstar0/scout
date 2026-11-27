//! Member syntax: turns the VM listing's call forms into method calls and field accesses.
//!
//! Each rule replaces one spelling of an operation with another spelling of the same
//! operation; `docs/source-view.md` lists them.

use std::collections::HashMap;
use std::sync::LazyLock;

use regex::Regex;

use crate::roles::TypeId;

use super::globals::{self, Access};
use super::listing::{Function, Tables, Width};
use super::model::{program_scope, program_scope_id, Model, Role};
use super::names::{self, Key};
use super::syntax::{call, member, name, walk_exprs_mut, Expr, Stmt};

static FIELD_MEMBER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^(U64|I64|I32|U32|I16|U16|I8|U8|REF|F32|F64|Bits32|Bits64)_([0-9A-F]+)$").expect("regex")
});
static GLOBAL_SLOT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^Globals_(ThisProgram|[0-9A-F]{8})\.(Store)?Slot(\d+)$").expect("regex"));
static SLOT_NAME: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^Slot\d+$").expect("regex"));

/// One observed use of a field, reported to the class model.
pub struct FieldUse {
    pub owner: TypeId,
    pub offset: u64,
    pub width: Option<Width>,
    pub ty: Option<String>,
}

pub struct Context<'a> {
    pub model: &'a Model<'a>,
    pub tables: &'a Tables,
    pub functions: &'a [Function],
    /// The function being rewritten.
    pub index: usize,
    /// Name of the parameter that is `this`, for an instance method.
    pub this: Option<String>,
    /// Variables with a known object type.
    pub typed: HashMap<String, TypeId>,
    pub views: HashMap<String, String>,
    pub uses: std::cell::RefCell<Vec<FieldUse>>,
    /// Global slots of this program the function reads or writes.
    pub globals: std::cell::RefCell<std::collections::BTreeSet<u32>>,
    pub global_widths: &'a globals::Widths,
    pub partial_globals: std::cell::RefCell<std::collections::BTreeSet<globals::Slot>>,
    /// Variable -> the types it is used as the receiver of a virtual call through.
    pub named_fields: HashMap<(TypeId, String), (TypeId, u64)>,
    pub rendered_types: HashMap<String, Option<TypeId>>,
    pub receivers: std::cell::RefCell<HashMap<String, std::collections::BTreeSet<String>>>,
    pub argument_names: std::cell::RefCell<HashMap<String, Option<String>>>,
}

/// Offset of a `field_NN` member name.
pub fn view_member_offset(field: &str) -> Option<u64> {
    let captures = FIELD_MEMBER.captures(field)?;
    u64::from_str_radix(&captures[2], 16).ok()
}

pub fn field_offset(field: &str) -> Option<u64> {
    u64::from_str_radix(field.strip_prefix("field_")?, 16).ok()
}

pub fn imported_id(callee: &str) -> Option<(u32, u32)> {
    let (scope, method) = callee.split_once('.')?;
    let digits = method.strip_prefix("func_")?;
    if digits.len() != 6 || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    Some((program_scope_id(scope)?, u32::from_str_radix(digits, 16).ok()?))
}

pub fn parse_number(text: &str) -> Option<u64> {
    let digits = text.trim_end_matches(['U', 'L', 'u', 'l']);
    match digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => digits.parse().ok(),
    }
}

/// `Inferred_Name_00ABCD` -> `Name_00ABCD`.
pub fn clean_name(text: &str) -> &str {
    text.strip_prefix("Inferred_").or_else(|| text.strip_prefix("Guessed_")).unwrap_or(text)
}

/// Native names carry their evidence in the name table, not in a prefix.
pub fn clean_native(text: &str) -> &str {
    text.strip_prefix("Guessed_").unwrap_or(text)
}

/// Verified key input cells for these wrappers. See the matching native name rows.
pub(super) fn hash_position(hash: u64) -> Option<usize> {
    match hash {
        0xEB4FCC8E8A932C82 | 0xF65641B2394B19A1 | 0xCF9EA4775A01F6EF | 0x3D69D139C1A6C206 | 0x35AC71F2B30D834B
        | 0x50B831D1E99F53A5 | 0x3E87DBFD88373C07 | 0x2C024B662D58A645 => Some(0),
        0xF812ADA38B08B2CD => Some(1),
        0x889D0264BB249D8D | 0xAD59F6F01770B280 => Some(2),
        _ => None,
    }
}

pub fn native_name<'a>(model: &Model<'a>, tables: &Tables, native: &'a str) -> &'a str {
    let signature = tables.natives.get(native);
    signature
        .and_then(|info| names::hex(&info.hash, Some(16)))
        .and_then(|hash| model.names.get(Key::Native(hash)))
        .or_else(|| {
            let info = signature?;
            let hash = names::hex(&info.hash, Some(16))?;
            super::native_types::BUILTIN.get(hash, info.cells?, info.arity?).map(|row| row.name.as_str())
        })
        .unwrap_or_else(|| clean_native(native))
}

/// Source-view spelling of a listing type name.
pub fn type_text(ctx_model: &Model, tables: &Tables, ty: &str) -> String {
    let (base, suffix) = match ty.find(['[', '?']) {
        Some(at) => ty.split_at(at),
        None => (ty, ""),
    };
    let mapped = match base {
        "VmValue" => "Value".to_string(),
        "VmValues" => "Values".to_string(),
        "PairValues.Pair16" => "Handle16".to_string(),
        _ => match view_type(ctx_model, tables, base) {
            Some(id) => ctx_model.label(id),
            None => base.to_string(),
        },
    };
    format!("{mapped}{suffix}")
}

/// The type a view class (`Object_XXXXXXXX` or a named view) stands for.
pub fn view_type(model: &Model, tables: &Tables, view: &str) -> Option<TypeId> {
    if let Some(found) = tables.views.get(view) {
        if let Some(name) = &found.type_name {
            return model.type_named(name);
        }
    }
    let digits = view.strip_prefix("Object_")?;
    (digits.len() == 8).then(|| model.type_named(digits)).flatten()
}

impl Context<'_> {
    fn class_id(&self) -> Option<TypeId> {
        self.model.methods[self.index].class.map(|index| self.model.classes[index].id)
    }

    pub(super) fn type_of(&self, expr: &Expr) -> Option<TypeId> {
        match expr {
            Expr::Name(text) if text == "this" => self.class_id(),
            Expr::Name(text) => self.typed.get(text).copied(),
            Expr::Cast(label, _) | Expr::New { ty: label, array: false, .. } => {
                self.rendered_types.get(label).copied().flatten()
            }
            _ => None,
        }
    }

    fn field_identity(&self, base: &Expr, field: &str) -> Option<(TypeId, u64)> {
        let ty = self.type_of(base)?;
        if let Some(offset) = field_offset(field) {
            return Some((self.model.field_owner(ty, offset)?, offset));
        }
        self.named_fields.get(&(ty, field.to_string())).copied()
    }

    /// Whether a load or store through `base` reads as a field of an object.
    fn object_base(&self, base: &Expr) -> bool {
        match base {
            Expr::Name(_) | Expr::Index(..) => true,
            Expr::Cast(..) => self.type_of(base).is_some(),
            Expr::Member(_, field) => !field.ends_with("Address") && !field.starts_with("Address_"),
            Expr::Call(callee, _) => {
                !matches!(callee.dotted().as_deref(), Some("Vm.Address" | "byte_offset" | "Vm.Globals"))
            }
            _ => false,
        }
    }

    pub(super) fn field(&mut self, base: Expr, offset: u64, width: Option<Width>) -> Expr {
        if let Some(ty) = self.type_of(&base) {
            if let Some(owner) = self.model.field_owner(ty, offset) {
                self.uses.borrow_mut().push(FieldUse { owner, offset, width, ty: None });
                if let Some(field) = self.model.field_name(owner, offset) {
                    self.named_fields.insert((ty, field.to_string()), (owner, offset));
                    return member(base, field);
                }
            }
        }
        member(base, &format!("field_{offset:02X}"))
    }

    /// The method-call form of a call through a virtual wrapper.
    fn virtual_call(&self, wrapper: &str, method: &str, type_name: &str, slot: u32, args: &mut Vec<Expr>) -> Expr {
        let _ = wrapper;
        let receiver = args.remove(0);
        if let Expr::Name(variable) = &receiver {
            if variable != "this" {
                let label = self.model.label_named(type_name);
                self.receivers.borrow_mut().entry(variable.clone()).or_default().insert(label);
            }
        }
        // The receiver's field is used as this type.
        if let Expr::Member(base, field) = &receiver {
            if let Some((owner, offset)) = self.field_identity(base, field) {
                let label = self.model.label_named(type_name);
                self.uses.borrow_mut().push(FieldUse { owner, offset, width: None, ty: Some(label) });
            }
        }
        let declared = self.model.type_named(type_name);
        let supplied = declared.and_then(|ty| self.model.slot_name(ty, slot)).or_else(|| {
            if declared.is_none() {
                self.model.full_hash(type_name).and_then(|hash| self.model.names.get(Key::Method(hash, slot)))
            } else {
                None
            }
        });
        if let Some(params) = declared.and_then(|ty| self.model.slot_parameters(ty, slot)) {
            self.record_arguments(params, args);
        }
        let name = supplied.map(str::to_string).unwrap_or_else(|| {
            if SLOT_NAME.is_match(method) {
                format!("Slot{slot}")
            } else {
                clean_name(method).to_string()
            }
        });
        // A call on `this` through a type that is not this class or a base of it names the
        // type, because slot numbers are per type.
        let receiver = if receiver.is_name("this") {
            match (declared, self.class_id()) {
                (Some(declared), Some(own)) if self.model.derives(own, declared) => receiver,
                _ => Expr::Cast(self.model.label_named(type_name), Box::new(receiver)),
            }
        } else {
            receiver
        };
        call(member(receiver, &name), std::mem::take(args))
    }

    fn local_call(&self, callee: usize, args: &mut Vec<Expr>) -> Option<Expr> {
        let method = &self.model.methods[callee];
        let instance = usize::from(method.role != Role::Static);
        if let Some(params) = super::typing::table_parameters(self.model, &self.functions[callee], callee) {
            if let Some(arguments) = args.get(instance..) {
                self.record_arguments(params, arguments);
            }
        }
        let caller = &self.model.methods[self.index];
        match method.role {
            Role::Static => {
                let target =
                    if caller.class.is_some() { member(name("Program"), &method.name) } else { name(&method.name) };
                Some(call(target, std::mem::take(args)))
            }
            _ => {
                if args.is_empty() {
                    return None;
                }
                let receiver = args.remove(0);
                // A direct call to the base class's entry is a base call.
                if receiver.is_name("this") {
                    if let (Some(own), Some(pc)) = (self.class_id(), Some(self.functions[callee].pc)) {
                        if let Some(slot) = self.model.base_slot(own, self.model.program, pc) {
                            if self.functions[self.index].pc != pc {
                                return Some(call(
                                    member(name("base"), &self.base_name(own, slot)),
                                    std::mem::take(args),
                                ));
                            }
                        }
                    }
                }
                Some(call(member(receiver, &method.name), std::mem::take(args)))
            }
        }
    }

    fn record_arguments(&self, params: &[String], args: &[Expr]) {
        if params.len() != args.len() {
            return;
        }
        let mut names = self.argument_names.borrow_mut();
        for (param, arg) in params.iter().zip(args) {
            if let Expr::Name(local) = arg {
                names
                    .entry(local.clone())
                    .and_modify(|known| {
                        if known.as_ref() != Some(param) {
                            *known = None;
                        }
                    })
                    .or_insert_with(|| Some(param.clone()));
            }
        }
    }

    fn base_name(&self, own: TypeId, slot: u32) -> String {
        match self.model.meta(own).map(|meta| meta.parent) {
            Some(crate::roles::TypeRef::Script(parent)) => self.model.slot_name(parent, slot),
            _ => None,
        }
        .map(str::to_string)
        .unwrap_or_else(|| format!("Slot{slot}"))
    }

    pub(super) fn hash_literal(&self, value: u32) -> Expr {
        self.model
            .names
            .get(Key::Hash(value))
            .map_or_else(|| Expr::Raw(format!("Hash(0x{value:08X})"), true), |text| Expr::Text(names::quoted(text)))
    }

    fn hash_position(&self, callee: &str) -> Option<usize> {
        let info = self.tables.natives.get(callee.strip_prefix("Natives.")?)?;
        hash_position(names::hex(&info.hash, Some(16))?)
    }

    fn rewrite_call(&mut self, callee: &str, args: &mut Vec<Expr>) -> Option<Expr> {
        if let Some(position) = self.hash_position(callee) {
            if let Some(Expr::Num(literal)) = args.get(position) {
                if let Some(value) = parse_number(literal).and_then(|value| u32::try_from(value).ok()) {
                    args[position] = self.hash_literal(value);
                }
            }
        }
        if let Some(((program, slot), width, access)) = globals::access(callee, args, self.tables) {
            if self.global_widths.get(&(program, slot)) == Some(&width) {
                self.partial_globals.borrow_mut().insert((program, slot));
                let scope = if program == self.model.program {
                    self.globals.borrow_mut().insert(slot);
                    "Program".to_string()
                } else {
                    program_scope(program)
                };
                let target = member(name(&scope), &self.model.global_name(program, slot));
                return Some(match access {
                    Access::Read => target,
                    Access::ReadSigned32 => Expr::Cast("int".to_string(), Box::new(target)),
                    Access::Write(value) => Expr::Assign("=".to_string(), Box::new(target), Box::new(value.clone())),
                });
            }
        }
        if let Some(access) = callee.strip_prefix("load_") {
            if args.len() == 2 && self.object_base(&args[0]) {
                if let Expr::Num(offset) = &args[1] {
                    let offset = parse_number(offset)?;
                    let base = args.remove(0);
                    return Some(self.field(base, offset, Width::of(access)));
                }
            }
            return None;
        }
        if let Some(access) = callee.strip_prefix("store_") {
            if args.len() == 3 && self.object_base(&args[0]) {
                if let Expr::Num(offset) = &args[1] {
                    let offset = parse_number(offset)?;
                    let value = args.pop()?;
                    let base = args.remove(0);
                    let width = Width::of(access);
                    let target = self.field(base, offset, width);
                    // The store keeps only the field's width; the cast records that for the
                    // cleanup, which removes it again.
                    let value = match width {
                        Some(Width::W32) => Expr::Cast("store32".to_string(), Box::new(value)),
                        Some(Width::W16) => Expr::Cast("store16".to_string(), Box::new(value)),
                        Some(Width::W8) => Expr::Cast("store8".to_string(), Box::new(value)),
                        _ => value,
                    };
                    return Some(Expr::Assign("=".to_string(), Box::new(target), Box::new(value)));
                }
            }
            return None;
        }
        if let Some(found) = self.tables.virtuals.get(callee) {
            if !args.is_empty() {
                let (wrapper, method) = callee.rsplit_once('.')?;
                let (type_name, slot) = (found.type_name.clone(), found.slot);
                return Some(self.virtual_call(wrapper, method, &type_name, slot, args));
            }
        }
        if let Some(native) = callee.strip_prefix("Natives.") {
            return Some(call(
                member(name("Native"), native_name(self.model, self.tables, native)),
                std::mem::take(args),
            ));
        }
        if let Some(&index) = self.model.by_name.get(callee) {
            return self.local_call(index, args);
        }
        let wrapper = self.tables.scripts.get(callee).filter(|_| callee.starts_with("Program_"));
        if let Some((program, pc)) = imported_id(callee).or_else(|| wrapper.map(|&(program, pc, _, _)| (program, pc))) {
            if let Some(params) = self.model.names.parameters(Key::Function(program, pc)) {
                self.record_arguments(params, args);
            }
            if args.first().is_some_and(|first| first.is_name("this")) {
                if let Some(own) = self.class_id() {
                    if let Some(slot) = self.model.base_slot(own, program, pc) {
                        args.remove(0);
                        return Some(call(member(name("base"), &self.base_name(own, slot)), std::mem::take(args)));
                    }
                }
            }
            if self.model.names.peek(Key::Function(program, pc)).is_some()
                || crate::names::program_name(program).is_some()
            {
                let function = self.model.imported_function_name(program, pc);
                return Some(call(member(name(&program_scope(program)), &function), std::mem::take(args)));
            }
            return None;
        }
        if let Some((ty, 1)) = self.tables.boxes.get(callee) {
            if args.len() == 1 {
                let label = self.model.label_named(ty);
                let is_value = self
                    .model
                    .type_named(ty)
                    .and_then(|id| self.model.meta(id))
                    .is_some_and(|meta| matches!(meta.parent, crate::roles::TypeRef::Builtin(index) if index != 0));
                if is_value && !label.starts_with("Type_") && !label.starts_with("Interface_") {
                    return Some(Expr::Cast(label, Box::new(args.remove(0))));
                }
            }
        }
        if let Some(view) = callee.strip_suffix(".Create") {
            if args.is_empty() && (self.tables.views.contains_key(view) || view.starts_with("Object_")) {
                let ty = self.rendered_type(view);
                return Some(Expr::New { ty, args: Vec::new(), array: false, init: None });
            }
        }
        if let Some(type_name) = self.tables.allocations.get(callee) {
            let ty = self.model.label_named(type_name);
            self.record_type(&ty, self.model.type_named(type_name));
            let array = callee.starts_with("NewArray.");
            return Some(Expr::New { ty, args: std::mem::take(args), array, init: None });
        }
        if callee == "Builtin_System_Type.GetTypeFromHandle" && args.len() == 1 {
            if let Expr::Num(index) = &args[0] {
                let id = self.model.resolve_index(parse_number(index)? as u32)?;
                return Some(Expr::Raw(format!("typeof({})", self.model.label(id)), true));
            }
        }
        // A 32-bit read inside a by-value slot: offset 0 is the slot's low half.
        if callee == "ValueBytes.I32" && args.len() == 2 {
            if let Expr::Num(offset) = &args[1] {
                let offset = parse_number(offset)?;
                if offset > 4 {
                    return None;
                }
                let cell = args.remove(0);
                let parameter = self.functions[self.index].params.iter().any(|param| cell.is_name(&param.name));
                return Some(if offset == 0 && !parameter {
                    Expr::Cast("int".to_string(), Box::new(cell))
                } else {
                    member(cell, &format!("field_{offset:02X}"))
                });
            }
        }
        if let Some(captures) = GLOBAL_SLOT.captures(callee) {
            if captures.get(2).is_some() && args.len() == 1 {
                let target = self.global(&captures[1], captures[3].parse().ok()?)?;
                return Some(Expr::Assign("=".to_string(), Box::new(target), Box::new(args.remove(0))));
            }
        }
        if callee == "Hash" && args.len() == 1 {
            if let Expr::Num(value) = &args[0] {
                let value = u32::try_from(parse_number(value)?).ok()?;
                let text = self.model.names.get(Key::Hash(value))?;
                return Some(Expr::Text(names::quoted(text)));
            }
        }
        None
    }

    fn global(&self, scope: &str, slot: u32) -> Option<Expr> {
        if scope != "ThisProgram" {
            let program = u32::from_str_radix(scope, 16).ok()?;
            let field = self.model.names.get(Key::Global(program, slot))?;
            return Some(member(name(&program_scope(program)), field));
        }
        self.globals.borrow_mut().insert(slot);
        let field = self.model.global_name(self.model.program, slot);
        if self.model.methods[self.index].class.is_some() || !field.starts_with("global_") {
            Some(member(name("Program"), &field))
        } else {
            Some(name(&field))
        }
    }

    fn rewrite_member(&mut self, object: &Expr, field: &str) -> Option<Expr> {
        if object.is_name("Hashes") {
            let info = self.tables.hashes.get(field)?;
            let low = info.value as u32;
            if info.value == u64::from(low) || info.value == i64::from(low as i32) as u64 {
                if let Some((text, _)) =
                    crate::names::catalog_constant(low).filter(|(text, _)| info.text.as_deref() == Some(*text))
                {
                    return Some(Expr::Text(names::quoted(text)));
                }
            }
            if let Ok(value) = u32::try_from(info.value) {
                if let Some(text) = self.model.names.get(Key::Hash(value)) {
                    return Some(Expr::Text(names::quoted(text)));
                }
            }
            return Some(match &info.text {
                Some(text) => Expr::Text(format!("\"{}\"", text.to_ascii_lowercase())),
                None => Expr::Raw(format!("Hash(0x{:08X})", info.value & 0xFFFF_FFFF), true),
            });
        }
        if let Expr::Name(scope) = object {
            if let Some(scope) = scope.strip_prefix("Globals_") {
                if let Some(slot) = field.strip_prefix("Slot").and_then(|slot| slot.parse().ok()) {
                    return self.global(scope, slot);
                }
            }
        }
        // A named property in the listing still identifies one exact view field.
        if let Some(captures) = FIELD_MEMBER.captures(field) {
            let offset = u64::from_str_radix(&captures[2], 16).ok()?;
            return Some(self.field(object.clone(), offset, Width::of(&captures[1])));
        }
        if let Expr::Name(variable) = object {
            let view = self.views.get(variable)?;
            let (offset, width) = *self.tables.views.get(view)?.members.get(field)?;
            let owner = self.type_of(object).and_then(|ty| self.model.field_owner(ty, offset))?;
            self.model.field_name(owner, offset)?;
            return Some(self.field(object.clone(), offset, Some(width)));
        }
        None
    }

    fn record_type(&mut self, label: &str, id: Option<TypeId>) {
        if let Some(id) = id {
            let known = self.rendered_types.entry(label.to_string()).or_insert(Some(id));
            if *known != Some(id) {
                *known = None;
            }
        }
    }

    fn rendered_type(&mut self, view: &str) -> String {
        let label = type_text(self.model, self.tables, view);
        self.record_type(&label, view_type(self.model, self.tables, view));
        label
    }

    fn is_named_this_field(&self, field: &str) -> bool {
        self.class_id().is_some_and(|id| self.named_fields.contains_key(&(id, field.to_string())))
    }

    fn rewrite_expr(&mut self, expr: &mut Expr) {
        let replacement = match expr {
            Expr::Name(text) if self.this.as_deref() == Some(text.as_str()) => Some(name("this")),
            Expr::Num(text) if text.ends_with("UL") => parse_number(text)
                .and_then(crate::names::field_constant)
                .map(|spelling| call(name("Murmur64"), vec![Expr::Text(names::quoted(spelling))])),
            Expr::Call(callee, args) => match callee.dotted() {
                Some(dotted) => self.rewrite_call(&dotted, args),
                None => None,
            },
            Expr::Member(object, field) => {
                let (object, field) = (object.clone(), field.clone());
                self.rewrite_member(&object, &field)
            }
            Expr::New { ty, .. } => {
                *ty = self.rendered_type(ty);
                None
            }
            Expr::Assign(op, target, value) if op == "=" => {
                // A freshly created object stored in a field types the field.
                if let (Expr::Member(base, field), Expr::New { ty, array: false, .. }) = (&**target, &**value) {
                    if let Some((owner, offset)) = self.field_identity(base, field) {
                        let use_ = FieldUse { owner, offset, width: None, ty: Some(ty.clone()) };
                        self.uses.borrow_mut().push(use_);
                    }
                }
                None
            }
            Expr::Cast(ty, _) => {
                *ty = self.rendered_type(ty);
                None
            }
            _ => None,
        };
        if let Some(replacement) = replacement {
            *expr = replacement;
        }
    }

    /// Collect the object types of parameters and locals declared through a view class.
    fn collect_types(&mut self, body: &[Stmt]) {
        let function = &self.functions[self.index];
        for param in &function.params {
            if let Some(id) = view_type(self.model, self.tables, &param.ty) {
                self.typed.insert(param.name.clone(), id);
                let variable = if self.this.as_deref() == Some(&param.name) { "this" } else { &param.name };
                self.views.insert(variable.to_string(), param.ty.clone());
            }
        }
        fn visit(ctx: &mut Context, stmts: &[Stmt]) {
            for stmt in stmts {
                match stmt {
                    Stmt::Local { ty, name, init, .. } => {
                        let declared = view_type(ctx.model, ctx.tables, ty).map(|id| (id, ty.clone())).or_else(|| {
                            let (callee, args) = init.as_ref()?.as_call()?;
                            let view = callee.strip_suffix(".Create")?;
                            if !args.is_empty() {
                                return None;
                            }
                            Some((view_type(ctx.model, ctx.tables, view)?, view.to_string()))
                        });
                        if let Some((id, view)) = declared {
                            ctx.typed.insert(name.clone(), id);
                            ctx.views.insert(name.clone(), view);
                        }
                    }
                    Stmt::If { then, otherwise, .. } => {
                        visit(ctx, then);
                        if let Some(otherwise) = otherwise {
                            visit(ctx, otherwise);
                        }
                    }
                    Stmt::While { body, .. }
                    | Stmt::DoWhile { body, .. }
                    | Stmt::For { body, .. }
                    | Stmt::Block(body) => visit(ctx, body),
                    Stmt::Switch { sections, .. } => sections.iter().for_each(|s| visit(ctx, &s.body)),
                    _ => {}
                }
            }
        }
        visit(self, body);
    }

    fn bounded_member_arguments(
        &mut self,
        expr: &mut Expr,
        blocked: &std::collections::HashSet<String>,
        modref: &dyn Fn(&str, usize, usize) -> Option<crate::lower::modref::Use>,
    ) {
        use crate::lower::modref::Use;
        let Expr::Call(callee, args) = expr else { return };
        let argc = args.len();
        for (index, argument) in args.iter_mut().enumerate() {
            let Expr::Member(base, address) = argument else { continue };
            let Expr::Name(local) = &**base else { continue };
            if blocked.contains(local) {
                continue;
            }
            let Some(view) = self.views.get(local).and_then(|view| self.tables.views.get(view)) else { continue };
            let Some(offset) = view.addresses.get(address).copied() else { continue };
            let mut at_offset = view.members.values().filter_map(|&(at, width)| (at == offset).then_some(width));
            let Some(width) = at_offset.next() else { continue };
            if !at_offset.all(|other| other == width) {
                continue;
            }
            let bytes = match width {
                Width::W8 => 1,
                Width::W16 => 2,
                Width::W32 | Width::F32 => 4,
                Width::W64 | Width::Ref | Width::F64 => 8,
            };
            if self.object_span(base, address, bytes).is_none() {
                continue;
            }
            let Some(callee) = callee.dotted() else { continue };
            if matches!(modref(&callee, index, argc), Some(Use::Bounded { lo, hi, .. }) if lo >= 0 && hi <= bytes as i64)
            {
                let field = self.field((**base).clone(), offset, Some(width));
                *argument = Expr::Unary("ref".into(), Box::new(field));
            }
        }
    }

    pub fn rewrite(
        &mut self,
        body: &mut Vec<Stmt>,
        modref: &dyn Fn(&str, usize, usize) -> Option<crate::lower::modref::Use>,
    ) {
        self.collect_types(body);
        // An assigned `this` parameter keeps its own variable.
        if let Some(this) = self.this.clone() {
            let mut assigned = false;
            super::syntax::walk_exprs(body, &mut |expr| match expr {
                Expr::Assign(_, target, _) if target.is_name(&this) => assigned = true,
                Expr::Unary(op, inner)
                    if (op == "ref" || op == "out" || op == "++" || op == "--") && inner.is_name(&this) =>
                {
                    assigned = true
                }
                Expr::Postfix(inner, _) if inner.is_name(&this) => assigned = true,
                _ => {}
            });
            if assigned {
                self.this = None;
                body.insert(
                    0,
                    Stmt::Local { ty: "var".to_string(), name: this, init: Some(name("this")), by_ref: false },
                );
            }
        }
        let blocked = if self.views.is_empty() { Default::default() } else { super::cleanup::rebound_names(body) };
        walk_exprs_mut(body, &mut |expr| {
            if !self.views.is_empty() {
                self.bounded_member_arguments(expr, &blocked, modref);
            }
            self.rewrite_expr(expr);
        });
        // Declared types and the implicit `this`.
        fn types(ctx: &Context, stmts: &mut [Stmt]) {
            for stmt in stmts {
                match stmt {
                    Stmt::Local { ty, .. } => *ty = type_text(ctx.model, ctx.tables, ty),
                    Stmt::If { then, otherwise, .. } => {
                        types(ctx, then);
                        if let Some(otherwise) = otherwise {
                            types(ctx, otherwise);
                        }
                    }
                    Stmt::For { init, body, .. } => {
                        if let Some(init) = init {
                            types(ctx, std::slice::from_mut(&mut **init));
                        }
                        types(ctx, body);
                    }
                    Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::Block(body) => types(ctx, body),
                    Stmt::Switch { sections, .. } => sections.iter_mut().for_each(|s| types(ctx, &mut s.body)),
                    _ => {}
                }
            }
        }
        types(self, body);
        walk_exprs_mut(body, &mut |expr| {
            if let Expr::Member(object, field) = expr {
                if object.is_name("this") && !self.is_named_this_field(field) {
                    *expr = name(field);
                }
            }
        });
    }

    pub(super) fn object_span(&self, base: &Expr, address: &str, bytes: u64) -> Option<u64> {
        let Expr::Name(local) = base else { return None };
        let offset = *self.tables.views.get(self.views.get(local)?)?.addresses.get(address)?;
        let ty = self.type_of(base)?;
        let owner = self.model.field_owner(ty, offset)?;
        let last = offset.checked_add(bytes.checked_sub(1)?)?;
        (self.model.field_owner(ty, last) == Some(owner)).then_some(offset)
    }

    pub(super) fn allocation_type(&self, ty: &str) -> Option<TypeId> {
        self.rendered_types.get(ty).copied().flatten()
    }

    /// Run after the temporary pass and while the listing view names are
    /// still available for both a field's base and its packed address.
    pub(super) fn packed_reads(&mut self, body: &mut [Stmt]) {
        walk_exprs_mut(body, &mut |expr| {
            let Expr::Call(callee, args) = expr else { return };
            let [address, Expr::Num(delta)] = args.as_slice() else { return };
            if !callee.is_name("load_u64") {
                return;
            }
            let (base, address) = match address {
                Expr::Member(base, address) => ((**base).clone(), address),
                Expr::Name(address) if address.starts_with("Address_") => (name("this"), address),
                _ => return,
            };
            let Expr::Name(local) = &base else { return };
            let Some(view) = self.views.get(local).and_then(|view| self.tables.views.get(view)) else { return };
            let Some(start) = view.addresses.get(address).copied() else { return };
            let Some(delta) = parse_number(delta) else { return };
            let Some(offset) = start.checked_add(delta) else { return };
            let Some(object) = self.type_of(&base) else { return };
            let Some(owner) = self.model.field_owner(object, offset) else { return };
            if offset % 8 != 0
                || offset.checked_add(7).and_then(|last| self.model.field_owner(object, last)) != Some(owner)
            {
                return;
            }
            let nested = view.spans.get(&start).is_some_and(|size| {
                delta.checked_add(8).is_some_and(|end| end <= *size)
                    && self.model.field_owner(object, start) == Some(owner)
            });
            *expr = if nested {
                member(self.field(base, start, None), &format!("field_{delta:02X}"))
            } else {
                self.field(base, offset, Some(Width::W64))
            };
        });
    }

    pub fn finish(&mut self, body: &mut Vec<Stmt>) {
        if !self.tables.global_addresses.is_empty() {
            walk_exprs_mut(body, &mut |expr| {
                let Expr::Call(callee, args) = expr else { return };
                if !callee.is_name("byte_offset") {
                    return;
                }
                let [address, _] = args.as_mut_slice() else { return };
                let Some((program, slot)) =
                    address.dotted().and_then(|key| self.tables.global_addresses.get(&key).copied())
                else {
                    return;
                };
                let Some(field) = self.model.names.get(Key::Global(program, slot)) else { return };
                let scope = if program == self.model.program {
                    self.globals.borrow_mut().insert(slot);
                    "Program".into()
                } else {
                    program_scope(program)
                };
                *address = call(name("AddressOf"), vec![member(name(&scope), field)]);
            });
        }
        if self.named_fields.is_empty() {
            return;
        }
        let mut locals: std::collections::HashSet<_> =
            self.functions[self.index].params.iter().map(|param| param.name.clone()).collect();
        super::syntax::walk_blocks_mut(body, &mut |block| {
            for stmt in block {
                if let Stmt::Local { name, .. } = stmt {
                    locals.insert(name.clone());
                }
                if let Stmt::For { init: Some(init), .. } = stmt {
                    if let Stmt::Local { name, .. } = &**init {
                        locals.insert(name.clone());
                    }
                }
            }
        });
        walk_exprs_mut(body, &mut |expr| {
            if let Expr::Member(object, field) = expr {
                // Imported fields have no declaration in this file. Keep the receiver visible.
                if object.is_name("this")
                    && !locals.contains(field)
                    && self.class_id().is_some_and(|id| {
                        self.named_fields
                            .get(&(id, field.clone()))
                            .is_some_and(|(owner, _)| self.model.class_of(*owner).is_some())
                    })
                {
                    *expr = name(field);
                }
            }
        });
    }
}

pub fn field_labels(model: &Model) -> HashMap<String, Option<TypeId>> {
    let mut labels = HashMap::new();
    for class in &model.classes {
        let mut id = class.id;
        for _ in 0..64 {
            let Some(meta) = model.meta(id) else { break };
            let label = model.label(id);
            let entry = labels.entry(label).or_insert(Some(id));
            if *entry != Some(id) {
                *entry = None;
            }
            let crate::roles::TypeRef::Script(parent) = meta.parent else { break };
            id = parent;
        }
    }
    labels
}

/// Resolve fields reached through another field's unique observed receiver
/// type. Their types are available only after visiting all method bodies.
pub fn nested_field_names(
    model: &Model,
    body: &mut Vec<Stmt>,
    class: usize,
    function: &Function,
    labels: &HashMap<String, Option<TypeId>>,
) {
    let mut locals: std::collections::HashSet<_> = function.params.iter().map(|param| param.name.clone()).collect();
    super::syntax::walk_blocks_mut(body, &mut |block| {
        for stmt in block {
            let stmt = match stmt {
                Stmt::For { init: Some(init), .. } => &**init,
                other => other,
            };
            if let Stmt::Local { name, .. } = stmt {
                locals.insert(name.clone());
            }
        }
    });
    let own = model.classes[class].id;
    walk_exprs_mut(body, &mut |expr| {
        let Expr::Member(receiver, field) = expr else { return };
        let Some(offset) = field_offset(field) else { return };
        let Some(ty) = nested_receiver(model, receiver, own, &locals, labels) else { return };
        let declaring = model.field_owner(ty, offset).or_else(|| {
            if model.is_interface(ty) {
                return None;
            }
            let mut covering = model
                .classes
                .iter()
                .filter(|child| {
                    child.id != ty && child.kind == super::model::ClassKind::Class && model.derives(child.id, ty)
                })
                .filter_map(|child| model.field_owner(child.id, offset));
            let first = covering.next()?;
            covering.next().is_none().then_some(first)
        });
        if let Some(label) = declaring.and_then(|owner| model.field_name(owner, offset)) {
            *field = label.to_string();
        }
    });
}

fn nested_receiver(
    model: &Model,
    expr: &Expr,
    own: TypeId,
    locals: &std::collections::HashSet<String>,
    labels: &HashMap<String, Option<TypeId>>,
) -> Option<TypeId> {
    let (receiver, field) = match expr {
        Expr::Name(field) if !locals.contains(field) && field != "this" => (own, field),
        Expr::Member(base, field) if base.is_name("this") => (own, field),
        Expr::Member(base, field) => (nested_receiver(model, base, own, locals, labels)?, field),
        _ => return None,
    };
    let mut candidates = model.classes.iter().filter(|class| model.derives(receiver, class.id)).flat_map(|class| {
        class.fields.iter().filter(move |(offset, _)| {
            model.field_owner(receiver, **offset) == Some(class.id)
                && model
                    .field_name(class.id, **offset)
                    .map_or_else(|| field_offset(field) == Some(**offset), |name| name == field)
        })
    });
    let (_, found) = candidates.next()?;
    if candidates.next().is_some() || found.types.len() != 1 {
        return None;
    }
    labels.get(found.types.first()?).copied().flatten()
}
