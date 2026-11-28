//! The class model: local types with their base class and interfaces, and the class each
//! function belongs to. Everything here comes from the program's type table (parent index,
//! interface map, method table) through `roles::Metadata`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::LazyLock;

use crate::program::Program;
use crate::roles::{Metadata, RoleIndex, TypeId, TypeMetadata, TypeRef};

use super::listing::{Function, Width};
use super::names::{Key, Names, SourceNames};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClassKind {
    Class,
    Struct,
    Interface,
}

#[derive(Clone, Debug, Default)]
pub struct Field {
    pub widths: BTreeSet<Width>,
    /// Type labels the field's value was used or created as.
    pub types: BTreeSet<String>,
    /// A primitive type proven by the operations in the source view.
    pub inferred: Option<&'static str>,
}

#[derive(Clone, Debug)]
pub struct Class {
    pub id: TypeId,
    pub label: String,
    pub kind: ClassKind,
    pub parent: TypeRef,
    /// Interfaces this type adds to its base class: (interface, first slot).
    pub interfaces: Vec<(TypeId, u32)>,
    /// Byte size of the instance data (after the 8-byte object header for classes).
    pub size: u64,
    pub method_count: usize,
    pub fields: BTreeMap<u64, Field>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Role {
    /// A function of no class.
    Static,
    /// Non-virtual instance method.
    Instance,
    /// New virtual slot of its class.
    Virtual { slot: u32 },
    /// Replaces the base class's entry at this slot.
    Override { slot: u32 },
    /// New slot that implements slot `method` of an interface.
    Interface { slot: u32, interface: TypeId, method: u32 },
}

#[derive(Clone, Debug)]
pub struct Method {
    /// Index into `Model::classes`, if the function belongs to a class.
    pub class: Option<usize>,
    pub role: Role,
    /// Name in the source view.
    pub name: String,
    /// Other types whose method table holds this function without inheriting it from `class`.
    pub also: Vec<(TypeId, u32)>,
}

pub struct Model<'a> {
    pub program: u32,
    pub roles: &'a RoleIndex,
    pub names: Names<'a>,
    /// This program's own types, which need not be part of the linked index.
    local: HashMap<TypeId, TypeMetadata>,
    pub classes: Vec<Class>,
    pub script_class: Option<usize>,
    inherited_field_rows: HashMap<(TypeId, u64), Option<Key>>,
    inherited_method_rows: HashMap<(TypeId, u32), Option<Key>>,
    by_id: HashMap<TypeId, usize>,
    /// First 32 bits of a type name hash -> the types carrying it.
    by_prefix: HashMap<u32, Vec<TypeId>>,
    /// Full 64-bit type name hash -> preferred TypeId (local classes first, then `by_prefix` order).
    by_hash: HashMap<u64, TypeId>,
    /// One entry per listing function, in listing order.
    pub methods: Vec<Method>,
    /// Listing function name -> index.
    pub by_name: HashMap<String, usize>,
    pub by_pc: HashMap<u32, usize>,
    /// Type index ranges of the imports: (first, end, providing program).
    imports: Vec<(u32, u32, u32)>,
    type_count: u32,
}

/// Accepts method table entries that are plain (0) or carry the struct-receiver flag (1).
fn entry_pc(meta: &TypeMetadata, slot: usize, program: u32) -> Option<u32> {
    let handle = meta.methods.get(slot)?;
    let target = handle.target?;
    (handle.flags <= 1 && !handle.is_builtin() && !handle.is_abstract() && target.program == program)
        .then_some(target.pc)
}

impl<'a> Model<'a> {
    pub fn new(program: &Program, roles: &'a RoleIndex, functions: &[Function], names: &'a SourceNames) -> Self {
        let types: Vec<TypeMetadata> = Metadata::parse(program).ok().map(|m| m.types).unwrap_or_default();
        let imports = program.imports.iter().skip(1).map(|i| (i.type_start, i.type_end, i.program_id)).collect();
        Self::from_parts(program.identifier, types, imports, roles, functions, names)
    }

    /// Build the model from this program's type records and import ranges.
    pub fn from_parts(
        identifier: u32,
        types: Vec<TypeMetadata>,
        imports: Vec<(u32, u32, u32)>,
        roles: &'a RoleIndex,
        functions: &[Function],
        names: &'a SourceNames,
    ) -> Self {
        let mut by_prefix: HashMap<u32, Vec<TypeId>> = HashMap::new();
        for meta in roles.metadata.values() {
            for ty in &meta.types {
                by_prefix.entry((ty.name_hash >> 32) as u32).or_default().push(ty.id);
            }
        }
        for ty in &types {
            let entry = by_prefix.entry((ty.name_hash >> 32) as u32).or_default();
            if !entry.contains(&ty.id) {
                entry.insert(0, ty.id);
            }
        }
        let mut model = Model {
            program: identifier,
            roles,
            names: Names::new(names),
            local: types.iter().map(|ty| (ty.id, ty.clone())).collect(),
            classes: Vec::new(),
            script_class: None,
            inherited_field_rows: HashMap::new(),
            inherited_method_rows: HashMap::new(),
            by_id: HashMap::new(),
            by_prefix,
            by_hash: HashMap::new(),
            methods: Vec::new(),
            by_name: HashMap::new(),
            by_pc: HashMap::new(),
            imports,
            type_count: types.len() as u32,
        };
        for ty in &types {
            let kind = match ty.parent {
                TypeRef::None => ClassKind::Interface,
                TypeRef::Builtin(index) if index != 0 => ClassKind::Struct,
                _ => ClassKind::Class,
            };
            let inherited: Vec<(TypeRef, u32)> = match ty.parent {
                TypeRef::Script(parent) => model
                    .meta(parent)
                    .map(|p| p.interfaces.iter().map(|m| (m.interface, m.slot_offset)).collect())
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            let interfaces = ty
                .interfaces
                .iter()
                .filter(|mapping| !inherited.contains(&(mapping.interface, mapping.slot_offset)))
                .filter_map(|mapping| match mapping.interface {
                    TypeRef::Script(id) if model.is_interface(id) => Some((id, mapping.slot_offset)),
                    _ => None,
                })
                .collect();
            model.by_id.insert(ty.id, model.classes.len());
            model.classes.push(Class {
                id: ty.id,
                label: String::new(),
                kind,
                parent: ty.parent,
                interfaces,
                size: u64::from(ty.size),
                method_count: ty.methods.len(),
                fields: BTreeMap::new(),
            });
        }
        for i in 0..model.classes.len() {
            model.classes[i].label =
                model.meta(model.classes[i].id).map(|meta| model.label_of(meta)).unwrap_or_default();
        }
        // Populate O(1) 64-bit hash lookup matching `type_named` precedence:
        // local `classes` in order first, then `by_prefix` candidates in order.
        let mut by_hash: HashMap<u64, TypeId> = HashMap::new();
        for class in &model.classes {
            if let Some(hash) = model.name_hash(class.id) {
                by_hash.entry(hash).or_insert(class.id);
            }
        }
        for candidates in model.by_prefix.values() {
            for &id in candidates {
                if let Some(hash) = model.name_hash(id) {
                    by_hash.entry(hash).or_insert(id);
                }
            }
        }
        model.by_hash = by_hash;

        model.index_inherited_members();

        // Which types list each function in their method table.
        let mut holders: HashMap<u32, Vec<(TypeId, u32)>> = HashMap::new();
        for ty in &types {
            for slot in 0..ty.methods.len() {
                if let Some(pc) = entry_pc(ty, slot, identifier) {
                    holders.entry(pc).or_default().push((ty.id, slot as u32));
                }
            }
        }
        for (index, function) in functions.iter().enumerate() {
            model.by_name.insert(function.name.clone(), index);
            model.by_pc.insert(function.pc, index);
            let mut method = Method { class: None, role: Role::Static, name: String::new(), also: Vec::new() };
            if let Some(held) = holders.get(&function.pc) {
                // The declaring type is the one every other holder derives from.
                let declaring = held
                    .iter()
                    .copied()
                    .find(|(candidate, _)| held.iter().all(|(other, _)| model.derives(*other, *candidate)))
                    .unwrap_or(held[0]);
                method.also = held.iter().copied().filter(|(other, _)| !model.derives(*other, declaring.0)).collect();
                let (owner, slot) = declaring;
                let meta = &model.local[&owner];
                let parent_slots = match meta.parent {
                    TypeRef::Script(parent) => model.meta(parent).map_or(0, |p| p.methods.len()),
                    _ => 0,
                };
                method.class = model.by_id.get(&owner).copied();
                method.role = if (slot as usize) < parent_slots {
                    Role::Override { slot }
                } else if let Some((interface, first)) = model.classes[method.class.unwrap()]
                    .interfaces
                    .iter()
                    .copied()
                    .filter(|(interface, first)| {
                        let count = model.meta(*interface).map_or(0, |m| m.methods.len()) as u32;
                        slot >= *first && slot < first + count
                    })
                    .max_by_key(|(_, first)| *first)
                {
                    Role::Interface { slot, interface, method: slot - first }
                } else {
                    Role::Virtual { slot }
                };
            }
            model.methods.push(method);
        }
        model
    }

    pub(super) fn name_script_class(&mut self, text: Option<&str>) {
        let Some(text) =
            crate::names::program_name(self.program).or(text).or_else(|| self.names.get(Key::Hash(self.program)))
        else {
            return;
        };
        let mut bytes = text.bytes();
        if !bytes.next().is_some_and(|byte| byte.is_ascii_alphabetic())
            || !bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            || crate::names::joaat(text.as_bytes()) != self.program
        {
            return;
        }
        let script_class = self.classes.iter().enumerate().filter(|(_, class)| {
            let mut ty = class.parent;
            for _ in 0..64 {
                let TypeRef::Script(parent) = ty else { break };
                let Some(base) = self.meta(parent) else { break };
                if matches!(base.name_hash, 0x752610ECA5D5315D | 0xF1E26D10D82CEB48) {
                    return class.kind == ClassKind::Class;
                }
                ty = base.parent;
            }
            false
        });
        let mut candidates = script_class.map(|(index, _)| index);
        let Some(index) = candidates.next() else { return };
        if candidates.next().is_some() || !self.classes[index].label.starts_with("Type_") {
            return;
        }
        let mut label = text.to_string();
        label[..1].make_ascii_uppercase();
        if self.classes.iter().any(|class| class.label == label) {
            return;
        }
        self.classes[index].label = label;
        self.script_class = Some(index);
    }

    pub fn is_interface(&self, id: TypeId) -> bool {
        self.meta(id).is_some_and(|meta| meta.parent == TypeRef::None)
    }

    pub fn meta(&self, id: TypeId) -> Option<&TypeMetadata> {
        self.local.get(&id).or_else(|| self.roles.type_metadata(id))
    }

    /// The type a type-table index of this program refers to.
    pub fn resolve_index(&self, index: u32) -> Option<TypeId> {
        if index < self.type_count {
            return Some(TypeId { program: self.program, index });
        }
        self.imports
            .iter()
            .find(|(start, end, _)| (*start..*end).contains(&index))
            .map(|(start, _, program)| TypeId { program: *program, index: index - start })
    }

    /// Interface methods implemented by local classes: interface -> slot -> implementing function.
    pub fn implementers(&self, interface: TypeId) -> BTreeMap<u32, usize> {
        let mut found = BTreeMap::new();
        for (index, method) in self.methods.iter().enumerate() {
            if let Role::Interface { interface: implemented, method: slot, .. } = method.role {
                if implemented == interface {
                    found.entry(slot).or_insert(index);
                }
            }
        }
        found
    }

    pub fn class_of(&self, id: TypeId) -> Option<usize> {
        self.by_id.get(&id).copied()
    }

    /// Source-view name of a type.
    pub fn label(&self, id: TypeId) -> String {
        if let Some(&index) = self.by_id.get(&id) {
            return self.classes[index].label.clone();
        }
        match self.meta(id) {
            Some(meta) => self.label_of(meta),
            None => format!("Type_{:08X}_{}", id.program, id.index),
        }
    }

    pub fn label_ref(&self, ty: TypeRef) -> Option<String> {
        match ty {
            TypeRef::Script(id) => Some(self.label(id)),
            _ => None,
        }
    }

    /// The type a VM type name (`type_<16 hex>`) or its 8-digit short form refers to.
    pub fn type_named(&self, name: &str) -> Option<TypeId> {
        let digits = name.strip_prefix("type_").unwrap_or(name);
        if digits.len() == 16 {
            let hash = u64::from_str_radix(digits, 16).ok()?;
            return self.by_hash.get(&hash).copied();
        }
        if digits.len() != 8 {
            return None;
        }
        let prefix = u32::from_str_radix(digits, 16).ok()?;
        let candidates = self.by_prefix.get(&prefix)?;
        let first = *candidates.first()?;
        candidates.iter().all(|id| self.name_hash(*id) == self.name_hash(first)).then_some(first)
    }

    pub fn type_by_hash(&self, hash: u64) -> Option<TypeId> {
        self.by_hash.get(&hash).copied()
    }

    pub fn label_by_hash(&self, hash: u64) -> String {
        match self.by_hash.get(&hash).copied() {
            Some(id) => self.label(id),
            None => {
                if let Some(name) = self.names.get(Key::Type(hash)) {
                    return name.to_string();
                }
                format!("Type_{:08X}", (hash >> 32) as u32)
            }
        }
    }

    pub fn name_hash(&self, id: TypeId) -> Option<u64> {
        self.meta(id).map(|meta| meta.name_hash)
    }

    /// Source-view label for a VM type name; names that are not hashes are returned as they are.
    pub fn label_named(&self, name: &str) -> String {
        let digits = name.strip_prefix("type_").unwrap_or(name);
        let is_hash = (digits.len() == 16 || digits.len() == 8) && digits.bytes().all(|b| b.is_ascii_hexdigit());
        if !is_hash || (!name.starts_with("type_") && digits.len() != 8) {
            return name.to_string();
        }
        match self.type_named(name) {
            Some(id) => self.label(id),
            None => {
                if let Some(name) = self.full_hash(name).and_then(|hash| self.names.get(Key::Type(hash))) {
                    return name.to_string();
                }
                format!("Type_{}", &digits[..8])
            }
        }
    }

    pub fn full_hash(&self, name: &str) -> Option<u64> {
        let digits = name.strip_prefix("type_")?;
        (digits.len() == 16).then(|| u64::from_str_radix(digits, 16).ok()).flatten()
    }

    /// The type that introduced a vtable slot.
    pub fn slot_declaring(&self, receiver: TypeId, slot: u32) -> Option<TypeId> {
        let mut declaring = receiver;
        for _ in 0..64 {
            let meta = self.meta(declaring)?;
            let TypeRef::Script(parent) = meta.parent else { break };
            let Some(base) = self.meta(parent) else { break };
            if slot as usize >= base.methods.len() {
                break;
            }
            declaring = parent;
        }
        Some(declaring)
    }

    fn interface_keys(&self, receiver: TypeId, slot: u32) -> impl Iterator<Item = Key> + '_ {
        self.meta(receiver).into_iter().flat_map(|meta| &meta.interfaces).filter_map(move |mapping| {
            let TypeRef::Script(interface) = mapping.interface else { return None };
            let number = slot.checked_sub(mapping.slot_offset)?;
            let interface = self.meta(interface)?;
            (interface.parent == TypeRef::None && (number as usize) < interface.methods.len())
                .then_some(Key::Method(interface.name_hash, number))
        })
    }

    /// Interface rows also name the class slot implementing that interface's method.
    pub fn slot_name(&self, receiver: TypeId, slot: u32) -> Option<&'a str> {
        let owner = self.slot_declaring(receiver, slot)?;
        self.names
            .unique(self.interface_keys(owner, slot))
            .or_else(|| self.names.get(Key::Method(self.name_hash(owner)?, slot)))
            .or_else(|| self.names.get(self.inherited_method_rows.get(&(owner, slot)).copied().flatten()?))
    }

    pub fn slot_parameters(&self, receiver: TypeId, slot: u32) -> Option<&'a [String]> {
        let owner = self.slot_declaring(receiver, slot)?;
        let mut interface = self.interface_keys(owner, slot).filter_map(|key| self.names.parameters(key));
        if let Some(first) = interface.next() {
            return interface.all(|params| params == first).then_some(first);
        }
        self.names.parameters(Key::Method(self.name_hash(owner)?, slot))
    }

    fn index_inherited_members(&mut self) {
        fn observe<K: Eq + std::hash::Hash>(
            seen: &mut HashMap<K, Option<Key>>,
            identity: K,
            row: Key,
            agrees: impl FnOnce(Key) -> bool,
        ) {
            seen.entry(identity)
                .and_modify(|old| {
                    if let Some(prior) = *old {
                        *old = agrees(prior).then_some(prior.min(row));
                    }
                })
                .or_insert(Some(row));
        }

        let mut fields = HashMap::new();
        let mut methods = HashMap::new();
        for (key, label) in self.names.member_rows() {
            let hash = match key {
                Key::Field(hash, _) | Key::Method(hash, _) => hash,
                _ => continue,
            };
            let Some(candidates) = self.by_prefix.get(&((hash >> 32) as u32)) else { continue };
            for &receiver in candidates {
                let Some(meta) = self.meta(receiver).filter(|meta| meta.name_hash == hash) else { continue };
                match key {
                    Key::Field(_, offset) => {
                        if let Some(owner) = self.field_owner(receiver, offset).filter(|owner| *owner != receiver) {
                            observe(&mut fields, (owner, offset), key, |old| self.names.peek(old) == Some(label));
                        }
                    }
                    Key::Method(_, slot) if (slot as usize) < meta.methods.len() => {
                        if let Some(owner) = self.slot_declaring(receiver, slot).filter(|owner| *owner != receiver) {
                            observe(&mut methods, (owner, slot), key, |old| self.names.peek(old) == Some(label));
                        }
                    }
                    _ => {}
                }
            }
        }
        self.inherited_field_rows = fields;
        self.inherited_method_rows = methods;
    }

    pub fn field_name(&self, owner: TypeId, offset: u64) -> Option<&'a str> {
        self.names
            .get(Key::Field(self.name_hash(owner)?, offset))
            .or_else(|| self.names.get(self.inherited_field_rows.get(&(owner, offset)).copied().flatten()?))
    }

    pub fn global_name(&self, program: u32, slot: u32) -> String {
        self.names.get(Key::Global(program, slot)).map(str::to_string).unwrap_or_else(|| format!("global_{slot}"))
    }

    pub fn imported_function_name(&self, program: u32, pc: u32) -> String {
        self.names.get(Key::Function(program, pc)).map(str::to_string).unwrap_or_else(|| format!("func_{pc:06X}"))
    }

    pub fn verified_type_name(&self, id: TypeId) -> Option<&'static str> {
        let meta = self.meta(id)?;
        crate::type_names::script_lookup(meta.name_hash, meta.name_hash32)
    }

    fn label_of(&self, meta: &TypeMetadata) -> String {
        if self.verified_type_name(meta.id).is_some() {
            return VERIFIED_LABELS.internal[&meta.name_hash].clone();
        }
        if let Some(name) = self.names.get(Key::Type(meta.name_hash)) {
            return name.to_string();
        }
        legacy_label(meta)
    }

    pub fn derives(&self, mut ty: TypeId, ancestor: TypeId) -> bool {
        for _ in 0..64 {
            if ty == ancestor {
                return true;
            }
            match self.meta(ty).map(|meta| meta.parent) {
                Some(TypeRef::Script(parent)) => ty = parent,
                _ => return false,
            }
        }
        false
    }

    /// The class in `ty`'s chain that declares the field at `offset`: the most basic one whose
    /// instance data reaches it.
    pub fn field_owner(&self, ty: TypeId, offset: u64) -> Option<TypeId> {
        let mut owner = None;
        let mut current = ty;
        for _ in 0..64 {
            let Some(meta) = self.meta(current) else { break };
            let header = if matches!(meta.parent, TypeRef::Builtin(index) if index != 0) { 0 } else { 8 };
            if (header..header + u64::from(meta.size)).contains(&offset) {
                owner = Some(current);
            }
            match meta.parent {
                TypeRef::Script(parent) => current = parent,
                _ => break,
            }
        }
        owner
    }

    /// The slot of `ty`'s base class whose entry is the function `(program, pc)`, when unique.
    pub fn base_slot(&self, ty: TypeId, program: u32, pc: u32) -> Option<u32> {
        let TypeRef::Script(parent) = self.meta(ty)?.parent else { return None };
        let meta = self.meta(parent)?;
        let mut slots = meta.methods.iter().enumerate().filter(|(_, handle)| {
            handle.target.is_some_and(|t| t.program == program && t.pc == pc) && !handle.is_builtin()
        });
        let first = slots.next()?.0 as u32;
        slots.next().is_none().then_some(first)
    }
}

fn legacy_label(meta: &TypeMetadata) -> String {
    if let Some(name) = crate::type_names::legacy_lookup(meta.name_hash, meta.name_hash32) {
        if name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return name.to_string();
        }
    }
    let prefix = if meta.parent == TypeRef::None { "Interface" } else { "Type" };
    format!("{prefix}_{:08X}", meta.name_hash >> 32)
}

struct ProgramScopes {
    labels: HashMap<u32, String>,
    programs: HashMap<String, u32>,
}

static PROGRAM_SCOPES: LazyLock<ProgramScopes> = LazyLock::new(|| {
    let mut labels = HashMap::new();
    let mut programs = HashMap::new();
    for (program, name) in crate::names::program_names() {
        let label = format!("Program_{}", crate::lower::source::identifier(name).trim_start_matches('@'));
        // Catalog labels must remain invertible and distinct from numeric placeholders.
        assert!(programs.insert(label.clone(), program).is_none(), "duplicate program scope {label}");
        labels.insert(program, label);
    }
    ProgramScopes { labels, programs }
});

pub(super) fn program_scope(program: u32) -> String {
    PROGRAM_SCOPES.labels.get(&program).cloned().unwrap_or_else(|| format!("Program_{program:08X}"))
}

pub(super) fn program_scope_id(scope: &str) -> Option<u32> {
    PROGRAM_SCOPES.programs.get(scope).copied().or_else(|| {
        let digits = scope.strip_prefix("Program_")?;
        (digits.len() == 8).then(|| u32::from_str_radix(digits, 16).ok()).flatten()
    })
}

/// Remove namespace and nesting qualifiers at this level while recursively shortening
/// the arguments of a closed generic. Empty angle brackets in compiler-generated
/// identifiers are part of the identifier itself.
fn type_separators(name: &str) -> impl Iterator<Item = usize> + '_ {
    let mut depth = 0;
    name.char_indices().filter_map(move |(i, ch)| {
        match ch {
            '<' => depth += 1,
            '>' => depth -= 1,
            '.' | '+' if depth == 0 => return Some(i),
            _ => {}
        }
        None
    })
}

pub(super) fn compiler_generated_type(full: &str) -> bool {
    let start = type_separators(full).last().map_or(0, |sep| sep + 1);
    full[start..].starts_with('<')
}

fn short_type(name: &str) -> String {
    let mut depth = 0;
    let mut start = 0;
    let mut arguments = None;
    for (i, ch) in name.char_indices() {
        match ch {
            '<' => {
                if depth == 0 {
                    arguments = Some(i);
                }
                depth += 1;
            }
            '>' => depth -= 1,
            '.' | '+' if depth == 0 => {
                start = i + 1;
                arguments = None;
            }
            _ => {}
        }
    }
    let generic = arguments.filter(|&i| i > start && name.ends_with('>') && i + 2 < name.len());
    let base = &name[start..generic.unwrap_or(name.len())];
    let (base, arity) =
        base.rsplit_once('`').and_then(|(base, arity)| Some((base, arity.parse::<usize>().ok()?))).unwrap_or((base, 0));
    let mut label = match base {
        "<>c" => "LambdaCache".to_string(),
        base if base.starts_with("<>c__DisplayClass") => {
            crate::lower::source::identifier(base.trim_start_matches("<>c__"))
        }
        base if base.starts_with('<') => {
            if let Some((method, _)) = base[1..].split_once(">d__") {
                format!("{}StateMachine", crate::lower::source::identifier(method))
            } else {
                crate::lower::source::identifier(base)
            }
        }
        _ => crate::lower::source::identifier(base),
    };
    if let Some(open) = generic {
        label.push('<');
        let mut first = open + 1;
        let last = name.len() - 1;
        depth = 0;
        for (i, ch) in name[..last].char_indices().filter(|(i, _)| *i > open) {
            match ch {
                '<' => depth += 1,
                '>' => depth -= 1,
                ',' if depth == 0 => {
                    label.push_str(&short_type(name[first..i].trim()));
                    label.push_str(", ");
                    first = i + 1;
                }
                _ => {}
            }
        }
        label.push_str(&short_type(name[first..last].trim()));
        label.push('>');
    } else if arity != 0 {
        label.push_str(&format!("<{}>", (1..=arity).map(|i| format!("T{i}")).collect::<Vec<_>>().join(", ")));
    }
    label
}

fn disambiguate(labels: &mut HashMap<u64, String>) {
    let mut counts = HashMap::new();
    for label in labels.values() {
        *counts.entry(label.clone()).or_insert(0) += 1;
    }
    for (&hash, label) in labels {
        if counts[label] > 1 {
            let suffix = label.find('<').unwrap_or(label.len());
            label.insert_str(suffix, &format!("_{hash:016X}"));
        }
    }
}

struct VerifiedLabels {
    internal: HashMap<u64, String>,
    collisions: HashMap<String, (String, &'static str)>,
}

static VERIFIED_LABELS: LazyLock<VerifiedLabels> = LazyLock::new(|| {
    let names: HashMap<_, _> = crate::type_names::script_names().collect();
    let mut internal: HashMap<_, _> = names.iter().map(|(&hash, name)| (hash, short_type(name))).collect();
    disambiguate(&mut internal);
    let collisions = internal
        .iter()
        .filter_map(|(&hash, label)| {
            let base = label.split('<').next()?;
            base.ends_with(&format!("_{hash:016X}"))
                .then(|| (base.to_string(), (short_type(names[&hash]), names[&hash])))
        })
        .collect();
    VerifiedLabels { internal, collisions }
});

fn qualifiers(full: &str) -> impl Iterator<Item = String> {
    let mut segments = Vec::new();
    let mut first = 0;
    for sep in type_separators(full) {
        segments.push(short_type(&full[first..sep]));
        first = sep + 1;
    }
    (0..segments.len()).rev().map(move |start| segments[start..].join("."))
}

/// Internal labels stay unambiguous while the analysis works with imported types. The
/// output only needs to disambiguate labels that survived rendering.
pub(super) fn shorten_labels(text: String) -> String {
    static TOKEN: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(
            r#"//[^\n]*|/\*(?s:.*?)\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|(?:@|\b)[A-Za-z_][A-Za-z_0-9]*_[0-9A-F]{16}\b"#,
        )
        .expect("source token pattern")
    });
    let mut groups = HashMap::<&str, BTreeSet<&str>>::new();
    for token in TOKEN.find_iter(&text) {
        let token = token.as_str();
        if let Some((short, _)) = VERIFIED_LABELS.collisions.get(token) {
            groups.entry(short).or_default().insert(token);
        }
    }
    let mut replacements = HashMap::new();
    for (short, group) in groups {
        let base = short.split('<').next().expect("short type");
        if group.len() == 1 {
            replacements.insert(*group.first().unwrap(), base.to_string());
            continue;
        }
        let mut counts = HashMap::new();
        for &token in &group {
            for qualifier in qualifiers(VERIFIED_LABELS.collisions[token].1) {
                *counts.entry(qualifier).or_insert(0) += 1;
            }
        }
        for token in group {
            if let Some(qualifier) = qualifiers(VERIFIED_LABELS.collisions[token].1).find(|q| counts[q] == 1) {
                replacements.insert(token, format!("{qualifier}.{base}"));
            }
        }
    }
    if replacements.is_empty() {
        return text;
    }
    let mut rendered = String::with_capacity(text.len());
    let mut start = 0;
    for token in TOKEN.find_iter(&text) {
        if let Some(replacement) = replacements.get(token.as_str()) {
            rendered.push_str(&text[start..token.start()]);
            rendered.push_str(replacement);
            start = token.end();
        }
    }
    rendered.push_str(&text[start..]);
    rendered
}

pub(super) fn unqualified_label(label: &str) -> &str {
    let base = label.split('<').next().unwrap_or(label);
    VERIFIED_LABELS.collisions.get(base).map_or(label, |(short, _)| short)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rendered_type_collisions_use_only_referenced_identities() {
        let single = "new GateButtons_DE519137366AF219(); // GateButtons_261799CCDD6FC1E9";
        assert_eq!(shorten_labels(single.to_string()), "new GateButtons(); // GateButtons_261799CCDD6FC1E9");
        let both = format!("{single}\nnew GateButtons_261799CCDD6FC1E9();");
        assert_eq!(
            shorten_labels(both),
            "new SharedVignettes.GateButtons(); // GateButtons_261799CCDD6FC1E9\nnew CarWash.GateButtons();"
        );
        assert_eq!(short_type("Example.Factory+<CreateAsync>d__1"), "CreateAsyncStateMachine");
    }

    #[test]
    fn source_type_labels_shorten_nested_generics_and_disambiguate() {
        assert_eq!(
            short_type("RSGS.World.OpenWorldEventStage`1<RSGS.Story.CouchLoader>"),
            "OpenWorldEventStage<CouchLoader>"
        );
        assert_eq!(
            short_type("NS.Outer+<>c__DisplayClass2_1`1<A.List`1<B.Item>, C.Key>"),
            "DisplayClass2_1<List<Item>, Key>"
        );
        let mut labels = [(1, "Stage<CouchLoader>".into()), (2, "Stage<CouchLoader>".into())].into();
        disambiguate(&mut labels);
        assert_eq!(labels[&1], "Stage_0000000000000001<CouchLoader>");
        assert_eq!(labels[&2], "Stage_0000000000000002<CouchLoader>");
    }
}
