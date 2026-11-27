//! Type layout, builtin/native/import resolution, vtable construction, and global/static allocation.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use crate::analysis::Signature;
use crate::builtins;
use crate::compile::encode::{ExportSpec, FuncId, ImportSpec, InterfaceEntry, TypeDescSpec, VTableEntry};
use crate::compile::pe_cli::{
    AttrArg, CliAssembly, CustomAttrData, CustomAttrParent, MemberRefParent, MethodDefOrRef, MethodSig, SigType,
    TypeDefOrRef,
};
use crate::error::{bail, Error, Result};
use crate::names::joaat;
use crate::program::Program;
use crate::roles::Metadata;
use crate::symbols::BUILTIN_TYPE_BASE;

/// Primitive value kinds corresponding to exact v0x6F operand/storage widths.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrimKind {
    Bool,
    I8,
    U8,
    I16,
    U16,
    Char,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
    IntPtr,
    UIntPtr,
}

impl PrimKind {
    pub fn size(self) -> u16 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 | Self::Char => 2,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 | Self::IntPtr | Self::UIntPtr => 8,
        }
    }

    pub fn align(self) -> u16 {
        self.size()
    }

    pub fn builtin_index(self) -> u8 {
        match self {
            Self::I8 => 7,
            Self::U8 => 8,
            Self::I16 => 9,
            Self::U16 => 10,
            Self::I32 => 11,
            Self::U32 => 12,
            Self::I64 => 13,
            Self::U64 => 14,
            Self::F32 => 15,
            Self::F64 => 16,
            Self::Bool => 17,
            Self::Char => 18,
            Self::IntPtr => 13,
            Self::UIntPtr => 14,
        }
    }

    pub fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    pub fn is_64bit(self) -> bool {
        matches!(self, Self::I64 | Self::U64 | Self::F64 | Self::IntPtr | Self::UIntPtr)
    }

    pub fn is_unsigned(self) -> bool {
        matches!(self, Self::Bool | Self::U8 | Self::U16 | Self::Char | Self::U32 | Self::U64 | Self::UIntPtr)
    }
}

/// Resolved VM representation of a .NET type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VmType {
    Void,
    Prim(PrimKind),
    String,
    Object,
    Delegate,
    Array(Box<VmType>),
    ByRef(Box<VmType>),
    Ptr(Box<VmType>),
    BuiltinValue { index: u8, size: u16, align: u16 },
    BuiltinRef { index: u8 },
    LocalStruct { td: u32, type_idx: u32, size: u16, align: u16, enum_prim: Option<PrimKind> },
    LocalClass { td: u32, type_idx: u32 },
    LocalInterface { td: u32, type_idx: u32 },
    Imported { global_type_idx: u32, is_value: bool, size: u16, align: u16 },
}

impl VmType {
    /// Number of 8-byte VM evaluation stack / local / parameter slots occupied by a value of this type.
    pub fn slots(&self) -> u64 {
        match self {
            Self::Void => 0,
            Self::Prim(_)
            | Self::String
            | Self::Object
            | Self::Delegate
            | Self::Array(_)
            | Self::ByRef(_)
            | Self::Ptr(_)
            | Self::BuiltinRef { .. }
            | Self::LocalClass { .. }
            | Self::LocalInterface { .. } => 1,
            Self::BuiltinValue { size, .. } => u64::from(*size).div_ceil(8).max(1),
            Self::LocalStruct { size, .. } => u64::from(*size).div_ceil(8).max(1),
            Self::Imported { is_value: false, .. } => 1,
            Self::Imported { is_value: true, size, .. } => u64::from(*size).div_ceil(8).max(1),
        }
    }

    /// Byte size when stored as a field inside an object, struct, or static/global frame.
    pub fn storage_size(&self) -> u16 {
        match self {
            Self::Void => 0,
            Self::Prim(p) => p.size(),
            Self::String
            | Self::Object
            | Self::Delegate
            | Self::Array(_)
            | Self::ByRef(_)
            | Self::Ptr(_)
            | Self::BuiltinRef { .. }
            | Self::LocalClass { .. }
            | Self::LocalInterface { .. } => 8,
            Self::BuiltinValue { size, .. } => *size,
            Self::LocalStruct { size, .. } => *size,
            Self::Imported { is_value: false, .. } => 8,
            Self::Imported { is_value: true, size, .. } => *size,
        }
    }

    pub fn storage_align(&self) -> u16 {
        match self {
            Self::Void => 1,
            Self::Prim(p) => p.align(),
            Self::String
            | Self::Object
            | Self::Delegate
            | Self::Array(_)
            | Self::ByRef(_)
            | Self::Ptr(_)
            | Self::BuiltinRef { .. }
            | Self::LocalClass { .. }
            | Self::LocalInterface { .. } => 8,
            Self::BuiltinValue { align, .. } => (*align).max(1),
            Self::LocalStruct { align, .. } => (*align).max(1),
            Self::Imported { is_value: false, .. } => 8,
            Self::Imported { is_value: true, align, .. } => (*align).max(1),
        }
    }

    pub fn is_gc_ref(&self) -> bool {
        matches!(
            self,
            Self::String
                | Self::Object
                | Self::Delegate
                | Self::Array(_)
                | Self::BuiltinRef { .. }
                | Self::LocalClass { .. }
                | Self::LocalInterface { .. }
                | Self::Imported { is_value: false, .. }
        )
    }

    pub fn is_value_type(&self) -> bool {
        matches!(
            self,
            Self::Prim(_) | Self::BuiltinValue { .. } | Self::LocalStruct { .. } | Self::Imported { is_value: true, .. }
        )
    }

    /// Underlying scalar kind if this type is a primitive or enum.
    pub fn scalar_prim(&self) -> Option<PrimKind> {
        match *self {
            Self::Prim(p) => Some(p),
            Self::LocalStruct { enum_prim: Some(p), .. } => Some(p),
            _ => None,
        }
    }

    /// Type index suitable for v0x6F opcodes (`0x8000_00NN` for builtins, `0..N` for local/imported).
    pub fn vm_type_index(&self) -> Option<u32> {
        match *self {
            Self::Void => Some((BUILTIN_TYPE_BASE as u32) | 19),
            Self::Prim(p) => Some((BUILTIN_TYPE_BASE as u32) | u32::from(p.builtin_index())),
            Self::String => Some((BUILTIN_TYPE_BASE as u32) | 6),
            Self::Object => Some(BUILTIN_TYPE_BASE as u32),
            Self::Delegate => Some((BUILTIN_TYPE_BASE as u32) | 2),
            Self::Array(_) => Some((BUILTIN_TYPE_BASE as u32) | 20),
            Self::BuiltinValue { index, .. } | Self::BuiltinRef { index } => {
                Some((BUILTIN_TYPE_BASE as u32) | u32::from(index))
            }
            Self::LocalStruct { type_idx, .. }
            | Self::LocalClass { type_idx, .. }
            | Self::LocalInterface { type_idx, .. } => Some(type_idx),
            Self::Imported { global_type_idx, .. } => Some(global_type_idx),
            Self::ByRef(_) | Self::Ptr(_) => None,
        }
    }
}

/// Resolved layout of an instance field.
#[derive(Clone, Debug)]
pub struct FieldInfo {
    pub field_row: u32,
    pub owner_td: u32,
    pub name: String,
    pub ty: VmType,
    /// Byte offset inside the instance payload (excluding the 8-byte object header for classes).
    pub offset: u32,
    pub owner_is_value_type: bool,
}

/// Resolved storage of a static field (either in Globals or Program Statics).
#[derive(Clone, Debug)]
pub struct StaticFieldInfo {
    pub field_row: u32,
    pub name: String,
    pub ty: VmType,
    pub offset: u32,
    pub is_program_static: bool,
    pub import_slot: u8,
}

/// How a method call (`MethodDef` or `MemberRef`) is lowered.
#[derive(Clone, Debug)]
pub enum CallTarget {
    Local { func: FuncId, sig: ResolvedMethodSig, md: u32 },
    ImportedScript { import_slot: u8, pc: u32, sig: ResolvedMethodSig },
    Native { rva: u32, argc: u8, retc: u8, sig: ResolvedMethodSig },
    Builtin { builtin_type: u8, method: u8, sig: ResolvedMethodSig },
    Intrinsic { name: String, opcode: u16, pops: u64, pushes: u64, sig: ResolvedMethodSig },
    DelegateCtor,
    DelegateInvoke { sig: ResolvedMethodSig },
    InitializeArray,
    JoaatHash,
    NoOp,
}

#[derive(Clone, Debug)]
pub struct ResolvedMethodSig {
    pub has_this: bool,
    pub this_ty: Option<VmType>,
    pub params: Vec<VmType>,
    pub ret: VmType,
}

impl ResolvedMethodSig {
    pub fn arg_slots(&self) -> u64 {
        let this_slots = if self.has_this { 1 } else { 0 };
        this_slots + self.params.iter().map(VmType::slots).sum::<u64>()
    }

    pub fn ret_slots(&self) -> u64 {
        self.ret.slots()
    }
}

/// Virtual method dispatch metadata for a `MethodDef` or `MemberRef`.
#[derive(Clone, Debug)]
pub struct VirtualSlotInfo {
    pub declaring_type_idx: u32,
    pub slot: u16,
    pub argc: u8,
    pub retc: u8,
    pub sig: ResolvedMethodSig,
}

/// Complete resolved program model built from a `CliAssembly` + optional dependencies/executable.
pub struct CompiledModel {
    pub identifier: u32,
    pub types: Vec<TypeDescSpec>,
    pub td_to_type_idx: HashMap<u32, u32>,
    pub td_vm_type: HashMap<u32, VmType>,
    pub td_ref_slots: HashMap<u32, Vec<u64>>,
    pub td_vtable_slots: HashMap<(u32, u32), u16>, // (td, md) -> vtable slot
    pub td_method_slots: HashMap<u32, Vec<(String, u16, u32)>>, // td -> [(name, slot, md)]
    pub instance_fields: HashMap<u32, FieldInfo>,
    pub static_fields: HashMap<u32, StaticFieldInfo>,
    pub field_rva_blobs: HashMap<u32, Vec<u8>>,
    pub md_to_func: HashMap<u32, FuncId>,
    pub md_sigs: HashMap<u32, ResolvedMethodSig>,
    pub func_names: HashMap<FuncId, String>,
    pub compiled_methods: Vec<(u32, FuncId)>,
    pub cctors: Vec<FuncId>,
    pub main_func: Option<FuncId>,
    pub exports: Vec<ExportSpec>,
    pub imports: Vec<ImportSpec>,
    pub globals_size: u32,
    pub globals_align: u32,
    pub global_ref_slots: Vec<u64>,
    pub statics_size: u32,
    pub statics_align: u32,
    /// Builtin lookup: (type full name, method name, arg_slots) -> (builtin_idx, method_idx, sig)
    builtin_by_name: HashMap<String, u8>,
    builtin_methods: HashMap<(u8, String, u64), (u8, Signature)>,
    /// Native hash -> wrapper RVA (populated when `--exe` is provided).
    pub native_hash_to_rva: HashMap<u64, u32>,
    /// Imported type metadata from `-d` dependency `.t59` files.
    pub imported_td: HashMap<u32, (u8, u32, u32, bool, u16)>, // td -> (import_slot, local_idx, global_idx, is_val, size)
    pub imported_methods: HashMap<u32, (u8, u32)>,             // md -> (import_slot, pc)
    pub native_methods: HashMap<u32, u32>,                     // md -> rva
    pub intrinsic_methods: HashMap<u32, String>,               // md -> intrinsic name
    pub dep_programs: HashMap<u32, Arc<Program>>,
    pub dep_metadata: HashMap<u32, Metadata>,
}

/// Optional external context passed into layout/symbol resolution.
#[derive(Default)]
pub struct LayoutContext {
    pub program_id_override: Option<u32>,
    pub dependencies: Vec<Arc<Program>>,
    pub native_hash_to_rva: HashMap<u64, u32>,
}

impl CompiledModel {
    pub fn build(asm: &CliAssembly, ctx: &LayoutContext) -> Result<Self> {
        let mut builtin_by_name = HashMap::new();
        let mut builtin_methods = HashMap::new();
        let btable = builtins::table();
        let bnames: HashMap<(u64, u64), &'static str> = btable.method_names.iter().copied().collect();
        for &(idx, ref info) in &btable.types {
            builtin_by_name.insert(info.name.clone(), idx as u8);
        }
        for &((ti, mi), sig) in &btable.methods {
            if let Some(&mname) = bnames.get(&(ti, mi)) {
                builtin_methods.entry((ti as u8, mname.to_owned(), sig.arguments)).or_insert((mi as u8, sig));
            }
        }

        // Index dependency programs by identifier.
        let mut dep_programs = HashMap::new();
        let mut dep_metadata = HashMap::new();
        for dep in &ctx.dependencies {
            if let Ok(meta) = Metadata::parse(dep) {
                dep_metadata.insert(dep.identifier, meta);
            }
            dep_programs.insert(dep.identifier, Arc::clone(dep));
        }

        // Index CustomAttributes by parent.
        let mut type_attrs: HashMap<u32, Vec<(String, CustomAttrData)>> = HashMap::new();
        let mut method_attrs: HashMap<u32, Vec<(String, CustomAttrData)>> = HashMap::new();
        let mut field_attrs: HashMap<u32, Vec<(String, CustomAttrData)>> = HashMap::new();
        let mut asm_attrs: Vec<(String, CustomAttrData)> = Vec::new();

        for ca in &asm.custom_attributes {
            let Some(attr_name) = asm.custom_attr_type_name(ca) else { continue };
            let Ok(data) = asm.decode_custom_attr(ca) else { continue };
            match ca.parent {
                CustomAttrParent::TypeDef(td) => type_attrs.entry(td).or_default().push((attr_name, data)),
                CustomAttrParent::MethodDef(md) => method_attrs.entry(md).or_default().push((attr_name, data)),
                CustomAttrParent::Field(fd) => field_attrs.entry(fd).or_default().push((attr_name, data)),
                CustomAttrParent::Assembly(_) => asm_attrs.push((attr_name, data)),
                _ => {}
            }
        }

        // Determine program identifier: CLI override > [assembly: ProgramId(...)] > [ProgramId(...)] on any type > joaat(module_name).
        let mut identifier = ctx.program_id_override;
        if identifier.is_none() {
            for (name, data) in asm_attrs.iter().chain(type_attrs.values().flatten()) {
                if short_attr_name(name) == "ProgramIdAttribute" {
                    if let Some(arg) = data.fixed.first() {
                        identifier = match arg {
                            AttrArg::U32(v) => Some(*v),
                            AttrArg::I32(v) => Some(*v as u32),
                            AttrArg::String(Some(s)) => Some(joaat(s.as_bytes())),
                            _ => None,
                        };
                        if identifier.is_some() {
                            break;
                        }
                    }
                }
            }
        }
        let identifier = identifier.unwrap_or_else(|| {
            let stem = asm.module_name.trim_end_matches(".dll").trim_end_matches(".exe");
            joaat(stem.as_bytes())
        });

        // Identify imported types & methods and collect required external program IDs.
        let mut imported_td_raw: HashMap<u32, (u32, u32)> = HashMap::new(); // td -> (prog_id, local_type_idx)
        let mut imported_md_raw: HashMap<u32, (u32, u32)> = HashMap::new(); // md -> (prog_id, pc)
        let mut native_methods: HashMap<u32, u32> = HashMap::new();
        let mut intrinsic_methods: HashMap<u32, String> = HashMap::new();
        let mut needed_programs: BTreeMap<u32, ()> = BTreeMap::new();

        for (&td, attrs) in &type_attrs {
            for (name, data) in attrs {
                if short_attr_name(name) == "ImportedTypeAttribute" && data.fixed.len() >= 2 {
                    let pid = attr_u32(&data.fixed[0])?;
                    let idx = attr_u32(&data.fixed[1])?;
                    imported_td_raw.insert(td, (pid, idx));
                    needed_programs.insert(pid, ());
                }
            }
        }
        for (&md, attrs) in &method_attrs {
            for (name, data) in attrs {
                match short_attr_name(name) {
                    "ScriptImportAttribute" if data.fixed.len() >= 2 => {
                        let pid = attr_u32(&data.fixed[0])?;
                        let pc = attr_u32(&data.fixed[1])?;
                        imported_md_raw.insert(md, (pid, pc));
                        needed_programs.insert(pid, ());
                    }
                    "NativeAttribute" if !data.fixed.is_empty() => {
                        let rva = attr_u32(&data.fixed[0])?;
                        native_methods.insert(md, rva);
                    }
                    "NativeHashAttribute" if !data.fixed.is_empty() => {
                        let hash = attr_u64(&data.fixed[0])?;
                        if let Some(&rva) = ctx.native_hash_to_rva.get(&hash) {
                            native_methods.insert(md, rva);
                        } else {
                            bail!(
                                "Native hash 0x{hash:016X} cannot be resolved to an RVA (pass --exe game_scarlett_master.exe)"
                            );
                        }
                    }
                    "VmIntrinsicAttribute" if !data.fixed.is_empty() => {
                        if let AttrArg::String(Some(iname)) = &data.fixed[0] {
                            intrinsic_methods.insert(md, iname.clone());
                        }
                    }
                    _ => {}
                }
            }
        }

        // Classify every TypeDef: local script type, delegate, SDK/attribute/internal helper, or imported stub.
        let mut skipped_tds = HashSet::<u32>::new();
        let mut delegate_tds = HashSet::<u32>::new();
        let mut local_tds = Vec::<u32>::new();

        for (i, row) in asm.type_defs.iter().enumerate() {
            let td = i as u32 + 1;
            let full = asm.type_def_full_name(td);
            if row.name == "<Module>"
                || full.starts_with("<PrivateImplementationDetails>")
                || full == "RageScript.VmMath"
                || full.starts_with("System.Runtime.CompilerServices.")
                || full.starts_with("Microsoft.CodeAnalysis.")
            {
                skipped_tds.insert(td);
                continue;
            }
            if imported_td_raw.contains_key(&td) {
                skipped_tds.insert(td);
                continue;
            }
            if is_delegate_extends(asm, row.extends) {
                delegate_tds.insert(td);
                skipped_tds.insert(td);
                continue;
            }
            // Skip attribute classes and extern-only static holder classes with no fields/implementations
            if is_attribute_extends(asm, row.extends) {
                skipped_tds.insert(td);
                continue;
            }
            local_tds.push(td);
        }

        // Assign local type indices 0..local_tds.len().
        let mut td_to_type_idx = HashMap::new();
        for (idx, &td) in local_tds.iter().enumerate() {
            td_to_type_idx.insert(td, idx as u32);
        }

        // Build sorted external imports table (slot 1..N sorted by program_id, with contiguous type ranges).
        let mut imports = Vec::new();
        let mut prog_to_import_slot: HashMap<u32, u8> = HashMap::new();
        let mut prog_type_base: HashMap<u32, u32> = HashMap::new();
        let mut next_type_idx = local_tds.len() as u32;
        for (&pid, _) in &needed_programs {
            if pid == identifier {
                continue;
            }
            let slot = (imports.len() + 1) as u8;
            let dep_type_count = dep_programs.get(&pid).map_or(1, |p| p.type_count.max(1));
            let type_start = next_type_idx;
            let type_end = next_type_idx + dep_type_count;
            next_type_idx = type_end;
            prog_to_import_slot.insert(pid, slot);
            prog_type_base.insert(pid, type_start);
            imports.push(ImportSpec {
                module_hash: u64::from(pid),
                program_id: pid,
                global_base: 0,
                type_start,
                type_end,
            });
        }

        let mut imported_td = HashMap::new();
        for (&td, &(pid, local_idx)) in &imported_td_raw {
            let slot = *prog_to_import_slot.get(&pid).unwrap_or(&0);
            let global_idx = prog_type_base.get(&pid).copied().unwrap_or(0) + local_idx;
            let (is_val, size) = dep_programs
                .get(&pid)
                .and_then(|p| p.type_info(u64::from(local_idx)))
                .map_or((false, 8), |ti| ((ti.flags & 0x4) != 0, ti.size as u16));
            imported_td.insert(td, (slot, local_idx, global_idx, is_val, size));
        }

        let mut imported_methods = HashMap::new();
        for (&md, &(pid, pc)) in &imported_md_raw {
            let slot = *prog_to_import_slot.get(&pid).unwrap_or(&0);
            imported_methods.insert(md, (slot, pc));
        }

        // First pass over local types: determine kind (class / interface / struct / enum) and enum primitive.
        let mut td_kind: HashMap<u32, LocalKind> = HashMap::new();
        for &td in &local_tds {
            let row = &asm.type_defs[td as usize - 1];
            let is_iface = (row.flags & 0x0000_0020) != 0;
            if is_iface {
                td_kind.insert(td, LocalKind::Interface);
            } else if is_enum_extends(asm, row.extends) {
                let mut prim = PrimKind::I32;
                for fd in asm.type_fields(td) {
                    let frow = &asm.fields[fd as usize - 1];
                    if (frow.flags & 0x0010) == 0 {
                        // instance field `value__`
                        if let Ok(sig) = asm.field_sig(frow.signature) {
                            prim = sig_to_prim(&sig).unwrap_or(PrimKind::I32);
                        }
                        break;
                    }
                }
                td_kind.insert(td, LocalKind::Enum(prim));
            } else if is_value_type_extends(asm, row.extends) {
                td_kind.insert(td, LocalKind::Struct);
            } else {
                td_kind.insert(td, LocalKind::Class);
            }
        }

        // Map ClassLayout & FieldLayout metadata.
        let class_layout_map: HashMap<u32, (u16, u32)> =
            asm.class_layouts.iter().map(|c| (c.parent, (c.packing_size, c.class_size))).collect();
        let field_layout_map: HashMap<u32, u32> = asm.field_layouts.iter().map(|f| (f.field, f.offset)).collect();

        // Recursively compute sizes, alignments, field offsets, and GC ref slots for all local types.
        let mut td_size: HashMap<u32, u16> = HashMap::new();
        let mut td_align: HashMap<u32, u16> = HashMap::new();
        let mut td_ref_slots: HashMap<u32, Vec<u64>> = HashMap::new();
        let mut instance_fields: HashMap<u32, FieldInfo> = HashMap::new();
        let mut visiting = HashSet::<u32>::new();

        // Helper closure-style struct for resolving SigType & laying out types on demand.
        struct LayoutPass<'a> {
            asm: &'a CliAssembly,
            td_kind: &'a HashMap<u32, LocalKind>,
            td_to_type_idx: &'a HashMap<u32, u32>,
            delegate_tds: &'a HashSet<u32>,
            builtin_by_name: &'a HashMap<String, u8>,
            imported_td: &'a HashMap<u32, (u8, u32, u32, bool, u16)>,
            class_layout_map: &'a HashMap<u32, (u16, u32)>,
            field_layout_map: &'a HashMap<u32, u32>,
            dep_programs: &'a HashMap<u32, Arc<Program>>,
            imported_td_raw: &'a HashMap<u32, (u32, u32)>,
            td_size: &'a mut HashMap<u32, u16>,
            td_align: &'a mut HashMap<u32, u16>,
            td_ref_slots: &'a mut HashMap<u32, Vec<u64>>,
            instance_fields: &'a mut HashMap<u32, FieldInfo>,
            visiting: &'a mut HashSet<u32>,
        }

        impl LayoutPass<'_> {
            fn resolve_type(&mut self, sig: &SigType) -> Result<VmType> {
                Ok(match sig {
                    SigType::Void => VmType::Void,
                    SigType::Bool => VmType::Prim(PrimKind::Bool),
                    SigType::Char => VmType::Prim(PrimKind::Char),
                    SigType::I1 => VmType::Prim(PrimKind::I8),
                    SigType::U1 => VmType::Prim(PrimKind::U8),
                    SigType::I2 => VmType::Prim(PrimKind::I16),
                    SigType::U2 => VmType::Prim(PrimKind::U16),
                    SigType::I4 => VmType::Prim(PrimKind::I32),
                    SigType::U4 => VmType::Prim(PrimKind::U32),
                    SigType::I8 => VmType::Prim(PrimKind::I64),
                    SigType::U8 => VmType::Prim(PrimKind::U64),
                    SigType::R4 => VmType::Prim(PrimKind::F32),
                    SigType::R8 => VmType::Prim(PrimKind::F64),
                    SigType::I => VmType::Prim(PrimKind::IntPtr),
                    SigType::U => VmType::Prim(PrimKind::UIntPtr),
                    SigType::String => VmType::String,
                    SigType::Object => VmType::Object,
                    SigType::SzArray(elem) => VmType::Array(Box::new(self.resolve_type(elem)?)),
                    SigType::ByRef(inner) => VmType::ByRef(Box::new(self.resolve_type(inner)?)),
                    SigType::Ptr(inner) => VmType::Ptr(Box::new(self.resolve_type(inner)?)),
                    SigType::ValueType(tdr) | SigType::Class(tdr) => self.resolve_tdr(*tdr)?,
                    SigType::GenericInst { generic, is_value, .. } => {
                        let name = tdr_name(self.asm, *generic);
                        if name.starts_with("System.Action")
                            || name.starts_with("System.Func")
                            || name.starts_with("System.Predicate")
                        {
                            VmType::Delegate
                        } else if let Some(&idx) = self.builtin_by_name.get(&name) {
                            let info = builtins::table().types.iter().find(|(i, _)| *i == u64::from(idx));
                            let sz = info.map_or(8, |(_, t)| t.size as u16);
                            if *is_value {
                                VmType::BuiltinValue { index: idx, size: sz, align: sz.min(8).max(1) }
                            } else {
                                VmType::BuiltinRef { index: idx }
                            }
                        } else if *is_value {
                            VmType::BuiltinValue { index: 1, size: 8, align: 8 }
                        } else {
                            VmType::Object
                        }
                    }
                    SigType::Var(_) | SigType::MVar(_) => VmType::Object,
                })
            }

            fn resolve_tdr(&mut self, tdr: TypeDefOrRef) -> Result<VmType> {
                match tdr {
                    TypeDefOrRef::TypeDef(td) => {
                        if self.delegate_tds.contains(&td) {
                            return Ok(VmType::Delegate);
                        }
                        if let Some(&(_, _, global_idx, is_val, size)) = self.imported_td.get(&td) {
                            return Ok(VmType::Imported {
                                global_type_idx: global_idx,
                                is_value: is_val,
                                size,
                                align: size.min(8).max(1),
                            });
                        }
                        let name = self.asm.type_def_full_name(td);
                        if let Some(special) = resolve_sdk_value_type(&name) {
                            if let Some(&type_idx) = self.td_to_type_idx.get(&td) {
                                self.ensure_layout(td)?;
                                return Ok(VmType::LocalStruct {
                                    td,
                                    type_idx,
                                    size: special.0,
                                    align: special.1,
                                    enum_prim: None,
                                });
                            }
                        }
                        let Some(&kind) = self.td_kind.get(&td) else {
                            return Ok(VmType::Object);
                        };
                        let type_idx = self.td_to_type_idx[&td];
                        match kind {
                            LocalKind::Class => Ok(VmType::LocalClass { td, type_idx }),
                            LocalKind::Interface => Ok(VmType::LocalInterface { td, type_idx }),
                            LocalKind::Enum(p) => Ok(VmType::LocalStruct {
                                td,
                                type_idx,
                                size: p.size(),
                                align: p.align(),
                                enum_prim: Some(p),
                            }),
                            LocalKind::Struct => {
                                self.ensure_layout(td)?;
                                Ok(VmType::LocalStruct {
                                    td,
                                    type_idx,
                                    size: self.td_size[&td],
                                    align: self.td_align[&td],
                                    enum_prim: None,
                                })
                            }
                        }
                    }
                    TypeDefOrRef::TypeRef(tr) => {
                        let name = self.asm.type_ref_full_name(tr);
                        Ok(self.resolve_external_name(&name))
                    }
                    TypeDefOrRef::TypeSpec(ts) => {
                        let sig = self.asm.type_spec_sig(ts)?;
                        self.resolve_type(&sig)
                    }
                    TypeDefOrRef::None => Ok(VmType::Object),
                }
            }

            fn resolve_external_name(&self, name: &str) -> VmType {
                match name {
                    "System.Void" => VmType::Void,
                    "System.Boolean" => VmType::Prim(PrimKind::Bool),
                    "System.Char" => VmType::Prim(PrimKind::Char),
                    "System.SByte" => VmType::Prim(PrimKind::I8),
                    "System.Byte" => VmType::Prim(PrimKind::U8),
                    "System.Int16" => VmType::Prim(PrimKind::I16),
                    "System.UInt16" => VmType::Prim(PrimKind::U16),
                    "System.Int32" => VmType::Prim(PrimKind::I32),
                    "System.UInt32" => VmType::Prim(PrimKind::U32),
                    "System.Int64" => VmType::Prim(PrimKind::I64),
                    "System.UInt64" => VmType::Prim(PrimKind::U64),
                    "System.Single" => VmType::Prim(PrimKind::F32),
                    "System.Double" => VmType::Prim(PrimKind::F64),
                    "System.IntPtr" => VmType::Prim(PrimKind::IntPtr),
                    "System.UIntPtr" => VmType::Prim(PrimKind::UIntPtr),
                    "System.String" => VmType::String,
                    "System.Object" => VmType::Object,
                    "System.Delegate" | "System.MulticastDelegate" | "System.Action" => VmType::Delegate,
                    _ if name.starts_with("System.Action`") || name.starts_with("System.Func`") => VmType::Delegate,
                    _ => {
                        if let Some(&idx) = self.builtin_by_name.get(name) {
                            let info = builtins::table().types.iter().find(|(i, _)| *i == u64::from(idx));
                            let (sz, flags) = info.map_or((0, 0), |(_, t)| (t.size as u16, t.flags));
                            if (flags & 0x4) != 0 {
                                VmType::BuiltinValue { index: idx, size: sz, align: sz.min(8).max(1) }
                            } else {
                                VmType::BuiltinRef { index: idx }
                            }
                        } else {
                            VmType::Object
                        }
                    }
                }
            }

            fn ensure_layout(&mut self, td: u32) -> Result<()> {
                if self.td_size.contains_key(&td) {
                    return Ok(());
                }
                if !self.visiting.insert(td) {
                    bail!("Cyclic value-type layout involving {}", self.asm.type_def_full_name(td));
                }
                let kind = self.td_kind[&td];
                let row = &self.asm.type_defs[td as usize - 1];
                let full_name = self.asm.type_def_full_name(td);

                match kind {
                    LocalKind::Interface => {
                        self.td_size.insert(td, 0);
                        self.td_align.insert(td, 1);
                        self.td_ref_slots.insert(td, Vec::new());
                        self.visiting.remove(&td);
                        return Ok(());
                    }
                    LocalKind::Enum(p) => {
                        self.td_size.insert(td, p.size());
                        self.td_align.insert(td, p.align());
                        self.td_ref_slots.insert(td, Vec::new());
                        // Record the underlying `value__` field at offset 0.
                        for fd in self.asm.type_fields(td) {
                            let frow = &self.asm.fields[fd as usize - 1];
                            if (frow.flags & 0x0010) == 0 {
                                self.instance_fields.insert(
                                    fd,
                                    FieldInfo {
                                        field_row: fd,
                                        owner_td: td,
                                        name: frow.name.clone(),
                                        ty: VmType::Prim(p),
                                        offset: 0,
                                        owner_is_value_type: true,
                                    },
                                );
                            }
                        }
                        self.visiting.remove(&td);
                        return Ok(());
                    }
                    LocalKind::Struct | LocalKind::Class => {}
                }

                let is_value = matches!(kind, LocalKind::Struct);
                let mut cursor: u32 = 0;
                let mut max_align: u16 = 1;
                let mut ref_slots = Vec::<u64>::new();

                // Inherit base class payload size & GC ref slots for classes.
                if !is_value {
                    if let TypeDefOrRef::TypeDef(base_td) = row.extends {
                        if self.td_kind.contains_key(&base_td) {
                            self.ensure_layout(base_td)?;
                            cursor = u32::from(self.td_size[&base_td]);
                            max_align = max_align.max(self.td_align[&base_td]);
                            ref_slots.extend_from_slice(&self.td_ref_slots[&base_td]);
                        } else if let Some(&(pid, local_idx)) = self.imported_td_raw.get(&base_td) {
                            if let Some(info) =
                                self.dep_programs.get(&pid).and_then(|p| p.type_info(u64::from(local_idx)))
                            {
                                cursor = info.size as u32;
                                max_align = 8;
                            }
                        }
                    }
                }

                let (pack, explicit_size) = self.class_layout_map.get(&td).copied().unwrap_or((0, 0));

                for fd in self.asm.type_fields(td) {
                    let frow = &self.asm.fields[fd as usize - 1];
                    if (frow.flags & 0x0010) != 0 {
                        continue; // static field
                    }
                    let sig = self.asm.field_sig(frow.signature)?;
                    let ty = self.resolve_type(&sig)?;
                    let fsize = u32::from(ty.storage_size());
                    let mut falign = ty.storage_align();
                    if pack != 0 {
                        falign = falign.min(pack).max(1);
                    }
                    let offset = if let Some(&explicit_off) = self.field_layout_map.get(&fd) {
                        explicit_off
                    } else {
                        let a = u32::from(falign);
                        (cursor + a - 1) & !(a - 1)
                    };
                    max_align = max_align.max(falign);
                    cursor = cursor.max(offset + fsize);

                    if ty.is_gc_ref() {
                        ref_slots.push(u64::from(offset) / 8);
                    } else if let VmType::LocalStruct { td: sub_td, .. } = ty {
                        if let Some(sub_refs) = self.td_ref_slots.get(&sub_td) {
                            let base_slot = u64::from(offset) / 8;
                            for &s in sub_refs {
                                ref_slots.push(base_slot + s);
                            }
                        }
                    }

                    self.instance_fields.insert(
                        fd,
                        FieldInfo {
                            field_row: fd,
                            owner_td: td,
                            name: frow.name.clone(),
                            ty,
                            offset,
                            owner_is_value_type: is_value,
                        },
                    );
                }

                // Known RAGE padded value types (e.g. Vector3 = 16 bytes, alignment 16).
                if let Some((special_sz, special_align)) = resolve_sdk_value_type(&full_name) {
                    cursor = cursor.max(u32::from(special_sz));
                    max_align = max_align.max(special_align);
                }

                let mut final_size = cursor.max(explicit_size);
                if is_value && final_size > 0 {
                    let a = u32::from(max_align);
                    final_size = (final_size + a - 1) & !(a - 1);
                }
                if final_size > u32::from(u16::MAX) {
                    bail!("Type {full_name} size {final_size} exceeds u16 maximum");
                }
                self.td_size.insert(td, final_size as u16);
                self.td_align.insert(td, max_align);
                self.td_ref_slots.insert(td, ref_slots);
                self.visiting.remove(&td);
                Ok(())
            }
        }

        let mut pass = LayoutPass {
            asm,
            td_kind: &td_kind,
            td_to_type_idx: &td_to_type_idx,
            delegate_tds: &delegate_tds,
            builtin_by_name: &builtin_by_name,
            imported_td: &imported_td,
            class_layout_map: &class_layout_map,
            field_layout_map: &field_layout_map,
            dep_programs: &dep_programs,
            imported_td_raw: &imported_td_raw,
            td_size: &mut td_size,
            td_align: &mut td_align,
            td_ref_slots: &mut td_ref_slots,
            instance_fields: &mut instance_fields,
            visiting: &mut visiting,
        };

        for &td in &local_tds {
            pass.ensure_layout(td)?;
        }

        // Lay out instance fields declared on `[ImportedType]` stubs so subclasses and callers
        // can read/write inherited fields at the imported type's payload offsets.
        for (&imp_td, &(_, _, _, is_val, _)) in &imported_td {
            let (pack, _) = class_layout_map.get(&imp_td).copied().unwrap_or((0, 0));
            let mut cursor = 0u32;
            for fd in asm.type_fields(imp_td) {
                let frow = &asm.fields[fd as usize - 1];
                if (frow.flags & 0x0010) != 0 {
                    continue;
                }
                let sig = asm.field_sig(frow.signature)?;
                let ty = pass.resolve_type(&sig)?;
                let fsize = u32::from(ty.storage_size());
                let mut falign = ty.storage_align();
                if pack != 0 {
                    falign = falign.min(pack).max(1);
                }
                let offset = if let Some(&explicit_off) = field_layout_map.get(&fd) {
                    explicit_off
                } else {
                    let a = u32::from(falign);
                    (cursor + a - 1) & !(a - 1)
                };
                cursor = cursor.max(offset + fsize);
                pass.instance_fields.insert(
                    fd,
                    FieldInfo {
                        field_row: fd,
                        owner_td: imp_td,
                        name: frow.name.clone(),
                        ty,
                        offset,
                        owner_is_value_type: is_val,
                    },
                );
            }
        }

        // Build td_vm_type map now that all sizes/alignments are known.
        let mut td_vm_type = HashMap::new();
        for &td in &local_tds {
            let vty = pass.resolve_tdr(TypeDefOrRef::TypeDef(td))?;
            td_vm_type.insert(td, vty);
        }

        // Allocate static fields into Globals (`hdr+0x124`) or Program Statics (`hdr+0x128`),
        // and extract FieldRVA blobs (for RuntimeHelpers.InitializeArray).
        let mut static_fields = HashMap::new();
        let mut field_rva_blobs = HashMap::new();
        let mut globals_cursor = 0u32;
        let mut globals_align = 8u32;
        let mut global_ref_slots = Vec::<u64>::new();
        let mut statics_cursor = 0u32;
        let mut statics_align = 8u32;

        // Collect all FieldRVA data first (including `<PrivateImplementationDetails>` helper fields!).
        for rva_row in &asm.field_rvas {
            let fd = rva_row.field;
            let frow = &asm.fields[fd as usize - 1];
            let sig = asm.field_sig(frow.signature)?;
            let byte_len = match sig {
                SigType::ValueType(TypeDefOrRef::TypeDef(td)) => {
                    class_layout_map.get(&td).map_or(0, |&(_, sz)| sz as usize)
                }
                _ => {
                    let ty = pass.resolve_type(&sig)?;
                    usize::from(ty.storage_size())
                }
            };
            if byte_len > 0 {
                if let Some(bytes) = asm.field_rva_bytes(fd, byte_len)? {
                    field_rva_blobs.insert(fd, bytes.to_vec());
                }
            }
        }

        for &td in &local_tds {
            for fd in asm.type_fields(td) {
                let frow = &asm.fields[fd as usize - 1];
                let is_static = (frow.flags & 0x0010) != 0;
                let is_literal = (frow.flags & 0x0040) != 0;
                let has_rva = (frow.flags & 0x0100) != 0;
                if !is_static || is_literal || has_rva {
                    continue;
                }
                let sig = asm.field_sig(frow.signature)?;
                let ty = pass.resolve_type(&sig)?;
                let size = u32::from(ty.storage_size());
                let align = u32::from(ty.storage_align()).max(1);
                let is_prog_static = field_attrs
                    .get(&fd)
                    .is_some_and(|al| al.iter().any(|(n, _)| short_attr_name(n) == "ProgramStaticAttribute"));
                if is_prog_static {
                    let off = (statics_cursor + align - 1) & !(align - 1);
                    statics_cursor = off + size;
                    statics_align = statics_align.max(align);
                    static_fields.insert(
                        fd,
                        StaticFieldInfo {
                            field_row: fd,
                            name: frow.name.clone(),
                            ty,
                            offset: off,
                            is_program_static: true,
                            import_slot: 0,
                        },
                    );
                } else {
                    // Align GC reference globals to 8-byte slot boundaries.
                    let eff_align = if ty.is_gc_ref() { align.max(8) } else { align };
                    let off = (globals_cursor + eff_align - 1) & !(eff_align - 1);
                    globals_cursor = off + size;
                    globals_align = globals_align.max(eff_align);
                    if ty.is_gc_ref() {
                        global_ref_slots.push(u64::from(off) / 8);
                    } else if let VmType::LocalStruct { td: sub_td, .. } = ty {
                        if let Some(sub_refs) = pass.td_ref_slots.get(&sub_td) {
                            let base_slot = u64::from(off) / 8;
                            for &s in sub_refs {
                                global_ref_slots.push(base_slot + s);
                            }
                        }
                    }
                    static_fields.insert(
                        fd,
                        StaticFieldInfo {
                            field_row: fd,
                            name: frow.name.clone(),
                            ty,
                            offset: off,
                            is_program_static: false,
                            import_slot: 0,
                        },
                    );
                }
            }
        }
        // Round global size up to 8-byte slot alignment if non-empty.
        if globals_cursor > 0 {
            globals_cursor = (globals_cursor + 7) & !7;
        }

        // Resolve signatures for every MethodDef and assign FuncIds to methods with CIL bodies.
        let mut md_sigs = HashMap::new();
        let mut md_to_func = HashMap::new();
        let mut func_names = HashMap::new();
        let mut compiled_methods = Vec::new();
        let mut cctors = Vec::new();

        for (i, mrow) in asm.methods.iter().enumerate() {
            let md = i as u32 + 1;
            let Some(owner_td) = asm.method_owner(md) else { continue };
            let raw_sig = asm.method_sig(mrow.signature)?;
            let mut params = Vec::with_capacity(raw_sig.params.len());
            for p in &raw_sig.params {
                params.push(pass.resolve_type(p)?);
            }
            let ret = pass.resolve_type(&raw_sig.ret)?;
            let this_ty = if raw_sig.has_this {
                let owner_vty = pass.resolve_tdr(TypeDefOrRef::TypeDef(owner_td))?;
                // Value-type instance methods receive a ByRef pointer to the struct payload as arg 0!
                Some(if owner_vty.is_value_type() { VmType::ByRef(Box::new(owner_vty)) } else { owner_vty })
            } else {
                None
            };
            md_sigs.insert(md, ResolvedMethodSig { has_this: raw_sig.has_this, this_ty, params, ret });

            if !skipped_tds.contains(&owner_td)
                && mrow.rva != 0
                && !native_methods.contains_key(&md)
                && !imported_methods.contains_key(&md)
                && !intrinsic_methods.contains_key(&md)
            {
                let fid = FuncId(compiled_methods.len() as u32);
                md_to_func.insert(md, fid);
                func_names.insert(fid, format!("{}.{}", asm.type_def_full_name(owner_td), mrow.name));
                compiled_methods.push((md, fid));
                if mrow.name == ".cctor" {
                    cctors.push(fid);
                }
            }
        }

        // Build vtables and interface tables for all local types in topological order (bases before derived).
        let mut td_vtable: HashMap<u32, Vec<VTableEntry>> = HashMap::new();
        let mut td_vtable_meta: HashMap<u32, Vec<VSlotKey>> = HashMap::new();
        let mut td_ifaces: HashMap<u32, Vec<InterfaceEntry>> = HashMap::new();
        let mut td_vtable_slots: HashMap<(u32, u32), u16> = HashMap::new();
        let mut td_method_slots: HashMap<u32, Vec<(String, u16, u32)>> = HashMap::new();

        #[derive(Clone, Debug, PartialEq, Eq)]
        struct VSlotKey {
            name: String,
            params: Vec<VmType>,
            ret: VmType,
            decl_md: Option<u32>,
        }

        let mut built_vtable = HashSet::<u32>::new();
        // Order: interfaces first, then classes/structs/enums respecting inheritance.
        let mut ordered_tds = Vec::with_capacity(local_tds.len());
        fn topo_visit(
            td: u32,
            asm: &CliAssembly,
            local_set: &HashSet<u32>,
            visited: &mut HashSet<u32>,
            out: &mut Vec<u32>,
        ) {
            if !visited.insert(td) {
                return;
            }
            let row = &asm.type_defs[td as usize - 1];
            if let TypeDefOrRef::TypeDef(base) = row.extends {
                if local_set.contains(&base) {
                    topo_visit(base, asm, local_set, visited, out);
                }
            }
            for ii in &asm.interface_impls {
                if ii.class == td {
                    if let TypeDefOrRef::TypeDef(iface) = ii.interface {
                        if local_set.contains(&iface) {
                            topo_visit(iface, asm, local_set, visited, out);
                        }
                    }
                }
            }
            out.push(td);
        }
        let local_set: HashSet<u32> = local_tds.iter().copied().collect();
        for &td in &local_tds {
            topo_visit(td, asm, &local_set, &mut built_vtable, &mut ordered_tds);
        }

        for &td in &ordered_tds {
            let kind = td_kind[&td];
            let row = &asm.type_defs[td as usize - 1];
            let mut vtable = Vec::<VTableEntry>::new();
            let mut vkeys = Vec::<VSlotKey>::new();
            let mut ifaces = Vec::<InterfaceEntry>::new();

            match kind {
                LocalKind::Interface => {
                    // Inherited super-interfaces (if any)
                    for ii in &asm.interface_impls {
                        if ii.class == td {
                            if let TypeDefOrRef::TypeDef(super_td) = ii.interface {
                                if let Some(&super_idx) = td_to_type_idx.get(&super_td) {
                                    let offset = vtable.len() as u32;
                                    ifaces.push(InterfaceEntry { type_index: super_idx, slot_offset: offset });
                                    if let Some(super_keys) = td_vtable_meta.get(&super_td) {
                                        for k in super_keys {
                                            vtable.push(VTableEntry::Abstract);
                                            vkeys.push(k.clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for md in asm.type_methods(td) {
                        let mrow = &asm.methods[md as usize - 1];
                        let sig = &md_sigs[&md];
                        let slot = vtable.len() as u16;
                        vtable.push(VTableEntry::Abstract);
                        vkeys.push(VSlotKey {
                            name: mrow.name.clone(),
                            params: sig.params.clone(),
                            ret: sig.ret.clone(),
                            decl_md: Some(md),
                        });
                        td_vtable_slots.insert((td, md), slot);
                        td_method_slots.entry(td).or_default().push((mrow.name.clone(), slot, md));
                    }
                }
                LocalKind::Enum(_) => {
                    vtable.extend([
                        VTableEntry::Builtin { builtin_type: 0, method: 1, unbox_this: false }, // Finalize
                        VTableEntry::Builtin { builtin_type: 41, method: 0, unbox_this: false }, // Enum.ToString
                        VTableEntry::Builtin { builtin_type: 1, method: 2, unbox_this: false }, // GetHashCode
                        VTableEntry::Builtin { builtin_type: 1, method: 0, unbox_this: false }, // Equals
                        VTableEntry::Builtin { builtin_type: 1, method: 1, unbox_this: false }, // GetType
                        VTableEntry::Builtin { builtin_type: 41, method: 1, unbox_this: false }, // Enum.CompareTo
                    ]);
                    ifaces.extend([
                        InterfaceEntry { type_index: 0x8000_0000, slot_offset: 0 },
                        InterfaceEntry { type_index: 0x8000_0001, slot_offset: 0 },
                        InterfaceEntry { type_index: 0x8000_0029, slot_offset: 0 },
                        InterfaceEntry { type_index: 0x8000_0052, slot_offset: 5 },
                    ]);
                }
                LocalKind::Struct => {
                    vtable.extend([
                        VTableEntry::Builtin { builtin_type: 0, method: 1, unbox_this: false }, // Finalize
                        VTableEntry::Builtin { builtin_type: 1, method: 3, unbox_this: false }, // ValueType.ToString
                        VTableEntry::Builtin { builtin_type: 1, method: 2, unbox_this: false }, // ValueType.GetHashCode
                        VTableEntry::Builtin { builtin_type: 1, method: 0, unbox_this: false }, // ValueType.Equals
                        VTableEntry::Builtin { builtin_type: 1, method: 1, unbox_this: false }, // ValueType.GetType
                    ]);
                    vkeys.extend([
                        VSlotKey { name: "Finalize".into(), params: vec![], ret: VmType::Void, decl_md: None },
                        VSlotKey { name: "ToString".into(), params: vec![], ret: VmType::String, decl_md: None },
                        VSlotKey {
                            name: "GetHashCode".into(),
                            params: vec![],
                            ret: VmType::Prim(PrimKind::I32),
                            decl_md: None,
                        },
                        VSlotKey {
                            name: "Equals".into(),
                            params: vec![VmType::Object],
                            ret: VmType::Prim(PrimKind::Bool),
                            decl_md: None,
                        },
                        VSlotKey {
                            name: "GetType".into(),
                            params: vec![],
                            ret: VmType::BuiltinRef { index: 5 },
                            decl_md: None,
                        },
                    ]);
                    ifaces.extend([
                        InterfaceEntry { type_index: 0x8000_0000, slot_offset: 0 },
                        InterfaceEntry { type_index: 0x8000_0001, slot_offset: 0 },
                    ]);
                }
                LocalKind::Class => {
                    match row.extends {
                        TypeDefOrRef::TypeDef(base_td) if td_vtable.contains_key(&base_td) => {
                            vtable.extend_from_slice(&td_vtable[&base_td]);
                            vkeys.extend_from_slice(&td_vtable_meta[&base_td]);
                            ifaces.extend_from_slice(&td_ifaces[&base_td]);
                            ifaces.push(InterfaceEntry { type_index: td_to_type_idx[&base_td], slot_offset: 0 });
                        }
                        TypeDefOrRef::TypeDef(base_td) if imported_td.contains_key(&base_td) => {
                            let (imp_slot, local_idx, global_idx, _, _) = imported_td[&base_td];
                            let pid = imported_td_raw[&base_td].0;
                            if let Some(meta) = dep_metadata.get(&pid) {
                                if let Some(bty) = meta.types.get(local_idx as usize) {
                                    for mh in &bty.methods {
                                        if mh.is_abstract() {
                                            vtable.push(VTableEntry::Abstract);
                                        } else if mh.is_builtin() {
                                            vtable.push(VTableEntry::Builtin {
                                                builtin_type: ((mh.raw >> 8) & 0xff) as u8,
                                                method: (mh.raw & 0xff) as u8,
                                                unbox_this: (mh.flags & 1) != 0,
                                            });
                                        } else if let Some(tgt) = mh.target {
                                            let mapped_slot = if tgt.program == pid {
                                                imp_slot
                                            } else {
                                                *prog_to_import_slot.get(&tgt.program).unwrap_or(&imp_slot)
                                            };
                                            vtable.push(VTableEntry::Imported {
                                                import_slot: mapped_slot,
                                                pc: tgt.pc,
                                                flags: mh.flags,
                                            });
                                        } else {
                                            vtable.push(VTableEntry::Abstract);
                                        }
                                        vkeys.push(VSlotKey {
                                            name: String::new(),
                                            params: vec![],
                                            ret: VmType::Void,
                                            decl_md: None,
                                        });
                                    }
                                }
                            } else {
                                vtable.extend([
                                    VTableEntry::Builtin { builtin_type: 0, method: 1, unbox_this: false },
                                    VTableEntry::Builtin { builtin_type: 0, method: 2, unbox_this: false },
                                    VTableEntry::Builtin { builtin_type: 0, method: 4, unbox_this: false },
                                    VTableEntry::Builtin { builtin_type: 0, method: 6, unbox_this: false },
                                ]);
                                for _ in 0..4 {
                                    vkeys.push(VSlotKey {
                                        name: String::new(),
                                        params: vec![],
                                        ret: VmType::Void,
                                        decl_md: None,
                                    });
                                }
                            }
                            // Populate base slot signatures from any `[VirtualSlot(N)]` declarations on
                            // the `[ImportedType]` stub so `override` methods in subclasses match by name.
                            for base_md in asm.type_methods(base_td) {
                                let explicit_slot = method_attrs.get(&base_md).and_then(|al| {
                                    al.iter().find_map(|(n, d)| {
                                        (short_attr_name(n) == "VirtualSlotAttribute")
                                            .then(|| d.fixed.first().and_then(|a| attr_u32(a).ok()))
                                            .flatten()
                                    })
                                });
                                if let Some(slot) = explicit_slot {
                                    let s = slot as usize;
                                    if s < vkeys.len() {
                                        let mr = &asm.methods[base_md as usize - 1];
                                        let sig = &md_sigs[&base_md];
                                        vkeys[s] = VSlotKey {
                                            name: mr.name.clone(),
                                            params: sig.params.clone(),
                                            ret: sig.ret.clone(),
                                            decl_md: Some(base_md),
                                        };
                                    }
                                }
                            }
                            ifaces.push(InterfaceEntry { type_index: 0x8000_0000, slot_offset: 0 });
                            ifaces.push(InterfaceEntry { type_index: global_idx, slot_offset: 0 });
                        }
                        _ => {
                            // Direct subclass of System.Object
                            vtable.extend([
                                VTableEntry::Builtin { builtin_type: 0, method: 1, unbox_this: false },
                                VTableEntry::Builtin { builtin_type: 0, method: 2, unbox_this: false },
                                VTableEntry::Builtin { builtin_type: 0, method: 4, unbox_this: false },
                                VTableEntry::Builtin { builtin_type: 0, method: 6, unbox_this: false },
                            ]);
                            vkeys.extend([
                                VSlotKey { name: "Finalize".into(), params: vec![], ret: VmType::Void, decl_md: None },
                                VSlotKey { name: "ToString".into(), params: vec![], ret: VmType::String, decl_md: None },
                                VSlotKey {
                                    name: "GetHashCode".into(),
                                    params: vec![],
                                    ret: VmType::Prim(PrimKind::I32),
                                    decl_md: None,
                                },
                                VSlotKey {
                                    name: "Equals".into(),
                                    params: vec![VmType::Object],
                                    ret: VmType::Prim(PrimKind::Bool),
                                    decl_md: None,
                                },
                            ]);
                            ifaces.push(InterfaceEntry { type_index: 0x8000_0000, slot_offset: 0 });
                        }
                    }
                }
            }

            // Apply virtual methods and overrides for classes & structs.
            if matches!(kind, LocalKind::Class | LocalKind::Struct) {
                let unbox = matches!(kind, LocalKind::Struct);
                // Collect explicit MethodImpl mappings on this class (decl_md -> body_md).
                let mut explicit_impls = HashMap::<u32, u32>::new();
                for mi in &asm.method_impls {
                    if mi.class == td {
                        if let (MethodDefOrRef::MethodDef(body), MethodDefOrRef::MethodDef(decl)) =
                            (mi.method_body, mi.method_decl)
                        {
                            explicit_impls.insert(decl, body);
                        }
                    }
                }

                // Process class's own virtual methods (overrides + new virtual slots).
                for md in asm.type_methods(td) {
                    let mrow = &asm.methods[md as usize - 1];
                    let is_virtual = (mrow.flags & 0x0040) != 0;
                    if !is_virtual {
                        continue;
                    }
                    let is_newslot = (mrow.flags & 0x0100) != 0;
                    let is_abstract = (mrow.flags & 0x0400) != 0;
                    let sig = &md_sigs[&md];
                    let entry = if is_abstract {
                        VTableEntry::Abstract
                    } else if let Some(&fid) = md_to_func.get(&md) {
                        VTableEntry::Local { func: fid, unbox_this: unbox }
                    } else {
                        VTableEntry::Abstract
                    };

                    // Check explicit [VirtualSlot(N)] attribute (for overriding imported base slots!).
                    let explicit_slot = method_attrs.get(&md).and_then(|al| {
                        al.iter().find_map(|(n, d)| {
                            (short_attr_name(n) == "VirtualSlotAttribute")
                                .then(|| d.fixed.first().and_then(|a| attr_u32(a).ok()))
                                .flatten()
                        })
                    });
                    if let Some(slot) = explicit_slot {
                        let s = slot as usize;
                        if s >= vtable.len() {
                            vtable.resize(s + 1, VTableEntry::Abstract);
                            vkeys.resize(
                                s + 1,
                                VSlotKey { name: String::new(), params: vec![], ret: VmType::Void, decl_md: None },
                            );
                        }
                        vtable[s] = entry;
                        vkeys[s] = VSlotKey {
                            name: mrow.name.clone(),
                            params: sig.params.clone(),
                            ret: sig.ret.clone(),
                            decl_md: Some(md),
                        };
                        td_vtable_slots.insert((td, md), slot as u16);
                        td_method_slots.entry(td).or_default().push((mrow.name.clone(), slot as u16, md));
                        continue;
                    }

                    // Override all matching inherited slots (both class virtual slot and any inherited
                    // interface slot with the same name & signature) when NewSlot is not set.
                    if !is_newslot {
                        let matching: Vec<usize> = vkeys
                            .iter()
                            .enumerate()
                            .filter(|(_, k)| k.name == mrow.name && k.params == sig.params && k.ret == sig.ret)
                            .map(|(i, _)| i)
                            .collect();
                        if !matching.is_empty() {
                            for &pos in &matching {
                                vtable[pos] = entry;
                            }
                            let primary = matching[0] as u16;
                            td_vtable_slots.insert((td, md), primary);
                            td_method_slots.entry(td).or_default().push((mrow.name.clone(), primary, md));
                            continue;
                        }
                    }

                    // Skip appending explicit-only interface implementations as standalone class slots
                    // (they are placed into the interface slot range below).
                    if explicit_impls.values().any(|&b| b == md) {
                        continue;
                    }

                    let slot = vtable.len() as u16;
                    vtable.push(entry);
                    vkeys.push(VSlotKey {
                        name: mrow.name.clone(),
                        params: sig.params.clone(),
                        ret: sig.ret.clone(),
                        decl_md: Some(md),
                    });
                    td_vtable_slots.insert((td, md), slot);
                    td_method_slots.entry(td).or_default().push((mrow.name.clone(), slot, md));
                }

                // Append interface implementation slot ranges for every implemented local interface.
                let mut mapped_ifaces: HashSet<u32> = ifaces.iter().map(|e| e.type_index).collect();
                for ii in &asm.interface_impls {
                    if ii.class != td {
                        continue;
                    }
                    let TypeDefOrRef::TypeDef(iface_td) = ii.interface else { continue };
                    let Some(&iface_idx) = td_to_type_idx.get(&iface_td) else { continue };
                    let Some(iface_keys) = td_vtable_meta.get(&iface_td).cloned() else { continue };

                    let slot_offset = vtable.len() as u32;
                    if mapped_ifaces.insert(iface_idx) {
                        ifaces.push(InterfaceEntry { type_index: iface_idx, slot_offset });
                    } else if let Some(existing) = ifaces.iter_mut().find(|e| e.type_index == iface_idx) {
                        existing.slot_offset = slot_offset;
                    }

                    for ik in &iface_keys {
                        // 1. Explicit MethodImpl match
                        let body_md = ik
                            .decl_md
                            .and_then(|d| explicit_impls.get(&d).copied())
                            // 2. Method declared directly on this type matching name+sig
                            .or_else(|| {
                                asm.type_methods(td).find(|&md| {
                                    let mr = &asm.methods[md as usize - 1];
                                    let s = &md_sigs[&md];
                                    mr.name == ik.name && s.params == ik.params && s.ret == ik.ret
                                })
                            });
                        let entry = if let Some(bmd) = body_md {
                            if let Some(&fid) = md_to_func.get(&bmd) {
                                VTableEntry::Local { func: fid, unbox_this: unbox }
                            } else {
                                VTableEntry::Abstract
                            }
                        } else if let Some(pos) =
                            vkeys.iter().position(|k| k.name == ik.name && k.params == ik.params && k.ret == ik.ret)
                        {
                            // Inherited implementation from base class
                            vtable[pos]
                        } else {
                            VTableEntry::Abstract
                        };
                        vtable.push(entry);
                        vkeys.push(ik.clone());
                    }
                }
            }

            td_vtable.insert(td, vtable);
            td_vtable_meta.insert(td, vkeys);
            td_ifaces.insert(td, ifaces);
        }

        // Register `[VirtualSlot(N)]` declarations on `[ImportedType]` stubs so `callvirt`
        // through imported base/interface references resolves to the exact slot.
        for &imp_td in imported_td.keys() {
            for md in asm.type_methods(imp_td) {
                let explicit_slot = method_attrs.get(&md).and_then(|al| {
                    al.iter().find_map(|(n, d)| {
                        (short_attr_name(n) == "VirtualSlotAttribute")
                            .then(|| d.fixed.first().and_then(|a| attr_u32(a).ok()))
                            .flatten()
                    })
                });
                if let Some(slot) = explicit_slot {
                    td_vtable_slots.insert((imp_td, md), slot as u16);
                }
            }
        }

        // Build serialized TypeDescSpec list in `0..local_tds.len()` order.
        let mut types = Vec::with_capacity(local_tds.len());
        for &td in &local_tds {
            let row = &asm.type_defs[td as usize - 1];
            let kind = td_kind[&td];
            let full_name = asm.type_def_full_name(td);
            let parent = match kind {
                LocalKind::Interface => u32::MAX,
                LocalKind::Enum(_) => 0x8000_0029,
                LocalKind::Struct => 0x8000_0001,
                LocalKind::Class => match row.extends {
                    TypeDefOrRef::TypeDef(base_td) => td_to_type_idx
                        .get(&base_td)
                        .copied()
                        .or_else(|| imported_td.get(&base_td).map(|x| x.2))
                        .unwrap_or(0x8000_0000),
                    _ => 0x8000_0000,
                },
            };
            let is_abstract = (row.flags & 0x0000_0080) != 0;
            let is_sealed = (row.flags & 0x0000_0100) != 0;
            let is_flags_enum = type_attrs
                .get(&td)
                .is_some_and(|al| al.iter().any(|(n, _)| short_attr_name(n) == "FlagsAttribute"));
            let flags: u32 = match kind {
                LocalKind::Interface => 0x0002_0223,
                LocalKind::Enum(_) => {
                    if is_flags_enum {
                        0x0000_005b
                    } else {
                        0x0000_004b
                    }
                }
                LocalKind::Struct => 0x0010_0007,
                LocalKind::Class => {
                    if is_abstract && is_sealed {
                        0x0002_0003 // static class
                    } else if is_abstract {
                        0x0000_0003
                    } else {
                        0x0000_0002
                    }
                }
            };
            let size = td_size[&td];
            let align = td_align[&td];
            let align_log2 = if size == 0 { 0 } else { align.trailing_zeros() as u16 };
            types.push(TypeDescSpec {
                full_name,
                parent,
                size,
                align_log2,
                flags,
                ref_slots: td_ref_slots[&td].clone(),
                methods: td_vtable.remove(&td).unwrap_or_default(),
                interfaces: td_ifaces.remove(&td).unwrap_or_default(),
            });
        }

        // Collect exports and main entry point.
        let mut exports = Vec::new();
        let mut main_func = None;
        let mut candidate_main = None;

        for &(md, fid) in &compiled_methods {
            let mrow = &asm.methods[md as usize - 1];
            if let Some(attrs) = method_attrs.get(&md) {
                for (name, data) in attrs {
                    match short_attr_name(name) {
                        "ScriptExportAttribute" => {
                            let (hash, flags) = match data.fixed.as_slice() {
                                [] => (joaat(mrow.name.as_bytes()), 1),
                                [AttrArg::String(Some(s))] => (joaat(s.as_bytes()), 1),
                                [AttrArg::String(Some(s)), f] => (joaat(s.as_bytes()), attr_u32(f).unwrap_or(1)),
                                [h] => (attr_u32(h).unwrap_or(0), 1),
                                [h, f, ..] => (attr_u32(h).unwrap_or(0), attr_u32(f).unwrap_or(1)),
                            };
                            exports.push(ExportSpec { name_hash: hash, func: fid, flags });
                        }
                        "ScriptMainAttribute" => {
                            main_func = Some(fid);
                        }
                        _ => {}
                    }
                }
            }
            if mrow.name == "Main" && (mrow.flags & 0x0010) != 0 {
                candidate_main = Some(fid);
            }
        }
        if main_func.is_none() {
            // If there is a single .cctor and no explicit ScriptMain, use it or Main as startup.
            main_func = if cctors.len() == 1 { Some(cctors[0]) } else { candidate_main };
        }
        if exports.is_empty() {
            if let Some(mf) = candidate_main {
                exports.push(ExportSpec { name_hash: 0, func: mf, flags: 1 });
            }
        }

        Ok(Self {
            identifier,
            types,
            td_to_type_idx,
            td_vm_type,
            td_ref_slots,
            td_vtable_slots,
            td_method_slots,
            instance_fields,
            static_fields,
            field_rva_blobs,
            md_to_func,
            md_sigs,
            func_names,
            compiled_methods,
            cctors,
            main_func,
            exports,
            imports,
            globals_size: globals_cursor,
            globals_align,
            global_ref_slots,
            statics_size: statics_cursor,
            statics_align,
            builtin_by_name,
            builtin_methods,
            native_hash_to_rva: ctx.native_hash_to_rva.clone(),
            imported_td,
            imported_methods,
            native_methods,
            intrinsic_methods,
            dep_programs,
            dep_metadata,
        })
    }

    /// Resolve a CLI `SigType` using this model's type maps.
    pub fn resolve_sig_type(&self, asm: &CliAssembly, sig: &SigType) -> Result<VmType> {
        Ok(match sig {
            SigType::Void => VmType::Void,
            SigType::Bool => VmType::Prim(PrimKind::Bool),
            SigType::Char => VmType::Prim(PrimKind::Char),
            SigType::I1 => VmType::Prim(PrimKind::I8),
            SigType::U1 => VmType::Prim(PrimKind::U8),
            SigType::I2 => VmType::Prim(PrimKind::I16),
            SigType::U2 => VmType::Prim(PrimKind::U16),
            SigType::I4 => VmType::Prim(PrimKind::I32),
            SigType::U4 => VmType::Prim(PrimKind::U32),
            SigType::I8 => VmType::Prim(PrimKind::I64),
            SigType::U8 => VmType::Prim(PrimKind::U64),
            SigType::R4 => VmType::Prim(PrimKind::F32),
            SigType::R8 => VmType::Prim(PrimKind::F64),
            SigType::I => VmType::Prim(PrimKind::IntPtr),
            SigType::U => VmType::Prim(PrimKind::UIntPtr),
            SigType::String => VmType::String,
            SigType::Object => VmType::Object,
            SigType::SzArray(e) => VmType::Array(Box::new(self.resolve_sig_type(asm, e)?)),
            SigType::ByRef(inner) => VmType::ByRef(Box::new(self.resolve_sig_type(asm, inner)?)),
            SigType::Ptr(inner) => VmType::Ptr(Box::new(self.resolve_sig_type(asm, inner)?)),
            SigType::ValueType(tdr) | SigType::Class(tdr) => self.resolve_tdr(asm, *tdr)?,
            SigType::GenericInst { is_value, generic, .. } => {
                let name = tdr_name(asm, *generic);
                if name.starts_with("System.Action")
                    || name.starts_with("System.Func")
                    || name.starts_with("System.Predicate")
                {
                    VmType::Delegate
                } else if let Some(&idx) = self.builtin_by_name.get(&name) {
                    let sz = builtins::table()
                        .types
                        .iter()
                        .find(|(i, _)| *i == u64::from(idx))
                        .map_or(8, |(_, t)| t.size as u16);
                    if *is_value {
                        VmType::BuiltinValue { index: idx, size: sz, align: sz.min(8).max(1) }
                    } else {
                        VmType::BuiltinRef { index: idx }
                    }
                } else {
                    VmType::Object
                }
            }
            SigType::Var(_) | SigType::MVar(_) => VmType::Object,
        })
    }

    pub fn resolve_tdr(&self, asm: &CliAssembly, tdr: TypeDefOrRef) -> Result<VmType> {
        match tdr {
            TypeDefOrRef::TypeDef(td) => {
                if let Some(ty) = self.td_vm_type.get(&td) {
                    return Ok(ty.clone());
                }
                if let Some(&(_, _, global_idx, is_val, size)) = self.imported_td.get(&td) {
                    return Ok(VmType::Imported {
                        global_type_idx: global_idx,
                        is_value: is_val,
                        size,
                        align: size.min(8).max(1),
                    });
                }
                let row = &asm.type_defs[td as usize - 1];
                if is_delegate_extends(asm, row.extends) {
                    return Ok(VmType::Delegate);
                }
                Ok(VmType::Object)
            }
            TypeDefOrRef::TypeRef(tr) => Ok(self.resolve_external_type_name(&asm.type_ref_full_name(tr))),
            TypeDefOrRef::TypeSpec(ts) => {
                let sig = asm.type_spec_sig(ts)?;
                self.resolve_sig_type(asm, &sig)
            }
            TypeDefOrRef::None => Ok(VmType::Object),
        }
    }

    /// Resolve a CLI metadata token (`0x01`/`0x02`/`0x1B`) to a `VmType`.
    pub fn resolve_type_token(&self, asm: &CliAssembly, token: u32) -> Result<VmType> {
        let row = token & 0x00ff_ffff;
        match token >> 24 {
            0x01 => self.resolve_tdr(asm, TypeDefOrRef::TypeRef(row)),
            0x02 => self.resolve_tdr(asm, TypeDefOrRef::TypeDef(row)),
            0x1b => self.resolve_tdr(asm, TypeDefOrRef::TypeSpec(row)),
            t => bail!("Unexpected type metadata token table 0x{t:02X} ({token:#x})"),
        }
    }

    fn resolve_external_type_name(&self, name: &str) -> VmType {
        match name {
            "System.Void" => VmType::Void,
            "System.Boolean" => VmType::Prim(PrimKind::Bool),
            "System.Char" => VmType::Prim(PrimKind::Char),
            "System.SByte" => VmType::Prim(PrimKind::I8),
            "System.Byte" => VmType::Prim(PrimKind::U8),
            "System.Int16" => VmType::Prim(PrimKind::I16),
            "System.UInt16" => VmType::Prim(PrimKind::U16),
            "System.Int32" => VmType::Prim(PrimKind::I32),
            "System.UInt32" => VmType::Prim(PrimKind::U32),
            "System.Int64" => VmType::Prim(PrimKind::I64),
            "System.UInt64" => VmType::Prim(PrimKind::U64),
            "System.Single" => VmType::Prim(PrimKind::F32),
            "System.Double" => VmType::Prim(PrimKind::F64),
            "System.IntPtr" => VmType::Prim(PrimKind::IntPtr),
            "System.UIntPtr" => VmType::Prim(PrimKind::UIntPtr),
            "System.String" => VmType::String,
            "System.Object" => VmType::Object,
            "System.Delegate" | "System.MulticastDelegate" | "System.Action" => VmType::Delegate,
            _ if name.starts_with("System.Action`") || name.starts_with("System.Func`") => VmType::Delegate,
            _ => {
                if let Some(&idx) = self.builtin_by_name.get(name) {
                    let info = builtins::table().types.iter().find(|(i, _)| *i == u64::from(idx));
                    let (sz, flags) = info.map_or((0, 0), |(_, t)| (t.size as u16, t.flags));
                    if (flags & 0x4) != 0 {
                        VmType::BuiltinValue { index: idx, size: sz, align: sz.min(8).max(1) }
                    } else {
                        VmType::BuiltinRef { index: idx }
                    }
                } else {
                    VmType::Object
                }
            }
        }
    }

    /// Resolve a CLI `MethodDef` (`0x06`), `MemberRef` (`0x0A`), or `MethodSpec` (`0x2B`) call target.
    pub fn resolve_call_target(&self, asm: &CliAssembly, token: u32) -> Result<CallTarget> {
        let table = token >> 24;
        let row = token & 0x00ff_ffff;
        match table {
            0x06 => self.resolve_method_def_call(asm, row),
            0x0a => self.resolve_member_ref_call(asm, row),
            0x2b => {
                let ms = asm
                    .method_specs
                    .get(row.saturating_sub(1) as usize)
                    .ok_or_else(|| Error::new(format!("MethodSpec {row} out of bounds")))?;
                match ms.method {
                    MethodDefOrRef::MethodDef(md) => self.resolve_method_def_call(asm, md),
                    MethodDefOrRef::MemberRef(mr) => self.resolve_member_ref_call(asm, mr),
                }
            }
            _ => bail!("Unsupported call token table 0x{table:02X} ({token:#x})"),
        }
    }

    fn resolve_method_def_call(&self, asm: &CliAssembly, md: u32) -> Result<CallTarget> {
        let mrow = &asm.methods[md as usize - 1];
        let owner_td = asm.method_owner(md).ok_or_else(|| Error::new(format!("MethodDef {md} has no owner")))?;
        let owner_name = asm.type_def_full_name(owner_td);
        let sig = self.md_sigs[&md].clone();

        if let Some(&rva) = self.native_methods.get(&md) {
            return Ok(CallTarget::Native { rva, argc: sig.arg_slots() as u8, retc: sig.ret_slots() as u8, sig });
        }
        if let Some(&(import_slot, pc)) = self.imported_methods.get(&md) {
            return Ok(CallTarget::ImportedScript { import_slot, pc, sig });
        }
        if let Some(iname) = self.intrinsic_methods.get(&md) {
            let (opcode, pops, pushes) = resolve_intrinsic(iname)?;
            return Ok(CallTarget::Intrinsic { name: iname.clone(), opcode, pops, pushes, sig });
        }
        if owner_name == "RageScript.HashString" && mrow.name == "Joaat" {
            return Ok(CallTarget::JoaatHash);
        }
        if is_delegate_extends(asm, asm.type_defs[owner_td as usize - 1].extends) {
            if mrow.name == ".ctor" {
                return Ok(CallTarget::DelegateCtor);
            }
            if mrow.name == "Invoke" {
                return Ok(CallTarget::DelegateInvoke { sig });
            }
        }
        if let Some(&func) = self.md_to_func.get(&md) {
            return Ok(CallTarget::Local { func, sig, md });
        }
        // Implicit default constructor on an `[ImportedType]` stub (when not explicitly bound via
        // `[ScriptImport]`): no-op, matching `System.Object..ctor()`.
        if self.imported_td.contains_key(&owner_td) && mrow.name == ".ctor" && sig.params.is_empty() {
            return Ok(CallTarget::NoOp);
        }
        bail!("Cannot resolve MethodDef {owner_name}.{} (RVA=0)", mrow.name)
    }

    fn resolve_member_ref_call(&self, asm: &CliAssembly, mr: u32) -> Result<CallTarget> {
        let mrow = asm
            .member_refs
            .get(mr.saturating_sub(1) as usize)
            .ok_or_else(|| Error::new(format!("MemberRef {mr} out of bounds")))?;
        let raw_sig = asm.method_sig(mrow.signature)?;
        let owner_name = match mrow.class {
            MemberRefParent::TypeRef(tr) => asm.type_ref_full_name(tr),
            MemberRefParent::TypeDef(td) => asm.type_def_full_name(td),
            MemberRefParent::TypeSpec(ts) => {
                let s = asm.type_spec_sig(ts)?;
                match s {
                    SigType::GenericInst { generic, .. } => tdr_name(asm, generic),
                    SigType::SzArray(_) => "System.Array".into(),
                    _ => "System.Object".into(),
                }
            }
            _ => "System.Object".into(),
        };

        let sig = self.resolve_method_sig_with_owner(asm, &raw_sig, &owner_name)?;

        // System.Object..ctor() is a no-op in the RAGE VM (object is already zero-allocated by 0x97).
        if owner_name == "System.Object" && mrow.name == ".ctor" && sig.params.is_empty() {
            return Ok(CallTarget::NoOp);
        }

        // System.Runtime.CompilerServices.RuntimeHelpers.InitializeArray -> opcode 0x17C!
        if owner_name == "System.Runtime.CompilerServices.RuntimeHelpers" && mrow.name == "InitializeArray" {
            return Ok(CallTarget::InitializeArray);
        }

        // System.Action / System.Func / Delegate constructors & Invoke
        if owner_name == "System.Delegate"
            || owner_name == "System.MulticastDelegate"
            || owner_name == "System.Action"
            || owner_name.starts_with("System.Action`")
            || owner_name.starts_with("System.Func`")
            || owner_name.starts_with("System.Predicate`")
        {
            if mrow.name == ".ctor" {
                return Ok(CallTarget::DelegateCtor);
            }
            if mrow.name == "Invoke" {
                return Ok(CallTarget::DelegateInvoke { sig });
            }
        }

        // System.Math / System.MathF -> direct VM math opcodes!
        if matches!(owner_name.as_str(), "System.Math" | "System.MathF") {
            if let Some((opcode, pops, pushes)) = resolve_system_math(&mrow.name, &sig) {
                return Ok(CallTarget::Intrinsic {
                    name: format!("{owner_name}.{}", mrow.name),
                    opcode,
                    pops,
                    pushes,
                    sig,
                });
            }
        }

        // Direct lookup in the executable-verified 102-type builtin table.
        let lookup_owner = if owner_name == "System.MulticastDelegate"
            || owner_name == "System.Action"
            || owner_name.starts_with("System.Action`")
            || owner_name.starts_with("System.Func`")
        {
            "System.Delegate"
        } else {
            owner_name.as_str()
        };
        if let Some(&btype) = self.builtin_by_name.get(lookup_owner) {
            let arg_slots = sig.arg_slots();
            if let Some(&(method, _)) = self.builtin_methods.get(&(btype, mrow.name.clone(), arg_slots)) {
                return Ok(CallTarget::Builtin { builtin_type: btype, method, sig });
            }
            // Also check parent builtin type (e.g. ValueType / Object)
            let btable = builtins::table();
            let mut cur = u64::from(btype);
            while let Some(&(_, par)) = btable.parents.iter().find(|(i, _)| *i == cur) {
                if let Some(&(method, _)) = self.builtin_methods.get(&(par as u8, mrow.name.clone(), arg_slots)) {
                    return Ok(CallTarget::Builtin { builtin_type: par as u8, method, sig });
                }
                cur = par;
            }
        }

        // MemberRef pointing to a TypeDef in this assembly (e.g. generic or nested call)
        if let MemberRefParent::TypeDef(td) = mrow.class {
            for md in asm.type_methods(td) {
                if asm.methods[md as usize - 1].name == mrow.name {
                    let s = &self.md_sigs[&md];
                    if s.params == sig.params && s.ret == sig.ret {
                        return self.resolve_method_def_call(asm, md);
                    }
                }
            }
        }

        bail!("Unsupported external call {owner_name}.{} ({} arg slots)", mrow.name, sig.arg_slots())
    }

    fn resolve_method_sig_with_owner(
        &self,
        asm: &CliAssembly,
        raw: &MethodSig,
        owner_name: &str,
    ) -> Result<ResolvedMethodSig> {
        let mut params = Vec::with_capacity(raw.params.len());
        for p in &raw.params {
            params.push(self.resolve_sig_type(asm, p)?);
        }
        let ret = self.resolve_sig_type(asm, &raw.ret)?;
        let this_ty = if raw.has_this {
            let oty = self.resolve_external_type_name(owner_name);
            Some(if oty.is_value_type() { VmType::ByRef(Box::new(oty)) } else { oty })
        } else {
            None
        };
        Ok(ResolvedMethodSig { has_this: raw.has_this, this_ty, params, ret })
    }

    /// Resolve a `callvirt` or `ldvirtftn` target to its `(declaring_type_idx, slot, argc, retc)` if virtual.
    pub fn resolve_virtual_slot(&self, asm: &CliAssembly, token: u32) -> Result<Option<VirtualSlotInfo>> {
        let table = token >> 24;
        let row = token & 0x00ff_ffff;
        match table {
            0x06 => {
                let mrow = &asm.methods[row as usize - 1];
                let is_virtual = (mrow.flags & 0x0040) != 0;
                if !is_virtual {
                    return Ok(None);
                }
                let owner_td = asm.method_owner(row).ok_or_else(|| Error::new("method has no owner"))?;
                if is_delegate_extends(asm, asm.type_defs[owner_td as usize - 1].extends) {
                    return Ok(None); // Delegates use 0x8C INVOKE_DELEGATE
                }
                let Some(decl_type_idx) = self
                    .td_to_type_idx
                    .get(&owner_td)
                    .copied()
                    .or_else(|| self.imported_td.get(&owner_td).map(|x| x.2))
                else {
                    return Ok(None);
                };
                let Some(&slot) = self.td_vtable_slots.get(&(owner_td, row)) else {
                    return Ok(None);
                };
                let sig = self.md_sigs[&row].clone();
                Ok(Some(VirtualSlotInfo {
                    declaring_type_idx: decl_type_idx,
                    slot,
                    argc: sig.arg_slots() as u8,
                    retc: sig.ret_slots() as u8,
                    sig,
                }))
            }
            0x0a => {
                let mrow = &asm.member_refs[row as usize - 1];
                let owner_name = match mrow.class {
                    MemberRefParent::TypeRef(tr) => asm.type_ref_full_name(tr),
                    MemberRefParent::TypeDef(td) => asm.type_def_full_name(td),
                    _ => return Ok(None),
                };
                // Object virtuals: Finalize (0), ToString (1), GetHashCode (2), Equals (3)
                if owner_name == "System.Object" {
                    let raw_sig = asm.method_sig(mrow.signature)?;
                    let sig = self.resolve_method_sig_with_owner(asm, &raw_sig, &owner_name)?;
                    let slot = match (mrow.name.as_str(), sig.params.len()) {
                        ("Finalize", 0) => Some(0u16),
                        ("ToString", 0) => Some(1),
                        ("GetHashCode", 0) => Some(2),
                        ("Equals", 1) => Some(3),
                        _ => None,
                    };
                    if let Some(slot) = slot {
                        return Ok(Some(VirtualSlotInfo {
                            declaring_type_idx: 0x8000_0000,
                            slot,
                            argc: sig.arg_slots() as u8,
                            retc: sig.ret_slots() as u8,
                            sig,
                        }));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum LocalKind {
    Class,
    Interface,
    Struct,
    Enum(PrimKind),
}

fn short_attr_name(full: &str) -> &str {
    full.rsplit('.').next().unwrap_or(full)
}

fn attr_u32(arg: &AttrArg) -> Result<u32> {
    match *arg {
        AttrArg::U32(v) => Ok(v),
        AttrArg::I32(v) => Ok(v as u32),
        AttrArg::U16(v) => Ok(u32::from(v)),
        AttrArg::I16(v) => Ok(v as u32),
        AttrArg::U8(v) => Ok(u32::from(v)),
        AttrArg::I8(v) => Ok(v as u32),
        _ => bail!("Expected integer attribute argument, got {arg:?}"),
    }
}

fn attr_u64(arg: &AttrArg) -> Result<u64> {
    match *arg {
        AttrArg::U64(v) => Ok(v),
        AttrArg::I64(v) => Ok(v as u64),
        AttrArg::U32(v) => Ok(u64::from(v)),
        AttrArg::I32(v) => Ok(v as u64),
        _ => bail!("Expected 64-bit integer attribute argument, got {arg:?}"),
    }
}

fn tdr_name(asm: &CliAssembly, tdr: TypeDefOrRef) -> String {
    match tdr {
        TypeDefOrRef::TypeDef(td) => asm.type_def_full_name(td),
        TypeDefOrRef::TypeRef(tr) => asm.type_ref_full_name(tr),
        _ => String::new(),
    }
}

fn is_value_type_extends(asm: &CliAssembly, ext: TypeDefOrRef) -> bool {
    tdr_name(asm, ext) == "System.ValueType"
}

fn is_enum_extends(asm: &CliAssembly, ext: TypeDefOrRef) -> bool {
    tdr_name(asm, ext) == "System.Enum"
}

fn is_delegate_extends(asm: &CliAssembly, ext: TypeDefOrRef) -> bool {
    matches!(tdr_name(asm, ext).as_str(), "System.Delegate" | "System.MulticastDelegate")
}

fn is_attribute_extends(asm: &CliAssembly, ext: TypeDefOrRef) -> bool {
    tdr_name(asm, ext) == "System.Attribute"
}

fn sig_to_prim(sig: &SigType) -> Option<PrimKind> {
    Some(match sig {
        SigType::Bool => PrimKind::Bool,
        SigType::Char => PrimKind::Char,
        SigType::I1 => PrimKind::I8,
        SigType::U1 => PrimKind::U8,
        SigType::I2 => PrimKind::I16,
        SigType::U2 => PrimKind::U16,
        SigType::I4 => PrimKind::I32,
        SigType::U4 => PrimKind::U32,
        SigType::I8 => PrimKind::I64,
        SigType::U8 => PrimKind::U64,
        SigType::R4 => PrimKind::F32,
        SigType::R8 => PrimKind::F64,
        SigType::I => PrimKind::IntPtr,
        SigType::U => PrimKind::UIntPtr,
        _ => return None,
    })
}

/// RAGE-specific padded value types whose serialized size differs from naive packed C# fields.
fn resolve_sdk_value_type(full_name: &str) -> Option<(u16, u16)> {
    match full_name {
        "RageScript.Vector3" | "Vector3" => Some((16, 16)),
        "RageScript.Vector4" | "Vector4" | "RageScript.Quaternion" | "Quaternion" => Some((16, 16)),
        "RageScript.Vector2" | "Vector2" => Some((8, 4)),
        "RageScript.HashString" | "HashString" => Some((4, 4)),
        "RageScript.Matrix34" | "Matrix34" | "RageScript.Matrix44" | "Matrix44" => Some((64, 16)),
        _ => None,
    }
}

/// Map `System.Math` / `System.MathF` methods to exact v0x6F opcodes.
fn resolve_system_math(method: &str, sig: &ResolvedMethodSig) -> Option<(u16, u64, u64)> {
    let p0 = sig.params.first()?.scalar_prim()?;
    Some(match (method, sig.params.len(), p0) {
        ("Abs", 1, PrimKind::I32) => (0x132, 1, 1),
        ("Abs", 1, PrimKind::I64) => (0x133, 1, 1),
        ("Abs", 1, PrimKind::F32) => (0x134, 1, 1),
        ("Sqrt", 1, PrimKind::F32) => (0x135, 1, 1),
        ("Pow", 2, PrimKind::F32) => (0x139, 2, 1),
        ("Sin", 1, PrimKind::F32) => (0x13a, 1, 1),
        ("Asin", 1, PrimKind::F32) => (0x13b, 1, 1),
        ("Cos", 1, PrimKind::F32) => (0x13c, 1, 1),
        ("Acos", 1, PrimKind::F32) => (0x13d, 1, 1),
        ("Tan", 1, PrimKind::F32) => (0x13e, 1, 1),
        ("Atan", 1, PrimKind::F32) => (0x13f, 1, 1),
        ("Atan2", 2, PrimKind::F32) => (0x140, 2, 1),
        ("Max", 2, PrimKind::I32) => (0x141, 2, 1),
        ("Max", 2, PrimKind::U32) => (0x142, 2, 1),
        ("Max", 2, PrimKind::I64) => (0x143, 2, 1),
        ("Max", 2, PrimKind::U64) => (0x144, 2, 1),
        ("Max", 2, PrimKind::F32) => (0x145, 2, 1),
        ("Min", 2, PrimKind::I32) => (0x146, 2, 1),
        ("Min", 2, PrimKind::U32) => (0x147, 2, 1),
        ("Min", 2, PrimKind::I64) => (0x148, 2, 1),
        ("Min", 2, PrimKind::U64) => (0x149, 2, 1),
        ("Min", 2, PrimKind::F32) => (0x14a, 2, 1),
        ("Floor", 1, PrimKind::F32) => (0x14c, 1, 1),
        ("Ceiling", 1, PrimKind::F32) => (0x14d, 1, 1),
        ("Clamp", 3, PrimKind::I32) => (0x14e, 3, 1),
        ("Clamp", 3, PrimKind::U32) => (0x14f, 3, 1),
        ("Clamp", 3, PrimKind::F32) => (0x150, 3, 1),
        ("Sign", 1, PrimKind::I32) => (0x152, 1, 1),
        ("Sign", 1, PrimKind::I64) => (0x153, 1, 1),
        ("Sign", 1, PrimKind::F32) => (0x154, 1, 1),
        _ => return None,
    })
}

/// Map a `[VmIntrinsic("name")]` attribute name to `(opcode, pops, pushes)`.
pub fn resolve_intrinsic(name: &str) -> Result<(u16, u64, u64)> {
    // Check every recovered intrinsic opcode against `crate::lower::recovered_intrinsic`!
    for op in 0x11e..=0x1e8u16 {
        if let Some((iname, pops, pushes)) = crate::lower::recovered_intrinsic(op) {
            if iname == name {
                return Ok((op, pops, pushes));
            }
        }
    }
    bail!("Unknown VM intrinsic name {name:?}")
}
