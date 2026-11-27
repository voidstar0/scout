//! Pure-Rust ECMA-335 PE/CLI metadata and CIL bytecode reader.
//!
//! Reads assemblies produced by Roslyn (`csc.dll` / `dotnet build`) without external dependencies:
//! PE sections, CLI `COR20` header, `#~` metadata tables, `#Strings`/`#US`/`#Blob` heaps,
//! type/method/field/local signatures, custom attribute blobs, `FieldRVA` data, and CIL bodies.

use std::collections::HashMap;

use crate::error::{bail, Error, Result};

/// Decoded ECMA-335 assembly ready for lowering to v0x6F bytecode.
pub struct CliAssembly {
    pub data: Vec<u8>,
    sections: Vec<PeSection>,
    pub entry_point_token: u32,
    us: (usize, usize),
    blob: (usize, usize),
    pub module_name: String,
    pub assembly_refs: Vec<String>,
    pub type_refs: Vec<TypeRefRow>,
    pub type_defs: Vec<TypeDefRow>,
    pub fields: Vec<FieldRow>,
    pub methods: Vec<MethodDefRow>,
    pub params: Vec<ParamRow>,
    pub interface_impls: Vec<InterfaceImplRow>,
    pub member_refs: Vec<MemberRefRow>,
    pub constants: Vec<ConstantRow>,
    pub custom_attributes: Vec<CustomAttributeRow>,
    pub class_layouts: Vec<ClassLayoutRow>,
    pub field_layouts: Vec<FieldLayoutRow>,
    pub stand_alone_sigs: Vec<u32>,
    pub method_impls: Vec<MethodImplRow>,
    pub type_specs: Vec<u32>,
    pub field_rvas: Vec<FieldRvaRow>,
    pub nested_classes: Vec<NestedClassRow>,
    pub method_specs: Vec<MethodSpecRow>,
    /// Map nested TypeDef 1-based index -> enclosing TypeDef 1-based index.
    pub enclosing_map: HashMap<u32, u32>,
}

#[derive(Clone, Debug)]
struct PeSection {
    va: u32,
    vsize: u32,
    raw_ptr: u32,
    raw_size: u32,
}

/// Coded index referencing a TypeDef, TypeRef, or TypeSpec (1-based row index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypeDefOrRef {
    TypeDef(u32),
    TypeRef(u32),
    TypeSpec(u32),
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemberRefParent {
    TypeDef(u32),
    TypeRef(u32),
    ModuleRef(u32),
    MethodDef(u32),
    TypeSpec(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MethodDefOrRef {
    MethodDef(u32),
    MemberRef(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CustomAttrParent {
    MethodDef(u32),
    Field(u32),
    TypeRef(u32),
    TypeDef(u32),
    Param(u32),
    Assembly(u32),
    Other(u8, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ResolutionScope {
    Module(u32),
    ModuleRef(u32),
    AssemblyRef(u32),
    TypeRef(u32),
}

#[derive(Clone, Debug)]
pub struct TypeRefRow {
    pub scope: ResolutionScope,
    pub name: String,
    pub namespace: String,
}

#[derive(Clone, Debug)]
pub struct TypeDefRow {
    pub flags: u32,
    pub name: String,
    pub namespace: String,
    pub extends: TypeDefOrRef,
    pub field_list: u32,
    pub method_list: u32,
}

#[derive(Clone, Debug)]
pub struct FieldRow {
    pub flags: u16,
    pub name: String,
    pub signature: u32,
}

#[derive(Clone, Debug)]
pub struct MethodDefRow {
    pub rva: u32,
    pub impl_flags: u16,
    pub flags: u16,
    pub name: String,
    pub signature: u32,
    pub param_list: u32,
}

#[derive(Clone, Debug)]
pub struct ParamRow {
    pub flags: u16,
    pub sequence: u16,
    pub name: String,
}

#[derive(Clone, Debug)]
pub struct InterfaceImplRow {
    pub class: u32,
    pub interface: TypeDefOrRef,
}

#[derive(Clone, Debug)]
pub struct MemberRefRow {
    pub class: MemberRefParent,
    pub name: String,
    pub signature: u32,
}

#[derive(Clone, Debug)]
pub struct ConstantRow {
    pub elem_type: u8,
    pub parent_tag: u8,
    pub parent_row: u32,
    pub value_blob: u32,
}

#[derive(Clone, Debug)]
pub struct CustomAttributeRow {
    pub parent: CustomAttrParent,
    pub ctor: MethodDefOrRef,
    pub value_blob: u32,
}

#[derive(Clone, Debug)]
pub struct ClassLayoutRow {
    pub packing_size: u16,
    pub class_size: u32,
    pub parent: u32,
}

#[derive(Clone, Debug)]
pub struct FieldLayoutRow {
    pub offset: u32,
    pub field: u32,
}

#[derive(Clone, Debug)]
pub struct MethodImplRow {
    pub class: u32,
    pub method_body: MethodDefOrRef,
    pub method_decl: MethodDefOrRef,
}

#[derive(Clone, Debug)]
pub struct FieldRvaRow {
    pub rva: u32,
    pub field: u32,
}

#[derive(Clone, Debug)]
pub struct NestedClassRow {
    pub nested: u32,
    pub enclosing: u32,
}

#[derive(Clone, Debug)]
pub struct MethodSpecRow {
    pub method: MethodDefOrRef,
    pub instantiation: u32,
}

/// Decoded ECMA-335 type signature.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SigType {
    Void,
    Bool,
    Char,
    I1,
    U1,
    I2,
    U2,
    I4,
    U4,
    I8,
    U8,
    R4,
    R8,
    String,
    Object,
    I,
    U,
    ValueType(TypeDefOrRef),
    Class(TypeDefOrRef),
    SzArray(Box<SigType>),
    ByRef(Box<SigType>),
    Ptr(Box<SigType>),
    GenericInst { is_value: bool, generic: TypeDefOrRef, args: Vec<SigType> },
    Var(u32),
    MVar(u32),
}

/// Decoded ECMA-335 method signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MethodSig {
    pub has_this: bool,
    pub explicit_this: bool,
    pub generic_count: u32,
    pub ret: SigType,
    pub params: Vec<SigType>,
}

/// Decoded CIL method body.
#[derive(Clone, Debug)]
pub struct MethodBody {
    pub max_stack: u16,
    pub locals: Vec<SigType>,
    pub init_locals: bool,
    pub instructions: Vec<CilInsn>,
}

#[derive(Clone, Debug)]
pub struct CilInsn {
    pub offset: u32,
    pub next_offset: u32,
    pub op: CilOp,
}

/// CIL instructions supported by the v0x6F compiler.
#[derive(Clone, Debug, PartialEq)]
pub enum CilOp {
    Nop,
    Break,
    LdNull,
    LdcI4(i32),
    LdcI8(i64),
    LdcR4(f32),
    LdcR8(f64),
    Dup,
    Pop,
    LdArg(u16),
    LdArga(u16),
    StArg(u16),
    LdLoc(u16),
    LdLoca(u16),
    StLoc(u16),
    LdFld(u32),
    LdFlda(u32),
    StFld(u32),
    LdSfld(u32),
    LdSflda(u32),
    StSfld(u32),
    LdStr(u32),
    LdToken(u32),
    LdFtn(u32),
    LdVirtFtn(u32),
    NewObj(u32),
    NewArr(u32),
    LdLen,
    LdElemI1,
    LdElemU1,
    LdElemI2,
    LdElemU2,
    LdElemI4,
    LdElemU4,
    LdElemI8,
    LdElemR4,
    LdElemR8,
    LdElemRef,
    LdElem(u32),
    LdElema(u32),
    StElemI1,
    StElemI2,
    StElemI4,
    StElemI8,
    StElemR4,
    StElemR8,
    StElemRef,
    StElem(u32),
    LdIndI1,
    LdIndU1,
    LdIndI2,
    LdIndU2,
    LdIndI4,
    LdIndU4,
    LdIndI8,
    LdIndR4,
    LdIndR8,
    LdIndRef,
    StIndI1,
    StIndI2,
    StIndI4,
    StIndI8,
    StIndR4,
    StIndR8,
    StIndRef,
    LdObj(u32),
    StObj(u32),
    CpObj(u32),
    InitObj(u32),
    Box(u32),
    Unbox(u32),
    UnboxAny(u32),
    IsInst(u32),
    CastClass(u32),
    Call(u32),
    CallVirt(u32),
    Ret,
    Br(u32),
    BrFalse(u32),
    BrTrue(u32),
    Beq(u32),
    BneUn(u32),
    Bge(u32),
    BgeUn(u32),
    Bgt(u32),
    BgtUn(u32),
    Ble(u32),
    BleUn(u32),
    Blt(u32),
    BltUn(u32),
    Switch(Vec<u32>),
    Add,
    Sub,
    Mul,
    Div,
    DivUn,
    Rem,
    RemUn,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    ShrUn,
    Neg,
    Not,
    ConvI1,
    ConvU1,
    ConvI2,
    ConvU2,
    ConvI4,
    ConvU4,
    ConvI8,
    ConvU8,
    ConvR4,
    ConvR8,
    ConvRUn,
    ConvI,
    ConvU,
    Ceq,
    Cgt,
    CgtUn,
    Clt,
    CltUn,
    Constrained(u32),
    Readonly,
    Volatile,
    Tail,
    SizeOf(u32),
    LocAlloc,
    Throw,
    Leave(u32),
}

/// Decoded custom attribute value (fixed positional arguments + named fields/properties).
#[derive(Clone, Debug)]
pub enum AttrArg {
    Bool(bool),
    I8(i8),
    U8(u8),
    I16(i16),
    U16(u16),
    I32(i32),
    U32(u32),
    I64(i64),
    U64(u64),
    F32(f32),
    F64(f64),
    String(Option<String>),
}

#[derive(Clone, Debug)]
pub struct CustomAttrData {
    pub fixed: Vec<AttrArg>,
    pub named: Vec<(String, AttrArg)>,
}

impl CliAssembly {
    pub fn parse(data: Vec<u8>) -> Result<Self> {
        if data.len() < 0x40 || &data[0..2] != b"MZ" {
            bail!("Not a PE/.NET assembly (missing MZ header)");
        }
        let pe_off = ru32(&data, 0x3c)? as usize;
        if pe_off + 24 > data.len() || &data[pe_off..pe_off + 4] != b"PE\0\0" {
            bail!("Invalid PE signature");
        }
        let num_sections = ru16(&data, pe_off + 6)? as usize;
        let opt_size = ru16(&data, pe_off + 20)? as usize;
        let opt_off = pe_off + 24;
        let magic = ru16(&data, opt_off)?;
        let dd_off = match magic {
            0x10b => opt_off + 96,  // PE32
            0x20b => opt_off + 112, // PE32+
            _ => bail!("Unknown PE optional header magic {magic:#x}"),
        };
        // DataDirectory[14] = CLR runtime header
        let cli_rva = ru32(&data, dd_off + 14 * 8)?;
        let cli_size = ru32(&data, dd_off + 14 * 8 + 4)?;
        if cli_rva == 0 || cli_size < 0x48 {
            bail!("PE image has no CLI/.NET metadata header");
        }

        let sec_off = opt_off + opt_size;
        let mut sections = Vec::with_capacity(num_sections);
        for i in 0..num_sections {
            let s = sec_off + i * 40;
            sections.push(PeSection {
                vsize: ru32(&data, s + 8)?,
                va: ru32(&data, s + 12)?,
                raw_size: ru32(&data, s + 16)?,
                raw_ptr: ru32(&data, s + 20)?,
            });
        }

        let rva_to_off = |rva: u32| -> Result<usize> {
            for sec in &sections {
                let span = sec.vsize.max(sec.raw_size);
                if rva >= sec.va && rva < sec.va.saturating_add(span) {
                    let delta = rva - sec.va;
                    if delta < sec.raw_size {
                        return Ok((sec.raw_ptr + delta) as usize);
                    }
                }
            }
            bail!("RVA {rva:#x} not mapped in any PE section")
        };

        let cli_off = rva_to_off(cli_rva)?;
        let meta_rva = ru32(&data, cli_off + 8)?;
        let entry_point_token = ru32(&data, cli_off + 20)?;
        let meta_off = rva_to_off(meta_rva)?;

        // BSJB metadata root
        if ru32(&data, meta_off)? != 0x424a_5342 {
            bail!("Missing BSJB CLI metadata root signature");
        }
        let ver_len = ru32(&data, meta_off + 12)? as usize;
        let mut cur = meta_off + 16 + ver_len;
        // Flags (u16) + Stream count (u16)
        let stream_count = ru16(&data, cur + 2)? as usize;
        cur += 4;

        let mut tables_stream = None;
        let mut strings = (0usize, 0usize);
        let mut us = (0usize, 0usize);
        let mut blob = (0usize, 0usize);

        for _ in 0..stream_count {
            let s_off = ru32(&data, cur)? as usize;
            let s_size = ru32(&data, cur + 4)? as usize;
            cur += 8;
            let name_start = cur;
            while cur < data.len() && data[cur] != 0 {
                cur += 1;
            }
            let name = std::str::from_utf8(&data[name_start..cur]).unwrap_or("");
            cur += 1; // NUL
            while (cur - meta_off) % 4 != 0 {
                cur += 1;
            }
            let abs = meta_off + s_off;
            match name {
                "#~" | "#-" => tables_stream = Some((abs, s_size)),
                "#Strings" => strings = (abs, s_size),
                "#US" => us = (abs, s_size),
                "#Blob" => blob = (abs, s_size),
                _ => {}
            }
        }

        let Some((t_off, _t_size)) = tables_stream else {
            bail!("CLI metadata missing #~ tables stream");
        };

        // Parse #~ header
        let heap_sizes = data[t_off + 6];
        let str_idx_sz: usize = if heap_sizes & 1 != 0 { 4 } else { 2 };
        let guid_idx_sz: usize = if heap_sizes & 2 != 0 { 4 } else { 2 };
        let blob_idx_sz: usize = if heap_sizes & 4 != 0 { 4 } else { 2 };
        let valid_mask = ru64(&data, t_off + 8)?;
        let mut pos = t_off + 24;

        let mut row_counts = [0u32; 64];
        for tid in 0..64 {
            if (valid_mask >> tid) & 1 != 0 {
                row_counts[tid] = ru32(&data, pos)?;
                pos += 4;
            }
        }

        let tbl_sz = |tid: usize| -> usize { if row_counts[tid] < 65536 { 2 } else { 4 } };
        let coded_sz = |tables: &[usize], tag_bits: u32| -> usize {
            let max_rows = tables.iter().map(|&t| row_counts[t]).max().unwrap_or(0);
            if max_rows < (1u32 << (16 - tag_bits)) {
                2
            } else {
                4
            }
        };

        let sz_type_def_or_ref = coded_sz(&[0x02, 0x01, 0x1b], 2);
        let sz_has_constant = coded_sz(&[0x04, 0x08, 0x17], 2);
        let sz_has_custom_attr = coded_sz(
            &[
                0x06, 0x04, 0x01, 0x02, 0x08, 0x09, 0x0a, 0x00, 0x0e, 0x17, 0x14, 0x11, 0x1a, 0x1b, 0x20, 0x23, 0x26,
                0x27, 0x28, 0x2a, 0x2c, 0x2b,
            ],
            5,
        );
        let sz_has_field_marshal = coded_sz(&[0x04, 0x08], 1);
        let sz_has_decl_security = coded_sz(&[0x02, 0x06, 0x20], 2);
        let sz_member_ref_parent = coded_sz(&[0x02, 0x01, 0x1a, 0x06, 0x1b], 3);
        let sz_has_semantics = coded_sz(&[0x14, 0x17], 1);
        let sz_method_def_or_ref = coded_sz(&[0x06, 0x0a], 1);
        let sz_member_forwarded = coded_sz(&[0x04, 0x06], 1);
        let sz_implementation = coded_sz(&[0x26, 0x23, 0x27], 2);
        let sz_custom_attr_type = coded_sz(&[0x06, 0x0a], 3);
        let sz_resolution_scope = coded_sz(&[0x00, 0x1a, 0x23, 0x01], 2);
        let sz_type_or_method_def = coded_sz(&[0x02, 0x06], 1);

        let read_idx = |pos: &mut usize, width: usize| -> Result<u32> {
            let v = if width == 2 { u32::from(ru16(&data, *pos)?) } else { ru32(&data, *pos)? };
            *pos += width;
            Ok(v)
        };
        let get_str = |idx: u32| -> String { read_cstr(&data, strings.0, strings.1, idx as usize) };

        let mut module_name = String::new();
        let mut assembly_refs = Vec::new();
        let mut type_refs = Vec::new();
        let mut type_defs = Vec::new();
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        let mut params = Vec::new();
        let mut interface_impls = Vec::new();
        let mut member_refs = Vec::new();
        let mut constants = Vec::new();
        let mut custom_attributes = Vec::new();
        let mut class_layouts = Vec::new();
        let mut field_layouts = Vec::new();
        let mut stand_alone_sigs = Vec::new();
        let mut method_impls = Vec::new();
        let mut type_specs = Vec::new();
        let mut field_rvas = Vec::new();
        let mut nested_classes = Vec::new();
        let mut method_specs = Vec::new();

        for tid in 0..64 {
            let n = row_counts[tid] as usize;
            if n == 0 {
                continue;
            }
            match tid {
                0x00 => {
                    // Module
                    for _ in 0..n {
                        pos += 2; // Generation
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        pos += guid_idx_sz * 3;
                        module_name = get_str(name);
                    }
                }
                0x01 => {
                    // TypeRef
                    for _ in 0..n {
                        let scope_raw = read_idx(&mut pos, sz_resolution_scope)?;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        let ns = read_idx(&mut pos, str_idx_sz)?;
                        let scope = match scope_raw & 3 {
                            0 => ResolutionScope::Module(scope_raw >> 2),
                            1 => ResolutionScope::ModuleRef(scope_raw >> 2),
                            2 => ResolutionScope::AssemblyRef(scope_raw >> 2),
                            _ => ResolutionScope::TypeRef(scope_raw >> 2),
                        };
                        type_refs.push(TypeRefRow { scope, name: get_str(name), namespace: get_str(ns) });
                    }
                }
                0x02 => {
                    // TypeDef
                    for _ in 0..n {
                        let flags = ru32(&data, pos)?;
                        pos += 4;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        let ns = read_idx(&mut pos, str_idx_sz)?;
                        let ext = decode_type_def_or_ref(read_idx(&mut pos, sz_type_def_or_ref)?);
                        let field_list = read_idx(&mut pos, tbl_sz(0x04))?;
                        let method_list = read_idx(&mut pos, tbl_sz(0x06))?;
                        type_defs.push(TypeDefRow {
                            flags,
                            name: get_str(name),
                            namespace: get_str(ns),
                            extends: ext,
                            field_list,
                            method_list,
                        });
                    }
                }
                0x03 => pos += n * tbl_sz(0x04), // FieldPtr
                0x04 => {
                    // Field
                    for _ in 0..n {
                        let flags = ru16(&data, pos)?;
                        pos += 2;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        let sig = read_idx(&mut pos, blob_idx_sz)?;
                        fields.push(FieldRow { flags, name: get_str(name), signature: sig });
                    }
                }
                0x05 => pos += n * tbl_sz(0x06), // MethodPtr
                0x06 => {
                    // MethodDef
                    for _ in 0..n {
                        let rva = ru32(&data, pos)?;
                        let impl_flags = ru16(&data, pos + 4)?;
                        let flags = ru16(&data, pos + 6)?;
                        pos += 8;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        let sig = read_idx(&mut pos, blob_idx_sz)?;
                        let param_list = read_idx(&mut pos, tbl_sz(0x08))?;
                        methods.push(MethodDefRow {
                            rva,
                            impl_flags,
                            flags,
                            name: get_str(name),
                            signature: sig,
                            param_list,
                        });
                    }
                }
                0x07 => pos += n * tbl_sz(0x08), // ParamPtr
                0x08 => {
                    // Param
                    for _ in 0..n {
                        let flags = ru16(&data, pos)?;
                        let sequence = ru16(&data, pos + 2)?;
                        pos += 4;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        params.push(ParamRow { flags, sequence, name: get_str(name) });
                    }
                }
                0x09 => {
                    // InterfaceImpl
                    for _ in 0..n {
                        let class = read_idx(&mut pos, tbl_sz(0x02))?;
                        let iface = decode_type_def_or_ref(read_idx(&mut pos, sz_type_def_or_ref)?);
                        interface_impls.push(InterfaceImplRow { class, interface: iface });
                    }
                }
                0x0a => {
                    // MemberRef
                    for _ in 0..n {
                        let class_raw = read_idx(&mut pos, sz_member_ref_parent)?;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        let sig = read_idx(&mut pos, blob_idx_sz)?;
                        let class = match class_raw & 7 {
                            0 => MemberRefParent::TypeDef(class_raw >> 3),
                            1 => MemberRefParent::TypeRef(class_raw >> 3),
                            2 => MemberRefParent::ModuleRef(class_raw >> 3),
                            3 => MemberRefParent::MethodDef(class_raw >> 3),
                            _ => MemberRefParent::TypeSpec(class_raw >> 3),
                        };
                        member_refs.push(MemberRefRow { class, name: get_str(name), signature: sig });
                    }
                }
                0x0b => {
                    // Constant
                    for _ in 0..n {
                        let elem_type = data[pos];
                        pos += 2; // elem_type + pad
                        let parent = read_idx(&mut pos, sz_has_constant)?;
                        let value_blob = read_idx(&mut pos, blob_idx_sz)?;
                        constants.push(ConstantRow {
                            elem_type,
                            parent_tag: (parent & 3) as u8,
                            parent_row: parent >> 2,
                            value_blob,
                        });
                    }
                }
                0x0c => {
                    // CustomAttribute
                    for _ in 0..n {
                        let p_raw = read_idx(&mut pos, sz_has_custom_attr)?;
                        let c_raw = read_idx(&mut pos, sz_custom_attr_type)?;
                        let val = read_idx(&mut pos, blob_idx_sz)?;
                        let parent = match p_raw & 0x1f {
                            0 => CustomAttrParent::MethodDef(p_raw >> 5),
                            1 => CustomAttrParent::Field(p_raw >> 5),
                            2 => CustomAttrParent::TypeRef(p_raw >> 5),
                            3 => CustomAttrParent::TypeDef(p_raw >> 5),
                            4 => CustomAttrParent::Param(p_raw >> 5),
                            14 => CustomAttrParent::Assembly(p_raw >> 5),
                            t => CustomAttrParent::Other(t as u8, p_raw >> 5),
                        };
                        let ctor = match c_raw & 7 {
                            2 => MethodDefOrRef::MethodDef(c_raw >> 3),
                            _ => MethodDefOrRef::MemberRef(c_raw >> 3),
                        };
                        custom_attributes.push(CustomAttributeRow { parent, ctor, value_blob: val });
                    }
                }
                0x0d => pos += n * (sz_has_field_marshal + blob_idx_sz), // FieldMarshal
                0x0e => pos += n * (2 + sz_has_decl_security + blob_idx_sz), // DeclSecurity
                0x0f => {
                    // ClassLayout
                    for _ in 0..n {
                        let packing_size = ru16(&data, pos)?;
                        let class_size = ru32(&data, pos + 2)?;
                        pos += 6;
                        let parent = read_idx(&mut pos, tbl_sz(0x02))?;
                        class_layouts.push(ClassLayoutRow { packing_size, class_size, parent });
                    }
                }
                0x10 => {
                    // FieldLayout
                    for _ in 0..n {
                        let offset = ru32(&data, pos)?;
                        pos += 4;
                        let field = read_idx(&mut pos, tbl_sz(0x04))?;
                        field_layouts.push(FieldLayoutRow { offset, field });
                    }
                }
                0x11 => {
                    // StandAloneSig
                    for _ in 0..n {
                        stand_alone_sigs.push(read_idx(&mut pos, blob_idx_sz)?);
                    }
                }
                0x12 => pos += n * (tbl_sz(0x02) + tbl_sz(0x14)), // EventMap
                0x13 => pos += n * tbl_sz(0x14),                  // EventPtr
                0x14 => pos += n * (2 + str_idx_sz + sz_type_def_or_ref), // Event
                0x15 => pos += n * (tbl_sz(0x02) + tbl_sz(0x17)), // PropertyMap
                0x16 => pos += n * tbl_sz(0x17),                  // PropertyPtr
                0x17 => pos += n * (2 + str_idx_sz + blob_idx_sz), // Property
                0x18 => pos += n * (2 + tbl_sz(0x06) + sz_has_semantics), // MethodSemantics
                0x19 => {
                    // MethodImpl
                    for _ in 0..n {
                        let class = read_idx(&mut pos, tbl_sz(0x02))?;
                        let body = decode_method_def_or_ref(read_idx(&mut pos, sz_method_def_or_ref)?);
                        let decl = decode_method_def_or_ref(read_idx(&mut pos, sz_method_def_or_ref)?);
                        method_impls.push(MethodImplRow { class, method_body: body, method_decl: decl });
                    }
                }
                0x1a => pos += n * str_idx_sz, // ModuleRef
                0x1b => {
                    // TypeSpec
                    for _ in 0..n {
                        type_specs.push(read_idx(&mut pos, blob_idx_sz)?);
                    }
                }
                0x1c => pos += n * (2 + sz_member_forwarded + str_idx_sz + tbl_sz(0x1a)), // ImplMap
                0x1d => {
                    // FieldRVA
                    for _ in 0..n {
                        let rva = ru32(&data, pos)?;
                        pos += 4;
                        let field = read_idx(&mut pos, tbl_sz(0x04))?;
                        field_rvas.push(FieldRvaRow { rva, field });
                    }
                }
                0x20 => pos += n * (4 + 8 + 4 + blob_idx_sz + str_idx_sz * 2), // Assembly
                0x21 => pos += n * 4,                                          // AssemblyProcessor
                0x22 => pos += n * 12,                                         // AssemblyOS
                0x23 => {
                    // AssemblyRef
                    for _ in 0..n {
                        pos += 12; // version (8) + flags (4)
                        let _pub_key = read_idx(&mut pos, blob_idx_sz)?;
                        let name = read_idx(&mut pos, str_idx_sz)?;
                        let _culture = read_idx(&mut pos, str_idx_sz)?;
                        let _hash = read_idx(&mut pos, blob_idx_sz)?;
                        assembly_refs.push(get_str(name));
                    }
                }
                0x24 => pos += n * (4 + tbl_sz(0x23)), // AssemblyRefProcessor
                0x25 => pos += n * (12 + tbl_sz(0x23)), // AssemblyRefOS
                0x26 => pos += n * (4 + str_idx_sz + blob_idx_sz), // File
                0x27 => pos += n * (4 + 4 + str_idx_sz * 2 + sz_implementation), // ExportedType
                0x28 => pos += n * (4 + 4 + str_idx_sz + sz_implementation), // ManifestResource
                0x29 => {
                    // NestedClass
                    for _ in 0..n {
                        let nested = read_idx(&mut pos, tbl_sz(0x02))?;
                        let enclosing = read_idx(&mut pos, tbl_sz(0x02))?;
                        nested_classes.push(NestedClassRow { nested, enclosing });
                    }
                }
                0x2a => pos += n * (2 + 2 + sz_type_or_method_def + str_idx_sz), // GenericParam
                0x2b => {
                    // MethodSpec
                    for _ in 0..n {
                        let method = decode_method_def_or_ref(read_idx(&mut pos, sz_method_def_or_ref)?);
                        let inst = read_idx(&mut pos, blob_idx_sz)?;
                        method_specs.push(MethodSpecRow { method, instantiation: inst });
                    }
                }
                0x2c => pos += n * (tbl_sz(0x2a) + sz_type_def_or_ref), // GenericParamConstraint
                _ => bail!("Unsupported CLI metadata table 0x{tid:02x} with {n} rows"),
            }
        }

        let mut enclosing_map = HashMap::new();
        for nc in &nested_classes {
            enclosing_map.insert(nc.nested, nc.enclosing);
        }

        Ok(Self {
            data,
            sections,
            entry_point_token,
            us,
            blob,
            module_name,
            assembly_refs,
            type_refs,
            type_defs,
            fields,
            methods,
            params,
            interface_impls,
            member_refs,
            constants,
            custom_attributes,
            class_layouts,
            field_layouts,
            stand_alone_sigs,
            method_impls,
            type_specs,
            field_rvas,
            nested_classes,
            method_specs,
            enclosing_map,
        })
    }

    pub fn rva_to_offset(&self, rva: u32) -> Result<usize> {
        for sec in &self.sections {
            let span = sec.vsize.max(sec.raw_size);
            if rva >= sec.va && rva < sec.va.saturating_add(span) {
                let delta = rva - sec.va;
                if delta < sec.raw_size {
                    return Ok((sec.raw_ptr + delta) as usize);
                }
            }
        }
        bail!("RVA {rva:#x} not in any PE section")
    }

    /// Return the raw slice for a `#Blob` heap index (excluding the compressed length prefix).
    pub fn blob_slice(&self, index: u32) -> Result<&[u8]> {
        let base = self.blob.0 + index as usize;
        let end = self.blob.0 + self.blob.1;
        if base >= end {
            bail!("Blob index {index:#x} outside #Blob heap");
        }
        let (len, hdr) = read_compressed_u32(&self.data[base..end])?;
        let start = base + hdr;
        let stop = start + len as usize;
        if stop > end {
            bail!("Blob at {index:#x} length {len} exceeds #Blob heap");
        }
        Ok(&self.data[start..stop])
    }

    /// Decode a UTF-16 user string from `#US` (token `0x70xxxxxx`).
    pub fn user_string(&self, token: u32) -> Result<String> {
        let idx = (token & 0x00ff_ffff) as usize;
        let base = self.us.0 + idx;
        let end = self.us.0 + self.us.1;
        if base >= end {
            bail!("User string token {token:#x} outside #US heap");
        }
        let (len, hdr) = read_compressed_u32(&self.data[base..end])?;
        let raw = self
            .data
            .get(base + hdr..base + hdr + len as usize)
            .ok_or_else(|| Error::new(format!("Truncated #US string at {token:#x}")))?;
        // Last byte is a terminal flag byte when length is odd.
        let byte_len = raw.len() & !1;
        let units: Vec<u16> = raw[..byte_len].chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect();
        String::from_utf16(&units).map_err(|e| Error::new(format!("Invalid UTF-16 string {token:#x}: {e}")))
    }

    /// Full .NET name of a TypeDef (1-based row index), using `+` for nested classes.
    pub fn type_def_full_name(&self, td: u32) -> String {
        let Some(row) = self.type_defs.get(td.saturating_sub(1) as usize) else {
            return format!("<invalid_typedef_{td}>");
        };
        if let Some(&enc) = self.enclosing_map.get(&td) {
            return format!("{}+{}", self.type_def_full_name(enc), row.name);
        }
        if row.namespace.is_empty() {
            row.name.clone()
        } else {
            format!("{}.{}", row.namespace, row.name)
        }
    }

    /// Full .NET name of a TypeRef (1-based row index), using `+` for nested type refs.
    pub fn type_ref_full_name(&self, tr: u32) -> String {
        let Some(row) = self.type_refs.get(tr.saturating_sub(1) as usize) else {
            return format!("<invalid_typeref_{tr}>");
        };
        if let ResolutionScope::TypeRef(enc) = row.scope {
            return format!("{}+{}", self.type_ref_full_name(enc), row.name);
        }
        if row.namespace.is_empty() {
            row.name.clone()
        } else {
            format!("{}.{}", row.namespace, row.name)
        }
    }

    /// Field range (1-based inclusive..exclusive) owned by TypeDef `td` (1-based).
    pub fn type_fields(&self, td: u32) -> std::ops::Range<u32> {
        let idx = td as usize - 1;
        let start = self.type_defs[idx].field_list;
        let end = self
            .type_defs
            .get(idx + 1)
            .map_or(self.fields.len() as u32 + 1, |next| next.field_list);
        start..end
    }

    /// Method range (1-based inclusive..exclusive) owned by TypeDef `td` (1-based).
    pub fn type_methods(&self, td: u32) -> std::ops::Range<u32> {
        let idx = td as usize - 1;
        let start = self.type_defs[idx].method_list;
        let end = self
            .type_defs
            .get(idx + 1)
            .map_or(self.methods.len() as u32 + 1, |next| next.method_list);
        start..end
    }

    /// Find the TypeDef (1-based) that owns MethodDef `md` (1-based).
    pub fn method_owner(&self, md: u32) -> Option<u32> {
        for (i, _) in self.type_defs.iter().enumerate() {
            let td = i as u32 + 1;
            if self.type_methods(td).contains(&md) {
                return Some(td);
            }
        }
        None
    }

    /// Find the TypeDef (1-based) that owns Field `fd` (1-based).
    pub fn field_owner(&self, fd: u32) -> Option<u32> {
        for (i, _) in self.type_defs.iter().enumerate() {
            let td = i as u32 + 1;
            if self.type_fields(td).contains(&fd) {
                return Some(td);
            }
        }
        None
    }

    /// Decode a field signature blob.
    pub fn field_sig(&self, blob_idx: u32) -> Result<SigType> {
        let blob = self.blob_slice(blob_idx)?;
        let mut cur = BlobCursor::new(blob);
        let tag = cur.u8()?;
        if tag != 0x06 {
            bail!("Expected FIELD signature tag 0x06, got {tag:#x}");
        }
        cur.sig_type()
    }

    /// Decode a method signature blob.
    pub fn method_sig(&self, blob_idx: u32) -> Result<MethodSig> {
        let blob = self.blob_slice(blob_idx)?;
        let mut cur = BlobCursor::new(blob);
        let cc = cur.u8()?;
        let has_this = (cc & 0x20) != 0;
        let explicit_this = (cc & 0x40) != 0;
        let generic_count = if (cc & 0x10) != 0 { cur.compressed_u32()? } else { 0 };
        let param_count = cur.compressed_u32()? as usize;
        let ret = cur.sig_type()?;
        let mut params = Vec::with_capacity(param_count);
        for _ in 0..param_count {
            params.push(cur.sig_type()?);
        }
        Ok(MethodSig { has_this, explicit_this, generic_count, ret, params })
    }

    /// Decode a TypeSpec signature blob.
    pub fn type_spec_sig(&self, ts: u32) -> Result<SigType> {
        let blob_idx = *self
            .type_specs
            .get(ts.saturating_sub(1) as usize)
            .ok_or_else(|| Error::new(format!("Invalid TypeSpec row {ts}")))?;
        let blob = self.blob_slice(blob_idx)?;
        let mut cur = BlobCursor::new(blob);
        cur.sig_type()
    }

    /// Decode a LocalVarSig from a StandAloneSig token (`0x11xxxxxx`).
    pub fn local_var_sig(&self, token: u32) -> Result<Vec<SigType>> {
        if token == 0 {
            return Ok(Vec::new());
        }
        if (token >> 24) != 0x11 {
            bail!("Expected StandAloneSig token 0x11xxxxxx, got {token:#x}");
        }
        let row = (token & 0x00ff_ffff) as usize;
        let blob_idx = *self
            .stand_alone_sigs
            .get(row.saturating_sub(1))
            .ok_or_else(|| Error::new(format!("Invalid StandAloneSig row {row}")))?;
        let blob = self.blob_slice(blob_idx)?;
        let mut cur = BlobCursor::new(blob);
        let tag = cur.u8()?;
        if tag != 0x07 {
            bail!("Expected LOCAL_SIG tag 0x07, got {tag:#x}");
        }
        let count = cur.compressed_u32()? as usize;
        let mut locals = Vec::with_capacity(count);
        for _ in 0..count {
            locals.push(cur.sig_type()?);
        }
        Ok(locals)
    }

    /// Read raw initial data for a `FieldRVA` row (used by `RuntimeHelpers.InitializeArray`).
    pub fn field_rva_bytes(&self, field_row: u32, byte_len: usize) -> Result<Option<&[u8]>> {
        let Some(rva_row) = self.field_rvas.iter().find(|r| r.field == field_row) else {
            return Ok(None);
        };
        let off = self.rva_to_offset(rva_row.rva)?;
        let slice = self
            .data
            .get(off..off + byte_len)
            .ok_or_else(|| Error::new(format!("FieldRVA data at {:#x}+{byte_len} out of bounds", rva_row.rva)))?;
        Ok(Some(slice))
    }

    /// Name of the attribute type for a `CustomAttributeRow`.
    pub fn custom_attr_type_name(&self, ca: &CustomAttributeRow) -> Option<String> {
        match ca.ctor {
            MethodDefOrRef::MethodDef(md) => self.method_owner(md).map(|td| self.type_def_full_name(td)),
            MethodDefOrRef::MemberRef(mr) => {
                let row = self.member_refs.get(mr.saturating_sub(1) as usize)?;
                match row.class {
                    MemberRefParent::TypeDef(td) => Some(self.type_def_full_name(td)),
                    MemberRefParent::TypeRef(tr) => Some(self.type_ref_full_name(tr)),
                    _ => None,
                }
            }
        }
    }

    /// Decode a CustomAttribute's fixed and named arguments using its constructor signature.
    pub fn decode_custom_attr(&self, ca: &CustomAttributeRow) -> Result<CustomAttrData> {
        let ctor_sig = match ca.ctor {
            MethodDefOrRef::MethodDef(md) => {
                let row = self.methods.get(md.saturating_sub(1) as usize).ok_or_else(|| Error::new("bad md"))?;
                self.method_sig(row.signature)?
            }
            MethodDefOrRef::MemberRef(mr) => {
                let row = self.member_refs.get(mr.saturating_sub(1) as usize).ok_or_else(|| Error::new("bad mr"))?;
                self.method_sig(row.signature)?
            }
        };
        let blob = self.blob_slice(ca.value_blob)?;
        let mut cur = BlobCursor::new(blob);
        let prolog = cur.u16()?;
        if prolog != 0x0001 {
            bail!("Invalid CustomAttribute prolog {prolog:#x}");
        }
        let mut fixed = Vec::with_capacity(ctor_sig.params.len());
        for p in &ctor_sig.params {
            fixed.push(cur.attr_arg(p)?);
        }
        let num_named = if cur.remaining() >= 2 { cur.u16()? } else { 0 };
        let mut named = Vec::with_capacity(num_named as usize);
        for _ in 0..num_named {
            let _kind = cur.u8()?; // 0x53 = field, 0x54 = property
            let elem = cur.u8()?;
            let name = cur.ser_string()?.unwrap_or_default();
            let ty = match elem {
                0x02 => SigType::Bool,
                0x04 => SigType::I1,
                0x05 => SigType::U1,
                0x06 => SigType::I2,
                0x07 => SigType::U2,
                0x08 => SigType::I4,
                0x09 => SigType::U4,
                0x0a => SigType::I8,
                0x0b => SigType::U8,
                0x0c => SigType::R4,
                0x0d => SigType::R8,
                0x0e => SigType::String,
                _ => bail!("Unsupported custom attribute named element type {elem:#x}"),
            };
            let val = cur.attr_arg(&ty)?;
            named.push((name, val));
        }
        Ok(CustomAttrData { fixed, named })
    }

    /// Decode the CIL body of MethodDef `md` (1-based). Returns `None` if RVA == 0 (abstract/extern).
    pub fn method_body(&self, md: u32) -> Result<Option<MethodBody>> {
        let row = self
            .methods
            .get(md.saturating_sub(1) as usize)
            .ok_or_else(|| Error::new(format!("MethodDef {md} out of bounds")))?;
        if row.rva == 0 {
            return Ok(None);
        }
        let off = self.rva_to_offset(row.rva)?;
        let first = *self.data.get(off).ok_or_else(|| Error::new("Truncated CIL header"))?;
        let (code_off, code_size, max_stack, local_sig_tok, init_locals) = match first & 0x3 {
            0x2 => {
                // Tiny header
                (off + 1, (first >> 2) as usize, 8u16, 0u32, false)
            }
            0x3 => {
                // Fat header (12 bytes)
                let flags = ru16(&self.data, off)?;
                let hdr_dwords = (flags >> 12) as usize;
                let max_stack = ru16(&self.data, off + 2)?;
                let code_size = ru32(&self.data, off + 4)? as usize;
                let local_tok = ru32(&self.data, off + 8)?;
                let init_locals = (flags & 0x10) != 0;
                (off + hdr_dwords * 4, code_size, max_stack, local_tok, init_locals)
            }
            _ => bail!("Unknown CIL method header format {first:#x} at RVA {:#x}", row.rva),
        };
        let code = self
            .data
            .get(code_off..code_off + code_size)
            .ok_or_else(|| Error::new(format!("Truncated CIL body for {}", row.name)))?;
        let locals = self.local_var_sig(local_sig_tok)?;
        let instructions = decode_cil(code)?;
        Ok(Some(MethodBody { max_stack, locals, init_locals, instructions }))
    }
}

fn decode_type_def_or_ref(raw: u32) -> TypeDefOrRef {
    if raw == 0 {
        return TypeDefOrRef::None;
    }
    let row = raw >> 2;
    if row == 0 {
        return TypeDefOrRef::None;
    }
    match raw & 3 {
        0 => TypeDefOrRef::TypeDef(row),
        1 => TypeDefOrRef::TypeRef(row),
        2 => TypeDefOrRef::TypeSpec(row),
        _ => TypeDefOrRef::None,
    }
}

fn decode_method_def_or_ref(raw: u32) -> MethodDefOrRef {
    match raw & 1 {
        0 => MethodDefOrRef::MethodDef(raw >> 1),
        _ => MethodDefOrRef::MemberRef(raw >> 1),
    }
}

struct BlobCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> BlobCursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn u8(&mut self) -> Result<u8> {
        let &b = self.bytes.get(self.pos).ok_or_else(|| Error::new("Unexpected end of CLI blob"))?;
        self.pos += 1;
        Ok(b)
    }

    fn u16(&mut self) -> Result<u16> {
        let v = ru16(self.bytes, self.pos)?;
        self.pos += 2;
        Ok(v)
    }

    fn u32(&mut self) -> Result<u32> {
        let v = ru32(self.bytes, self.pos)?;
        self.pos += 4;
        Ok(v)
    }

    fn u64(&mut self) -> Result<u64> {
        let v = ru64(self.bytes, self.pos)?;
        self.pos += 8;
        Ok(v)
    }

    fn compressed_u32(&mut self) -> Result<u32> {
        let (val, used) = read_compressed_u32(&self.bytes[self.pos..])?;
        self.pos += used;
        Ok(val)
    }

    fn ser_string(&mut self) -> Result<Option<String>> {
        let first = *self.bytes.get(self.pos).ok_or_else(|| Error::new("Unexpected EOF reading SerString"))?;
        if first == 0xff {
            self.pos += 1;
            return Ok(None);
        }
        let len = self.compressed_u32()? as usize;
        let slice = self
            .bytes
            .get(self.pos..self.pos + len)
            .ok_or_else(|| Error::new("Truncated SerString in CustomAttribute"))?;
        self.pos += len;
        let s = std::str::from_utf8(slice).map_err(|e| Error::new(format!("Invalid UTF-8 SerString: {e}")))?;
        Ok(Some(s.to_owned()))
    }

    fn attr_arg(&mut self, ty: &SigType) -> Result<AttrArg> {
        Ok(match ty {
            SigType::Bool => AttrArg::Bool(self.u8()? != 0),
            SigType::I1 => AttrArg::I8(self.u8()? as i8),
            SigType::U1 => AttrArg::U8(self.u8()?),
            SigType::I2 => AttrArg::I16(self.u16()? as i16),
            SigType::U2 | SigType::Char => AttrArg::U16(self.u16()?),
            SigType::I4 => AttrArg::I32(self.u32()? as i32),
            SigType::U4 => AttrArg::U32(self.u32()?),
            SigType::I8 => AttrArg::I64(self.u64()? as i64),
            SigType::U8 => AttrArg::U64(self.u64()?),
            SigType::R4 => AttrArg::F32(f32::from_bits(self.u32()?)),
            SigType::R8 => AttrArg::F64(f64::from_bits(self.u64()?)),
            SigType::String => AttrArg::String(self.ser_string()?),
            // Enum fixed arguments in custom attributes default to 4-byte int32 if not otherwise specified.
            SigType::ValueType(_) => AttrArg::I32(self.u32()? as i32),
            other => bail!("Unsupported CustomAttribute argument type {other:?}"),
        })
    }

    fn sig_type(&mut self) -> Result<SigType> {
        loop {
            let elem = self.u8()?;
            return Ok(match elem {
                0x01 => SigType::Void,
                0x02 => SigType::Bool,
                0x03 => SigType::Char,
                0x04 => SigType::I1,
                0x05 => SigType::U1,
                0x06 => SigType::I2,
                0x07 => SigType::U2,
                0x08 => SigType::I4,
                0x09 => SigType::U4,
                0x0a => SigType::I8,
                0x0b => SigType::U8,
                0x0c => SigType::R4,
                0x0d => SigType::R8,
                0x0e => SigType::String,
                0x0f => SigType::Ptr(Box::new(self.sig_type()?)),
                0x10 => SigType::ByRef(Box::new(self.sig_type()?)),
                0x11 => SigType::ValueType(decode_type_def_or_ref(self.compressed_u32()?)),
                0x12 => SigType::Class(decode_type_def_or_ref(self.compressed_u32()?)),
                0x13 => SigType::Var(self.compressed_u32()?),
                0x15 => {
                    let kind = self.u8()?;
                    let is_value = kind == 0x11;
                    let generic = decode_type_def_or_ref(self.compressed_u32()?);
                    let argc = self.compressed_u32()? as usize;
                    let mut args = Vec::with_capacity(argc);
                    for _ in 0..argc {
                        args.push(self.sig_type()?);
                    }
                    SigType::GenericInst { is_value, generic, args }
                }
                0x18 => SigType::I,
                0x19 => SigType::U,
                0x1c => SigType::Object,
                0x1d => SigType::SzArray(Box::new(self.sig_type()?)),
                0x1e => SigType::MVar(self.compressed_u32()?),
                // CMOD_REQD / CMOD_OPT / PINNED: skip modifier and parse underlying type
                0x1f | 0x20 => {
                    let _tok = self.compressed_u32()?;
                    continue;
                }
                0x45 => continue, // PINNED
                _ => bail!("Unsupported CLI signature element type {elem:#x}"),
            });
        }
    }
}

fn read_compressed_u32(bytes: &[u8]) -> Result<(u32, usize)> {
    let &b0 = bytes.first().ok_or_else(|| Error::new("Empty compressed u32"))?;
    if b0 & 0x80 == 0 {
        Ok((u32::from(b0), 1))
    } else if b0 & 0xc0 == 0x80 {
        let &b1 = bytes.get(1).ok_or_else(|| Error::new("Truncated 2-byte compressed u32"))?;
        Ok((((u32::from(b0 & 0x3f)) << 8) | u32::from(b1), 2))
    } else if b0 & 0xe0 == 0xc0 {
        if bytes.len() < 4 {
            bail!("Truncated 4-byte compressed u32");
        }
        let v = ((u32::from(b0 & 0x1f)) << 24)
            | (u32::from(bytes[1]) << 16)
            | (u32::from(bytes[2]) << 8)
            | u32::from(bytes[3]);
        Ok((v, 4))
    } else {
        bail!("Invalid compressed u32 lead byte {b0:#x}")
    }
}

/// Decode a CIL method bytecode stream into structured instructions.
pub fn decode_cil(code: &[u8]) -> Result<Vec<CilInsn>> {
    let mut out = Vec::new();
    let mut pc = 0usize;
    let len = code.len();

    let take_i8 = |pc: &mut usize| -> Result<i8> {
        let &b = code.get(*pc).ok_or_else(|| Error::new("Truncated CIL i8 operand"))?;
        *pc += 1;
        Ok(b as i8)
    };
    let take_u8 = |pc: &mut usize| -> Result<u8> {
        let &b = code.get(*pc).ok_or_else(|| Error::new("Truncated CIL u8 operand"))?;
        *pc += 1;
        Ok(b)
    };
    let take_u16 = |pc: &mut usize| -> Result<u16> {
        let v = ru16(code, *pc)?;
        *pc += 2;
        Ok(v)
    };
    let take_i32 = |pc: &mut usize| -> Result<i32> {
        let v = ru32(code, *pc)? as i32;
        *pc += 4;
        Ok(v)
    };
    let take_u32 = |pc: &mut usize| -> Result<u32> {
        let v = ru32(code, *pc)?;
        *pc += 4;
        Ok(v)
    };
    let take_u64 = |pc: &mut usize| -> Result<u64> {
        let v = ru64(code, *pc)?;
        *pc += 8;
        Ok(v)
    };

    while pc < len {
        let start = pc as u32;
        let b = take_u8(&mut pc)?;
        let op = match b {
            0x00 => CilOp::Nop,
            0x01 => CilOp::Break,
            0x02..=0x05 => CilOp::LdArg(u16::from(b - 0x02)),
            0x06..=0x09 => CilOp::LdLoc(u16::from(b - 0x06)),
            0x0a..=0x0d => CilOp::StLoc(u16::from(b - 0x0a)),
            0x0e => CilOp::LdArg(u16::from(take_u8(&mut pc)?)),
            0x0f => CilOp::LdArga(u16::from(take_u8(&mut pc)?)),
            0x10 => CilOp::StArg(u16::from(take_u8(&mut pc)?)),
            0x11 => CilOp::LdLoc(u16::from(take_u8(&mut pc)?)),
            0x12 => CilOp::LdLoca(u16::from(take_u8(&mut pc)?)),
            0x13 => CilOp::StLoc(u16::from(take_u8(&mut pc)?)),
            0x14 => CilOp::LdNull,
            0x15 => CilOp::LdcI4(-1),
            0x16..=0x1e => CilOp::LdcI4(i32::from(b - 0x16)),
            0x1f => CilOp::LdcI4(i32::from(take_i8(&mut pc)?)),
            0x20 => CilOp::LdcI4(take_i32(&mut pc)?),
            0x21 => CilOp::LdcI8(take_u64(&mut pc)? as i64),
            0x22 => CilOp::LdcR4(f32::from_bits(take_u32(&mut pc)?)),
            0x23 => CilOp::LdcR8(f64::from_bits(take_u64(&mut pc)?)),
            0x25 => CilOp::Dup,
            0x26 => CilOp::Pop,
            0x28 => CilOp::Call(take_u32(&mut pc)?),
            0x2a => CilOp::Ret,
            // Short branches (i8 relative to next instruction)
            0x2b..=0x37 => {
                let delta = i64::from(take_i8(&mut pc)?);
                let target = (pc as i64 + delta) as u32;
                match b {
                    0x2b => CilOp::Br(target),
                    0x2c => CilOp::BrFalse(target),
                    0x2d => CilOp::BrTrue(target),
                    0x2e => CilOp::Beq(target),
                    0x2f => CilOp::Bge(target),
                    0x30 => CilOp::Bgt(target),
                    0x31 => CilOp::Ble(target),
                    0x32 => CilOp::Blt(target),
                    0x33 => CilOp::BneUn(target),
                    0x34 => CilOp::BgeUn(target),
                    0x35 => CilOp::BgtUn(target),
                    0x36 => CilOp::BleUn(target),
                    _ => CilOp::BltUn(target),
                }
            }
            // Long branches (i32 relative to next instruction)
            0x38..=0x44 => {
                let delta = i64::from(take_i32(&mut pc)?);
                let target = (pc as i64 + delta) as u32;
                match b {
                    0x38 => CilOp::Br(target),
                    0x39 => CilOp::BrFalse(target),
                    0x3a => CilOp::BrTrue(target),
                    0x3b => CilOp::Beq(target),
                    0x3c => CilOp::Bge(target),
                    0x3d => CilOp::Bgt(target),
                    0x3e => CilOp::Ble(target),
                    0x3f => CilOp::Blt(target),
                    0x40 => CilOp::BneUn(target),
                    0x41 => CilOp::BgeUn(target),
                    0x42 => CilOp::BgtUn(target),
                    0x43 => CilOp::BleUn(target),
                    _ => CilOp::BltUn(target),
                }
            }
            0x45 => {
                let count = take_u32(&mut pc)? as usize;
                let base = pc + count * 4;
                let mut targets = Vec::with_capacity(count);
                for _ in 0..count {
                    let delta = i64::from(take_i32(&mut pc)?);
                    targets.push((base as i64 + delta) as u32);
                }
                CilOp::Switch(targets)
            }
            0x46 => CilOp::LdIndI1,
            0x47 => CilOp::LdIndU1,
            0x48 => CilOp::LdIndI2,
            0x49 => CilOp::LdIndU2,
            0x4a => CilOp::LdIndI4,
            0x4b => CilOp::LdIndU4,
            0x4c | 0x4d => CilOp::LdIndI8,
            0x4e => CilOp::LdIndR4,
            0x4f => CilOp::LdIndR8,
            0x50 => CilOp::LdIndRef,
            0x51 => CilOp::StIndRef,
            0x52 => CilOp::StIndI1,
            0x53 => CilOp::StIndI2,
            0x54 => CilOp::StIndI4,
            0x55 => CilOp::StIndI8,
            0x56 => CilOp::StIndR4,
            0x57 => CilOp::StIndR8,
            0x58 | 0xd6 | 0xd7 => CilOp::Add,
            0x59 | 0xd8 | 0xd9 => CilOp::Sub,
            0x5a | 0xda | 0xdb => CilOp::Mul,
            0x5b => CilOp::Div,
            0x5c => CilOp::DivUn,
            0x5d => CilOp::Rem,
            0x5e => CilOp::RemUn,
            0x5f => CilOp::And,
            0x60 => CilOp::Or,
            0x61 => CilOp::Xor,
            0x62 => CilOp::Shl,
            0x63 => CilOp::Shr,
            0x64 => CilOp::ShrUn,
            0x65 => CilOp::Neg,
            0x66 => CilOp::Not,
            0x67 | 0xb3 | 0x82 => CilOp::ConvI1,
            0x68 | 0xb5 | 0x83 => CilOp::ConvI2,
            0x69 | 0xb7 | 0x84 => CilOp::ConvI4,
            0x6a | 0xb9 | 0x85 => CilOp::ConvI8,
            0x6b => CilOp::ConvR4,
            0x6c => CilOp::ConvR8,
            0x6d | 0xb8 | 0x88 => CilOp::ConvU4,
            0x6e | 0xba | 0x89 => CilOp::ConvU8,
            0x6f => CilOp::CallVirt(take_u32(&mut pc)?),
            0x70 => CilOp::CpObj(take_u32(&mut pc)?),
            0x71 => CilOp::LdObj(take_u32(&mut pc)?),
            0x72 => CilOp::LdStr(take_u32(&mut pc)?),
            0x73 => CilOp::NewObj(take_u32(&mut pc)?),
            0x74 => CilOp::CastClass(take_u32(&mut pc)?),
            0x75 => CilOp::IsInst(take_u32(&mut pc)?),
            0x76 => CilOp::ConvRUn,
            0x79 => CilOp::Unbox(take_u32(&mut pc)?),
            0x7a => CilOp::Throw,
            0x7b => CilOp::LdFld(take_u32(&mut pc)?),
            0x7c => CilOp::LdFlda(take_u32(&mut pc)?),
            0x7d => CilOp::StFld(take_u32(&mut pc)?),
            0x7e => CilOp::LdSfld(take_u32(&mut pc)?),
            0x7f => CilOp::LdSflda(take_u32(&mut pc)?),
            0x80 => CilOp::StSfld(take_u32(&mut pc)?),
            0x81 => CilOp::StObj(take_u32(&mut pc)?),
            0x8c => CilOp::Box(take_u32(&mut pc)?),
            0x8d => CilOp::NewArr(take_u32(&mut pc)?),
            0x8e => CilOp::LdLen,
            0x8f => CilOp::LdElema(take_u32(&mut pc)?),
            0x90 => CilOp::LdElemI1,
            0x91 => CilOp::LdElemU1,
            0x92 => CilOp::LdElemI2,
            0x93 => CilOp::LdElemU2,
            0x94 => CilOp::LdElemI4,
            0x95 => CilOp::LdElemU4,
            0x96 | 0x97 => CilOp::LdElemI8,
            0x98 => CilOp::LdElemR4,
            0x99 => CilOp::LdElemR8,
            0x9a => CilOp::LdElemRef,
            0x9b | 0x9f => CilOp::StElemI8,
            0x9c => CilOp::StElemI1,
            0x9d => CilOp::StElemI2,
            0x9e => CilOp::StElemI4,
            0xa0 => CilOp::StElemR4,
            0xa1 => CilOp::StElemR8,
            0xa2 => CilOp::StElemRef,
            0xa3 => CilOp::LdElem(take_u32(&mut pc)?),
            0xa4 => CilOp::StElem(take_u32(&mut pc)?),
            0xa5 => CilOp::UnboxAny(take_u32(&mut pc)?),
            0xd0 => CilOp::LdToken(take_u32(&mut pc)?),
            0xd1 | 0xb6 | 0x87 => CilOp::ConvU2,
            0xd2 | 0xb4 | 0x86 => CilOp::ConvU1,
            0xd3 | 0xd4 | 0x8a => CilOp::ConvI,
            0xe0 | 0xd5 | 0x8b => CilOp::ConvU,
            0xdf => CilOp::StIndI8, // stind.i
            0xdd => {
                let delta = i64::from(take_i32(&mut pc)?);
                CilOp::Leave((pc as i64 + delta) as u32)
            }
            0xde => {
                let delta = i64::from(take_i8(&mut pc)?);
                CilOp::Leave((pc as i64 + delta) as u32)
            }
            0xfe => {
                let b2 = take_u8(&mut pc)?;
                match b2 {
                    0x01 => CilOp::Ceq,
                    0x02 => CilOp::Cgt,
                    0x03 => CilOp::CgtUn,
                    0x04 => CilOp::Clt,
                    0x05 => CilOp::CltUn,
                    0x06 => CilOp::LdFtn(take_u32(&mut pc)?),
                    0x07 => CilOp::LdVirtFtn(take_u32(&mut pc)?),
                    0x09 => CilOp::LdArg(take_u16(&mut pc)?),
                    0x0a => CilOp::LdArga(take_u16(&mut pc)?),
                    0x0b => CilOp::StArg(take_u16(&mut pc)?),
                    0x0c => CilOp::LdLoc(take_u16(&mut pc)?),
                    0x0d => CilOp::LdLoca(take_u16(&mut pc)?),
                    0x0e => CilOp::StLoc(take_u16(&mut pc)?),
                    0x0f => CilOp::LocAlloc,
                    0x13 => CilOp::Volatile,
                    0x14 => CilOp::Tail,
                    0x15 => CilOp::InitObj(take_u32(&mut pc)?),
                    0x16 => CilOp::Constrained(take_u32(&mut pc)?),
                    0x1c => CilOp::SizeOf(take_u32(&mut pc)?),
                    0x1e => CilOp::Readonly,
                    _ => bail!("Unsupported 2-byte CIL opcode 0xFE {b2:02X} at IL_{start:04X}"),
                }
            }
            _ => bail!("Unsupported CIL opcode 0x{b:02X} at IL_{start:04X}"),
        };
        out.push(CilInsn { offset: start, next_offset: pc as u32, op });
    }
    Ok(out)
}

fn read_cstr(data: &[u8], heap_start: usize, heap_len: usize, idx: usize) -> String {
    if idx >= heap_len {
        return String::new();
    }
    let slice = &data[heap_start + idx..heap_start + heap_len];
    let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
    String::from_utf8_lossy(&slice[..end]).into_owned()
}

fn ru16(data: &[u8], off: usize) -> Result<u16> {
    let b: [u8; 2] = data
        .get(off..off + 2)
        .ok_or_else(|| Error::new(format!("Read u16 at {off:#x} out of bounds")))?
        .try_into()
        .unwrap();
    Ok(u16::from_le_bytes(b))
}

fn ru32(data: &[u8], off: usize) -> Result<u32> {
    let b: [u8; 4] = data
        .get(off..off + 4)
        .ok_or_else(|| Error::new(format!("Read u32 at {off:#x} out of bounds")))?
        .try_into()
        .unwrap();
    Ok(u32::from_le_bytes(b))
}

fn ru64(data: &[u8], off: usize) -> Result<u64> {
    let b: [u8; 8] = data
        .get(off..off + 8)
        .ok_or_else(|| Error::new(format!("Read u64 at {off:#x} out of bounds")))?
        .try_into()
        .unwrap();
    Ok(u64::from_le_bytes(b))
}
