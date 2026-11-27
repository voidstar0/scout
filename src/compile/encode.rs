//! v0x6F bytecode instruction encoder, label patcher, and binary program serializer.
//!
//! Produces complete v0x6F program payloads accepted by both `Program::parse` / `Metadata::parse`
//! and the game engine's `scrProgram` resource placer (`03E091C0` / `03E09470`).

use std::collections::HashMap;

use crate::error::{bail, Result};
use crate::instruction::{OPCODE_MULTIPLIER, OPERAND_MASK, OPERAND_MULTIPLIER};
use crate::names::joaat;
use crate::op;
use crate::opcodes;
use crate::program::{
    field, HEADER_SIZE, IMPORT_RECORD as IMPORT_RECORD_SIZE, PAYLOAD_POINTER_BASE, POINTER_OFFSET_MASK, SIGNATURE,
    SIGNATURE_OFFSET, TYPE_RECORD as TYPE_RECORD_SIZE,
};
use crate::type_names::murmur64;

const OPCODE_DECODE_MULT: u16 = OPCODE_MULTIPLIER;
const OPERAND_DECODE_MULT: u8 = OPERAND_MULTIPLIER;

/// Multiplicative inverse of `a` (must be odd) modulo 2^16 via Newton's method.
const fn inv_u16(a: u16) -> u16 {
    let mut x: u16 = 1;
    let mut i = 0;
    while i < 5 {
        x = x.wrapping_mul(2u16.wrapping_sub(a.wrapping_mul(x)));
        i += 1;
    }
    x
}

/// Multiplicative inverse of `a` (must be odd) modulo 2^8 via Newton's method.
const fn inv_u8(a: u8) -> u8 {
    let mut x: u8 = 1;
    let mut i = 0;
    while i < 4 {
        x = x.wrapping_mul(2u8.wrapping_sub(a.wrapping_mul(x)));
        i += 1;
    }
    x
}

const OPCODE_ENCODE_MULT: u16 = inv_u16(OPCODE_DECODE_MULT);
const OPERAND_ENCODE_MULT: u8 = inv_u8(OPERAND_DECODE_MULT);

const _: () = assert!(OPCODE_ENCODE_MULT.wrapping_mul(OPCODE_DECODE_MULT) == 1);
const _: () = assert!(OPERAND_ENCODE_MULT.wrapping_mul(OPERAND_DECODE_MULT) == 1);

/// Encode a single decoded opcode + plain operand bytes into the v0x6F code stream.
pub fn encode_instruction(opcode: u16, operands: &[u8], out: &mut Vec<u8>) -> Result<()> {
    let Some(info) = opcodes::info(opcode) else {
        bail!("Cannot encode unknown opcode {opcode:#x}");
    };
    if operands.len() != usize::from(info.width) {
        bail!(
            "Opcode {opcode:#05x} expects {} operand bytes, got {}",
            info.width,
            operands.len()
        );
    }
    let raw_op = opcode.wrapping_mul(OPCODE_ENCODE_MULT);
    out.extend_from_slice(&raw_op.to_le_bytes());
    for (pos, &plain) in operands.iter().enumerate() {
        let encoded = plain.wrapping_mul(OPERAND_ENCODE_MULT) ^ OPERAND_MASK[pos];
        out.push(encoded);
    }
    Ok(())
}

/// Patch encoded operand bytes in-place inside an already-emitted code buffer.
fn patch_operands(code: &mut [u8], ins_pc: usize, plain_operands: &[u8]) {
    let start = ins_pc + 2;
    for (pos, &plain) in plain_operands.iter().enumerate() {
        code[start + pos] = plain.wrapping_mul(OPERAND_ENCODE_MULT) ^ OPERAND_MASK[pos];
    }
}

/// Encode the GC reference bitmap descriptor used at `type+0x08` and `hdr+0x160`.
///
/// Exact inverse of the engine's bitmap encoder at RVA `00070A30`:
/// - No GC references -> `(size_bytes << 3) | 1`
/// - Every 8-byte slot is a GC reference -> `((size_bytes + 7) & !7) | 2`
/// - Mixed, `size_bytes <= 0xff8` and highest ref slot `<= 50` ->
///   `(((size_bytes + 7) & 0xff8)) | ((bitmask & 0x7_ffff_ffff_ffff) << 12) | 3`
/// - Larger mixed types return `GcBitmap::External` (stored in constant pool with tag `6` for
///   globals, or bitmap pool with tag `4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GcBitmap {
    Inline(u64),
    /// Raw u64-word bitmap for large global frames (> 0xff8 bytes or ref slot > 50).
    External { size_bytes: u64, words: Vec<u64> },
}

pub fn encode_gc_bitmap(size_bytes: u64, ref_slots: &[u64]) -> GcBitmap {
    if size_bytes == 0 || ref_slots.is_empty() {
        return GcBitmap::Inline((size_bytes << 3) | 1);
    }
    let total_slots = size_bytes.div_ceil(8);
    let mut words = vec![0u64; (total_slots as usize).div_ceil(64).max(1)];
    let mut highest = 0u64;
    let mut count = 0u64;
    for &slot in ref_slots {
        if slot < total_slots {
            let w = (slot / 64) as usize;
            let b = slot % 64;
            if (words[w] & (1u64 << b)) == 0 {
                words[w] |= 1u64 << b;
                count += 1;
                highest = highest.max(slot);
            }
        }
    }
    if count == 0 {
        return GcBitmap::Inline((size_bytes << 3) | 1);
    }
    if count == total_slots {
        let aligned = (size_bytes + 7) & !7;
        return GcBitmap::Inline(aligned | 2);
    }
    if size_bytes <= 0xff8 && highest <= 0x32 {
        let aligned = (size_bytes + 7) & 0xff8;
        let shifted = (words[0] << 12) & 0x7fff_ffff_ffff_f000;
        return GcBitmap::Inline(aligned | shifted | 3);
    }
    GcBitmap::External { size_bytes, words }
}

/// Symbolic label inside a function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LabelId(pub u32);

/// Symbolic function identifier inside the program being assembled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FuncId(pub u32);

/// A single instruction in our assembler IR before PC assignment and operand encoding.
#[derive(Clone, Debug)]
pub enum AsmOp {
    /// Raw opcode with fixed, already-resolved plain operand bytes.
    Raw { opcode: u16, operands: Vec<u8> },
    /// Define a branch target label at the current PC.
    Label(LabelId),
    /// Unconditional jump (`0x09C`, i32 displacement relative to `pc + 2`).
    Jump(LabelId),
    /// Conditional branch (`0x09F`, `0x0A1`, `0x0A2`, `0x0A4`, `0x0A5..=0x0C4`, i32 displacement).
    Branch { opcode: u16, target: LabelId },
    /// Switch jump table (`0x09E`: u32 count, u32 constant-pool offset of i32 deltas from `pc + 2`).
    Switch { targets: Vec<LabelId> },
    /// Direct call to a local function in this program (`0x085`: import=0, u32 pc).
    CallLocal(FuncId),
    /// Push function handle for a local function (`0x07E`: import=0, u32 pc).
    LoadLocalFunc(FuncId),
    /// Push a string literal (`0x034`: u32 constant-pool offset of a `System.String` object).
    PushString(String),
    /// Push the index of an array-initializer byte blob (`0x02E` pushing u32 descriptor index).
    PushArrayInitIndex(Vec<u8>),
}

/// Constant-pool builder for strings, switch tables, and array initializers.
#[derive(Default)]
pub struct ConstantPool {
    pub bytes: Vec<u8>,
    strings: HashMap<String, u32>,
    /// Array initializer descriptors: `(offset_in_constants, byte_len)` for `hdr+0x98`.
    pub array_inits: Vec<(u32, u32)>,
}

impl ConstantPool {
    pub fn align(&mut self, alignment: usize) {
        let rem = self.bytes.len() % alignment;
        if rem != 0 {
            self.bytes.resize(self.bytes.len() + (alignment - rem), 0);
        }
    }

    /// Intern a `System.String` object in the constant pool and return its pool-relative offset.
    ///
    /// Layout verified against `03DE76A7` (`PUSH_STRING`) and `Program::string_literal`:
    /// - `+0x00`: u64 = 0 (filled at runtime with `&builtin_types[6]`)
    /// - `+0x08`: u32 = byte length (excluding NUL)
    /// - `+0x0C`: u32 = byte length + 1 (capacity)
    /// - `+0x10`: u32 = 1 (element byte size)
    /// - `+0x14`: u32 = 0 (flags; bit 2 = indirect)
    /// - `+0x18`: u64 = `((len + 1) << 3) | 1` (no-ref GC bitmap)
    /// - `+0x20`: u64 = 0 (filled at runtime with `&builtin_types[18]`)
    /// - `+0x28`: UTF-8 bytes + trailing NUL
    pub fn intern_string(&mut self, text: &str) -> u32 {
        if let Some(&off) = self.strings.get(text) {
            return off;
        }
        self.align(8);
        let offset = self.bytes.len() as u32;
        let raw = text.as_bytes();
        let len = raw.len() as u32;
        let cap = len + 1;
        let gc = (u64::from(cap) << 3) | 1;
        self.bytes.extend_from_slice(&0u64.to_le_bytes()); // +0x00
        self.bytes.extend_from_slice(&len.to_le_bytes()); // +0x08
        self.bytes.extend_from_slice(&cap.to_le_bytes()); // +0x0C
        self.bytes.extend_from_slice(&1u32.to_le_bytes()); // +0x10
        self.bytes.extend_from_slice(&0u32.to_le_bytes()); // +0x14
        self.bytes.extend_from_slice(&gc.to_le_bytes()); // +0x18
        self.bytes.extend_from_slice(&0u64.to_le_bytes()); // +0x20
        self.bytes.extend_from_slice(raw);
        self.bytes.push(0); // NUL terminator
        self.align(8);
        self.strings.insert(text.to_owned(), offset);
        offset
    }

    /// Append raw bytes for an array initializer (`0x17C`) and return its descriptor index.
    pub fn add_array_init(&mut self, data: &[u8]) -> u32 {
        self.align(8);
        let offset = self.bytes.len() as u32;
        self.bytes.extend_from_slice(data);
        self.align(4);
        let index = self.array_inits.len() as u32;
        self.array_inits.push((offset, data.len() as u32));
        index
    }

    /// Reserve space for a switch table of `count` i32 entries; returns the pool offset.
    pub fn reserve_switch_table(&mut self, count: usize) -> u32 {
        self.align(4);
        let offset = self.bytes.len() as u32;
        self.bytes.resize(self.bytes.len() + count * 4, 0);
        offset
    }

    /// Append raw bytes (aligned) and return the pool offset.
    pub fn push_aligned(&mut self, data: &[u8], alignment: usize) -> u32 {
        self.align(alignment);
        let offset = self.bytes.len() as u32;
        self.bytes.extend_from_slice(data);
        offset
    }
}

/// Function definition ready for assembly.
#[derive(Clone, Debug)]
pub struct AsmFunction {
    pub id: FuncId,
    pub name: String,
    pub ops: Vec<AsmOp>,
}

/// Method table entry in a type descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VTableEntry {
    /// Abstract method (`u64::MAX`).
    Abstract,
    /// Builtin method handle (`0xff_0000_0000 | (builtin_type << 8) | method`, optional unbox flag).
    Builtin { builtin_type: u8, method: u8, unbox_this: bool },
    /// Local function in this program (`import = 0`, optional bit-40 unbox flag).
    Local { func: FuncId, unbox_this: bool },
    /// Imported function from another program (`import_slot >= 1`, `pc`, optional flags).
    Imported { import_slot: u8, pc: u32, flags: u32 },
}

/// Interface/ancestor slot mapping in a type descriptor (`type+0x60`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterfaceEntry {
    pub type_index: u32,
    pub slot_offset: u32,
}

/// Local type descriptor to serialize into the program's type table (`0x88` bytes each).
#[derive(Clone, Debug)]
pub struct TypeDescSpec {
    pub full_name: String,
    pub parent: u32,
    pub size: u16,
    pub align_log2: u16,
    pub flags: u32,
    pub ref_slots: Vec<u64>,
    pub methods: Vec<VTableEntry>,
    pub interfaces: Vec<InterfaceEntry>,
}

/// Export table entry (`12` bytes each at `hdr+0x100`).
#[derive(Clone, Debug)]
pub struct ExportSpec {
    pub name_hash: u32,
    pub func: FuncId,
    pub flags: u32,
}

/// Import table entry (`24` bytes each at `hdr+0x148`).
///
/// Slot 0 is always reserved for this program itself (zeroed on disk, populated by `03E09482`).
/// Subsequent slots MUST be sorted ascending by `program_id` AND have ascending `type_end`.
#[derive(Clone, Copy, Debug)]
pub struct ImportSpec {
    pub module_hash: u64,
    pub program_id: u32,
    pub global_base: u32,
    pub type_start: u32,
    pub type_end: u32,
}

/// Complete program specification ready to assemble and serialize into v0x6F bytes.
#[derive(Clone, Debug)]
pub struct ProgramSpec {
    pub identifier: u32,
    pub main_func: Option<FuncId>,
    pub functions: Vec<AsmFunction>,
    pub types: Vec<TypeDescSpec>,
    pub exports: Vec<ExportSpec>,
    /// External imports (slot 1..N). Slot 0 (self) is inserted automatically.
    pub imports: Vec<ImportSpec>,
    pub globals_size: u32,
    pub globals_align: u32,
    pub global_ref_slots: Vec<u64>,
    pub statics_size: u32,
    pub statics_align: u32,
}

/// Result of assembling a `ProgramSpec`: serialized bytes plus assigned function PCs.
pub struct BuiltProgram {
    pub bytes: Vec<u8>,
    pub func_pcs: HashMap<FuncId, u32>,
}

/// Assemble all functions and serialize a complete v0x6F program resource.
pub fn build_program(spec: &ProgramSpec) -> Result<BuiltProgram> {
    let mut constants = ConstantPool::default();
    let mut code = Vec::<u8>::new();
    let mut func_pcs = HashMap::<FuncId, u32>::new();

    struct PendingCall {
        ins_pc: usize,
        opcode: u16,
        target: FuncId,
    }
    struct PendingSwitch {
        ins_pc: usize,
        table_offset: u32,
        targets: Vec<LabelId>,
    }

    let mut pending_calls = Vec::<PendingCall>::new();

    // Pass 1: emit each function, resolving intra-function branches/switches immediately,
    // and collecting inter-function call/handle fixups.
    for func in &spec.functions {
        let start_pc = code.len() as u32;
        func_pcs.insert(func.id, start_pc);

        let mut labels = HashMap::<LabelId, u32>::new();
        let mut pending_branches = Vec::<(usize, LabelId)>::new();
        let mut pending_switches = Vec::<PendingSwitch>::new();

        for op_item in &func.ops {
            match op_item {
                AsmOp::Label(id) => {
                    labels.insert(*id, code.len() as u32);
                }
                AsmOp::Raw { opcode, operands } => {
                    encode_instruction(*opcode, operands, &mut code)?;
                }
                AsmOp::Jump(target) => {
                    let ins_pc = code.len();
                    encode_instruction(op::JUMP, &[0, 0, 0, 0], &mut code)?;
                    pending_branches.push((ins_pc, *target));
                }
                AsmOp::Branch { opcode, target } => {
                    let Some(info) = opcodes::info(*opcode) else {
                        bail!("Unknown branch opcode {opcode:#x}");
                    };
                    if info.width != 4 {
                        bail!("Branch opcode {opcode:#x} must have 4-byte displacement, has {}", info.width);
                    }
                    let ins_pc = code.len();
                    encode_instruction(*opcode, &[0, 0, 0, 0], &mut code)?;
                    pending_branches.push((ins_pc, *target));
                }
                AsmOp::Switch { targets } => {
                    let ins_pc = code.len();
                    let table_offset = constants.reserve_switch_table(targets.len());
                    let mut operands = [0u8; 8];
                    operands[0..4].copy_from_slice(&(targets.len() as u32).to_le_bytes());
                    operands[4..8].copy_from_slice(&table_offset.to_le_bytes());
                    encode_instruction(op::SWITCH, &operands, &mut code)?;
                    pending_switches.push(PendingSwitch { ins_pc, table_offset, targets: targets.clone() });
                }
                AsmOp::CallLocal(target) => {
                    let ins_pc = code.len();
                    encode_instruction(op::CALL_SCRIPT, &[0, 0, 0, 0, 0], &mut code)?;
                    pending_calls.push(PendingCall { ins_pc, opcode: op::CALL_SCRIPT, target: *target });
                }
                AsmOp::LoadLocalFunc(target) => {
                    let ins_pc = code.len();
                    encode_instruction(0x07e, &[0, 0, 0, 0, 0], &mut code)?;
                    pending_calls.push(PendingCall { ins_pc, opcode: 0x07e, target: *target });
                }
                AsmOp::PushString(text) => {
                    let offset = constants.intern_string(text);
                    encode_instruction(op::PUSH_STRING, &offset.to_le_bytes(), &mut code)?;
                }
                AsmOp::PushArrayInitIndex(blob) => {
                    let idx = constants.add_array_init(blob);
                    encode_instruction(0x02e, &idx.to_le_bytes(), &mut code)?;
                }
            }
        }

        // Resolve intra-function branches (relative to ins_pc + 2).
        for (ins_pc, target) in pending_branches {
            let Some(&target_pc) = labels.get(&target) else {
                bail!("Function {} references undefined label {:?}", func.name, target);
            };
            let delta = i64::from(target_pc) - (ins_pc as i64 + 2);
            let delta_i32 = i32::try_from(delta)
                .map_err(|_| crate::error::Error::new(format!("Branch displacement {delta} out of i32 range")))?;
            patch_operands(&mut code, ins_pc, &delta_i32.to_le_bytes());
        }

        // Resolve switch jump tables in the constant pool.
        for sw in pending_switches {
            for (i, target) in sw.targets.iter().enumerate() {
                let Some(&target_pc) = labels.get(target) else {
                    bail!("Function {} switch references undefined label {:?}", func.name, target);
                };
                let delta = i64::from(target_pc) - (sw.ins_pc as i64 + 2);
                let delta_i32 = i32::try_from(delta)
                    .map_err(|_| crate::error::Error::new(format!("Switch displacement {delta} out of i32 range")))?;
                let pos = sw.table_offset as usize + i * 4;
                constants.bytes[pos..pos + 4].copy_from_slice(&delta_i32.to_le_bytes());
            }
        }
    }

    // Pass 2: patch inter-function local calls and function handles.
    for call in pending_calls {
        let Some(&target_pc) = func_pcs.get(&call.target) else {
            bail!("Reference to undefined local function {:?}", call.target);
        };
        let mut operands = [0u8; 5];
        operands[0] = 0; // import slot 0 = self
        operands[1..5].copy_from_slice(&target_pc.to_le_bytes());
        debug_assert!(matches!(call.opcode, op::CALL_SCRIPT | 0x07e));
        patch_operands(&mut code, call.ins_pc, &operands);
    }

    // Encode global GC bitmap (may append words to the constant pool for very large global frames).
    let (global_gc_word, global_gc_pool_off) = match encode_gc_bitmap(u64::from(spec.globals_size), &spec.global_ref_slots)
    {
        GcBitmap::Inline(word) => (word, u32::MAX),
        GcBitmap::External { size_bytes, words } => {
            let mut raw = Vec::with_capacity(words.len() * 8);
            for w in words {
                raw.extend_from_slice(&w.to_le_bytes());
            }
            let off = constants.push_aligned(&raw, 8);
            ((size_bytes << 3) | 6, off)
        }
    };

    // Ensure non-empty constant pool (matching shipped tiny scripts, which have at least 1 byte).
    if constants.bytes.is_empty() {
        constants.bytes.push(0);
    }

    // Assemble the flat resource payload starting with the 0x180-byte header.
    let mut out = vec![0u8; HEADER_SIZE];

    let align_out = |buf: &mut Vec<u8>, align: usize| {
        let rem = buf.len() % align;
        if rem != 0 {
            buf.resize(buf.len() + (align - rem), 0);
        }
    };

    // 1. Code segment at +0x180 (16-byte aligned).
    let code_offset = out.len();
    out.extend_from_slice(&code);
    align_out(&mut out, 16);

    // 2. Constant pool (16-byte aligned).
    let const_offset = out.len();
    out.extend_from_slice(&constants.bytes);
    align_out(&mut out, 16);

    // 3. Per-type method tables and interface tables.
    struct TypeTableOffsets {
        methods_off: usize,
        ifaces_off: usize,
    }
    let mut type_aux = Vec::with_capacity(spec.types.len());
    for ty in &spec.types {
        align_out(&mut out, 8);
        let methods_off = if ty.methods.is_empty() { 0 } else { out.len() };
        for entry in &ty.methods {
            let raw: u64 = match *entry {
                VTableEntry::Abstract => u64::MAX,
                VTableEntry::Builtin { builtin_type, method, unbox_this } => {
                    let mut v = 0x0000_00ff_0000_0000u64 | (u64::from(builtin_type) << 8) | u64::from(method);
                    if unbox_this {
                        v |= 1u64 << 40;
                    }
                    v
                }
                VTableEntry::Local { func, unbox_this } => {
                    let Some(&pc) = func_pcs.get(&func) else {
                        bail!("VTable entry references undefined local function {:?}", func);
                    };
                    let mut v = u64::from(pc);
                    if unbox_this {
                        v |= 1u64 << 40;
                    }
                    v
                }
                VTableEntry::Imported { import_slot, pc, flags } => {
                    u64::from(pc) | (u64::from(import_slot) << 32) | (u64::from(flags) << 40)
                }
            };
            out.extend_from_slice(&raw.to_le_bytes());
        }
        align_out(&mut out, 8);
        let ifaces_off = if ty.interfaces.is_empty() { 0 } else { out.len() };
        for iface in &ty.interfaces {
            out.extend_from_slice(&iface.type_index.to_le_bytes());
            out.extend_from_slice(&iface.slot_offset.to_le_bytes());
        }
        type_aux.push(TypeTableOffsets { methods_off, ifaces_off });
    }
    align_out(&mut out, 16);

    // 4. Local type descriptor table (`0x88` bytes each).
    let type_table_offset = if spec.types.is_empty() { 0 } else { out.len() };
    for (idx, (ty, aux)) in spec.types.iter().zip(&type_aux).enumerate() {
        let mut rec = [0u8; TYPE_RECORD_SIZE];
        let gc_word = match encode_gc_bitmap(u64::from(ty.size), &ty.ref_slots) {
            GcBitmap::Inline(w) => w,
            GcBitmap::External { size_bytes, .. } => {
                // Fallback conservatively if a single object exceeds 0xff8 bytes with mixed refs.
                (size_bytes << 3) | 1
            }
        };
        let hash64 = murmur64(ty.full_name.as_bytes());
        let hash32 = joaat(ty.full_name.as_bytes());
        write_u64(&mut rec, 0x08, gc_word);
        write_u64(&mut rec, 0x10, hash64);
        write_u32(&mut rec, 0x18, hash32);
        write_u32(&mut rec, 0x1c, idx as u32);
        write_u32(&mut rec, 0x20, ty.parent);
        write_u32(&mut rec, 0x34, u32::MAX); // non-generic template
        write_u64(&mut rec, 0x50, PAYLOAD_POINTER_BASE); // owning program pointer (+0x0)
        if aux.methods_off != 0 {
            write_u64(&mut rec, 0x58, ptr5(aux.methods_off));
        }
        if aux.ifaces_off != 0 {
            write_u64(&mut rec, 0x60, ptr5(aux.ifaces_off));
        }
        write_u32(&mut rec, 0x6c, ty.flags);
        write_u16(&mut rec, 0x70, ty.size);
        write_u16(&mut rec, 0x72, ty.align_log2);
        write_u16(&mut rec, 0x7e, ty.methods.len() as u16);
        write_u16(&mut rec, 0x80, ty.interfaces.len() as u16);
        out.extend_from_slice(&rec);
    }
    align_out(&mut out, 16);

    // 5. Import table (`24` bytes each; slot 0 is self, zeroed on disk).
    let import_count = 1 + spec.imports.len();
    let imports_offset = out.len();
    // Slot 0: zeroed on disk; filled by `03E09482` at load time.
    out.extend_from_slice(&[0u8; IMPORT_RECORD_SIZE]);
    let mut sorted_imports = spec.imports.clone();
    sorted_imports.sort_by_key(|imp| imp.program_id);
    for imp in &sorted_imports {
        let mut rec = [0u8; IMPORT_RECORD_SIZE];
        write_u64(&mut rec, 0x00, imp.module_hash);
        write_u32(&mut rec, 0x08, imp.program_id);
        write_u32(&mut rec, 0x0c, imp.global_base);
        write_u32(&mut rec, 0x10, imp.type_start);
        write_u32(&mut rec, 0x14, imp.type_end);
        out.extend_from_slice(&rec);
    }
    align_out(&mut out, 16);

    // 6. Export table (`12` bytes each).
    let exports_offset = if spec.exports.is_empty() { 0 } else { out.len() };
    for exp in &spec.exports {
        let Some(&pc) = func_pcs.get(&exp.func) else {
            bail!("Export 0x{:08X} references undefined function {:?}", exp.name_hash, exp.func);
        };
        out.extend_from_slice(&exp.name_hash.to_le_bytes());
        out.extend_from_slice(&pc.to_le_bytes());
        out.extend_from_slice(&exp.flags.to_le_bytes());
    }
    align_out(&mut out, 16);

    // 7. Array initializer descriptor table (`hdr+0x98`, 8 bytes each: `(offset, bytes)`).
    let array_init_offset = if constants.array_inits.is_empty() { 0 } else { out.len() };
    for &(off, len) in &constants.array_inits {
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
    }
    align_out(&mut out, 16);

    // 8. Minimal pgBase::m_BlockMap (24 bytes, matching shipped tiny scripts at `hdr+0x008`).
    let block_map_offset = out.len();
    let mut block_map = [0u8; 24];
    write_u32(&mut block_map, 8, 1);
    out.extend_from_slice(&block_map);
    align_out(&mut out, 16);

    // Populate the 0x180-byte program header.
    let main_pc = match spec.main_func {
        Some(fid) => *func_pcs
            .get(&fid)
            .ok_or_else(|| crate::error::Error::new(format!("main_func {fid:?} not found")))?,
        None => u32::MAX,
    };

    write_u64(&mut out, field::BLOCK_MAP, ptr5(block_map_offset));
    write_u32(&mut out, field::IDENTIFIER, spec.identifier);
    write_u32(&mut out, field::REFCOUNT, 1);
    write_u32(&mut out, SIGNATURE_OFFSET, SIGNATURE[0]);
    write_u32(&mut out, SIGNATURE_OFFSET + 4, SIGNATURE[1]);
    write_u32(&mut out, SIGNATURE_OFFSET + 8, SIGNATURE[2]);
    write_u32(&mut out, field::CONTENT_HASH, joaat(&spec.identifier.to_le_bytes()));
    write_u32(&mut out, field::TYPE_COUNT, spec.types.len() as u32);
    write_u32(&mut out, field::TYPE_CAPACITY, spec.types.len() as u32);
    if !spec.types.is_empty() {
        write_u64(&mut out, field::TYPE_TABLE, ptr5(type_table_offset));
    }
    if array_init_offset != 0 {
        write_u64(&mut out, field::ARRAY_INITS, ptr5(array_init_offset));
    }
    write_u32(&mut out, field::MAIN_PC, main_pc);
    write_u32(&mut out, field::SECONDARY_INIT_PC, u32::MAX);
    write_u32(&mut out, field::INIT_FLAGS, 1);
    write_u32(&mut out, field::EXPORT_COUNT, spec.exports.len() as u32);
    write_u32(&mut out, field::ARRAY_INIT_COUNT, constants.array_inits.len() as u32);
    write_u64(&mut out, field::CODE, ptr5(code_offset));
    write_u64(&mut out, field::CONSTANTS, ptr5(const_offset));
    write_u32(&mut out, field::CODE_SIZE, code.len() as u32);
    write_u32(&mut out, field::CONSTANTS_SIZE, constants.bytes.len() as u32);
    if !spec.exports.is_empty() {
        write_u64(&mut out, field::EXPORTS, ptr5(exports_offset));
    }
    write_u32(&mut out, field::SCRIPT_FLAGS, 0x192);
    write_u32(&mut out, field::GLOBALS_ALIGN, spec.globals_align.max(8));
    write_u32(&mut out, field::GLOBALS_SIZE, spec.globals_size);
    write_u32(&mut out, field::STATICS_SIZE, spec.statics_size);
    write_u32(&mut out, field::STATICS_ALIGN, spec.statics_align.max(8));
    write_u32(&mut out, field::EXPORT_FLAGS, if spec.exports.is_empty() { u32::MAX } else { 1 });
    write_u32(&mut out, field::IMPORT_CAPACITY, import_count as u32);
    write_u32(&mut out, field::IMPORT_COUNT, import_count as u32);
    write_u64(&mut out, field::IMPORTS, ptr5(imports_offset));
    write_u64(&mut out, field::GLOBAL_GC_BITMAP, global_gc_word);
    if global_gc_pool_off != u32::MAX {
        write_u32(&mut out, field::GLOBAL_GC_WORDS, global_gc_pool_off);
    }

    Ok(BuiltProgram { bytes: out, func_pcs })
}

fn ptr5(offset: usize) -> u64 {
    PAYLOAD_POINTER_BASE | (offset as u64 & POINTER_OFFSET_MASK)
}

fn write_u16(buf: &mut [u8], at: usize, val: u16) {
    buf[at..at + 2].copy_from_slice(&val.to_le_bytes());
}

fn write_u32(buf: &mut [u8], at: usize, val: u32) {
    buf[at..at + 4].copy_from_slice(&val.to_le_bytes());
}

fn write_u64(buf: &mut [u8], at: usize, val: u64) {
    buf[at..at + 8].copy_from_slice(&val.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction;
    use crate::program::Program;
    use crate::roles::Metadata;

    #[test]
    fn encode_decode_roundtrip_all_opcodes() {
        let mut buf = Vec::new();
        for (op, info) in opcodes::OPCODES.iter().enumerate() {
            let operands: Vec<u8> = (0..info.width).map(|i| i.wrapping_mul(37).wrapping_add(0x13)).collect();
            encode_instruction(op as u16, &operands, &mut buf).unwrap();
        }
        let decoded = instruction::decode(&buf).unwrap();
        assert_eq!(decoded.len(), opcodes::OPCODES.len());
        for (op, ins) in decoded.iter().enumerate() {
            assert_eq!(ins.opcode, op as u16);
            let expected: Vec<u8> =
                (0..opcodes::OPCODES[op].width).map(|i| i.wrapping_mul(37).wrapping_add(0x13)).collect();
            assert_eq!(ins.operands(), expected.as_slice());
        }
    }

    #[test]
    fn gc_bitmap_matches_shipped_carwash_vectors() {
        assert_eq!(encode_gc_bitmap(0, &[]), GcBitmap::Inline(0x1));
        assert_eq!(encode_gc_bitmap(4, &[]), GcBitmap::Inline(0x21));
        assert_eq!(encode_gc_bitmap(12, &[]), GcBitmap::Inline(0x61));
        assert_eq!(encode_gc_bitmap(8, &[0]), GcBitmap::Inline(0x0a));
        assert_eq!(encode_gc_bitmap(16, &[0, 1]), GcBitmap::Inline(0x12));
        // CarWash type[0]: 304 bytes, mask 0x0001f001_afff8
        let mask: u64 = 0x0001_f001_afff_8;
        let slots: Vec<u64> = (0..38).filter(|b| (mask >> b) & 1 != 0).collect();
        assert_eq!(encode_gc_bitmap(304, &slots), GcBitmap::Inline(0x0001_f001_afff_8133));
    }

    #[test]
    fn builds_valid_program_with_string_switch_and_type() {
        let l_case0 = LabelId(0);
        let l_case1 = LabelId(1);
        let l_end = LabelId(2);
        let f_add = FuncId(0);
        let f_main = FuncId(1);
        let spec = ProgramSpec {
            identifier: 0x1122_3344,
            main_func: Some(f_main),
            functions: vec![
                AsmFunction {
                    id: f_add,
                    name: "Add".into(),
                    ops: vec![
                        AsmOp::Raw { opcode: op::ENTER, operands: vec![0x20] },
                        AsmOp::Raw { opcode: 0x02, operands: vec![] },
                        AsmOp::Raw { opcode: 0x03, operands: vec![] },
                        AsmOp::Raw { opcode: 0xfa, operands: vec![] },
                        AsmOp::Raw { opcode: op::LEAVE_ONE, operands: vec![] },
                    ],
                },
                AsmFunction {
                    id: f_main,
                    name: "Main".into(),
                    ops: vec![
                        AsmOp::Raw { opcode: op::ENTER, operands: vec![0x10] },
                        AsmOp::Raw { opcode: 0x02, operands: vec![] },
                        AsmOp::Switch { targets: vec![l_case0, l_case1] },
                        AsmOp::PushString("default".into()),
                        AsmOp::Raw { opcode: 0x80, operands: vec![] },
                        AsmOp::Raw { opcode: 0x21, operands: vec![] },
                        AsmOp::Jump(l_end),
                        AsmOp::Label(l_case0),
                        AsmOp::Raw { opcode: 0x23, operands: vec![] },
                        AsmOp::Raw { opcode: 0x24, operands: vec![] },
                        AsmOp::CallLocal(f_add),
                        AsmOp::Jump(l_end),
                        AsmOp::Label(l_case1),
                        AsmOp::Raw { opcode: 0x29, operands: vec![] },
                        AsmOp::Label(l_end),
                        AsmOp::Raw { opcode: op::LEAVE_ONE, operands: vec![] },
                    ],
                },
            ],
            types: vec![TypeDescSpec {
                full_name: "Demo.Script".into(),
                parent: 0x8000_0000,
                size: 8,
                align_log2: 3,
                flags: 0x0000_0002,
                ref_slots: vec![0],
                methods: vec![
                    VTableEntry::Builtin { builtin_type: 0, method: 1, unbox_this: false },
                    VTableEntry::Builtin { builtin_type: 0, method: 2, unbox_this: false },
                    VTableEntry::Builtin { builtin_type: 0, method: 4, unbox_this: false },
                    VTableEntry::Builtin { builtin_type: 0, method: 6, unbox_this: false },
                    VTableEntry::Local { func: f_add, unbox_this: false },
                ],
                interfaces: vec![InterfaceEntry { type_index: 0x8000_0000, slot_offset: 0 }],
            }],
            exports: vec![ExportSpec { name_hash: joaat(b"main"), func: f_main, flags: 1 }],
            imports: vec![],
            globals_size: 16,
            globals_align: 8,
            global_ref_slots: vec![],
            statics_size: 0,
            statics_align: 8,
        };

        let built = build_program(&spec).unwrap();
        let program = Program::parse(built.bytes).unwrap();
        assert_eq!(program.identifier, 0x1122_3344);
        assert_eq!(program.type_count, 1);
        assert_eq!(program.exports.len(), 1);
        assert_eq!(program.main_pc(), Some(built.func_pcs[&f_main]));
        let insns = program.instructions().unwrap();
        let push_str = insns.iter().find(|i| i.opcode == op::PUSH_STRING).unwrap();
        assert_eq!(program.string_literal(push_str.u_from(0)).unwrap(), b"default");
        let meta = Metadata::parse(&program).unwrap();
        assert_eq!(meta.types.len(), 1);
        assert_eq!(meta.types[0].methods.len(), 5);
        assert_eq!(meta.types[0].methods[4].plain_target().unwrap().pc, built.func_pcs[&f_add]);
    }
}
