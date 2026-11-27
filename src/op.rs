//! Named opcodes, VM architectural constants, and typed instruction-family tables.

/// Byte width of one VM operand-stack / frame slot.
pub const SLOT_BYTES: u64 = 8;
/// Byte size of a heap object header (type-descriptor pointer).
pub const OBJECT_HEADER_BYTES: u64 = 8;
/// Byte size of an array header before element 0.
pub const ARRAY_HEADER_BYTES: u64 = 24;
/// Byte length of an encoded opcode word (branch offsets are relative to `pc + OPCODE_BYTES`).
pub const OPCODE_BYTES: i64 = 2;
/// Fixed evaluation-stack capacity used in lowered listings and stack-depth verification.
pub const VM_STACK_SLOTS: usize = 16_384;
/// High flag bit marking a type descriptor that resolves through a runtime specialization map.
pub const RUNTIME_SPECIALIZED_FLAG: u64 = 0x8000_0000;

// ---- Frame & stack operations ----
pub const NOP: u16 = 0x000;
pub const NOP_ALT: u16 = 0x203;
pub const LOAD_PARAM_ADDR: u16 = 0x00b;
pub const LOAD_LOCAL_ADDR: u16 = 0x016;
pub const STORE_LOCAL_KEEP: u16 = 0x020;
pub const PUSH_STRING: u16 = 0x034;
pub const DUP: u16 = 0x035;
pub const DUP_N: u16 = 0x036;
pub const DUP_AT: u16 = 0x037;
pub const MOVE_STACK_BLOCK: u16 = 0x04f;
pub const LOAD_FUNCTION: u16 = 0x07e;
pub const POP: u16 = 0x080;
pub const POP_N: u16 = 0x081;
pub const ROTATE: u16 = 0x082;
pub const LOAD_LOCAL_ADDR_WIDE: u16 = 0x18b;
pub const INSERT_SLOTS: u16 = 0x170;
pub const MOVE_STACK_BLOCK128: u16 = 0x1f7;

// ---- Calls & control flow ----
pub const ENTER: u16 = 0x083;
pub const ENTER_ALT: u16 = 0x084;
pub const ENTER_WIDE: u16 = 0x18e;

pub const CALL_SCRIPT: u16 = 0x085;
pub const CALL_SCRIPT_SHORT: u16 = 0x086;
pub const CALL_VIRTUAL: u16 = 0x087;
pub const CALL_VIRTUAL_SHORT: u16 = 0x088;
pub const CALL_VIRTUAL_BUILTIN: u16 = 0x089;
pub const CALL_VIRTUAL_WIDE: u16 = 0x18f;
pub const CALL_BUILTIN: u16 = 0x08a;
pub const CALL_NATIVE: u16 = 0x08b;
pub const CALL_DELEGATE: u16 = 0x08c;
pub const NEW_BUILTIN_OBJECT: u16 = 0x16f;

pub const LEAVE: u16 = 0x090;
pub const LEAVE_ONE: u16 = 0x091;
pub const LEAVE_N: u16 = 0x092;

pub const JUMP: u16 = 0x09c;
pub const JUMP_ALT: u16 = 0x09d;
pub const SWITCH: u16 = 0x09e;

// ---- Types, objects, boxing & arrays ----
pub const TRY_CAST: u16 = 0x08d;
pub const TRY_CAST_BUILTIN: u16 = 0x08e;
pub const UNBOX_ADDR_AT: u16 = 0x08f;
pub const NEW_ARRAY_BUILTIN: u16 = 0x093;
pub const ARRAY_SET_REF_SHORT: u16 = 0x094;
pub const BOX_BUILTIN: u16 = 0x095;
pub const BOX: u16 = 0x096;
pub const NEW_OBJECT: u16 = 0x097;
pub const NEW_BUILTIN_46: u16 = 0x098;
pub const UNBOX_BUILTIN: u16 = 0x172;
pub const UNBOX: u16 = 0x173;
pub const UNBOX_ADDR: u16 = 0x174;
pub const BOX_FROM_ADDR_BUILTIN: u16 = 0x175;
pub const BOX_FROM_ADDR: u16 = 0x176;
pub const STORE_VALUE_TYPED: u16 = 0x177;
pub const CLEAR_BYTES: u16 = 0x179;
pub const BYTES_EQUAL: u16 = 0x17a;
pub const NEW_ARRAY: u16 = 0x17b;
pub const ARRAY_INIT: u16 = 0x17c;
pub const ARRAY_LENGTH: u16 = 0x17d;

pub fn is_enter(opcode: u16) -> bool {
    matches!(opcode, ENTER | ENTER_ALT | ENTER_WIDE)
}

pub fn is_exit(opcode: u16) -> bool {
    matches!(opcode, LEAVE | LEAVE_ONE | LEAVE_N)
}

pub fn is_jump(opcode: u16) -> bool {
    matches!(opcode, JUMP | JUMP_ALT)
}

pub fn is_nop(opcode: u16) -> bool {
    matches!(opcode, NOP | NOP_ALT)
}

pub fn is_script_call(opcode: u16) -> bool {
    matches!(opcode, CALL_SCRIPT | CALL_SCRIPT_SHORT)
}

pub fn is_virtual_call(opcode: u16) -> bool {
    matches!(opcode, CALL_VIRTUAL | CALL_VIRTUAL_SHORT | CALL_VIRTUAL_BUILTIN | CALL_VIRTUAL_WIDE)
}

/// Whether lowering this opcode takes an address into the physical evaluation stack.
pub fn escapes_stack(opcode: u16) -> bool {
    matches!(opcode, 0x49..=0x4f | INSERT_SLOTS | 0x171 | 0x1cd..=0x1d0 | 0x1d8 | MOVE_STACK_BLOCK128)
}

/// Whether an instruction addresses the parameter frame (which only an entry opcode creates).
///
/// Covers parameter loads/stores/addresses (`01..0B`), fields of parameter 0 (`3D`, `3F`, `55`, `57`),
/// in-place parameter increments/decrements (`103`, `107`, `10A`, `10E`), and two-slot forms (`1EA`, `1EB`).
pub fn uses_parameters(opcode: u16) -> bool {
    matches!(opcode, 0x01..=0x0b | 0x3d | 0x3f | 0x55 | 0x57 | 0x103 | 0x107 | 0x10a | 0x10e | 0x1ea | 0x1eb)
}

/// Opcodes whose handlers have not been analysed (docs/vm-semantics.md lists the nine that
/// occur in the corpus; the others never occur there): neither their stack effect nor whether
/// they transfer control is known. Analyses that reason about control flow must give up on
/// code that contains one. `tests/extended_semantics.rs` checks this set against the lowering.
pub fn is_unanalysed(opcode: u16) -> bool {
    matches!(
        opcode,
        0x06a
            | 0x078
            | 0x0ec
            | 0x178
            | 0x191
            | 0x192
            | 0x19b..=0x1a1
            | 0x1d1..=0x1d5
            | 0x1f9..=0x202
            | 0x204..=0x211
    )
}

const FLOATING4: [&str; 4] = ["i32", "i64", "f32", "f64"];
const NUMERIC6: [&str; 6] = ["i32", "u32", "i64", "u64", "f32", "f64"];
const INTEGER4: [&str; 4] = ["i32", "u32", "i64", "u64"];
const UNSIGNED2: [&str; 2] = ["u32", "u64"];
const SIGNED2: [&str; 2] = ["i32", "i64"];
const SMALL5: [&str; 5] = ["i8", "u8", "i16", "u16", "i32"];
const SMALL6: [&str; 6] = ["i8", "u8", "i16", "u16", "i32", "u64"];
const STORE5: [&str; 5] = ["i8", "i16", "i32", "u64", "ref"];

/// Pick the kind for `opcode` from a family of consecutive opcodes starting at `first`.
fn kind(kinds: &[&'static str], opcode: u16, first: u16) -> &'static str {
    kinds[usize::from(opcode - first)]
}

/// A conditional branch: compares one operand against zero or two operands against each other.
#[derive(Clone, Copy, Debug)]
pub struct Branch {
    pub kind: &'static str,
    pub relation: &'static str,
    pub operands: u64,
}

pub fn branch(opcode: u16) -> Option<Branch> {
    let (kind, relation, operands) = match opcode {
        0x9f | 0xa0 => ("u32", "==", 1),
        0xa1 => ("u64", "==", 1),
        0xa2 | 0xa3 => ("u32", "!=", 1),
        0xa4 => ("u64", "!=", 1),
        0xa5..=0xa7 => (kind(&FLOATING4, opcode, 0xa5), "==", 2),
        0xa8 => ("f64", "!=", 2), // Same handler as 0xac.
        0xa9..=0xac => (kind(&FLOATING4, opcode, 0xa9), "!=", 2),
        0xad..=0xb2 => (kind(&NUMERIC6, opcode, 0xad), ">", 2),
        0xb3..=0xb8 => (kind(&NUMERIC6, opcode, 0xb3), ">=", 2),
        0xb9..=0xbe => (kind(&NUMERIC6, opcode, 0xb9), "<", 2),
        0xbf..=0xc4 => (kind(&NUMERIC6, opcode, 0xbf), "<=", 2),
        _ => return None,
    };
    Some(Branch { kind, relation, operands })
}

/// A typed binary operation: either a comparison producing 0/1 or an arithmetic operator.
#[derive(Clone, Copy, Debug)]
pub struct BinaryOp {
    pub kind: &'static str,
    pub operator: &'static str,
    pub is_comparison: bool,
}

impl BinaryOp {
    pub fn is_shift(&self) -> bool {
        matches!(self.operator, "<<" | ">>")
    }
}

pub fn binary(opcode: u16) -> Option<BinaryOp> {
    let comparison = |kind, operator| BinaryOp { kind, operator, is_comparison: true };
    let arithmetic = |kind, operator| BinaryOp { kind, operator, is_comparison: false };
    Some(match opcode {
        0xc9..=0xcc => comparison(kind(&FLOATING4, opcode, 0xc9), "=="),
        0xcd..=0xd2 => comparison(kind(&NUMERIC6, opcode, 0xcd), ">"),
        0xd3..=0xd8 => comparison(kind(&NUMERIC6, opcode, 0xd3), "<"),
        0xd9..=0xdc => comparison(kind(&FLOATING4, opcode, 0xd9), "!="),
        0xdd..=0xe2 => comparison(kind(&NUMERIC6, opcode, 0xdd), ">="),
        0xe3..=0xe8 => comparison(kind(&NUMERIC6, opcode, 0xe3), "<="),
        0xfa..=0xfd => arithmetic(kind(&FLOATING4, opcode, 0xfa), "+"),
        0xfe..=0x101 => arithmetic(kind(&FLOATING4, opcode, 0xfe), "-"),
        0x110..=0x113 => arithmetic(kind(&FLOATING4, opcode, 0x110), "*"),
        0x114..=0x119 => arithmetic(kind(&NUMERIC6, opcode, 0x114), "/"),
        0x11a..=0x11d => arithmetic(kind(&INTEGER4, opcode, 0x11a), "%"),
        0x120..=0x121 => arithmetic(kind(&UNSIGNED2, opcode, 0x120), "&"),
        0x122..=0x123 => arithmetic(kind(&UNSIGNED2, opcode, 0x122), "|"),
        0x124..=0x125 => arithmetic(kind(&UNSIGNED2, opcode, 0x124), "^"),
        0x128..=0x129 => arithmetic(kind(&SIGNED2, opcode, 0x128), "<<"),
        0x12a..=0x12d => arithmetic(kind(&INTEGER4, opcode, 0x12a), ">>"),
        _ => return None,
    })
}

/// A typed field access relative to an object address: (kind, base byte offset).
#[derive(Clone, Copy, Debug)]
pub struct FieldAccess {
    pub kind: &'static str,
    pub base: u64,
}

pub fn field_load(opcode: u16) -> Option<FieldAccess> {
    let (kind, base) = match opcode {
        0x3e => ("u64", OBJECT_HEADER_BYTES),
        0x56 => ("u64", 0),
        0x193 => ("i8", OBJECT_HEADER_BYTES),
        0x194 => ("u8", OBJECT_HEADER_BYTES),
        0x195 => ("i16", OBJECT_HEADER_BYTES),
        0x196 => ("u16", OBJECT_HEADER_BYTES),
        0x197 => ("i32", OBJECT_HEADER_BYTES),
        0x198 => ("u64", OBJECT_HEADER_BYTES),
        0x38..=0x3c => (kind(&SMALL5, opcode, 0x38), OBJECT_HEADER_BYTES),
        0x42..=0x47 => (kind(&SMALL6, opcode, 0x42), ARRAY_HEADER_BYTES),
        0x50..=0x54 => (kind(&SMALL5, opcode, 0x50), 0),
        0xed..=0xf2 => (kind(&SMALL6, opcode, 0xed), 0),
        // u16-offset forms without a header bias: i8, u8, i16, u16, i32, u64.
        0x1a2..=0x1a7 => (kind(&SMALL6, opcode, 0x1a2), 0),
        _ => return None,
    };
    Some(FieldAccess { kind, base })
}

pub fn field_store(opcode: u16) -> Option<FieldAccess> {
    let (kind, base) = match opcode {
        // u16-offset forms: i8, i16, i32, u64, ref behind the 8-byte header, then unbiased.
        0x1b2..=0x1b6 => (kind(&STORE5, opcode, 0x1b2), OBJECT_HEADER_BYTES),
        0x1b8..=0x1bc => (kind(&STORE5, opcode, 0x1b8), 0),
        0x63..=0x67 => (kind(&STORE5, opcode, 0x63), OBJECT_HEADER_BYTES),
        0x6b..=0x6f => (kind(&STORE5, opcode, 0x6b), ARRAY_HEADER_BYTES),
        0x71..=0x75 => (kind(&STORE5, opcode, 0x71), 0),
        0xf4..=0xf8 => (kind(&STORE5, opcode, 0xf4), 0),
        _ => return None,
    };
    Some(FieldAccess { kind, base })
}

/// Scalar program-global loads: (kind, operand bytes of the byte offset). The u8-offset family
/// 0x5a..=0x5e and the u32-offset family 0x1aa..=0x1ae share their handlers' final load.
pub fn global_load(opcode: u16) -> Option<(&'static str, usize)> {
    match opcode {
        0x05a..=0x05e => Some((kind(&SMALL5, opcode, 0x05a), 1)),
        0x1aa..=0x1ae => Some((kind(&SMALL5, opcode, 0x1aa), 4)),
        _ => None,
    }
}

/// Scalar program-global stores narrower than a slot: i8, i16, i32.
pub fn global_store(opcode: u16) -> Option<(&'static str, usize)> {
    match opcode {
        0x079..=0x07b => Some((kind(&STORE5, opcode, 0x079), 1)),
        0x1be..=0x1c0 => Some((kind(&STORE5, opcode, 0x1be), 4)),
        _ => None,
    }
}

/// Kind loaded by the stack-relative loads 0x49..=0x4e.
pub fn stack_load_kind(opcode: u16) -> &'static str {
    kind(&SMALL6, opcode, 0x49)
}
