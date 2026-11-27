//! Function discovery: entry points, function bodies, frames and signatures.

use std::collections::{HashMap, HashSet};

use crate::instruction::Instruction;
use crate::op;
use crate::program::Program;

/// The values an entry opcode encodes about its function frame.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Frame {
    pub parameters: u64,
    pub reserved_locals: u64,
    pub alignment: u64,
}

impl Frame {
    pub fn of(entry: &Instruction) -> Self {
        match entry.opcode {
            op::ENTER_WIDE => {
                Frame { parameters: entry.u(0, 1), reserved_locals: entry.u(1, 2), alignment: entry.u(3, 1) }
            }
            op::ENTER | op::ENTER_ALT => {
                let packed = entry.u(0, 1);
                Frame { parameters: packed >> 4, reserved_locals: packed & 15, alignment: entry.u(1, 1) }
            }
            _ => Frame::default(),
        }
    }
}

/// A callable's argument count and the number of slots it leaves on the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature {
    pub arguments: u64,
    pub returns: u64,
}

/// How a function body returns, derived from the slot counts of its exit opcodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReturnKind {
    Void,
    Value,
    Values,
}

impl ReturnKind {
    pub fn of(body: &[Instruction]) -> Self {
        let sizes = exit_sizes(body);
        if sizes.len() > 1 {
            return ReturnKind::Values;
        }
        match sizes.iter().next() {
            None | Some(0) => ReturnKind::Void,
            Some(1) => ReturnKind::Value,
            Some(_) => ReturnKind::Values,
        }
    }

    pub fn csharp(self) -> &'static str {
        match self {
            ReturnKind::Void => "void",
            ReturnKind::Value => "VmValue",
            ReturnKind::Values => "VmValues",
        }
    }
}

/// Number of slots an exit opcode returns.
pub fn returned_slots(exit: &Instruction) -> u64 {
    match exit.opcode {
        op::LEAVE => 0,
        op::LEAVE_ONE => 1,
        _ => exit.u_from(0),
    }
}

fn exit_sizes(body: &[Instruction]) -> HashSet<u64> {
    body.iter().filter(|i| op::is_exit(i.opcode)).map(returned_slots).collect()
}

/// PCs that begin a function: entry opcodes, plus exports and local call targets that land on an
/// instruction boundary.
pub fn entry_points(program: &Program, instructions: &[Instruction]) -> HashSet<u32> {
    let mut starts: HashSet<u32> = instructions.iter().filter(|i| op::is_enter(i.opcode)).map(|i| i.pc).collect();
    let boundaries: HashSet<u32> = instructions.iter().map(|i| i.pc).collect();
    let exports = program.exports.iter().map(|e| e.pc);
    let local_calls = instructions
        .iter()
        .filter(|i| op::is_script_call(i.opcode) && i.u(0, 1) == 0)
        .filter_map(|i| u32::try_from(i.u_from(1)).ok());
    starts.extend(exports.chain(local_calls).filter(|pc| boundaries.contains(pc)));
    starts.extend(program.main_pc().filter(|pc| boundaries.contains(pc)));
    if let Ok(metadata) = crate::roles::Metadata::parse(program) {
        starts.extend(metadata.entry_points(instructions));
    }
    let tails = frameless_tails(program, instructions, &starts);
    starts.extend(tails);
    starts
}

const SWITCH_DELTA_BYTES: usize = 4;

/// Target PC of a jump or conditional branch (relative to the end of the 2-byte opcode word).
pub fn relative_target(ins: &Instruction) -> i64 {
    i64::from(ins.pc) + op::OPCODE_BYTES + ins.s()
}

/// Every PC `ins` may branch to, or `None` if a switch table cannot be read.
pub fn branch_targets(program: &Program, ins: &Instruction) -> Option<Vec<i64>> {
    if op::is_jump(ins.opcode) || op::branch(ins.opcode).is_some() {
        return Some(vec![relative_target(ins)]);
    }
    if ins.opcode != op::SWITCH {
        return Some(Vec::new());
    }
    let (count, offset) = (ins.u(0, 4) as usize, ins.u(4, 4) as usize);
    let table =
        program.constants().get(offset..offset.checked_add(SWITCH_DELTA_BYTES.checked_mul(count)?)?)?;
    Some(
        table
            .chunks_exact(SWITCH_DELTA_BYTES)
            .map(|delta| {
                i64::from(ins.pc) + op::OPCODE_BYTES + i64::from(i32::from_le_bytes(delta.try_into().unwrap()))
            })
            .collect(),
    )
}

fn uses_parameters(ins: &Instruction) -> bool {
    op::uses_parameters(ins.opcode)
}

/// Code fragments that follow a function but do not belong to it.
///
/// The compiler places helper fragments without an entry opcode (for example the guarded
/// one-time initializers of program statics and lazily created singletons) directly after a
/// function; no call instruction refers to them by PC. They take no parameters and may use
/// local slots as scratch. A fragment is recognized only when all of this holds:
///
/// - the instruction before it is an exit, so nothing falls into it (unreachable epilogues the
///   compiler leaves after a jump are not fragments), and it does not begin with an exit;
/// - no branch or switch of the preceding code targets the fragment and none of the fragment
///   leaves it (every switch table of the body must be readable);
/// - the fragment addresses no parameter and contains an exit of its own;
/// - neither the preceding code nor the fragment contains an opcode whose handler has not been
///   analysed (`op::is_unanalysed`): such an instruction might transfer control across the
///   boundary, so the two closure conditions above would prove nothing.
///
/// Its exits can then not be exits of the preceding function, and it is listed separately.
fn frameless_tails(program: &Program, instructions: &[Instruction], starts: &HashSet<u32>) -> Vec<u32> {
    let mut tails = Vec::new();
    for body in bodies(instructions, starts) {
        if body.iter().any(|ins| op::is_unanalysed(ins.opcode)) {
            continue;
        }
        let Some(targets) = body.iter().map(|ins| branch_targets(program, ins)).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut begin = 0;
        for split in 1..body.len() {
            let previous = &body[split - 1];
            if !op::is_exit(previous.opcode)
                || op::is_exit(body[split].opcode)
                || op::is_enter(body[split].opcode)
                || op::is_nop(body[split].opcode)
            {
                continue;
            }
            let boundary = i64::from(body[split].pc);
            let first = i64::from(body[begin].pc);
            let head_closed = targets[begin..split].iter().flatten().all(|target| (first..boundary).contains(target));
            let tail_closed = targets[split..].iter().flatten().all(|target| *target >= boundary);
            let tail = &body[split..];
            if head_closed
                && tail_closed
                && !tail.iter().any(uses_parameters)
                && tail.iter().any(|ins| op::is_exit(ins.opcode))
            {
                tails.push(body[split].pc);
                begin = split;
            }
        }
    }
    tails
}

/// Split the instruction stream into bodies, each beginning at an entry point (the first body may
/// begin elsewhere when the code does not start with one).
pub fn bodies<'a>(instructions: &'a [Instruction], starts: &HashSet<u32>) -> Vec<&'a [Instruction]> {
    let mut out = Vec::new();
    let mut begin = 0;
    for (index, ins) in instructions.iter().enumerate() {
        if index > begin && starts.contains(&ins.pc) {
            out.push(&instructions[begin..index]);
            begin = index;
        }
    }
    if begin < instructions.len() {
        out.push(&instructions[begin..]);
    }
    out
}

/// Signatures of functions whose exits all return the same number of slots.
pub fn signatures(instructions: &[Instruction], starts: &HashSet<u32>) -> HashMap<u32, Signature> {
    bodies(instructions, starts)
        .into_iter()
        .filter(|body| starts.contains(&body[0].pc))
        .filter_map(|body| {
            let sizes = exit_sizes(body);
            let &returns = sizes.iter().next().filter(|_| sizes.len() == 1)?;
            Some((body[0].pc, Signature { arguments: Frame::of(&body[0]).parameters, returns }))
        })
        .collect()
}

/// One past the highest local slot an instruction addresses, if it addresses locals.
pub fn local_extent(ins: &Instruction) -> Option<u64> {
    let (opcode, slot) = (ins.opcode, ins.u(0, 1));
    match opcode {
        0x0d..=0x13 => Some(u64::from(opcode - 0x0d) + 1),
        0x18..=0x1e => Some(u64::from(opcode - 0x18) + 1),
        0x0c | 0x16 | 0x17 | 0x20 | 0x104 | 0x108 | 0x10b | 0x10f => Some(slot + 1),
        0x14 | 0x15 | 0x1f => Some(slot + ins.u(1, 1)),
        0x1ec | 0x1ed | 0x1ee => Some(slot + 2),
        // u16-indexed local forms.
        0x189 | 0x18b | 0x18c => Some(ins.u(0, 2) + 1),
        0x18a | 0x18d => Some(ins.u(0, 2) + ins.u(2, 2)),
        _ => None,
    }
}
