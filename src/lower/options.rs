//! Recover the isolated seven-byte options aggregate accepted by native 75549F1970AC6ACD.
//!
//! This is deliberately a narrow ABI-backed fold, not general struct/type reconstruction.
//! See docs/hash-semantics.md for the wrapper and consumer disassembly.
use std::collections::HashSet;
use std::ops::Range;

use crate::instruction::Instruction;
use crate::op;
use crate::symbols::Symbols;

const OPTIONS_NATIVE: u64 = 0x7554_9f19_70ac_6acd;
const OPTIONS_WRAPPER: u64 = 0x0446_5bb0;
const CONSTRUCTION_LENGTH: usize = 6;

/// Replace `body[start..end]` with one push. The native at `end` is lowered normally.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PackedOptionsFold {
    pub start: usize,
    pub end: usize,
    pub local_slot: u64,
    pub option6: u8,
}

impl PackedOptionsFold {
    pub fn expression(self) -> String {
        format!("PackedOptions7(option6: {})", self.packed_bits() >> 48)
    }

    /// Bytes 0..5 are zero, byte 6 is the explicit option, byte 7 is canonical zero.
    pub fn packed_bits(self) -> u64 {
        u64::from(self.option6) << 48
    }
}

/// Emit once per listing only if a construction was folded. The neutral option name is
/// intentional: its authored name and the meaning of value 6 are not established.
pub(crate) const PACKED_OPTIONS_HELPER: &str = "    // Seven-byte native options: zero flags/options at bytes 0..5, explicit byte 6.\n    private static VmValue PackedOptions7(byte option6) => (ulong)option6 << 48;\n";

/// Plan safe folds before frame declarations are chosen. `labels` must contain *all* direct
/// and switch branch targets for this function, including targets of unreachable branches.
/// Callers should use these plans only for readable listings, and can exclude their consumed
/// address instructions when deciding whether the function needs an addressable local frame.
pub(crate) fn recover(body: &[Instruction], labels: &HashSet<i64>, symbols: &Symbols) -> Vec<PackedOptionsFold> {
    if body.first().is_none_or(|entry| !op::is_enter(entry.opcode)) {
        return Vec::new();
    }
    (0..body.len()).filter_map(|start| candidate(body, start, labels, symbols)).collect()
}

fn candidate(
    body: &[Instruction],
    start: usize,
    labels: &HashSet<i64>,
    symbols: &Symbols,
) -> Option<PackedOptionsFold> {
    let end = start.checked_add(CONSTRUCTION_LENGTH)?;
    let sequence = body.get(start..end)?;
    let native = body.get(end)?;
    if native.opcode != op::CALL_NATIVE || native.u(4, 1) != 2 || native.u(5, 1) != 0 {
        return None;
    }
    let rva = native.u(0, 4);
    let (hash, _) = symbols.native(rva);
    // A known conflicting mapping defeats the historical RVA fallback.
    if hash != OPTIONS_NATIVE && !(hash == 0 && rva == OPTIONS_WRAPPER) {
        return None;
    }
    if sequence[0].opcode != 0x16 || sequence[1].opcode != 0x179 || sequence[1].u_from(0) != 7 {
        return None;
    }
    let local_slot = sequence[0].u(0, 1);
    if sequence[2].opcode != 0x16 || sequence[2].u(0, 1) != local_slot {
        return None;
    }
    let option6 = match sequence[3].opcode {
        0x21..=0x2a => (sequence[3].opcode - 0x21) as u8,
        0x2d => u8::try_from(sequence[3].u_from(0)).ok()?,
        _ => return None,
    };
    let store = op::field_store(sequence[4].opcode)?;
    if store.kind != "i8" || store.base + sequence[4].u_from(0) != 6 {
        return None;
    }
    let loaded_slot = match sequence[5].opcode {
        0x0c => sequence[5].u(0, 1),
        0x0d..=0x13 => u64::from(sequence[5].opcode - 0x0d),
        _ => return None,
    };
    if loaded_slot != local_slot || sequence[1..].iter().any(|ins| labels.contains(&i64::from(ins.pc))) {
        return None;
    }

    // No alias may expose the cleared/stored bytes, and no other read may observe the original
    // local slot. Reject other frame and stack address operations conservatively, including
    // those after this pattern; an address to a neighboring slot can be offset into this one.
    // This also excludes a write to the high byte via another local address. The listing starts
    // locals at zero, so its byte 7 is zero. Independently of VM initialization, wrapper04465BB0
    // reads exactly bytes0..6: with this sole-consumer restriction byte7 is unobservable. Thus
    // canonicalizing it to zero cannot change any native input or later local read.
    for (index, ins) in body.iter().enumerate() {
        if (start..end).contains(&index) {
            continue;
        }
        if matches!(ins.opcode, 0x0b | 0x16 | 0x18b | 0x49..=0x4f | 0x170 | 0x1f7)
            || local_range(ins).is_some_and(|range| range.contains(&local_slot))
        {
            return None;
        }
    }
    Some(PackedOptionsFold { start, end, local_slot, option6 })
}

/// Include full run widths and in-place local arithmetic, not just scalar loads/stores.
fn local_range(ins: &Instruction) -> Option<Range<u64>> {
    let slot = ins.u(0, 1);
    let (first, count) = match ins.opcode {
        0x0d..=0x13 => (u64::from(ins.opcode - 0x0d), 1),
        0x18..=0x1e => (u64::from(ins.opcode - 0x18), 1),
        0x0c | 0x16 | 0x17 | 0x20 | 0x104 | 0x108 | 0x10b | 0x10f => (slot, 1),
        0x14 | 0x15 | 0x1f => (slot, ins.u(1, 1)),
        0x1ec | 0x1ed | 0x1ee => (slot, 2),
        0x189 | 0x18b | 0x18c => (ins.u(0, 2), 1),
        0x18a | 0x18d => (ins.u(0, 2), ins.u(2, 2)),
        _ => return None,
    };
    Some(first..first + count)
}
