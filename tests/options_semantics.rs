//! ABI-based options folding and refusal cases, using actual encoded bytecode fixtures.
use std::collections::HashSet;
use symbols::Symbols;
use scout::{instruction, op, symbols};

// Exercise the exact implementation without widening the library's public lowering API.
#[path = "../src/lower/options.rs"]
mod options;

fn decode(ops: &[(u16, &[u8])]) -> Vec<instruction::Instruction> {
    let mask = [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2];
    let mut code = Vec::new();
    for &(opcode, operands) in ops {
        assert_eq!(operands.len(), usize::from(scout::opcodes::info(opcode).unwrap().width));
        let word = (0..=u16::MAX).find(|v| v.wrapping_mul(0x3315) == opcode).unwrap();
        code.extend(word.to_le_bytes());
        for (index, &byte) in operands.iter().enumerate() {
            code.push((0..=u8::MAX).find(|v| (v ^ mask[index]).wrapping_mul(0x6d) == byte).unwrap());
        }
    }
    instruction::decode(&code).unwrap()
}

fn pattern() -> Vec<(u16, &'static [u8])> {
    vec![
        (0x84, &[0, 0]),
        (0x2f, &[0x27, 0x97, 0x77, 0x57]),
        (0x16, &[0]),
        (0x179, &[7, 0]),
        (0x16, &[0]),
        (0x27, &[]),
        (0x71, &[6]),
        (0x0d, &[]),
        (0x8b, &[0xb0, 0x5b, 0x46, 0x04, 2, 0]),
        (0x90, &[]),
    ]
}

fn folds(ops: &[(u16, &[u8])]) -> Vec<options::PackedOptionsFold> {
    options::recover(&decode(ops), &HashSet::new(), &Symbols::default())
}

#[test]
fn isolated_options_construction_preserves_all_seven_consumed_bytes() {
    let plan = folds(&pattern());
    assert_eq!(plan.len(), 1);
    let plan = plan[0];
    assert_eq!((plan.start, plan.end, plan.local_slot), (2, 8, 0));
    assert_eq!(plan.expression(), "PackedOptions7(option6: 6)");
    assert_eq!(plan.packed_bits().to_le_bytes(), [0, 0, 0, 0, 0, 0, 6, 0]);
    assert!(options::PACKED_OPTIONS_HELPER.contains("(ulong)option6 << 48"));
    // Test the byte boundary too: no sign extension into byte7.
    let mut ops = pattern();
    ops[5] = (0x2d, &[255]);
    assert_eq!(folds(&ops)[0].packed_bits().to_le_bytes(), [0, 0, 0, 0, 0, 0, 255, 0]);
}

#[test]
fn native_identity_and_exact_abi_are_required() {
    let body = decode(&pattern());
    let mut symbols = Symbols::default();
    symbols.native_hashes.insert(0x04465bb0, 0xdead);
    assert!(options::recover(&body, &HashSet::new(), &symbols).is_empty());
    let mut ops = pattern();
    ops[8] = (0x8b, &[0x34, 0x12, 0, 0, 2, 0]);
    assert!(folds(&ops).is_empty());
    symbols.native_hashes.insert(0x1234, 0x75549f1970ac6acd);
    assert_eq!(options::recover(&decode(&ops), &HashSet::new(), &symbols).len(), 1);
    for signature in [&[0xb0, 0x5b, 0x46, 0x04, 1, 0][..], &[0xb0, 0x5b, 0x46, 0x04, 2, 1][..]] {
        ops[8] = (0x8b, signature);
        assert!(folds(&ops).is_empty());
    }
}

#[test]
fn every_interior_branch_entry_prevents_folding() {
    let body = decode(&pattern());
    for index in 3..8 {
        let labels = HashSet::from([i64::from(body[index].pc)]);
        assert!(options::recover(&body, &labels, &Symbols::default()).is_empty(), "index {index}");
    }
    // A branch to the first instruction still executes the entire construction.
    let labels = HashSet::from([i64::from(body[2].pc)]);
    assert_eq!(options::recover(&body, &labels, &Symbols::default()).len(), 1);
}

#[test]
fn other_reads_writes_and_overlapping_runs_prevent_dead_local_elimination() {
    for extra in
        [(0x0d, &[][..]), (0x18, &[][..]), (0x20, &[0][..]), (0x14, &[0, 2][..]), (0x1ed, &[0][..]), (0x104, &[0][..])]
    {
        let mut ops = pattern();
        ops.insert(1, extra);
        assert!(folds(&ops).is_empty(), "extra opcode {:x}", extra.0);
        let mut ops = pattern();
        ops.insert(9, extra);
        assert!(folds(&ops).is_empty(), "later opcode {:x}", extra.0);
    }
    // A local with an unrelated scalar read does not alias this slot.
    let mut ops = pattern();
    ops.insert(9, (0x0e, &[]));
    assert_eq!(folds(&ops).len(), 1);
}

#[test]
fn other_addresses_and_changed_layouts_are_not_folded() {
    for extra in [(0x16, &[1][..]), (0x0b, &[0][..]), (0x170, &[1, 2][..]), (0x1f7, &[2, 0][..])] {
        let mut ops = pattern();
        ops.insert(1, extra);
        assert!(folds(&ops).is_empty());
    }
    for (index, replacement) in [
        (3, (0x179, &[8, 0][..])),
        (4, (0x16, &[1][..])),
        (6, (0x71, &[7][..])),
        (6, (0x72, &[6][..])),
        (7, (0x0e, &[][..])),
    ] {
        let mut ops = pattern();
        ops[index] = replacement;
        assert!(folds(&ops).is_empty());
    }
}
