//! Bytecode fixtures for operations recovered from x64 handlers. These assertions cover stack
//! effects, offsets and dispatch fallback; handler byte fingerprints tie the fixtures to the source.
use scout::lower::{Emitter, ListingOptions};
use scout::program::Program;
use scout::symbols::{Dependencies, Symbols};

fn fixture(ops: &[(u16, &[u8])], type_flags: u32) -> Program {
    fixture_with_statics(ops, type_flags, 0)
}

/// `statics` is header field 0x128, the byte size of the program's static block.
fn fixture_with_statics(ops: &[(u16, &[u8])], type_flags: u32, statics: u32) -> Program {
    let mask = [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2, 0x0d, 0x1c, 0x2f, 0x3e, 0x49, 0x58, 0x6b, 0x7a];
    let mut code = Vec::new();
    for &(op, operands) in ops {
        assert_eq!(operands.len(), usize::from(scout::opcodes::info(op).unwrap().width));
        let word = (0..=u16::MAX).find(|v| v.wrapping_mul(0x3315) == op).unwrap();
        code.extend(word.to_le_bytes());
        for (i, &byte) in operands.iter().enumerate() {
            code.push((0..=u8::MAX).find(|v| (v ^ mask[i]).wrapping_mul(0x6d) == byte).unwrap());
        }
    }
    let types = 0x180 + code.len();
    let imports = types + 0x88;
    let mut data = vec![0; imports + 24];
    for (at, value) in [
        (0x10, 0x12345678),
        (0x18, 0x6f),
        (0x1c, 0xeadbce67),
        (0x20, 0x5936cab2),
        (0x28, 1),
        (0x30, 0x50000000 | types as u32),
        (0xe8, 0x50000180),
        (0xf8, code.len() as u32),
        (0x128, statics),
        (0x144, 1),
        (0x148, 0x50000000 | imports as u32),
        (types + 0x6c, type_flags),
        (imports + 8, 0x12345678),
        (imports + 20, 1),
    ] {
        data[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    data[types + 0x70..types + 0x72].copy_from_slice(&13u16.to_le_bytes());
    data[0x180..0x180 + code.len()].copy_from_slice(&code);
    Program::parse(data).unwrap()
}

fn listing(ops: &[(u16, &[u8])], type_flags: u32) -> (String, usize) {
    listing_mode(ops, type_flags, true)
}

fn listing_mode(ops: &[(u16, &[u8])], type_flags: u32, raw: bool) -> (String, usize) {
    let program = fixture(ops, type_flags);
    let symbols = Symbols::default();
    let deps = Dependencies::new();
    let mut emitter = Emitter::new(&program, &symbols, &deps);
    let mut out = Vec::new();
    emitter.listing(&program.instructions().unwrap(), &mut out, ListingOptions { raw, ..Default::default() }).unwrap();
    (String::from_utf8(out).unwrap(), emitter.unresolved_sites())
}

#[test]
fn immediate_dword_selection_preserves_the_upper_cell_in_both_listing_modes() {
    let operands = [0x7d, 0x87, 0x96, 0xe9, 0xb4, 0xa8, 0x39, 0x92];
    let ops: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x02, &[]), (0xeb, &operands), (0x91, &[])];
    for raw in [true, false] {
        let (text, unresolved) = listing_mode(ops, 0, raw);
        assert_eq!(unresolved, 0, "{text}");
        assert!(text.contains("& 0xFFFFFFFF00000000UL"), "{text}");
        assert!(text.contains("!= 0 ? 0x9239A8B4U : 0xE996877DU"), "{text}");
        assert!(!text.contains("store_i32("), "selection does not introduce a helper call: {text}");
        if !raw {
            assert!(!text.contains("stack["), "unaddressed selection can remain scalar: {text}");
        }
    }
}

#[test]
fn immediate_dword_selection_uses_uint_hash_constants_without_sign_extension() {
    let operands = [0x27, 0x97, 0x77, 0x57, 0x83, 0xba, 0x86, 0xbf];
    let ops: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x02, &[]), (0xeb, &operands), (0x91, &[])];
    let (text, unresolved) = listing_mode(ops, 0, false);
    assert_eq!(unresolved, 0);
    assert!(text.contains("Hashes.combat"), "{text}");
    assert!(text.contains("public const uint combat = 0x57779727U"), "{text}");
    assert!(!text.contains("0xFFFFFFFFBF86BA83UL"), "{text}");
}

#[test]
fn xrefs_keep_cells_below_the_selector_and_do_not_forward_its_low_word() {
    use std::collections::HashMap;
    use scout::xref::{Context, Site};
    let target = 0x1234abcdu32;
    let operands = [0x7d, 0x87, 0x96, 0xe9, 0xb4, 0xa8, 0x39, 0x92];
    let pushed = target.to_le_bytes();
    for beneath in [true, false] {
        let mut ops: Vec<(u16, &[u8])> = vec![(0x2e, &pushed)];
        if beneath {
            ops.push((0x22, &[]));
        }
        ops.extend([(0xeb, &operands[..]), (0x8b, &[0x34, 0x12, 0, 0, 2, 0][..]), (0x90, &[])]);
        let program = fixture(&ops, 0);
        let symbols = Symbols::default();
        let dependencies = Dependencies::new();
        let local_signatures = HashMap::new();
        let native_hashes = HashMap::from([(0x1234, 0xfeed)]);
        let context = Context {
            program: &program,
            symbols: &symbols,
            dependencies: &dependencies,
            local_signatures: &local_signatures,
            native_hashes: &native_hashes,
        };
        let sites = context.trace(&program.instructions().unwrap(), 0, target);
        let expected =
            if beneath { Site::Native { hash: 0xfeed, arg: 0, args: 2 } } else { Site::Other { opcode: 0xeb } };
        assert_eq!(sites, vec![expected]);
    }
}

#[test]
fn integer_widening_and_identity_conversions_are_resolved() {
    let (text, unresolved) = listing(
        &[(0x84, &[0, 0]), (0x2b, &[]), (0x15d, &[]), (0x160, &[]), (0x161, &[]), (0x164, &[]), (0x91, &[])],
        0,
    );
    assert_eq!(unresolved, 0);
    assert!(text.contains("unchecked((long)as_i32("));
    assert!(text.contains("(ulong)as_u32("));
    // Both full-slot conversions consume one slot; identity handlers consume nothing.
    assert_eq!(text.matches("sp -= 1;").count(), 2);
}

#[test]
fn fixed_block_load_store_preserve_header_bias_and_two_slot_shape() {
    for (load, store, expected) in [(0x1ef, 0x1f0, "0x18"), (0x1f1, 0x1f2, "0x28"), (0x1f3, 0x1f4, "0x10")] {
        let (text, unresolved) =
            listing(&[(0x84, &[0x10, 0]), (0x02, &[]), (0x02, &[]), (load, &[0x10]), (store, &[0x10]), (0x90, &[])], 0);
        assert_eq!(unresolved, 0, "{text}");
        assert!(text.contains("zero_slots(2)"));
        assert!(text.contains("sp -= 3;"));
        assert_eq!(text.matches(&format!(", {expected})")).count(), 2);
        assert_eq!(text.matches(", 16);").count(), 2);
    }
}

#[test]
fn typed_value_store_uses_byte_size_and_keeps_dynamic_types_unresolved() {
    let ops: &[(u16, &[u8])] =
        &[(0x84, &[0x10, 0]), (0x02, &[]), (0x21, &[]), (0x22, &[]), (0x177, &[0, 0, 0, 0]), (0x90, &[])];
    let (text, unresolved) = listing(ops, 0);
    assert_eq!(unresolved, 0);
    assert!(text.contains("sp -= 3;"));
    assert!(text.contains(", 13);"));
    let (text, unresolved) = listing(ops, 0x80000000);
    assert_eq!(unresolved, 1);
    assert!(text.contains("runtime-specialized value store"));
}

#[test]
fn global_block_operations_resolve_provider_and_byte_offset() {
    let (text, unresolved) =
        listing(&[(0x84, &[0, 0]), (0x1f5, &[0, 0xe0, 0, 0, 0]), (0x1f6, &[0, 0xf0, 0, 0, 0]), (0x90, &[])], 0);
    assert_eq!(unresolved, 0);
    assert!(text.contains("Vm.Globals(0x12345678U), 0x1C"));
    assert!(text.contains("Vm.Globals(0x12345678U), 0x1E"));
    assert!(text.contains("sp -= 2;"));
}

#[test]
fn stack_block_move_uses_overlap_safe_copy_and_retains_two_slots() {
    let (text, unresolved) =
        listing(&[(0x84, &[0, 0]), (0x21, &[]), (0x22, &[]), (0x23, &[]), (0x1f7, &[3, 8]), (0x92, &[2])], 0);
    assert_eq!(unresolved, 0);
    assert!(text.contains("sp -= 3;"));
    assert!(text.contains(
        "Vm.Intrinsic(\"move_bytes\", 0, Vm.Address(stack, sp), byte_offset(Vm.Address(stack, sp), 8), 16);"
    ));
    assert!(text.contains("sp += 2;"));
}

#[test]
fn store_keep_two_slots_does_not_consume_them_and_reserves_locals() {
    let (text, unresolved) =
        listing(&[(0x84, &[0x20, 0]), (0x1ea, &[0]), (0x1ee, &[4]), (0x1eb, &[0]), (0x90, &[])], 0);
    assert_eq!(unresolved, 0);
    assert!(text.contains("new VmValue[6]"));
    assert_eq!(text.matches("sp -= 2;").count(), 1);
    assert!(text.contains("locals[4] = stack[sp - (2)]"));
    assert!(text.contains("locals[5] = stack[sp - (1)]"));
}

#[test]
fn shipped_handler_bytes_match_the_sign_and_zero_extension_evidence_when_available() {
    use scout::rpf::pe::PeImage;
    let Ok(path) = std::env::var("SC_TEST_EXE") else { return };
    let Ok(data) = std::fs::read(path) else {
        return;
    };
    let pe = PeImage::parse(data).unwrap();
    assert_eq!(pe.bytes(0x03de6ccb, 8).unwrap(), &[0x49, 0x8b, 0x4d, 0x00, 0x48, 0x63, 0x51, 0xf8]);
    assert_eq!(pe.bytes(0x03de8d8c, 7).unwrap(), &[0x49, 0x8b, 0x4d, 0x00, 0x8b, 0x51, 0xf8]);
    assert_eq!(pe.bytes(0x03de916f, 4).unwrap(), &[0x48, 0x89, 0x51, 0xf8]);
    let info = scout::opcodes::info(0x0eb).unwrap();
    assert_eq!((info.handler, info.width), (0x03de42eb, 8));
    assert_eq!(
        pe.bytes(info.handler, 42).unwrap(),
        &[
            0x49, 0x8b, 0x45, 0x00, 0x31, 0xc9, 0x49, 0x89, 0xf7, 0x48, 0x83, 0xc6, 0x08, 0x83, 0x78, 0xf8, 0x00, 0x0f,
            0x95, 0xc1, 0x8b, 0x4c, 0x8c, 0x30, 0x89, 0x48, 0xf8, 0xc4, 0xc1, 0x7b, 0x10, 0x47, 0x0a, 0x49, 0x83, 0xc7,
            0x0a, 0xe9, 0x36, 0xe3, 0xff, 0xff,
        ]
    );
}

/// Export the exact full-pipeline listings and decoded instructions for compiled differential
/// checks. The C# oracle interprets the fixture instructions; 0EB writes four individual bytes.
#[test]
fn export_partial_cell_selection_fixtures_when_requested() {
    let Ok(directory) = std::env::var("SC_SELECT_DWORD_TEST_DIR") else { return };
    let directory = std::path::Path::new(&directory);
    std::fs::create_dir_all(directory).unwrap();
    let select = [0x7d, 0x87, 0x96, 0xe9, 0xb4, 0xa8, 0x39, 0x92];
    let select_zero = [0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff];
    let select_next = [0, 0, 0, 0x80, 1, 0, 0, 0];
    let mut cases: Vec<(&str, Vec<(u16, &[u8])>)> = vec![
        ("value", vec![(0x84, &[0x20, 0]), (0x02, &[]), (0xeb, &select), (0x91, &[])]),
        ("prefix", vec![(0x84, &[0x20, 0]), (0x03, &[]), (0x02, &[]), (0xeb, &select), (0x92, &[2])]),
        ("nested", vec![(0x84, &[0x20, 0]), (0x02, &[]), (0xeb, &select_zero), (0xeb, &select_next), (0x91, &[])]),
        ("stale_cell", vec![(0x84, &[0x20, 0]), (0x02, &[]), (0xeb, &select), (0x80, &[]), (0x37, &[0]), (0x91, &[])]),
        (
            "effectful_source",
            vec![(0x84, &[0x20, 0]), (0x8b, &[0x34, 0x12, 0, 0, 0, 1]), (0xeb, &select), (0x35, &[]), (0x92, &[2])],
        ),
        ("pointer_load", vec![(0x84, &[0x20, 0]), (0x02, &[]), (0x56, &[0]), (0xeb, &select), (0x91, &[])]),
        // A carried selected cell crosses both paths of a forward join.
        (
            "join",
            vec![
                (0x84, &[0x20, 0]),
                (0x02, &[]),
                (0xeb, &select),
                (0x03, &[]),
                (0x9f, &[14, 0, 0, 0]),
                (0xeb, &select_zero),
                (0x91, &[]),
            ],
        ),
        // Counter is initialized to three, so high-bit input values cannot create long loops.
        (
            "backedge",
            vec![
                (0x84, &[0x20, 0]),
                (0x24, &[]),
                (0x09, &[1]),
                (0x02, &[]),
                (0xeb, &select_zero),
                (0x10a, &[1]),
                (0x03, &[]),
                (0xa2, &[0xef, 0xff, 0xff, 0xff]),
                (0x91, &[]),
            ],
        ),
    ];
    for (name, before) in [("aliased", false), ("aliased_mutation_before", true)] {
        let mut ops: Vec<(u16, &[u8])> =
            vec![(0x84, &[0x22, 0]), (0x170, &[1, 1]), (0x18, &[]), (0x0d, &[]), (0x02, &[]), (0x74, &[0])];
        if before {
            ops.extend([(0x0d, &[][..]), (0x8b, &[0x34, 0x12, 0, 0, 1, 0][..])]);
        }
        ops.extend([(0xeb, &select[..]), (0x0d, &[][..]), (0x8b, &[0x35, 0x12, 0, 0, 1, 0][..]), (0x91, &[][..])]);
        cases.push((name, ops));
    }
    let mut manifest = Vec::new();
    for (index, (name, ops)) in cases.into_iter().enumerate() {
        let program = fixture(&ops, 0);
        let instructions = program.instructions().unwrap();
        let decoded: Vec<_> = instructions
            .iter()
            .map(|ins| serde_json::json!({"pc": ins.pc, "opcode": ins.opcode, "operands": ins.operands()}))
            .collect();
        for raw in [true, false] {
            let (text, unresolved) = listing_mode(&ops, 0, raw);
            assert_eq!(unresolved, 0, "{name} raw={raw}: {text}");
            std::fs::write(directory.join(format!("{index}-{}.cs", if raw { "raw" } else { "readable" })), text)
                .unwrap();
        }
        manifest.push(serde_json::json!({"name":name,"instructions":decoded}));
    }
    std::fs::write(directory.join("fixtures.json"), serde_json::to_string_pretty(&manifest).unwrap()).unwrap();
}

/// Push `pops` constants, run one recovered operation, and check the explicit stack transcript:
/// one `sp -= pops`, exactly `pushes` new pushes, and the expected operation text.
fn assert_stack_effect(op: u16, operands: &[u8], pops: usize, pushes: usize, expected: &str) {
    let mut ops: Vec<(u16, &[u8])> = vec![(0x84, &[0x10, 0])];
    ops.extend(std::iter::repeat((0x21u16, &[][..])).take(pops));
    ops.push((op, operands));
    ops.push((0x90, &[]));
    let (text, unresolved) = listing(&ops, 0);
    assert_eq!(unresolved, 0, "{op:03X}: {text}");
    assert!(text.contains(expected), "{op:03X} lacks {expected:?}: {text}");
    if pops != 0 {
        assert_eq!(text.matches(&format!("sp -= {pops};")).count(), 1, "{op:03X}: {text}");
    }
    assert_eq!(text.matches("sp -= ").count(), usize::from(pops != 0), "{op:03X}: {text}");
    assert_eq!(text.matches("stack[sp++] = ").count(), pops + pushes, "{op:03X}: {text}");
}

#[test]
fn recovered_scalar_and_vector_operations_have_exact_stack_effects() {
    let cases: &[(u16, usize, usize, &str)] = &[
        (0x1d9, 4, 2, "Vm.Intrinsic(\"f32x4_add\", 2, "),
        (0x1da, 4, 2, "Vm.Intrinsic(\"f32x4_sub\", 2, "),
        (0x1db, 4, 2, "f32x4_mul"),
        (0x1dc, 4, 2, "f32x4_div_reciprocal"),
        (0x1dd, 4, 2, "f32x4_min"),
        (0x1de, 4, 2, "f32x4_max"),
        (0x1df, 6, 2, "f32x4_clamp"),
        (0x1e0, 6, 2, "f32x4_lerp"),
        (0x1e1, 3, 2, "f32x4_scale"),
        (0x1e2, 6, 2, "f32x4_multiply_add"),
        (0x1e3, 4, 1, "f32x4_dot"),
        (0x1e4, 2, 2, "f32x4_normalize"),
        (0x1e5, 1, 2, "f32x4_splat"),
        (0x1e6, 4, 1, "f32x3_dot"),
        (0x1e7, 2, 2, "f32x3_normalize"),
        (0x1e8, 3, 2, "f32x3_from_scalars"),
        (0x132, 1, 1, "Vm.Intrinsic(\"i32_abs\", 1, "),
        (0x135, 1, 1, "f32_sqrt"),
        (0x137, 2, 1, "i32_pow"),
        (0x13a, 1, 1, "f32_sin"),
        (0x140, 2, 1, "f32_atan2"),
        (0x141, 2, 1, "Vm.Intrinsic(\"i32_max\", 1, "),
        (0x14a, 2, 1, "f32_min"),
        (0x14e, 3, 1, "i32_clamp"),
        (0x150, 3, 1, "f32_clamp"),
        (0x151, 3, 1, "f32_lerp"),
        (0x153, 1, 1, "i64_sign"),
        (0x11e, 2, 1, "f32_fmod"),
        (0x15e, 1, 1, "f32_to_i32_truncate"),
        (0x163, 1, 1, "f64_to_i64_truncate"),
        (0x168, 1, 1, "u64_to_f32"),
        (0x155, 1, 1, "unchecked((int)(sbyte)as_u32("),
        (0x157, 1, 1, "unchecked((uint)(byte)as_u32("),
        (0x159, 1, 1, "unchecked((int)(short)as_u32("),
        (0x15b, 1, 1, "unchecked((uint)(ushort)as_u32("),
        (0x165, 1, 1, "(float)as_i32("),
        (0x169, 1, 1, "(float)as_f64("),
        (0x16d, 1, 1, "(double)as_u64("),
        (0x16e, 1, 1, "(double)as_f32("),
        (0x0e9, 3, 1, " != 0 ? "),
        (0x17e, 2, 1, "Vm.Intrinsic(\"array_get_i8\", 1, "),
        (0x180, 2, 1, "array_get_i16"),
        (0x181, 2, 1, "array_get_u16"),
        (0x174, 1, 1, ", 0x8)"),
    ];
    for &(op, pops, pushes, expected) in cases {
        assert_stack_effect(op, &[], pops, pushes, expected);
    }
}

#[test]
fn recovered_operand_forms_decode_offsets_sizes_and_depths() {
    // Byte selection: zero selects operand byte 0, nonzero operand byte 1.
    assert_stack_effect(0x0ea, &[7, 9], 1, 1, " != 0 ? 9UL : 7UL)");
    // Pointer-cell element address with a u8 stride.
    assert_stack_effect(0x1d7, &[0x40], 2, 1, "unchecked((uint)(64 * as_i32(");
    // Array value store consumes array, index and `count` value slots.
    assert_stack_effect(0x188, &[2], 4, 0, "Vm.Intrinsic(\"array_set_value\", 0, ");
    // u16-offset stores behind the 8-byte header and without a bias.
    assert_stack_effect(0x1b2, &[0x70, 0x03], 2, 0, "store_i8(");
    assert_stack_effect(0x1b2, &[0x70, 0x03], 2, 0, ", 0x378, ");
    assert_stack_effect(0x1b3, &[0x10, 0x00], 2, 0, "store_i16(");
    assert_stack_effect(0x1b5, &[0x30, 0x01], 2, 0, ", 0x138, ");
    assert_stack_effect(0x1b8, &[0x30, 0x01], 2, 0, "store_i8(");
    assert_stack_effect(0x1ba, &[0x30, 0x01], 2, 0, ", 0x130, ");
    assert_stack_effect(0x1bc, &[0x08, 0x00], 2, 0, "store_ref(");
    // Block stores: u16 offset then u16 byte size; 16 bytes take two value slots plus the address.
    assert_stack_effect(0x1b7, &[0x30, 0x02, 0x10, 0x00], 3, 0, ", 0x238), ");
    assert_stack_effect(0x1bd, &[0x30, 0x02, 0x0c, 0x00], 3, 0, ", 0x230), ");
    assert_stack_effect(0x1bd, &[0x30, 0x02, 0x0c, 0x00], 3, 0, ", 12);");
    // u16-offset loads.
    assert_stack_effect(0x193, &[0x04, 0x01], 1, 1, "load_i8(");
    assert_stack_effect(0x195, &[0x04, 0x01], 1, 1, ", 0x10C)");
    assert_stack_effect(0x1a2, &[0x04, 0x01], 1, 1, "load_i8(");
    assert_stack_effect(0x1a6, &[0x04, 0x01], 1, 1, "load_i32(");
    assert_stack_effect(0x1a7, &[0x04, 0x01], 1, 1, ", 0x104)");
    assert_stack_effect(0x1a8, &[0x08, 0x00, 0x10, 0x00], 1, 2, "zero_slots(2)");
    assert_stack_effect(0x1a9, &[0x08, 0x01], 1, 1, ", 0x108)");
    // In-place rewrites below the top keep the upper slots: pop `depth`, push `depth`.
    assert_stack_effect(0x0f9, &[2], 2, 2, "load_u64(");
    assert_stack_effect(0x08f, &[3], 3, 3, ", 0x8)");
    // Three immediate f32 lanes and a zero lane occupy two slots.
    let lanes = [0x9a, 0xc9, 0x2c, 0xc5, 0x31, 0xd0, 0x88, 0x45, 0x36, 0xbc, 0xb9, 0x41];
    assert_stack_effect(0x1e9, &lanes, 0, 2, "0x4588D031C52CC99AUL");
    assert_stack_effect(0x1e9, &lanes, 0, 2, "0x0000000041B9BC36UL");
}

#[test]
fn wide_local_forms_match_their_narrow_counterparts() {
    // Locals 0x101 and 0x102..0x104 through u16 indices; the frame must cover them.
    let ops: &[(u16, &[u8])] = &[
        (0x84, &[0x10, 0]),
        (0x189, &[0x01, 0x01]),
        (0x18c, &[0x02, 0x01]),
        (0x18a, &[0x02, 0x01, 0x03, 0x00]),
        (0x18d, &[0x02, 0x01, 0x03, 0x00]),
        (0x18b, &[0x04, 0x01]),
        (0x80, &[]),
        (0x90, &[]),
    ];
    for raw in [true, false] {
        let (text, unresolved) = listing_mode(ops, 0, raw);
        assert_eq!(unresolved, 0, "{text}");
        // The readable listing drops this frame: its only address is discarded, so every cell
        // is a private local (`frame_sroa`) and nothing of the function remains observable.
        if raw {
            assert!(text.contains("VmValue[] locals = new VmValue[261];"), "{text}");
            assert!(text.contains("Vm.Address(locals, 260)"), "{text}");
        } else {
            assert!(!text.contains("locals"), "{text}");
        }
    }
    let (text, _) = listing(ops, 0);
    assert!(text.contains("= locals[257];") && text.contains("locals[258] = "), "{text}");
    assert_eq!(text.matches("sp -= 3;").count(), 1, "{text}");
    for slot in 258..=260 {
        assert!(text.contains(&format!("= locals[{slot}];")) && text.contains(&format!("locals[{slot}] = ")), "{text}");
    }
}

#[test]
fn global_byte_offset_forms_resolve_provider_slot_and_size() {
    let ops: &[(u16, &[u8])] = &[
        (0x84, &[0, 0]),
        (0x61, &[0, 0x34]),
        (0x80, &[]),
        (0x60, &[0, 0x38, 12]),
        (0x7d, &[0, 0x48, 12]),
        (0x90, &[]),
    ];
    let (text, unresolved) = listing(ops, 0);
    assert_eq!(unresolved, 0, "{text}");
    // Address of byte 0x34 = slot 6 + 4 bytes.
    assert!(text.contains("byte_offset(Vm.Address(Vm.Globals(0x12345678U), 0x6), 4)"), "{text}");
    // 12 bytes load as one whole slot and one partial slot, and store back from two slots.
    assert!(text.contains("Vm.Globals(0x12345678U)[0x7]"), "{text}");
    assert!(
        text.contains("Vm.Intrinsic(\"load_partial_slot\", 1, Vm.Address(Vm.Globals(0x12345678U), 0x7), 8, 4)"),
        "{text}"
    );
    assert!(text.contains("Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(Vm.Globals(0x12345678U), 0x9), "), "{text}");
    assert!(text.contains(", 12);"), "{text}");
    assert_eq!(text.matches("sp -= 2;").count(), 1, "{text}");
}

#[test]
fn scalar_global_forms_use_the_kind_and_offset_width_of_their_family() {
    let ops: &[(u16, &[u8])] = &[
        (0x84, &[0, 0]),
        (0x5b, &[0, 0x31]),
        (0x7b, &[0, 0x34]),
        (0x5e, &[0, 0x38]),
        (0x79, &[0, 0x3d]),
        (0x1ac, &[0, 0x02, 0x01, 0, 0]),
        (0x1bf, &[0, 0x06, 0x01, 0, 0]),
        (0x1ae, &[0, 0x08, 0x01, 0, 0]),
        (0x1c0, &[0, 0x0c, 0x01, 0, 0]),
        (0x90, &[]),
    ];
    let (text, unresolved) = listing(ops, 0);
    assert_eq!(unresolved, 0, "{text}");
    for expected in [
        "load_u8(Vm.Address(Vm.Globals(0x12345678U), 0x6), 1)",
        "store_i32(Vm.Address(Vm.Globals(0x12345678U), 0x6), 4, ",
        "load_i32(Vm.Address(Vm.Globals(0x12345678U), 0x7), 0)",
        "store_i8(Vm.Address(Vm.Globals(0x12345678U), 0x7), 5, ",
        "load_i16(Vm.Address(Vm.Globals(0x12345678U), 0x20), 2)",
        "store_i16(Vm.Address(Vm.Globals(0x12345678U), 0x20), 6, ",
        "load_i32(Vm.Address(Vm.Globals(0x12345678U), 0x21), 0)",
        "store_i32(Vm.Address(Vm.Globals(0x12345678U), 0x21), 4, ",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    assert_eq!(text.matches("sp -= 1;").count(), 4, "{text}");
    assert_eq!(text.matches("stack[sp++] = ").count(), 4, "{text}");
}

#[test]
fn frame_allocation_replaces_the_size_slot_by_an_address() {
    assert_stack_effect(0x1d6, &[4], 1, 1, "Vm.Intrinsic(\"frame_alloc_zeroed\", 1, ");
    assert_stack_effect(0x1d6, &[4], 1, 1, ", 4)[0]");
}

#[test]
fn builtin_unbox_follows_the_static_payload_size_cases_of_its_handler() {
    // Builtin 11 (4 bytes), 13 (8 bytes), 21 (16 bytes), 0 (no payload): pops/pushes per case.
    for (builtin, pops, pushes, expected) in [
        (11u8, 1usize, 1usize, "load_i32("),
        (7, 1, 1, "load_u8("),
        (9, 1, 1, "load_u16("),
        (13, 1, 1, "load_u64("),
        (21, 1, 2, ", 0x10)"),
        (0, 0, 0, ""),
    ] {
        let ops: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x21, &[]), (0x172, &[builtin]), (0x90, &[])];
        let program = fixture(ops, 0);
        let mut symbols = Symbols::default();
        scout::builtins::install(&mut symbols);
        let deps = Dependencies::new();
        let mut emitter = Emitter::new(&program, &symbols, &deps);
        let mut out = Vec::new();
        emitter
            .listing(&program.instructions().unwrap(), &mut out, ListingOptions { raw: true, ..Default::default() })
            .unwrap();
        let text = String::from_utf8(out).unwrap();
        assert_eq!(emitter.unresolved_sites(), 0, "{text}");
        assert!(text.contains(expected), "{builtin}: {text}");
        assert_eq!(text.matches("sp -= 1;").count(), pops, "{builtin}: {text}");
        assert_eq!(text.matches("stack[sp++] = ").count(), 1 + pushes, "{builtin}: {text}");
    }
    // Without the executable-derived table the size is unknown and the site stays unresolved.
    assert_eq!(listing(&[(0x84, &[0x10, 0]), (0x21, &[]), (0x172, &[11]), (0x90, &[])], 0).1, 1);
    assert_eq!(listing(&[(0x84, &[0x10, 0]), (0x21, &[]), (0x175, &[11, 1]), (0x90, &[])], 0).1, 1);
}

#[test]
fn builtin_dependent_forms_stay_unresolved_without_the_executable_table_and_resolve_with_it() {
    let ops: &[(u16, &[u8])] =
        &[(0x84, &[0x10, 0]), (0x21, &[]), (0x95, &[11]), (0x98, &[]), (0x21, &[]), (0x8e, &[11, 1]), (0x90, &[])];
    let program = fixture(ops, 0);
    for installed in [false, true] {
        let mut symbols = Symbols::default();
        if installed {
            scout::builtins::install(&mut symbols);
        }
        let deps = Dependencies::new();
        let mut emitter = Emitter::new(&program, &symbols, &deps);
        let mut out = Vec::new();
        emitter
            .listing(&program.instructions().unwrap(), &mut out, ListingOptions { raw: true, ..Default::default() })
            .unwrap();
        let text = String::from_utf8(out).unwrap();
        if installed {
            assert_eq!(emitter.unresolved_sites(), 0, "{text}");
            assert!(text.contains("Vm.Intrinsic(\"box<System.Int32>\", 1, "), "{text}");
            assert!(
                text.contains(
                    "Vm.NewObject(new VmType(\"System.Threading.Tasks.Task\", 16, 2147483694U, 0x004C2080U))"
                ),
                "{text}"
            );
            // Cast flag bit 0 does not change the handler's operation.
            assert!(text.contains("Vm.Intrinsic(\"try_cast<System.Int32>\", 1, "), "{text}");
        } else {
            assert_eq!(emitter.unresolved_sites(), 3, "{text}");
        }
    }
}

#[test]
fn box_from_address_replaces_the_pointer_slot_and_respects_runtime_descriptors() {
    let ops: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x21, &[]), (0x22, &[]), (0x176, &[0, 0, 0, 0, 2]), (0x90, &[])];
    let (text, unresolved) = listing(ops, 0);
    assert_eq!(unresolved, 0, "{text}");
    assert!(text.contains("Vm.Intrinsic(\"box_from_address<"), "{text}");
    assert_eq!(text.matches("sp -= 2;").count(), 1, "{text}");
    assert_eq!(text.matches("stack[sp++] = ").count(), 4, "{text}");
    let (text, unresolved) = listing(ops, 0x80000000);
    assert_eq!(unresolved, 1);
    assert!(text.contains("runtime-specialized box from address"), "{text}");
    let zero_depth: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x21, &[]), (0x176, &[0, 0, 0, 0, 0]), (0x90, &[])];
    assert_eq!(listing(zero_depth, 0).1, 1);
}

/// (opcode, handler RVA, byte length of the handler's own straight-line code, FNV-1a64 of those
/// bytes) for every operation lowered from the second interpreter pass, the builtin call
/// handlers whose record offsets the builtin table relies on, and the cast handler.
const RECOVERED_HANDLERS: &[(u16, u32, usize, u64)] = &[
    (0x05a, 0x03de5146, 0xb8, 0xbabac8c1f3c2d76f),
    (0x05b, 0x03de3ba6, 0xb8, 0x3464bb681fc41d65),
    (0x05c, 0x03de64d9, 0xc3, 0xe88dd90ca1787609),
    (0x05d, 0x03de4c07, 0xb8, 0xc965a7b9cdb0528a),
    (0x05e, 0x03de3c79, 0xb7, 0xa5d6fb2e0787b5ec),
    (0x060, 0x03de55dd, 0xea, 0x5389731b235b2757),
    (0x061, 0x03de48c3, 0xbe, 0x2ed0beeedcb94912),
    (0x079, 0x03de4cdb, 0xc6, 0xacb5dae01dbce691),
    (0x07a, 0x03de6a33, 0xcc, 0x255dec9f0f4a5ac1),
    (0x07b, 0x03de4457, 0xc6, 0xc7f5adddf706fb46),
    (0x07d, 0x03de3f41, 0xeb, 0xb9d6c89c9d63c829),
    (0x08f, 0x03de4f3f, 0x1b, 0x68453a1ec8032878),
    (0x095, 0x03de6356, 0xcf, 0x729a9be2ac87c543),
    (0x098, 0x03de54e1, 0x23, 0x82b6e2a8abe7d1ed),
    (0x0e9, 0x03de451d, 0x21, 0xc75ee913d4f36061),
    (0x0ea, 0x03de4393, 0x1e, 0xdaaa1c5064ad8654),
    (0x0f9, 0x03de4886, 0x20, 0x62efdce38d39d155),
    (0x11e, 0x03de43b1, 0x23, 0xd8b143bbcd7c0da4),
    (0x11f, 0x03de73db, 0x28, 0xa0ca57368397c184),
    (0x132, 0x03de47d3, 0x1a, 0x0fe4971a983c6764),
    (0x133, 0x03de3c5e, 0x1b, 0x509259d53556ad2d),
    (0x134, 0x03de8373, 0x20, 0xd302edc0d0c4cae8),
    (0x135, 0x03de7403, 0xe, 0x89d18da5a0a422ff),
    (0x136, 0x03de6a06, 0x12, 0x83659b14bdd24703),
    (0x137, 0x03de5b8b, 0x32, 0xb3f3ed8d6837d24f),
    (0x138, 0x03de5287, 0x36, 0xb4976aa0b02a2eda),
    (0x139, 0x03de49ca, 0x28, 0x8e7a3c37aab9dd7f),
    (0x13a, 0x03de43d4, 0x16, 0x8a1a2fac9ae00563),
    (0x13b, 0x03de3d4b, 0x16, 0x39a2fe5a575b88a4),
    (0x13c, 0x03de36bc, 0x16, 0xce88ed98b50451bb),
    (0x13d, 0x03de35e6, 0x16, 0x55bd57615aa94c7f),
    (0x13e, 0x03de82a2, 0x1b, 0xf5166b602de86494),
    (0x13f, 0x03de7e48, 0x16, 0xe7975d881311a9b0),
    (0x140, 0x03de7a43, 0x21, 0x07a8ea428e1564be),
    (0x141, 0x03de79bf, 0x17, 0x3c2ca74d06e71ed0),
    (0x142, 0x03de7989, 0x17, 0xee71c013be757082),
    (0x143, 0x03de79d6, 0x18, 0xbcc80ab4c002c527),
    (0x144, 0x03de7a64, 0x1c, 0xb078f12fb23e60f3),
    (0x145, 0x03de8230, 0x18, 0x5a95e1d2938f6840),
    (0x146, 0x03de82e1, 0x20, 0x0b7cf5c2799c2bf5),
    (0x147, 0x03de35fc, 0x17, 0xc87d02107906bd95),
    (0x148, 0x03de36d2, 0x18, 0xa6aa58641d842987),
    (0x149, 0x03de3d9d, 0x18, 0xea4adc9d8598e957),
    (0x14a, 0x03de4438, 0x13, 0xa8b584975e0e01c6),
    (0x14b, 0x03de4a64, 0x1c, 0x610412ee8a30d737),
    (0x14c, 0x03de53ce, 0x10, 0x797c087351ac814f),
    (0x14d, 0x03de5e75, 0x10, 0x666355e4997f08c9),
    (0x14e, 0x03de6c42, 0x22, 0x079f1f3fc2645694),
    (0x14f, 0x03de765f, 0x2b, 0x9c79f62edeed0761),
    (0x150, 0x03de3553, 0x1d, 0x2728b0a6b547d281),
    (0x151, 0x03de3d7b, 0x22, 0xdfdbfcecbd1a24d3),
    (0x152, 0x03de49f2, 0x23, 0xd60598c899ff9ffb),
    (0x153, 0x03de5893, 0x21, 0x64e938d227c82166),
    (0x154, 0x03de6cf5, 0x29, 0xa87f84a3f1900b63),
    (0x155, 0x03de7dda, 0x10, 0x0a1516dec45cee92),
    (0x156, 0x03de7dda, 0x10, 0x0a1516dec45cee92),
    (0x157, 0x03de8a33, 0x10, 0xee74e6f6fdcb688e),
    (0x158, 0x03de8a33, 0x10, 0xee74e6f6fdcb688e),
    (0x159, 0x03de89ec, 0xa, 0xffa3f9948679a7d3),
    (0x15a, 0x03de89ec, 0xa, 0xffa3f9948679a7d3),
    (0x15b, 0x03de2de0, 0xd, 0x0c1d99c65a207ab8),
    (0x15c, 0x03de2de0, 0xd, 0x0c1d99c65a207ab8),
    (0x15e, 0x03de3113, 0xe, 0x913e20b95ec4639e),
    (0x15f, 0x03de3528, 0xe, 0x8eafa8d7ad8d1cd6),
    (0x162, 0x03de84f8, 0xf, 0x8958ca9e3439070f),
    (0x163, 0x03de8a24, 0xf, 0x5d5f8999917500e1),
    (0x165, 0x03de919c, 0xe, 0xb4d449a4d101e6df),
    (0x166, 0x03de9614, 0x1f, 0xbb846ce48aaf3c83),
    (0x167, 0x03de2818, 0xf, 0x2f16c4801542ec9b),
    (0x168, 0x03de2ac8, 0x35, 0x1f6a2cd86cfc0898),
    (0x169, 0x03de2c47, 0x12, 0x32506b0c9ae51336),
    (0x16a, 0x03de2f6a, 0xe, 0x1af37d08ca379c16),
    (0x16b, 0x03de33b4, 0x11, 0x12fa0c3428fc10fd),
    (0x16c, 0x03de4429, 0xf, 0xae7eff60b2e58a05),
    (0x16d, 0x03de632f, 0x27, 0x7beac26ae5348d84),
    (0x16e, 0x03de84ba, 0x13, 0x88df52088dfed1a4),
    (0x172, 0x03de949d, 0x66, 0xb01c3afd799ba1db),
    (0x174, 0x03de2995, 0xe, 0x11e4fc0b3cb705fd),
    (0x175, 0x03de2b98, 0x89, 0x7a3f87af9a035d74),
    (0x176, 0x03de2e40, 0x105, 0x0f3fbfa33f8ffabb),
    (0x17e, 0x03de9521, 0x47, 0x7a38e525c171c4d7),
    (0x180, 0x03de29c3, 0x26, 0x3e7e599746e83bf2),
    (0x181, 0x03de2c21, 0x26, 0x4cc521187270cf3d),
    (0x188, 0x03de8d53, 0x39, 0x82d476004255d0cf),
    (0x189, 0x03de91aa, 0x2b, 0xc14b9bcd8c1083d2),
    (0x18a, 0x03de9681, 0x47, 0xc735b928239528ae),
    (0x18b, 0x03de292f, 0x27, 0x3c6370ec90f15077),
    (0x18c, 0x03de2b0f, 0x2c, 0xaf16b30af7c8f870),
    (0x18d, 0x03de2d5e, 0x53, 0xcbf105686cc90f03),
    (0x193, 0x03de8a43, 0x17, 0x365a7f75d4bdafad),
    (0x195, 0x03de9221, 0x17, 0xcd418e5a0733d32c),
    (0x1a2, 0x03de2956, 0x16, 0x08d6480720143386),
    (0x1a3, 0x03de2b3b, 0x16, 0x541091a4ddc98141),
    (0x1a4, 0x03de2dca, 0x16, 0xa43e56fab3332b9f),
    (0x1a5, 0x03de3121, 0x16, 0x55fff3d24eb5b008),
    (0x1a6, 0x03de3648, 0x15, 0x1d81715dbc62533a),
    (0x1a7, 0x03de53f4, 0x1a, 0x763e542ad68729be),
    (0x1a8, 0x03de78de, 0x40, 0x3cf2ac40a3d5285f),
    (0x1a9, 0x03de8682, 0x12, 0xc2b7a6900f2c9484),
    (0x1b2, 0x03de4da1, 0x1e, 0x5043a5668edf26f1),
    (0x1b3, 0x03de73ba, 0x21, 0x16c6bf1bdb734b1f),
    (0x1b5, 0x03de8a77, 0x24, 0x179de805436026b2),
    (0x1b7, 0x03de9238, 0x7c, 0x580eb2d032770a8e),
    (0x1b8, 0x03de2683, 0x18, 0xb9d67892d376e8bd),
    (0x1b9, 0x03de29a3, 0x20, 0xc3ae9c60e1b6cd6f),
    (0x1ba, 0x03de2c59, 0x1e, 0xd4e1fc040907ebf2),
    (0x1bb, 0x03de2f78, 0x1f, 0x7e27527fcbf569cd),
    (0x1bc, 0x03de3427, 0x44, 0x1d6fea5f3130a5e6),
    (0x1bd, 0x03de4bc0, 0x2c, 0x0d95c0b666681a64),
    (0x1aa, 0x03de8b60, 0xb7, 0xb7a37bd83e920027),
    (0x1ab, 0x03de8f91, 0xb7, 0x4cb976c0742782e0),
    (0x1ac, 0x03de93ce, 0xcf, 0xba6a321b968bde14),
    (0x1ad, 0x03de2728, 0xb7, 0x0142481eb6afedbc),
    (0x1ae, 0x03de29e9, 0xb6, 0xb4afed61bb519250),
    (0x1be, 0x03de72f5, 0xc5, 0x1b483d3b84f5f31b),
    (0x1bf, 0x03de85bb, 0xc7, 0x24bb5a744553babe),
    (0x1c0, 0x03de8a9b, 0xc5, 0xddf08bc6f4ba88da),
    (0x1d6, 0x03de8d98, 0x5f, 0x59d3d8549e662939),
    (0x1d7, 0x03de91d5, 0x22, 0xb5aa57d57a7abe8f),
    (0x1d9, 0x03de296c, 0x13, 0xce0cfac5fff5170c),
    (0x1da, 0x03de2b85, 0x13, 0xb631cb6d8173b977),
    (0x1db, 0x03de2e2d, 0x13, 0xe4c273ac5bda7555),
    (0x1dc, 0x03de338a, 0x2a, 0x2e9e8f9c2bc92e6d),
    (0x1dd, 0x03de471f, 0x13, 0xeb871f97446c06ac),
    (0x1de, 0x03de6dd4, 0x1d, 0x6943761fa3fe676c),
    (0x1df, 0x03de8507, 0x1d, 0x1b02ea5385dafe30),
    (0x1e0, 0x03de8a5a, 0x1d, 0xb06cda61bc8d079d),
    (0x1e1, 0x03de8eaf, 0x19, 0xe2ce2d0a332c14af),
    (0x1e2, 0x03de93ab, 0x23, 0x45124086a5aeaa34),
    (0x1e3, 0x03de2805, 0x13, 0x91fdfc8527e195a2),
    (0x1e4, 0x03de2afd, 0x12, 0xdabf35da71a9301e),
    (0x1e5, 0x03de2db1, 0x19, 0x6cf862893acec01e),
    (0x1e6, 0x03de3137, 0x31, 0xe0a654ece31ab526),
    (0x1e7, 0x03de36ea, 0x4c, 0x5fd9b15cead49e95),
    (0x1e8, 0x03de5a32, 0x1c, 0xad1b06521fbe9563),
    (0x1e9, 0x03de83d3, 0x6a, 0xa04915c6f63c75c7),
    // Third pass: statics, field hooks, stack addresses, constructors and element loads.
    (0x062, 0x03de3dff, 0x41, 0x1245fd0f25efcecc),
    (0x069, 0x03de4e64, 0x4f, 0x3e5505e4f7be52ac),
    (0x077, 0x03de5fcc, 0x53, 0xfab68b9e3c926ced),
    (0x07f, 0x03de41b5, 0x136, 0x92e140ae63966e02),
    (0x099, 0x03de6f22, 0x9f, 0x6bc9ddda19abb50e),
    (0x171, 0x03de9048, 0x10c, 0x63bb5f6e3c623f0a),
    (0x183, 0x03de33c5, 0x62, 0xae6cd434a2434672),
    (0x190, 0x03de41b5, 0x136, 0x92e140ae63966e02),
    (0x1c2, 0x03de92b4, 0xf7, 0x0eb12555eb950f57),
    (0x1c3, 0x03de26ff, 0x29, 0x290108ae612a32ee),
    (0x1c4, 0x03de2a9f, 0x29, 0xc7fd760075c9ed9a),
    (0x1c5, 0x03de2d35, 0x29, 0xf7786b54e32580bb),
    (0x1c6, 0x03de3070, 0x29, 0xa2823969b9c06900),
    (0x1c7, 0x03de3597, 0x29, 0xdd2db51d71efba8b),
    (0x1c8, 0x03de50ed, 0x29, 0xa0f58ac90643775b),
    (0x1c9, 0x03de7756, 0x51, 0x195334798a8ac0fb),
    (0x1ca, 0x03de8694, 0x29, 0x36a4ca784ac0af15),
    (0x1cb, 0x03de8c17, 0x68, 0x167b6c66f915e3f6),
    (0x1cc, 0x03de9164, 0x14, 0xa5f6633a782f7f41),
    (0x1cd, 0x03de9568, 0xac, 0x56c850d64dba77b8),
    (0x1ce, 0x03de2827, 0x108, 0x2e8df4dcc707e4dc),
    (0x1cf, 0x03de9568, 0xac, 0x56c850d64dba77b8),
    (0x1d0, 0x03de2827, 0x108, 0x2e8df4dcc707e4dc),
    (0x1d8, 0x03de96c8, 0x1a, 0x36d4a90c2c36f7bf),
    (0x1f8, 0x03de4315, 0x29, 0xc8b0f13fcb763c83),
    (0x08a, 0x03de6e06, 0xc3, 0xdff0564688ca219a),
    (0x08d, 0x03de3a2c, 0x13b, 0xc2c2b4d920ee5f3c),
    (0x16f, 0x03de8760, 0x117, 0x9aff92bad1743aca),
];

#[test]
fn recovered_handlers_keep_their_table_entries_and_shipped_bytes() {
    for &(op, handler, _, _) in RECOVERED_HANDLERS {
        assert_eq!(scout::opcodes::info(op).unwrap().handler, handler, "{op:03X}");
    }
    let Ok(path) = std::env::var("SC_TEST_EXE") else { return };
    let Ok(data) = std::fs::read(path) else {
        return;
    };
    let pe = scout::rpf::pe::PeImage::parse(data).unwrap();
    for &(op, handler, length, expected) in RECOVERED_HANDLERS {
        let hash = pe
            .bytes(handler, length)
            .unwrap()
            .iter()
            .fold(0xCBF2_9CE4_8422_2325u64, |hash, byte| (hash ^ u64::from(*byte)).wrapping_mul(0x100000001B3));
        assert_eq!(hash, expected, "handler bytes of {op:03X} differ from the analysed build");
    }
}

/// Raw listing of `ops` with the executable-verified builtin table installed.
fn listing_with_builtins(ops: &[(u16, &[u8])], statics: u32) -> (String, usize) {
    let program = fixture_with_statics(ops, 0, statics);
    let mut symbols = Symbols::default();
    scout::builtins::install(&mut symbols);
    let deps = Dependencies::new();
    let mut emitter = Emitter::new(&program, &symbols, &deps);
    let mut out = Vec::new();
    emitter
        .listing(&program.instructions().unwrap(), &mut out, ListingOptions { raw: true, ..Default::default() })
        .unwrap();
    (String::from_utf8(out).unwrap(), emitter.unresolved_sites())
}

/// One operation between `pops` constant pushes and the exit, in a program with a 64-byte
/// static block: (`sp -= ` total, pushes beyond the constants, text).
fn static_effect(op: u16, operands: &[u8], pops: usize) -> (String, usize) {
    let mut ops: Vec<(u16, &[u8])> = vec![(0x84, &[0x10, 0])];
    ops.extend(std::iter::repeat((0x21u16, &[][..])).take(pops));
    ops.push((op, operands));
    ops.push((0x90, &[]));
    let (text, unresolved) = listing_with_builtins(&ops, 64);
    assert_eq!(unresolved, 0, "{op:03X}: {text}");
    let pushes = text.matches("stack[sp++] = ").count() - pops;
    (text, pushes)
}

#[test]
fn program_statics_use_their_own_segment_and_respect_its_size() {
    // Import 0, byte offset 13: slot 1, delta 5. Loads push one slot.
    for (op, kind) in [(0x1c3, "i8"), (0x1c4, "u8"), (0x1c5, "i16"), (0x1c6, "u16"), (0x1c7, "i32"), (0x1c8, "u64")] {
        let (text, pushes) = static_effect(op, &[0, 13, 0, 0, 0], 0);
        assert_eq!(pushes, 1, "{text}");
        assert!(
            text.contains(&format!("load_{kind}(Vm.Address(Vm.Statics(0x12345678U), 0x1), 5)")),
            "{op:03X}: {text}"
        );
        assert!(!text.contains("Vm.Globals("), "{text}");
    }
    // Address, 12-byte block load (two slots), 16-byte load.
    let (text, pushes) = static_effect(0x1ca, &[0, 16, 0, 0, 0], 0);
    assert!(pushes == 1 && text.contains("= Vm.Address(Vm.Statics(0x12345678U), 0x2);"), "{text}");
    let (text, pushes) = static_effect(0x1c9, &[0, 20, 0, 0, 0, 12, 0], 0);
    assert!(pushes == 2 && text.contains("zero_slots(2)") && text.contains(", 4), 12);"), "{text}");
    let (text, pushes) = static_effect(0x1f8, &[0, 32, 0, 0, 0], 0);
    assert!(pushes == 2 && text.contains("Vm.Address(Vm.Statics(0x12345678U), 0x4), 16);"), "{text}");
    // Block store: 12 bytes take two slots; a zero size still pops one slot and copies nothing.
    let (text, pushes) = static_effect(0x1cb, &[0, 8, 0, 0, 0, 12, 0], 2);
    assert!(
        pushes == 0
            && text.contains("sp -= 2;")
            && text.contains("Vm.Statics(0x12345678U), 0x1), Vm.Address(new VmValues("),
        "{text}"
    );
    let (text, pushes) = static_effect(0x1cb, &[0, 8, 0, 0, 0, 0, 0], 1);
    assert!(pushes == 0 && text.contains("sp -= 1;") && !text.contains("copy_bytes"), "{text}");
    // An access past header field 0x128, or in a program without statics, is not lowered.
    let outside: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x1c8, &[0, 60, 0, 0, 0]), (0x90, &[])];
    assert_eq!(listing_with_builtins(outside, 64).1, 1);
    assert_eq!(listing_with_builtins(outside, 0).1, 1);
    assert_eq!(listing_with_builtins(outside, 68).1, 0);
}

#[test]
fn field_hooks_and_stack_addresses_do_not_change_the_stack() {
    // 1CE: address, one value slot (4 bytes). The hook sees the target and a pointer to the value.
    let (text, pushes) = static_effect(0x1ce, &[8, 0, 4, 0], 2);
    assert_eq!((pushes, text.matches("sp -= ").count()), (0, 0), "{text}");
    assert!(
        text.contains(
            "Vm.Intrinsic(\"address_field_hook\", 0, stack[sp - 2], 8, 4, Vm.Address(stack, sp - 1), 0x1CE);"
        ),
        "{text}"
    );
    // 1D0 has no value slots; 1CD/1CF take an object handle. Sixteen bytes are two slots.
    let (text, _) = static_effect(0x1d0, &[8, 0, 4, 0], 1);
    assert!(
        text.contains("address_field_hook\", 0, stack[sp - 1], 8, 4, Vm.Address(stack, sp - 0), 0x1D0);"),
        "{text}"
    );
    let (text, pushes) = static_effect(0x1cd, &[0x20, 0, 16, 0], 3);
    assert_eq!((pushes, text.matches("sp -= ").count()), (0, 0), "{text}");
    assert!(
        text.contains("object_field_hook\", 0, stack[sp - 3], 32, 16, Vm.Address(stack, sp - 2), 0x1CD);"),
        "{text}"
    );
    let (text, _) = static_effect(0x1cf, &[0x20, 0, 16, 0], 1);
    assert!(
        text.contains("object_field_hook\", 0, stack[sp - 1], 32, 16, Vm.Address(stack, sp - 0), 0x1CF);"),
        "{text}"
    );
    // 1D8 pushes the address of the cell `depth` below the top, evaluated before the push.
    let (text, pushes) = static_effect(0x1d8, &[2], 3);
    assert_eq!((pushes, text.matches("sp -= ").count()), (1, 0), "{text}");
    assert!(text.contains("= Vm.Address(stack, sp - 2);\n        stack[sp++] = "), "{text}");
    // In readable mode these functions keep real stack storage.
    let ops: &[(u16, &[u8])] =
        &[(0x84, &[0x10, 0]), (0x21, &[]), (0x1d8, &[1]), (0x1d8, &[1]), (0x92, &[3]), (0x90, &[])];
    let (readable, unresolved) = listing_mode(ops, 0, false);
    assert!(unresolved == 0 && readable.contains("Vm.Address(stack, "), "{readable}");
}

#[test]
fn packed_stores_handles_allocations_and_inner_casts_have_exact_stack_effects() {
    // 077: address plus three values, DWORDs at +0x10, +0x14, +0x18; 069 adds the 8-byte header.
    let (text, pushes) = static_effect(0x077, &[0x10, 3], 4);
    assert!(pushes == 0 && text.contains("sp -= 4;"), "{text}");
    for offset in ["0x10", "0x14", "0x18"] {
        assert_eq!(text.matches(&format!(", {offset}, stack_")).count(), 1, "{text}");
    }
    let (text, _) = static_effect(0x069, &[0x10, 2], 3);
    assert!(
        text.contains(", 0x18, stack_") && text.contains(", 0x1C, stack_") && text.matches("store_i32(").count() == 2,
        "{text}"
    );
    // A zero count pops the address only.
    let (text, pushes) = static_effect(0x077, &[0x10, 0], 1);
    assert!(pushes == 0 && text.contains("sp -= 1;") && !text.contains("store_i32("), "{text}");
    // 1CC replaces a handle by the DWORD at +8; 07F/190 replace a receiver by a method handle.
    let (text, pushes) = static_effect(0x1cc, &[], 1);
    assert!(pushes == 1 && text.contains("(ulong)as_u32(load_i32(") && text.contains(", 0x8))"), "{text}");
    let (text, pushes) = static_effect(0x07f, &[0, 0, 0, 0, 4], 1);
    assert!(pushes == 1 && text.contains("Vm.Intrinsic(\"virtual_function_handle<type_"), "{text}");
    assert!(text.contains(", 4)[0]"), "{text}");
    let (text, pushes) = static_effect(0x190, &[0, 0, 0, 0, 0x34, 0x12], 1);
    assert!(pushes == 1 && text.contains(", 4660)[0]"), "{text}");
    // 099 allocates without a constructor; the wide global block store takes ceil(size/8) slots.
    let (text, pushes) = static_effect(0x099, &[0, 0, 0, 0], 0);
    assert!(pushes == 1 && text.contains("Vm.Intrinsic(\"allocate_instance<type_"), "{text}");
    let (text, pushes) = static_effect(0x1c2, &[0, 0x18, 0, 0, 0, 12, 0], 2);
    assert!(
        pushes == 0
            && text.contains("sp -= 2;")
            && text.contains("Vm.Address(Vm.Globals(0x12345678U), 0x3)")
            && text.contains(", 12);"),
        "{text}"
    );
    // Cast flag bit 1 selects the inner-descriptor form; the slot is replaced either way.
    let (text, pushes) = static_effect(0x08e, &[11, 2], 1);
    assert!(pushes == 1 && text.contains("Vm.Intrinsic(\"try_cast_inner<System.Int32>\", 1, "), "{text}");
    let (text, _) = static_effect(0x08e, &[11, 3], 1);
    assert!(text.contains("try_cast_inner<System.Int32>"), "{text}");
}

#[test]
fn builtin_value_constructors_and_runtime_constants_need_the_table_and_the_balance_proof() {
    // System.Guid (builtin 21) method 1 takes `this` and two arguments and leaves the 16-byte value.
    let ops: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x21, &[]), (0x22, &[]), (0x171, &[1, 21]), (0x92, &[2])];
    let (text, unresolved) = listing_with_builtins(ops, 0);
    assert_eq!(unresolved, 0, "{text}");
    assert!(text.contains("Array.Clear(stack, sp - 2, 2);"), "{text}");
    assert!(text.contains("stack[sp - 2 + 2] = Vm.Address(stack, sp - 2);"), "{text}");
    assert!(text.contains("sp += 3;") && text.contains("sp -= 3;") && text.contains("Vm.Builtin(21, 1, 0, "), "{text}");
    // Without the executable table, or for a method the balance table does not cover, nothing is assumed.
    assert_eq!(listing(ops, 0).1, 1);
    let unproven: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x21, &[]), (0x171, &[0, 21]), (0x92, &[2])];
    assert_eq!(listing_with_builtins(unproven, 0).1, 1);
    // Runtime constants 0, 1 and 4 are one slot, 3 is two; index 2 never occurs and stays open.
    for (index, slots) in [(0u8, 1usize), (1, 1), (3, 2), (4, 1)] {
        let (text, pushes) = static_effect(0x062, &[index], 0);
        assert_eq!(pushes, slots, "{text}");
        assert!(text.contains(&format!("Vm.Intrinsic(\"runtime_constant_{index}\", {slots}")), "{text}");
    }
    assert_eq!(listing(&[(0x84, &[0x10, 0]), (0x062, &[2]), (0x90, &[])], 0).1, 1);
}

#[test]
fn element_loads_are_lowered_only_when_their_function_balance_fixes_the_count() {
    // array, index -> the two slots the exit returns.
    let fixed: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x21, &[]), (0x21, &[]), (0x183, &[]), (0x92, &[2])];
    for raw in [true, false] {
        let (text, unresolved) = listing_mode(fixed, 0, raw);
        assert_eq!(unresolved, 0, "{text}");
        assert!(text.contains("Vm.Intrinsic(\"array_get_value\", 2, "), "{text}");
    }
    // Two loads from unrelated arrays in one equation stay unresolved in both modes.
    let open: &[(u16, &[u8])] = &[
        (0x84, &[0x10, 0]),
        (0x21, &[]),
        (0x21, &[]),
        (0x183, &[]),
        (0x22, &[]),
        (0x21, &[]),
        (0x183, &[]),
        (0x92, &[4]),
    ];
    assert_eq!(listing_mode(open, 0, true).1, 2);
    assert_eq!(listing_mode(open, 0, false).1, 2);
    // The same two loads from parameter 0, which is never written, share one count: 2 + 2.
    let shared: &[(u16, &[u8])] = &[
        (0x84, &[0x10, 0]),
        (0x02, &[]),
        (0x21, &[]),
        (0x183, &[]),
        (0x02, &[]),
        (0x22, &[]),
        (0x183, &[]),
        (0x92, &[4]),
    ];
    let (text, unresolved) = listing_mode(shared, 0, true);
    assert_eq!(unresolved, 0, "{text}");
    assert_eq!(text.matches("Vm.Intrinsic(\"array_get_value\", 2, ").count(), 2, "{text}");
    // Audit EL1: the second array operand is pushed as parameter 0 and then overwritten with
    // parameter 1 through its stack address (`1D8`, store). The sites read different arrays
    // and must not share a count; both stay unresolved in both modes.
    let overwritten: &[(u16, &[u8])] = &[
        (0x84, &[0x20, 0]),
        (0x02, &[]),
        (0x21, &[]),
        (0x183, &[]),
        (0x02, &[]),
        (0x1d8, &[1]),
        (0x03, &[]),
        (0x74, &[0]),
        (0x21, &[]),
        (0x183, &[]),
        (0x92, &[4]),
    ];
    assert_eq!(listing_mode(overwritten, 0, true).1, 2);
    assert_eq!(listing_mode(overwritten, 0, false).1, 2);
}

#[test]
fn a_parameterless_fragment_after_an_exit_is_a_function_of_its_own() {
    // A void function followed by a fragment without an entry opcode that returns one slot.
    let ops: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x90, &[]), (0x21, &[]), (0x91, &[])];
    let (text, unresolved) = listing(ops, 0);
    assert_eq!(unresolved, 0, "{text}");
    assert_eq!(text.matches("[VmFunction(").count(), 2, "{text}");
    assert!(text.contains("public static void func_000000(VmValue arg0)"), "{text}");
    assert!(text.contains("public static VmValue func_000006()"), "{text}");
    // A fragment that reads a parameter, begins with an exit, or follows a jump stays where it is.
    let parameter: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x90, &[]), (0x02, &[]), (0x91, &[])];
    assert_eq!(listing(parameter, 0).0.matches("[VmFunction(").count(), 1);
    let epilogue: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x90, &[]), (0x90, &[])];
    assert_eq!(listing(epilogue, 0).0.matches("[VmFunction(").count(), 1);
    // A branch from the function into the code after its first exit keeps it one function.
    let reached: &[(u16, &[u8])] =
        &[(0x84, &[0x10, 0]), (0x21, &[]), (0xa0, &[3]), (0x90, &[]), (0x21, &[]), (0x91, &[])];
    assert_eq!(listing(reached, 0).0.matches("[VmFunction(").count(), 1);
    // Audit FS1: the in-place parameter increments and decrements address the parameter frame
    // too; code after an exit that uses one belongs to the function that owns the frame.
    for op in [0x103, 0x107, 0x10a, 0x10e] {
        let pushes: &[(u16, &[u8])] = if matches!(op, 0x107 | 0x10e) { &[(0x18, &[])] } else { &[] };
        let mut ops: Vec<(u16, &[u8])> = vec![(0x84, &[0x11, 0]), (0x02, &[]), (0x91, &[]), (op, &[0])];
        ops.extend_from_slice(pushes);
        ops.extend_from_slice(&[(0x21, &[]), (0x18, &[]), (0x90, &[])]);
        let (text, _) = listing(&ops, 0);
        assert_eq!(text.matches("[VmFunction(").count(), 1, "{op:03X}: {text}");
    }
    // Audit FS2: an opcode whose handler was never analysed might transfer control, so neither
    // a head nor a tail that contains one is split.
    for op in (0..scout::opcodes::OPCODES.len() as u16).filter(|op| scout::op::is_unanalysed(*op)) {
        let operands = vec![0u8; usize::from(scout::opcodes::info(op).unwrap().width)];
        let head: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (op, &operands), (0x90, &[]), (0x21, &[]), (0x91, &[])];
        assert_eq!(listing(head, 0).0.matches("[VmFunction(").count(), 1, "{op:03X} in the head");
        let tail: &[(u16, &[u8])] = &[(0x84, &[0x10, 0]), (0x90, &[]), (op, &operands), (0x21, &[]), (0x91, &[])];
        assert_eq!(listing(tail, 0).0.matches("[VmFunction(").count(), 1, "{op:03X} in the tail");
    }
}

/// The lists the fragment split relies on are checked against the lowering itself: every opcode
/// whose raw lowering names the parameter frame must block a split, and the opcodes lowered as a
/// bare unresolved marker (no handler analysis at all) are exactly `op::is_unanalysed` plus the
/// element load, whose handler is analysed and transfers no control.
#[test]
fn fragment_split_opcode_lists_match_the_lowering() {
    let mut unanalysed = Vec::new();
    // Every raw listing declares the frame once; a lowering that uses it mentions it again.
    let declared =
        listing(&[(0x84, &[0x22, 0]), (0x21, &[]), (0x21, &[]), (0x21, &[]), (0x21, &[]), (0x00, &[]), (0x90, &[])], 0)
            .0
            .matches("parameters")
            .count();
    for op in 0..scout::opcodes::OPCODES.len() as u16 {
        if scout::op::is_enter(op) || scout::op::is_exit(op) || op == scout::op::SWITCH {
            continue;
        }
        let operands = vec![0u8; usize::from(scout::opcodes::info(op).unwrap().width)];
        // Four values on the stack first, so popping forms have operands.
        let ops: &[(u16, &[u8])] =
            &[(0x84, &[0x22, 0]), (0x21, &[]), (0x21, &[]), (0x21, &[]), (0x21, &[]), (op, &operands), (0x90, &[])];
        let program = fixture(ops, 0);
        let Ok(instructions) = program.instructions() else { continue };
        let symbols = Symbols::default();
        let deps = Dependencies::new();
        let mut emitter = Emitter::new(&program, &symbols, &deps);
        let mut out = Vec::new();
        if emitter.listing(&instructions, &mut out, ListingOptions { raw: true, ..Default::default() }).is_err() {
            continue;
        }
        let text = String::from_utf8(out).unwrap();
        let marker = format!("0x{op:03X}U, \"");
        let bare = text.lines().any(|line| {
            line.contains("Unresolved(")
                && line.contains(&marker)
                && line
                    .trim_end()
                    .ends_with(&format!("\"sub_{:07X}\");", scout::opcodes::info(op).unwrap().handler))
        });
        if bare {
            unanalysed.push(op);
        }
        // A parameter-frame use after an exit must keep the code in one function.
        if text.matches("parameters").count() > declared {
            let tail: &[(u16, &[u8])] = &[
                (0x84, &[0x22, 0]),
                (0x90, &[]),
                (0x21, &[]),
                (0x21, &[]),
                (0x21, &[]),
                (0x21, &[]),
                (op, &operands),
                (0x90, &[]),
            ];
            assert_eq!(listing(tail, 0).0.matches("[VmFunction(").count(), 1, "{op:03X} names the parameter frame");
        }
    }
    let expected: Vec<u16> = (0..scout::opcodes::OPCODES.len() as u16)
        .filter(|op| scout::op::is_unanalysed(*op) || *op == 0x183)
        .collect();
    assert_eq!(unanalysed, expected, "{unanalysed:03X?}");
}
