use scout::lower::{Emitter, ListingOptions};
use scout::program::Program;
use scout::symbols::{Dependencies, Symbols};

// Build real encoded bytecode so tests exercise the decoder and the full listing pipeline.
fn program(ops: &[(u16, &[u8])]) -> Program {
    let mask = [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2];
    let mut code = Vec::new();
    for &(op, args) in ops {
        assert_eq!(args.len(), scout::opcodes::info(op).unwrap().width as usize);
        let encoded = (0..=u16::MAX).find(|n| n.wrapping_mul(0x3315) == op).unwrap();
        code.extend(encoded.to_le_bytes());
        for (i, &arg) in args.iter().enumerate() {
            code.push((0..=u8::MAX).find(|n| (n ^ mask[i]).wrapping_mul(0x6d) == arg).unwrap());
        }
    }
    let mut data = vec![0u8; 0x180];
    data[0xbc..0xc0].copy_from_slice(&u32::MAX.to_le_bytes());
    for (at, value) in
        [(0x18, 0x6fu32), (0x1c, 0xeadbce67), (0x20, 0x5936cab2), (0xe8, 0x50000180), (0xf8, code.len() as u32)]
    {
        data[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    data.extend(code);
    Program::parse(data).unwrap()
}

fn listing(ops: &[(u16, &[u8])], raw: bool) -> (String, usize) {
    let program = program(ops);
    let mut symbols = Symbols::default();
    symbols.native_hashes.insert(0x1234, 0xfeed);
    symbols.native_names.insert(0xfeed, "GET_VALUE".into());
    let dependencies = Dependencies::new();
    let mut emitter = Emitter::new(&program, &symbols, &dependencies);
    let mut out = Vec::new();
    emitter.listing(&program.instructions().unwrap(), &mut out, ListingOptions { raw, ..Default::default() }).unwrap();
    (String::from_utf8(out).unwrap(), emitter.unresolved_sites())
}

#[test]
fn folds_stack_into_named_call_and_retains_dispatch_metadata() {
    let ops: &[(u16, &[u8])] = &[(0x84, &[0, 0]), (0x28, &[]), (0x8b, &[0x34, 0x12, 0, 0, 1, 1]), (0x91, &[])];
    let (clean, _) = listing(ops, false);
    assert!(clean.contains("return Natives.Guessed_GET_VALUE(7);"), "{clean}");
    assert!(clean.contains("Vm.Native(0x000000000000FEEDUL, 0x00001234U, 1, arg0)[0]"));
    assert!(!clean.contains("stack["));
    let (raw, _) = listing(ops, true);
    assert!(raw.contains("stack[sp++]"));
    assert!(!raw.contains("class Natives"));
}

#[test]
fn duplicated_call_result_is_evaluated_once() {
    let (clean, _) = listing(&[(0x84, &[0, 0]), (0x8b, &[0x34, 0x12, 0, 0, 0, 1]), (0x35, &[]), (0x92, &[2])], false);
    assert_eq!(clean.matches("= Natives.Guessed_GET_VALUE();").count(), 1, "{clean}");
    assert!(clean.contains("return new VmValues(v_000004_0, v_000004_0);"), "{clean}");
}

#[test]
fn preserves_stack_storage_after_address_escape() {
    let (clean, _) = listing(
        &[(0x84, &[0, 0]), (0x28, &[]), (0x170, &[1, 2]), (0x8b, &[0x34, 0x12, 0, 0, 2, 0]), (0x90, &[])],
        false,
    );
    assert!(clean.contains("slot_0 = 7;"), "{clean}");
    assert!(clean.contains("Vm.Address(stack, 1 - 1)"));
    assert!(clean.contains("ref VmValue slot_1 = ref stack[1]"));
    assert!(!clean.contains("sp -="));
}

#[test]
fn carries_values_across_a_removed_jump() {
    // Jump from PC 6 to PC 12. Its carried value must survive the boundary.
    let (clean, _) = listing(&[(0x84, &[0, 0]), (0x28, &[]), (0x9c, &[4, 0, 0, 0]), (0x91, &[])], false);
    assert!(clean.contains("return 7;"), "{clean}");
    assert!(!clean.contains("stack["), "{clean}");
}

#[test]
fn unknown_instructions_keep_their_operands_and_counts() {
    let ops: &[(u16, &[u8])] = &[(0x84, &[0, 0]), (0x28, &[]), (0x78, &[0, 0]), (0x90, &[])];
    let (raw, raw_count) = listing(ops, true);
    let (clean, clean_count) = listing(ops, false);
    assert_eq!(raw_count, 1);
    assert_eq!(clean_count, raw_count);
    let site = raw.lines().find(|line| line.trim_start().starts_with("Unresolved(")).unwrap();
    assert!(clean.contains(site));
}

#[test]
fn different_native_signatures_receive_distinct_wrappers() {
    let (clean, _) = listing(
        &[(0x84, &[0, 0]), (0x8b, &[0x34, 0x12, 0, 0, 0, 1]), (0x8b, &[0x34, 0x12, 0, 0, 1, 2]), (0x92, &[2])],
        false,
    );
    assert!(clean.contains("Guessed_GET_VALUE_00001234_a1_r2"), "{clean}");
    assert!(clean.contains("public static VmValues"));
}

#[test]
fn source_stack_limit_is_per_function_and_default_lowering_is_unchanged() {
    let ops: &[(u16, &[u8])] =
        &[(0x84, &[0, 0]), (0x28, &[]), (0x35, &[]), (0x92, &[2]), (0x84, &[0, 0]), (0x28, &[]), (0x91, &[])];
    let program = program(ops);
    let symbols = Symbols::default();
    let dependencies = Dependencies::new();
    let render = |source_stack_limit| {
        let mut out = Vec::new();
        Emitter::new(&program, &symbols, &dependencies)
            .listing(
                &program.instructions().unwrap(),
                &mut out,
                ListingOptions { source_stack_limit, ..Default::default() },
            )
            .unwrap();
        String::from_utf8(out).unwrap()
    };
    let default = render(None);
    assert_eq!(default, render(Some(4)));
    assert!(!default.contains("stack[sp++]"), "{default}");
    let bounded = render(Some(3));
    assert_eq!(bounded.matches("VM stack layout retained").count(), 1, "{bounded}");
    assert!(bounded.contains("stack[sp++]"), "{bounded}");
    assert!(bounded.contains("return 7;"), "{bounded}");
    assert_eq!(bounded.matches("[VmFunction(").count(), 2, "{bounded}");
}
