//! Metadata-to-listing regression tests using tiny encoded resources, with no corpus dependency.
use std::collections::HashSet;
use std::sync::Arc;

use scout::analysis;
use scout::driver;
use scout::lower::{Emitter, ListingOptions};
use scout::program::Program;
use scout::symbols::{Dependencies, Symbols};

const COMPOUND_BASE_HASH: u64 = 0xF1E2_6D10_D82C_EB48;

struct TypeSpec {
    hash: u64,
    parent: u32,
    methods: Vec<u64>,
    interfaces: Vec<(u32, u32)>,
}

fn u32_at(data: &mut [u8], at: usize, value: u32) {
    data[at..at + 4].copy_from_slice(&value.to_le_bytes());
}
fn u64_at(data: &mut [u8], at: usize, value: u64) {
    data[at..at + 8].copy_from_slice(&value.to_le_bytes());
}
fn u16_at(data: &mut [u8], at: usize, value: u16) {
    data[at..at + 2].copy_from_slice(&value.to_le_bytes());
}
fn table(data: &mut Vec<u8>, pointer_at: usize, bytes: usize) -> usize {
    let offset = data.len();
    u64_at(data, pointer_at, 0x5000_0000 | offset as u64);
    data.resize(offset + bytes, 0);
    offset
}

fn fixture(
    id: u32,
    ops: &[(u16, &[u8])],
    types: Vec<TypeSpec>,
    imports: &[(u32, u32, u32)],
    main_pc: Option<u32>,
) -> Arc<Program> {
    let mask = [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2];
    let mut code = Vec::new();
    for &(op, args) in ops {
        assert_eq!(args.len(), scout::opcodes::info(op).unwrap().width as usize);
        let encoded = (0..=u16::MAX).find(|word| word.wrapping_mul(0x3315) == op).unwrap();
        code.extend(encoded.to_le_bytes());
        for (i, &arg) in args.iter().enumerate() {
            code.push((0..=u8::MAX).find(|byte| (byte ^ mask[i]).wrapping_mul(0x6d) == arg).unwrap());
        }
    }
    let mut data = vec![0u8; 0x180];
    for (at, value) in [
        (0x10, id),
        (0x18, 0x6f),
        (0x1c, 0xeadbce67),
        (0x20, 0x5936cab2),
        (0x28, types.len() as u32),
        (0xbc, main_pc.unwrap_or(u32::MAX)),
        (0xe8, 0x50000180),
        (0xf8, code.len() as u32),
        (0x144, imports.len() as u32 + 1),
    ] {
        u32_at(&mut data, at, value);
    }
    data.extend(code);
    let type_table = table(&mut data, 0x30, types.len() * 0x88);
    let import_table = table(&mut data, 0x148, (imports.len() + 1) * 24);
    for (index, (program, start, end)) in
        std::iter::once((id, 0, types.len() as u32)).chain(imports.iter().copied()).enumerate()
    {
        let at = import_table + 24 * index;
        u32_at(&mut data, at + 8, program);
        u32_at(&mut data, at + 16, start);
        u32_at(&mut data, at + 20, end);
    }
    for (index, spec) in types.iter().enumerate() {
        let at = type_table + index * 0x88;
        u64_at(&mut data, at + 0x10, spec.hash);
        u32_at(&mut data, at + 0x1c, index as u32);
        u32_at(&mut data, at + 0x20, spec.parent);
        u16_at(&mut data, at + 0x7e, spec.methods.len() as u16);
        u16_at(&mut data, at + 0x80, spec.interfaces.len() as u16);
        let methods = table(&mut data, at + 0x58, spec.methods.len() * 8);
        for (slot, &handle) in spec.methods.iter().enumerate() {
            u64_at(&mut data, methods + slot * 8, handle);
        }
        let interfaces = table(&mut data, at + 0x60, spec.interfaces.len() * 8);
        for (slot, &(interface, adjustment)) in spec.interfaces.iter().enumerate() {
            u32_at(&mut data, interfaces + slot * 8, interface);
            u32_at(&mut data, interfaces + slot * 8 + 4, adjustment);
        }
    }
    Arc::new(Program::parse(data).unwrap())
}

fn listing(program: &Arc<Program>, dependencies: &[Arc<Program>], functions: Option<&HashSet<u64>>) -> (String, usize) {
    let mut symbols = Symbols::default();
    let mut linked = Dependencies::new();
    // Match single-file CLI linking: current program first, explicit dependencies second.
    driver::link(&mut symbols, &mut linked, std::slice::from_ref(program)).unwrap();
    driver::link(&mut symbols, &mut linked, dependencies).unwrap();
    let mut emitter = Emitter::new(program, &symbols, &linked);
    let mut out = Vec::new();
    emitter
        .listing(&program.instructions().unwrap(), &mut out, ListingOptions { functions, ..Default::default() })
        .unwrap();
    (String::from_utf8(out).unwrap(), emitter.unresolved_sites())
}

fn compound_type(hash: u64, parent: u32, handle: u64) -> TypeSpec {
    let mut methods = vec![u64::MAX; 22];
    methods[21] = handle;
    TypeSpec { hash, parent, methods, interfaces: Vec::new() }
}

fn base(returns_one: bool) -> Arc<Program> {
    let ops: &[(u16, &[u8])] =
        if returns_one { &[(0x84, &[0x20, 0]), (0x28, &[]), (0x91, &[])] } else { &[(0x84, &[0x20, 0]), (0x90, &[])] };
    fixture(1, ops, vec![compound_type(COMPOUND_BASE_HASH, 0x80000000, 0)], &[], None)
}

fn child(virtual_call: bool, flagged: bool) -> Arc<Program> {
    let mut ty = compound_type(0x12345678, 1, if flagged { 1 << 40 } else { 0 });
    ty.interfaces.push((1, 0));
    let call: (u16, &[u8]) = if virtual_call { (0x88, &[2, 1, 0, 21]) } else { (0x85, &[0, 0, 0, 0, 0]) };
    fixture(
        2,
        &[
            // Concrete override at PC zero; use eventKind so the name is observable in the body.
            (0x84, &[0x20, 0]),
            (0x03, &[]),
            (0x8b, &[0x34, 0x12, 0, 0, 1, 0]),
            (0x90, &[]),
            // Caller at PC 0x10.
            (0x84, &[0, 0]),
            (0x21, &[]),
            (0x25, &[]),
            call,
            (0x90, &[]),
        ],
        vec![ty],
        &[(1, 1, 2)],
        None,
    )
}

#[test]
fn main_without_enter_is_split_before_unreachable_code_cleanup() {
    let program = fixture(
        3,
        &[
            (0x84, &[0, 0]),
            (0x90, &[]),
            // This reachable startup function has no ENTER and follows another function's return.
            (0x8b, &[0x34, 0x12, 0, 0, 0, 0]),
            (0x90, &[]),
        ],
        vec![],
        &[],
        Some(6),
    );
    let instructions = program.instructions().unwrap();
    let starts = analysis::entry_points(&program, &instructions);
    let bodies = analysis::bodies(&instructions, &starts);
    assert_eq!(bodies.len(), 2);
    assert_eq!(bodies[1][0].pc, 6);
    let (text, unresolved) = listing(&program, &[], None);
    assert_eq!(unresolved, 0);
    assert!(text.contains("[VmFunction(0x000006)]"), "{text}");
    let main = text.split("public static void ScriptMain()").nth(1).expect(&text);
    assert!(main.contains("Natives.sub_00001234();"), "{text}");
    assert_eq!(text.matches("[VmFunction(").count(), 2);
}

#[test]
fn compound_override_uses_inferred_role_and_parameter_names() {
    let (text, unresolved) = listing(&child(false, false), &[base(false)], None);
    assert_eq!(unresolved, 0);
    assert!(text.contains("void Inferred_OnCompoundEvent_000000(VmValue self, VmValue eventKind)"), "{text}");
    assert!(text.contains("Virtual override: type 0, slot 21"), "{text}");
    assert!(text.contains("Inferred: compound base slot 21"), "{text}");
    assert!(text.contains("Natives.sub_00001234(eventKind);"), "{text}");
    assert!(text.contains("[VmFunction(0x000000)]"));
}

#[test]
fn direct_local_call_references_the_renamed_definition() {
    let (text, unresolved) = listing(&child(false, false), &[base(false)], None);
    assert_eq!(unresolved, 0);
    assert!(text.contains("Inferred_OnCompoundEvent_000000(0, 4);"), "{text}");
    assert!(!text.contains("Vm.Script("), "{text}");
    assert!(!text.contains("func_000000("), "{text}");
}

#[test]
fn filtered_output_keeps_dispatch_for_an_omitted_local_definition() {
    let only_caller = HashSet::from([0x10]);
    let (text, unresolved) = listing(&child(false, false), &[base(false)], Some(&only_caller));
    assert_eq!(unresolved, 0);
    // The omitted definition is reached only through a wrapper that keeps the VM dispatch.
    assert!(text.contains("ThisProgram.Inferred_OnCompoundEvent_000000(0, 4);"), "{text}");
    assert!(
        text.contains(
            "public static void Inferred_OnCompoundEvent_000000(VmValue arg0, VmValue arg1) =>\n            Vm.Script(0x00000002U, 0x000000, 0, arg0, arg1);"
        ),
        "{text}"
    );
    assert_eq!(text.matches("Inferred_OnCompoundEvent_000000(").count(), 2, "{text}");
    assert_eq!(text.matches("[VmFunction(").count(), 1, "{text}");
}

#[test]
fn virtual_call_uses_agreed_metadata_signature_without_devirtualizing() {
    let (text, unresolved) = listing(&child(true, false), &[base(false)], None);
    assert_eq!(unresolved, 0, "{text}");
    // The identifier carries the shortest unique prefix of the type hash; the forwarded
    // Vm.Virtual call below keeps the full identity.
    assert!(text.contains("Virtual_type_F1E26D10.Slot21(0, 4);"), "{text}");
    assert!(
        text.contains(
            "public static void Slot21(VmValue receiver, VmValue arg1) =>\n            Vm.Virtual(\"type_F1E26D10D82CEB48\", 21, 0, receiver, arg1);"
        ),
        "{text}"
    );
}

#[test]
fn conflicting_or_flagged_virtual_targets_remain_explicitly_unresolved() {
    for (program, dependency) in [(child(true, false), base(true)), (child(true, true), base(false))] {
        let (text, unresolved) = listing(&program, &[dependency], None);
        assert_eq!(unresolved, 1, "{text}");
        assert!(text.contains("virtual type_F1E26D10D82CEB48.Method_21, argc 2"), "{text}");
        assert!(!text.contains("Vm.Virtual("), "{text}");
    }
}
