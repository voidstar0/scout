//! Virtual-call return counts from the reviewed table and from stack-balance inference, on tiny
//! encoded resources with no corpus dependency.
use std::collections::HashMap;
use std::sync::Arc;

use scout::driver;
use scout::lower::stack_depth::{self, Status};
use scout::lower::{Emitter, ListingOptions};
use scout::program::Program;
use scout::symbols::{Dependencies, Symbols};
use scout::virtual_signatures::{Key, Table};

const INTERFACE: u64 = 0x0123_4567_89AB_CDEF;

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

/// An interface with three abstract slots and no implementation anywhere.
fn interface() -> TypeSpec {
    TypeSpec { hash: INTERFACE, parent: u32::MAX, methods: vec![u64::MAX; 3], interfaces: Vec::new() }
}

/// `value(a, b) => a.Method_2(b)` and `void(a, b) { a.Method_2(b); drop }` on type index `ty`.
fn callers(id: u32, ty: u8, types: Vec<TypeSpec>, imports: &[(u32, u32, u32)]) -> Arc<Program> {
    fixture(
        id,
        &[
            (0x84, &[0x20, 0]),
            (0x21, &[]),
            (0x25, &[]),
            (0x88, &[2, ty, 0, 2]),
            (0x91, &[]),
            // PC 0x0E: the same call, result discarded by a void function.
            (0x84, &[0x20, 0]),
            (0x21, &[]),
            (0x25, &[]),
            (0x88, &[2, ty, 0, 2]),
            (0x80, &[]),
            (0x90, &[]),
        ],
        types,
        imports,
        None,
    )
}

fn translate(program: &Arc<Program>, dependencies: &[Arc<Program>], table: &str) -> (String, usize, Vec<(u32, Key)>) {
    let mut symbols = Symbols::default();
    symbols.proven_virtuals = Table::parse(table);
    let mut linked = Dependencies::new();
    driver::link(&mut symbols, &mut linked, std::slice::from_ref(program)).unwrap();
    driver::link(&mut symbols, &mut linked, dependencies).unwrap();
    let mut emitter = Emitter::new(program, &symbols, &linked);
    let mut out = Vec::new();
    emitter
        .listing(&program.instructions().unwrap(), &mut out, ListingOptions { raw: true, ..Default::default() })
        .unwrap();
    (String::from_utf8(out).unwrap(), emitter.unresolved_sites(), emitter.unknown_virtuals().to_vec())
}

const KEY: Key = Key { type_hash: INTERFACE, slot: 2, arguments: 2 };

#[test]
fn unimplemented_interface_calls_resolve_only_through_an_exact_table_row() {
    let program = callers(7, 0, vec![interface()], &[]);
    let (text, unresolved, unknown) = translate(&program, &[], "");
    assert_eq!(unresolved, 2, "{text}");
    assert!(text.contains("virtual type_0123456789ABCDEF.Method_2, argc 2"), "{text}");
    assert_eq!(unknown.iter().map(|(_, key)| *key).collect::<Vec<_>>(), vec![KEY, KEY]);

    let (text, unresolved, unknown) = translate(&program, &[], "0x0123456789ABCDEF\t2\t2\t1\tbalance\n");
    assert_eq!(unresolved, 0, "{text}");
    assert!(unknown.is_empty());
    assert_eq!(text.matches("Vm.Virtual(\"type_0123456789ABCDEF\", 2, 1, ").count(), 2, "{text}");

    // Another slot, argument count or type does not apply.
    for row in ["0x0123456789ABCDEF\t1\t2\t1", "0x0123456789ABCDEF\t2\t3\t1", "0x0123456789ABCDEE\t2\t2\t1"] {
        assert_eq!(translate(&program, &[], row).1, 2, "{row}");
    }
    // Contradictory rows poison the identity instead of picking one.
    assert_eq!(translate(&program, &[], "0x0123456789ABCDEF\t2\t2\t1\n0x0123456789ABCDEF\t2\t2\t0\n").1, 2);
}

#[test]
fn imported_types_are_identified_by_the_name_hash_of_the_linked_provider() {
    let provider = fixture(1, &[(0x84, &[0, 0]), (0x90, &[])], vec![interface()], &[], None);
    // The caller has no local types; index 0 falls into the import's range.
    let program = callers(8, 0, vec![], &[(1, 0, 1)]);
    let row = "0x0123456789ABCDEF\t2\t2\t1\n";
    let (text, unresolved, _) = translate(&program, std::slice::from_ref(&provider), row);
    assert_eq!(unresolved, 0, "{text}");
    // Without the provider the type has no known identity, so nothing is assumed.
    let (_, unresolved, unknown) = translate(&program, &[], row);
    assert_eq!(unresolved, 2);
    assert!(unknown.is_empty(), "an unidentified type is not offered to inference either");
}

#[test]
fn stack_balance_proves_the_count_from_the_raw_listing() {
    let program = callers(7, 0, vec![interface()], &[]);
    let (text, _, unknown) = translate(&program, &[], "");
    let unknown: HashMap<u32, Key> = unknown.into_iter().collect();
    let functions = stack_depth::functions(&text);
    assert_eq!(functions.len(), 2, "{text}");
    let evidence: Vec<_> = functions.iter().map(|(_, lines)| stack_depth::analyze(lines, &unknown)).collect();
    assert!(evidence.iter().all(|e| e.status == Status::Complete && e.equations.len() == 1), "{evidence:?}");
    let solution = stack_depth::solve(&evidence);
    let proof = &solution.proven[&KEY];
    assert_eq!((proof.returns, proof.direct_functions, proof.direct_exits, proof.verified_functions), (1, 2, 2, 2));
    // The proven row then resolves both sites, and the resolved listing is itself balanced.
    let (text, unresolved, _) = translate(&program, &[], "0x0123456789ABCDEF\t2\t2\t1\n");
    assert_eq!(unresolved, 0);
    for (_, lines) in stack_depth::functions(&text) {
        let evidence = stack_depth::analyze(&lines, &HashMap::new());
        assert_eq!(evidence.status, Status::Complete);
        assert!(evidence.exits == 1 && evidence.equations.is_empty());
    }
    // A wrong count would not be: the same check rejects it.
    let (text, _, _) = translate(&program, &[], "0x0123456789ABCDEF\t2\t2\t0\n");
    let statuses: Vec<_> = stack_depth::functions(&text)
        .iter()
        .map(|(_, lines)| stack_depth::analyze(lines, &HashMap::new()).status)
        .collect();
    assert_eq!(statuses, vec![Status::Violation, Status::Violation]);
}
