use super::*;

const SIGNATURE: &str = "    // Parameter note: key and self.\n    [VmFunction(0x000010)]\n    public static VmValue Sample(VmValue self, VmValue key)\n    {\n";

fn effects() -> Vec<NativeOutputEffect> {
    vec![
        NativeOutputEffect::two_optional_16_byte_outputs("Natives.Placement".to_owned(), 4).unwrap(),
        NativeOutputEffect::one_optional_160_byte_output("Natives.Record".to_owned(), 2).unwrap(),
    ]
}

fn transform(source: &str) -> (String, Vec<(&'static str, Outcome)>, Definitions) {
    let mut definitions = Definitions::default();
    let (lines, outcomes) = recover(source.lines().map(str::to_owned).collect(), &effects(), None, &mut definitions);
    (lines.join("\n"), outcomes, definitions)
}

/// A `locals` frame of `count` cells: `cells` keep array aliases, the others are the scalars
/// `frame_escape` has already separated.
fn locals(count: usize, cells: &[usize], body: &str) -> String {
    let mut text = format!("VmValue[] locals = new VmValue[{count}];\n");
    for cell in 0..count {
        if cells.contains(&cell) {
            text.push_str(&format!("ref VmValue local_{cell} = ref locals[{cell}];\n"));
        } else {
            text.push_str(&format!("VmValue local_{cell} = default;\n"));
        }
    }
    text + body
}

fn parameters(body: &str) -> String {
    format!("{SIGNATURE}VmValue[] parameters = new VmValue[] {{ self, key }};\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\n{body}\n    }}")
}

fn names(text: &str, array: &str) -> bool {
    text.lines().any(|line| mentions(line, array) != 0)
}

fn recovered(source: &str) -> String {
    let (text, outcomes, _) = transform(source);
    assert!(!outcomes.is_empty(), "{text}");
    for (array, outcome) in &outcomes {
        assert!(matches!(outcome, Outcome::Recovered { .. }), "{array}: {outcome:?}\n{text}");
        assert!(!names(&text, array), "{text}");
    }
    assert!(!names(&text, "stack"), "{text}");
    text
}

fn refused(source: &str) -> &'static str {
    let (text, outcomes, _) = transform(source);
    assert_eq!(text, source, "a refused function must be returned unchanged");
    match outcomes.as_slice() {
        [(_, Outcome::Refused(reason))] => reason,
        other => panic!("expected one refusal, got {other:?}"),
    }
}

const ESCAPE: &str = "address: stack address read by a call, return, expression or memory store";
/// The same escape, written as an address expression instead of a variable holding one.
const DIRECT: &str = "address: stack address expression passed to a call, returned or stored";

#[test]
fn typed_stores_loads_and_clears_become_plain_locals() {
    let body = "Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 0), 32);\nstore_i32(Vm.Address(locals, 0), 0x0, 0x8D29D00FU);\nstore_i32(Vm.Address(locals, 0), 0x4, 0xDF4EF86FU);\nVmValue p = Vm.Address(locals, 0);\nstore_i32(p, 0x8, Key());\nstore_i32(byte_offset(p, 0x8), 0x4, 7);\nVm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(locals, 0), 0x18), 7);\nlocals[4] = Next();\nreturn new VmValues(local_0, local_1, load_i32(Vm.Address(locals, 1), 0x4), local_3, load_u64(byte_offset(p, 0x20), 0x0));";
    let (text, outcomes, definitions) = transform(&locals(6, &[0, 1, 2, 3, 4], body));
    assert!(
        matches!(
            outcomes.as_slice(),
            [("locals", Outcome::Recovered { addresses: 1, stores: 4, loads: 2, blocks: 2 })]
        ),
        "{outcomes:?}"
    );
    // The array and its aliases are gone; the scalar that was already separate is untouched.
    assert!(text.starts_with("VmValue local_0 = default;\nVmValue local_1 = default;\nVmValue local_2 = default;\nVmValue local_3 = default;\nVmValue local_4 = default;\nVmValue local_5 = default;\n"), "{text}");
    // The first store at offset 0 of a zero cell is the value itself; every later field keeps
    // its own store, so two keys are never merged into one 64-bit literal.
    assert!(text.contains("local_0 = 0x8D29D00FU;\nlocal_0 = ValueBytes.WithI32(local_0, 0x4, 0xDF4EF86FU);\nVmValue p = default;\nlocal_1 = (ulong)as_u32(Key());\nlocal_1 = ValueBytes.WithI32(local_1, 0x4, 7);\nlocal_3 = 0;\nlocal_4 = Next();\nreturn new VmValues(local_0, local_1, ValueBytes.I32(local_1, 0x4), local_3, local_4);"), "{text}");
    let mut helpers = Vec::new();
    definitions.write(&mut helpers).unwrap();
    let helpers = String::from_utf8(helpers).unwrap();
    assert!(helpers.contains("load_i32(Vm.Address(new VmValues(cell), 0), byteOffset)"), "{helpers}");
    assert!(helpers.contains("store_i32(Vm.Address(copy, 0), byteOffset, value);"), "{helpers}");
}

#[test]
fn parameters_start_as_their_arguments_and_are_the_parameters_again() {
    let body = "VmValue v = load_i32(Vm.Address(parameters, 1), 0x0);\nstore_i8(Vm.Address(parameters, 1), 0x7, v);\np0 = Next(p0);\nreturn Sum(v, Sum(parameters[0], p1));";
    let text = recovered(&parameters(body));
    assert_eq!(
        text,
        format!("{SIGNATURE}VmValue v = ValueBytes.I32(key, 0x0);\nkey = ValueBytes.WithI8(key, 0x7, v);\nself = Next(self);\nreturn Sum(v, Sum(self, key));\n    }}")
    );
    // The argument value is read at entry, so a later use of the argument's own name would see a
    // stale copy after the cell changed; the emitter never prints one, and it is refused.
    assert_eq!(refused(&parameters(&format!("{body}\nUse(key);"))), "argument name used besides its frame cell");
    let late = parameters(body).replace("ref VmValue p1", "Use(0);\nref VmValue p1");
    assert_eq!(refused(&late), "frame prologue not recognized");
    let escaped = parameters(body).replace("{ self, key }", "{ self, @key }");
    assert_eq!(refused(&escaped), "unsupported frame array declaration");
    // An address into the parameters that reaches a call keeps the array.
    assert_eq!(refused(&parameters("Use(Vm.Address(parameters, 0));\nreturn p1;")), DIRECT);
}

#[test]
fn each_frame_array_is_decided_separately() {
    let frame = |body: &str| {
        format!("VmValue[] parameters = new VmValue[] {{ self, key }};\nVmValue[] locals = new VmValue[2];\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\nref VmValue local_0 = ref locals[0];\nVmValue local_1 = default;\n{body}")
    };
    let private = "store_i16(Vm.Address(locals, 0), 0x2, p1);\nreturn load_i32(Vm.Address(parameters, 1), 0x4);";
    let (text, outcomes, _) = transform(&frame(private));
    assert!(matches!(
        outcomes.as_slice(),
        [("locals", Outcome::Recovered { .. }), ("parameters", Outcome::Recovered { .. })]
    ));
    assert!(
        text.ends_with("local_0 = ValueBytes.WithI16(local_0, 0x2, key);\nreturn ValueBytes.I32(key, 0x4);"),
        "{text}"
    );
    // The parameter address escapes: `locals` is still private and is rewritten on its own.
    let (text, outcomes, _) = transform(&frame(&format!("Use(Vm.Address(parameters, 1));\n{private}")));
    assert!(
        matches!(
            outcomes.as_slice(),
            [("locals", Outcome::Recovered { .. }), ("parameters", Outcome::Refused(DIRECT))]
        ),
        "{outcomes:?}"
    );
    assert!(text.contains("VmValue[] parameters = new VmValue[] { self, key };") && !names(&text, "locals"), "{text}");
    assert!(text.ends_with("Use(Vm.Address(parameters, 1));\nlocal_0 = ValueBytes.WithI16(local_0, 0x2, p1);\nreturn load_i32(Vm.Address(parameters, 1), 0x4);"), "{text}");
    // And the other way round.
    let (text, outcomes, _) = transform(&frame(&format!("Use(Vm.Address(locals, 0));\n{private}")));
    assert!(
        matches!(
            outcomes.as_slice(),
            [("locals", Outcome::Refused(DIRECT)), ("parameters", Outcome::Recovered { .. })]
        ),
        "{outcomes:?}"
    );
    assert!(text.ends_with("Use(Vm.Address(locals, 0));\nstore_i16(Vm.Address(locals, 0), 0x2, key);\nreturn ValueBytes.I32(key, 0x4);"), "{text}");
    // A local address parked in a parameter cell is private only while no parameter address is
    // observable; with one, the local array stays.
    let parked =
        "p0 = Vm.Address(locals, 0);\nstore_i32(p0, 0x0, key);\nUse(Vm.Address(parameters, 1));\nreturn local_0;";
    let (text, outcomes, _) = transform(&frame(parked));
    assert_eq!(text, frame(parked));
    assert!(
        matches!(outcomes[0], ("locals", Outcome::Refused(reason)) if reason.contains("held in a frame cell")),
        "{outcomes:?}"
    );
}

#[test]
fn every_observable_use_of_a_frame_address_keeps_the_array() {
    let frame = |body: &str| locals(4, &[0, 1, 2], body);
    for (body, reason) in [
        ("Use(Vm.Address(locals, 0));\nreturn local_0;", DIRECT),
        ("VmValue p = Vm.Address(locals, 1);\nNatives.Other(p);\nreturn local_1;", ESCAPE),
        ("VmValue p = Vm.Address(locals, 1);\nVmValue r = Vm.Script(0x1U, 0x2, 1, p)[0];\nreturn r;", ESCAPE),
        ("return Vm.Address(locals, 0);", DIRECT),
        ("VmValue p = Vm.Address(locals, 0);\nreturn p;", ESCAPE),
        ("store_u64(heap, 0x0, Vm.Address(locals, 0));\nreturn 0;", DIRECT),
        ("VmValue p = Vm.Address(locals, 0);\nif (as_u64(p) == 0) goto L_1;\nL_1:\nreturn 0;", ESCAPE),
        ("VmValue p = Vm.Address(locals, 0);\nreturn load_i32(p, n);", "dynamic offset through a stack address"),
        ("store_i32(Vm.Address(locals, 0), n, 1);\nreturn 0;", "dynamic offset through a stack address"),
        ("Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 0), n);\nreturn 0;", "unaligned or partial block operation on stack cells"),
        ("Mutate(ref local_0);\nreturn local_0;", "stack cell passed by reference or mutated in place"),
        ("local_0++;\nreturn local_0;", "stack cell passed by reference or mutated in place"),
        ("Use(locals);\nreturn 0;", DIRECT),
        ("return locals[n];", DIRECT),
        // Cell 3 was separated as a scalar, so no address was supposed to reach it.
        ("store_i32(Vm.Address(locals, 2), 0x8, 1);\nreturn 0;", "stack cell without a name"),
        ("return load_i32(Vm.Address(locals, 0), 0x6);", "access crossing a cell boundary"),
        // Different addresses on two paths: the load has no single cell.
        ("VmValue p = heap;\nif (as_u32(n) != 0) goto L_1;\np = Vm.Address(locals, 0);\nL_1:\nreturn load_u64(p, 0x0);", ESCAPE),
        ("store_ref(Vm.Address(locals, 0), 0x0, Vm.Address(locals, 1));\nreturn 0;", "address: stack address stored as a reference"),
        ("local_0 = Vm.Address(locals, 1);\nstore_ref(Vm.Address(locals, 0), 0x0, n);\nreturn 0;", "reference store over a stack address"),
        ("store_ref(Vm.Address(locals, 0), 0x4, n);\nreturn 0;", "access crossing a cell boundary"),
    ] {
        assert_eq!(refused(&frame(body)), reason, "{body}");
    }
    // Declarations the proof does not understand.
    assert_eq!(
        refused(&locals(4, &[0], "return 0;").replace("ref locals[0]", "ref locals[4]")),
        "frame alias outside the array"
    );
    assert_eq!(refused(&locals(4, &[0], "return 0;").replace("ref locals[0]", "ref locals[n]")), "dynamic frame alias");
    assert_eq!(
        refused(&locals(4, &[0], "return 0;").replace("new VmValue[4]", "new VmValue[n]")),
        "unsupported frame array declaration"
    );
    let twice = locals(4, &[0], "VmValue[] locals = new VmValue[2];\nreturn 0;");
    assert_eq!(refused(&twice), "several frame array declarations");
    // With an evaluation-stack array still in the function there is nothing to rename it to.
    let stacked = format!(
        "VmValue[] stack = new VmValue[16384];\nref VmValue slot_0 = ref stack[0];\n{}",
        locals(2, &[0], "return local_0;")
    );
    assert_eq!(refused(&stacked), "evaluation stack array still present");
    // No frame array: nothing to do, nothing reported.
    let (text, outcomes, _) = transform("VmValue local_0 = default;\nreturn local_0;");
    assert!(outcomes.is_empty() && text == "VmValue local_0 = default;\nreturn local_0;");
}

#[test]
fn reference_stores_keep_their_barrier_call_on_a_one_cell_copy() {
    let body = "local_0 = Next();\nstore_ref(Vm.Address(locals, 0), 0x0, Make());\nVmValue p = Vm.Address(locals, 1);\nstore_ref(p, 0x0, local_0);\nreturn Sum(local_0, local_1);";
    let (text, _, definitions) = transform(&locals(2, &[0, 1], body));
    assert!(text.ends_with("local_0 = Next();\nlocal_0 = ValueBytes.WithREF(local_0, 0x0, Make());\nVmValue p = default;\nlocal_1 = ValueBytes.WithREF(local_1, 0x0, local_0);\nreturn Sum(local_0, local_1);"), "{text}");
    let mut helpers = Vec::new();
    definitions.write(&mut helpers).unwrap();
    assert!(String::from_utf8(helpers).unwrap().contains("public static VmValue WithREF(VmValue cell, ulong byteOffset, VmValue value)\n        {\n            var copy = new VmValues(cell);\n            store_ref(Vm.Address(copy, 0), byteOffset, value);\n            return copy[0];"));
}

#[test]
fn block_operations_run_on_by_value_images_of_the_cells() {
    let frame = |body: &str| locals(4, &[0, 1, 2, 3], body);
    // Bytes arriving from memory: the original copy into fresh slots, then the cells.
    let load = recovered(&frame("Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 1), byte_offset(source, 0x10), 16);\nreturn Sum(local_1, local_2);"));
    assert!(load.ends_with("VmValues block_0 = zero_slots(2);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(block_0, 0), byte_offset(source, 0x10), 16);\nlocal_1 = block_0[0];\nlocal_2 = block_0[1];\nreturn Sum(local_1, local_2);"), "{load}");
    // A partial destination keeps its other bytes through the image.
    let partial = recovered(&frame("local_1 = Next();\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(Vm.Address(locals, 1), 0x4), source, 6);\nreturn Sum(local_1, local_2);"));
    assert!(partial.ends_with("local_1 = Next();\nVmValues block_0 = new VmValues(local_1, local_2);\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(Vm.Address(block_0, 0), 0x4), source, 6);\nlocal_1 = block_0[0];\nlocal_2 = block_0[1];\nreturn Sum(local_1, local_2);"), "{partial}");
    // Cells copied out to memory, compared, and copied between two private arrays.
    let out = recovered(&frame("local_0 = Next();\nVm.Intrinsic(\"copy_bytes\", 0, target, byte_offset(Vm.Address(locals, 0), 0x4), 12);\nreturn Vm.Intrinsic(\"bytes_equal\", 1, Vm.Address(locals, 0), Vm.Address(locals, 2), 12)[0];"));
    assert!(out.ends_with("Vm.Intrinsic(\"copy_bytes\", 0, target, byte_offset(Vm.Address(new VmValues(local_0, local_1), 0), 0x4), 12);\nreturn Vm.Intrinsic(\"bytes_equal\", 1, Vm.Address(new VmValues(local_0, local_1), 0), Vm.Address(new VmValues(local_2, local_3), 0), 12)[0];"), "{out}");
    let both = format!("VmValue[] parameters = new VmValue[] {{ self, key }};\nVmValue[] locals = new VmValue[2];\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 0), Vm.Address(parameters, 0), 16);\nreturn Sum(local_0, local_1);");
    let text = recovered(&both);
    assert!(text.ends_with("VmValues block_0 = zero_slots(2);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(block_0, 0), Vm.Address(new VmValues(self, key), 0), 16);\nlocal_0 = block_0[0];\nlocal_1 = block_0[1];\nreturn Sum(local_0, local_1);"), "{text}");
}

#[test]
fn proven_native_outputs_are_images_assigned_back_after_the_call() {
    let frame = |body: &str| locals(5, &[0, 1, 2, 3], body);
    let call = "local_0 = Next();\nVmValue a = Vm.Address(locals, 0);\nVmValue b = Vm.Address(locals, 2);\nVmValue ok = Natives.Placement(key, Group(), a, b);\nif (as_u32(ok) == 0) goto L_1;\nreturn Sum(local_0, local_3);\nL_1:\nreturn local_1;";
    let text = recovered(&frame(call));
    assert!(text.contains("VmValues output_0 = new VmValues(local_0, local_1);\nVmValues output_1 = new VmValues(local_2, local_3);\nVmValue ok = Natives.Placement(key, Group(), Vm.Address(output_0, 0), Vm.Address(output_1, 0));\nlocal_0 = output_0[0];\nlocal_1 = output_0[1];\nlocal_2 = output_1[0];\nlocal_3 = output_1[1];\nif (as_u32(ok) == 0) goto L_1;"), "{text}");
    // Discarded and bare calls, and an output inside a cell.
    let bare = recovered(&frame(
        "_ = Natives.Placement(key, 1, heap, byte_offset(Vm.Address(locals, 0), 0x8));\nreturn local_2;",
    ));
    assert!(bare.contains("VmValues output_0 = new VmValues(local_1, local_2);\n_ = Natives.Placement(key, 1, heap, Vm.Address(output_0, 0));\nlocal_1 = output_0[0];\nlocal_2 = output_0[1];"), "{bare}");
    let offset =
        recovered(&frame("Natives.Placement(key, 1, heap, byte_offset(Vm.Address(locals, 0), 0x4));\nreturn local_2;"));
    assert!(offset.contains("VmValues output_0 = new VmValues(local_0, local_1, local_2);\nNatives.Placement(key, 1, heap, byte_offset(Vm.Address(output_0, 0), 0x4));\nlocal_0 = output_0[0];\nlocal_1 = output_0[1];\nlocal_2 = output_0[2];"), "{offset}");
    for (from, to, reason) in [
        // The two output ranges share bytes: two images would disagree.
        ("Vm.Address(locals, 2);", "Vm.Address(locals, 1);", "overlapping native output buffers"),
        // Not the proven wrapper, not the proven arity, not a whole statement, not an output position.
        ("Natives.Placement(", "Natives.Placemint(", ESCAPE),
        ("Natives.Placement(key, Group(), a, b)", "Natives.Placement(key, a, b)", ESCAPE),
        ("Natives.Placement(key, Group(), a, b)", "Use(Natives.Placement(key, Group(), a, b))", ESCAPE),
        ("Natives.Placement(key, Group(), a, b)", "Natives.Placement(a, Group(), heap, b)", ESCAPE),
        ("VmValue ok = Natives", "local_1 = Natives", "native result assigned to its own output cell"),
        // 16 bytes from cell 3 reach cell 4, which has no array alias.
        ("Vm.Address(locals, 2);", "Vm.Address(locals, 3);", "stack cell without a name"),
        ("local_0 = Next();", "local_1 = Vm.Address(locals, 3);", "native output over a stack address"),
    ] {
        assert_eq!(refused(&frame(&call.replace(from, to))), reason, "{from} -> {to}");
    }
    // The 160-byte contract covers twenty cells.
    let record = locals(
        21,
        &(0..21).collect::<Vec<_>>(),
        "VmValue ok = Natives.Record(key, Vm.Address(locals, 1));\nreturn Sum(ok, local_20);",
    );
    let text = recovered(&record);
    assert!(
        text.contains(
            "local_19, local_20);\nVmValue ok = Natives.Record(key, Vm.Address(output_0, 0));\nlocal_1 = output_0[0];"
        ) && text.contains("local_20 = output_0[19];\nreturn Sum(ok, local_20);"),
        "{text}"
    );
}

#[test]
fn low_reads_of_a_sign_extended_field_are_the_low_bits_of_the_value() {
    let run = |line: &str| simplify_low_reads(vec![line.to_owned()]).remove(0);
    assert_eq!(run("int v = as_i32(ValueBytes.I32(arg1, 0x0));"), "int v = as_i32(arg1);");
    assert_eq!(
        run("if (as_u32(ValueBytes.I32(Next(a, b[1]), 0x0)) != as_i32(ValueBytes.I32(c, 0x0))) goto L_1;"),
        "if (as_u32(Next(a, b[1])) != as_i32(c)) goto L_1;"
    );
    for kept in [
        "int v = as_i32(ValueBytes.I32(arg1, 0x4));",
        "int v = as_i32(ValueBytes.I32(arg1, 0x0) + 1);",
        "ulong v = as_u64(ValueBytes.I32(arg1, 0x0));",
        "int v = Other.as_i32(ValueBytes.I32(arg1, 0x0));",
        "int v = was_i32(ValueBytes.I32(arg1, 0x0));",
        "int v = as_i32(ValueBytes.I16(arg1, 0x0));",
        "Log(\"as_i32(ValueBytes.I32(arg1, 0x0))\");",
    ] {
        assert_eq!(run(kept), kept);
    }
}

#[test]
fn export_compiled_frame_cell_cases() {
    let Ok(directory) = std::env::var("SC_FRAME_CELLS_TEST_DIR") else {
        return;
    };
    let all = |count: usize, body: &str| locals(count, &(0..count).collect::<Vec<_>>(), body);
    let both = |body: &str| {
        format!("VmValue[] parameters = new VmValue[] {{ a, b }};\nVmValue[] locals = new VmValue[4];\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nref VmValue local_2 = ref locals[2];\nref VmValue local_3 = ref locals[3];\n{body}")
    };
    let mut cases: Vec<String> = Vec::new();
    // Field stores of every width and position into zero, known and unknown cells.
    for (kind, offset) in
        [("i32", 0), ("i32", 4), ("i16", 0), ("i16", 6), ("i8", 0), ("i8", 3), ("i8", 7), ("u64", 0), ("ref", 0)]
    {
        cases.push(all(3, &format!("store_{kind}(Vm.Address(locals, 1), 0x{offset:X}, Effect(a));\nreturn Sum(local_1, Sum(local_0, local_2));")));
        cases.push(all(3, &format!("local_1 = Effect(b);\nVmValue p = Vm.Address(locals, 0);\nstore_{kind}(byte_offset(p, 0x8), 0x{offset:X}, a);\nstore_i16(p, 0xA, b);\nreturn Sum(local_1, load_i32(p, 0xC));")));
        cases.push(all(3, &format!("local_1 = 0x1122334455667788UL;\nstore_{kind}(Vm.Address(locals, 1), 0x{offset:X}, 0x8D29D00FU);\nstore_i8(Vm.Address(locals, 1), 0x2, a);\nreturn Sum(local_1, load_u8(Vm.Address(locals, 1), 0x{offset:X}));")));
    }
    cases.extend([
        // Several keys in one cell, clears of every shape, loads of every kind.
        all(4, "Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 0), 32);\nstore_i32(Vm.Address(locals, 0), 0x0, 0x8D29D00FU);\nstore_i32(Vm.Address(locals, 0), 0x4, 0xDF4EF86FU);\nVmValue p = Vm.Address(locals, 0);\nstore_i32(p, 0x8, Effect(a));\nstore_i32(p, 0xC, 0xBCBDDF6BU);\nVm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(locals, 0), 0x18), 7);\nreturn Sum(Sum(local_0, local_1), Sum(local_2, local_3));"),
        all(3, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nlocal_2 = Sum(a, b);\nVm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(locals, 0), 0x6), 12);\nreturn Sum(Sum(local_0, local_1), local_2);"),
        all(3, "local_1 = Effect(a);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 1), 4);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 2), 4);\nreturn Sum(local_1, local_2);"),
        all(2, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nreturn Sum(Sum(load_i8(Vm.Address(locals, 0), 0x7), load_u8(Vm.Address(locals, 0), 0xF)), Sum(Sum(load_i16(Vm.Address(locals, 0), 0x6), load_u16(Vm.Address(locals, 1), 0x2)), Sum(load_i32(Vm.Address(locals, 0), 0x4), load_u64(Vm.Address(locals, 0), 0x8))));"),
        all(2, "local_0 = Effect(a);\nreturn load_i32(Vm.Address(locals, 0), 0x6);"),
        // A scalar whose address is only taken for a clear and a whole read (the 4-byte key idiom).
        all(3, "VmValue v = Effect(a);\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 2), 4);\nif (as_i32(v) != as_i32(local_2)) goto L_1;\nreturn 1;\nL_1:\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 2), 4);\nstore_i32(Vm.Address(locals, 2), 0x0, 0x78280982U);\nreturn Sum(v, local_2);"),
        // Reference stores: barrier order, old bits and faults.
        all(2, "local_0 = Effect(a);\nstore_ref(Vm.Address(locals, 0), 0x0, Effect(b));\nstore_ref(Vm.Address(locals, 1), 0x0, local_0);\nreturn Sum(local_0, local_1);"),
        all(2, "store_ref(Vm.Address(locals, 0), 0x0, Vm.Address(heap, 1));\nreturn load_u64(local_0, 0x0);"),
        all(2, "store_ref(Vm.Address(locals, 0), 0x0, Vm.Address(locals, 1));\nreturn 0;"),
        // Blocks: memory to cells, cells to memory, cell to cell, partial, overlapping, compared.
        all(4, "Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 1), byte_offset(Vm.Address(heap, 0), 0x8), 16);\nreturn Sum(Sum(local_0, local_1), Sum(local_2, local_3));"),
        all(4, "local_1 = Effect(a);\nlocal_2 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(Vm.Address(locals, 1), 0x4), Vm.Address(heap, 1), 6);\nreturn Sum(Sum(local_0, local_1), Sum(local_2, local_3));"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(heap, 0), byte_offset(Vm.Address(locals, 0), 0x4), 12);\nreturn Sum(load_u64(Vm.Address(heap, 0), 0x0), load_u64(Vm.Address(heap, 1), 0x0));"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 2), Vm.Address(locals, 0), 16);\nreturn Sum(Sum(local_0, local_1), Sum(local_2, local_3));"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nlocal_2 = Sum(a, b);\nVm.Intrinsic(\"move_bytes\", 0, byte_offset(Vm.Address(locals, 0), 0x4), Vm.Address(locals, 0), 16);\nreturn Sum(Sum(local_0, local_1), Sum(local_2, local_3));"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nlocal_2 = Sum(a, b);\nVm.Intrinsic(\"move_bytes\", 0, Vm.Address(locals, 0), byte_offset(Vm.Address(locals, 0), 0x3), 13);\nreturn Sum(Sum(local_0, local_1), Sum(local_2, local_3));"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 0), byte_offset(Vm.Address(locals, 0), 0x8), 16);\nreturn Sum(local_0, local_1);"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 2), Vm.Address(new VmValues(local_1, Effect(local_0)), 0), 12);\nreturn Sum(local_2, local_3);"),
        all(4, "local_0 = Effect(a);\nlocal_1 = Effect(b);\nlocal_2 = a;\nlocal_3 = Effect(b);\nreturn Sum(Vm.Intrinsic(\"bytes_equal\", 1, Vm.Address(locals, 0), Vm.Address(locals, 2), 16)[0], Vm.Intrinsic(\"bytes_equal\", 1, byte_offset(Vm.Address(locals, 0), 0x4), byte_offset(Vm.Address(locals, 2), 0x4), 3)[0]);"),
        all(2, "local_0 = Effect(a);\nreturn Vm.Intrinsic(\"bytes_equal\", 1, Vm.Address(locals, 0), Vm.Address(heap, 0), 8)[0];"),
        // An address held in another cell, copied, offset, joined and carried around a back edge.
        all(3, "VmValue n = 0;\nVmValue p = Vm.Address(locals, 0);\nL_1:\nVmValue q = byte_offset(p, 0x8);\nstore_i16(q, 0x2, Sum(n, a));\nstore_i8(p, 0x1, load_i16(q, 0x2));\nlocal_2 = Sum(local_2, Effect(local_1));\nn = as_u32(n) + 1U;\nif (as_u32(n) != 3) goto L_1;\nreturn Sum(Sum(local_0, local_1), local_2);"),
        all(3, "local_2 = Vm.Address(locals, 0);\nstore_i32(local_2, 0x4, Effect(a));\nVmValue again = load_u64(Vm.Address(locals, 2), 0x0);\nstore_i8(again, 0x0, b);\nlocal_2 = 0;\nreturn Sum(local_0, local_2);"),
        all(3, "VmValue p = 0;\nif (as_u32(a) != 0) goto L_1;\np = Vm.Address(locals, 0);\ngoto L_2;\nL_1:\np = Vm.Address(locals, 0);\nL_2:\nstore_u64(p, 0x0, Effect(b));\nstore_i16(p, 0xA, a);\nreturn Sum(local_0, local_1);"),
        all(3, "VmValue p = Vm.Address(heap, 0);\nif (as_u32(a) != 0) goto L_1;\np = Vm.Address(locals, 0);\nL_1:\nstore_u64(p, 0x0, Effect(b));\nreturn Sum(local_0, load_u64(Vm.Address(heap, 0), 0x0));"),
        // Addresses that become observable: every one of these must stay exactly as it is.
        all(3, "local_1 = Effect(a);\nPoke(Vm.Address(locals, 0), b);\nreturn Sum(Sum(local_0, local_1), local_2);"),
        all(3, "VmValue p = Vm.Address(locals, 1);\nstore_u64(Vm.Address(heap, 0), 0x0, p);\nPoke(load_u64(Vm.Address(heap, 0), 0x0), b);\nreturn Sum(local_1, local_2);"),
        all(3, "VmValue n = 0;\nL_1:\nlocal_1 = Sum(local_1, Effect(local_0));\nn = as_u32(n) + 1U;\nif (as_u32(n) != 3) goto L_1;\nPoke(Vm.Address(locals, 0), b);\nreturn Sum(local_0, local_1);"),
        all(3, "return Sum(Vm.Address(locals, 0), a);"),
        // Proven native outputs: every write pattern of the contract, joins and loops around it.
        all(5, "local_0 = Effect(a);\nlocal_3 = Effect(b);\nVmValue ok = Natives.Placement(a, b, Vm.Address(locals, 0), Vm.Address(locals, 2));\nreturn Sum(Sum(ok, local_0), Sum(Sum(local_1, local_2), Sum(local_3, local_4)));"),
        all(5, "VmValue n = 0;\nVmValue x = Vm.Address(locals, 1);\nL_1:\n_ = Natives.Placement(Sum(a, n), Effect(b), Vm.Address(heap, 0), byte_offset(x, 0x4));\nlocal_4 = Sum(local_4, local_2);\nn = as_u32(n) + 1U;\nif (as_u32(n) != 4) goto L_1;\nreturn Sum(Sum(local_1, local_2), Sum(local_3, Sum(local_4, load_u64(Vm.Address(heap, 1), 0x0))));"),
        all(5, "VmValue ok = Natives.Placement(a, b, Vm.Address(locals, 0), Vm.Address(locals, 1));\nreturn Sum(ok, local_1);"),
        all(5, "VmValue ok = Natives.Placement(Vm.Address(locals, 0), b, Vm.Address(locals, 0), Vm.Address(locals, 2));\nreturn Sum(ok, local_1);"),
        // Parameters: seeded from the arguments, updated in place, partly read, copied whole.
        both("VmValue v = load_i32(Vm.Address(parameters, 1), 0x4);\nstore_i8(Vm.Address(parameters, 0), 0x7, Effect(v));\np1 = Sum(p1, p0);\nreturn Sum(v, Sum(p0, p1));"),
        both("Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 1), Vm.Address(parameters, 0), 16);\nVm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(parameters, 0), 0x2), 9);\nreturn Sum(Sum(local_1, local_2), Sum(p0, p1));"),
        both("p0 = Vm.Address(locals, 2);\nstore_i32(p0, 0x4, Effect(p1));\nVmValue n = 0;\nL_1:\nstore_i16(Vm.Address(parameters, 1), 0x0, Sum(p1, n));\nn = as_u32(n) + 1U;\nif (as_u32(n) != 2) goto L_1;\nreturn Sum(local_2, p1);"),
        both("Poke(Vm.Address(parameters, 0), 5);\nstore_i32(Vm.Address(locals, 0), 0x4, p1);\nreturn Sum(local_0, Sum(p0, p1));"),
        both("p0 = Vm.Address(locals, 2);\nstore_i32(p0, 0x4, Effect(p1));\nPoke(Vm.Address(parameters, 1), 5);\nreturn Sum(local_2, p1);"),
        both("VmValue ok = Natives.Placement(p0, p1, Vm.Address(parameters, 0), Vm.Address(locals, 1));\nreturn Sum(Sum(ok, p0), Sum(p1, Sum(local_1, local_2)));"),
    ]);
    let mut methods = String::new();
    let mut calls = String::new();
    let mut helpers = Definitions::default();
    let mut rewritten = 0;
    for (index, source) in cases.iter().enumerate() {
        let (output, outcomes, definitions) = transform(source);
        assert!(!outcomes.is_empty(), "{source}");
        for (array, outcome) in &outcomes {
            match outcome {
                Outcome::Recovered { .. } => assert!(!names(&output, array), "{output}"),
                Outcome::Refused(_) => assert!(names(&output, array), "{output}"),
                Outcome::Skipped => unreachable!(),
            }
        }
        if outcomes.iter().any(|(_, outcome)| matches!(outcome, Outcome::Recovered { .. })) {
            rewritten += 1;
            assert_ne!(&output, source);
        } else {
            assert_eq!(&output, source);
        }
        helpers.merge(definitions);
        for (name, text) in [("Before", source), ("After", &output)] {
            methods.push_str(&format!("    static VmValue {name}{index}(VmValue a, VmValue b)\n    {{\n        VmValue[] heap = Heap();\n{text}\n    }}\n"));
        }
        calls.push_str(&format!("        Compare({index}, Before{index}, After{index});\n"));
    }
    let mut helper = Vec::new();
    helpers.write(&mut helper).unwrap();
    let runtime = super::super::stack_sroa::tests::RUNTIME;
    let extended = runtime
        .replace(
            "        if (name != \"move_bytes\" && name != \"copy_bytes\") throw new Exception(name);",
            "        if (name == \"bytes_equal\") {\n            if (args[0].Buffer == null || args[1].Buffer == null) throw new Exception(\"not an address\");\n            bool equal = true;\n            for (long i = 0; i < (long)args[2].Bits; i++) equal &= Byte(args[0], i) == Byte(args[1], i);\n            return new VmValues(equal ? 1 : 0);\n        }\n        if (name != \"move_bytes\" && name != \"copy_bytes\") throw new Exception(name);",
        )
        // Every loop condition goes through `as_u32`: a hard budget ends a runaway loop.
        .replace(
            "    public static uint as_u32(VmValue v) => unchecked((uint)v.Bits);",
            "    public static int Budget;\n    public static uint as_u32(VmValue v) { if (--Budget < 0) throw new Exception(\"loop budget\"); return unchecked((uint)v.Bits); }",
        )
        .replace("Vm.Trace.Clear(); Vm.FailAt = failAt;", "Vm.Trace.Clear(); Vm.FailAt = failAt; Vm.Budget = 10000;")
        .replace("static class Program {", NATIVES);
    assert!(
        extended.contains("bytes_equal")
            && extended.contains("loop budget")
            && extended.contains("Vm.Budget = 10000")
            && extended.contains("class Natives")
    );
    let program = extended
        .replace("//METHODS", &(methods + std::str::from_utf8(&helper).unwrap()))
        .replace("//CALLS", &calls)
        .replace("//REWRITTEN", &rewritten.to_string());
    let directory = std::path::Path::new(&directory);
    std::fs::create_dir_all(directory).unwrap();
    std::fs::write(directory.join("Check.cs"), program).unwrap();
    std::fs::write(
        directory.join("Check.csproj"),
        "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>disable</Nullable><NoWarn>0162;0164;0168;0219;1717;8981</NoWarn></PropertyGroup></Project>",
    )
    .unwrap();
    std::fs::write(
        directory.join("NuGet.Config"),
        "<configuration><packageSources><clear /></packageSources></configuration>",
    )
    .unwrap();
    eprintln!("{rewritten} of {} exported cases were rewritten", cases.len());
}

/// A native honouring the proven contract: each output may be written within 16 bytes, is never
/// read and is not kept. Which bytes it writes depends on the key, including nothing at all.
const NATIVES: &str = r#"public static class Natives {
    public static VmValue Placement(VmValue key, VmValue group, VmValue first, VmValue second) {
        Vm.Step("placement:" + Vm.Show(key) + ":" + group.Bits.ToString("X"));
        ulong mode = key.Bits % 5;
        if (mode == 0) return 0;
        if (mode != 1) { store_u64(first, 0, unchecked(key.Bits * 3)); store_i32(first, 8, group); }
        if (mode >= 3) { store_u64(second, 0, unchecked(group.Bits + 1)); store_i8(second, 15, key); }
        if (mode == 4) { store_i16(first, 14, group); }
        return 1;
    }
}
static class Program {"#;

/// Audit X1 (FC4): `returnSlot = arg1;` is an assignment; the clear and the store after it run.
#[test]
fn a_local_whose_name_begins_with_return_does_not_end_its_block() {
    let source = "VmValue[] locals = new VmValue[4];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nVmValue returnSlot = default;\nlocal_0 = arg0;\nreturnSlot = arg1;\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 0), 16);\nstore_i32(Vm.Address(locals, 1), 0x0, returnSlot);\nreturn unchecked(as_u64(local_0) + as_u64(local_1));";
    let output = recovered(source);
    assert!(output.contains("local_0 = 0;"), "{output}");
    assert!(output.contains("local_1 = (ulong)as_u32(returnSlot);"), "{output}");
}

/// Audit FC1: a frame alias declared after a label would reset its cell on every pass.
#[test]
fn a_frame_alias_declared_after_a_label_is_refused() {
    let source = "VmValue[] locals = new VmValue[4];\nVmValue i = default;\ni = arg0;\nL_1:\nref VmValue local_1 = ref locals[1];\nlocal_1 = unchecked(as_u32(local_1) + 5U);\nstore_i8(Vm.Address(locals, 1), 0x4, i);\ni = unchecked(as_u32(i) - 1U);\nif (as_i32(i) > 0) goto L_1;\nreturn local_1;";
    assert_eq!(refused(source), "cell alias declared after a label or inside a loop");
}

struct TestOracle {
    assumptions: stack_sroa::Assumptions,
    type_sizes: std::collections::HashMap<&'static str, i64>,
}

impl stack_sroa::Callees for TestOracle {
    fn script(&self, _: u32, _: u32, _: usize) -> Option<std::sync::Arc<Vec<stack_sroa::Use>>> {
        None
    }
    fn local(&self, _: &str, _: usize) -> Option<std::sync::Arc<Vec<stack_sroa::Use>>> {
        None
    }
    fn native(&self, _: &str, _: usize) -> Option<std::sync::Arc<Vec<stack_sroa::Use>>> {
        None
    }
    fn type_size(&self, name: &str) -> Option<i64> {
        self.type_sizes.get(name).copied()
    }
    fn assumptions(&self) -> stack_sroa::Assumptions {
        self.assumptions
    }
}

#[test]
fn partial_frame_scalarizes_independent_locals_and_protects_escaped_structs() {
    let body = concat!(
        "local_0 = arg0;\n",
        "store_i32(Vm.Address(locals, 1), 0x0, arg1);\n",
        "local_2 = 13;\n",
        "Unknown(Vm.Address(locals, 2));\n",
        "local_4 = 1;\n",
        "local_6 = 99;\n",
        "Unknown(Vm.Address(locals, 4));\n",
        "store_i32(Vm.Address(locals, 7), 0x0, arg0);\n",
        "return Sum(Sum(local_0, local_1), Sum(Sum(local_2, local_5), local_7));",
    );
    let source = locals(8, &(0..8).collect::<Vec<_>>(), body);
    // Strict mode (default assumptions) refuses completely.
    assert_eq!(refused(&source), DIRECT);

    let oracle = TestOracle {
        assumptions: stack_sroa::Assumptions { temporaries: true, scratch_cells: true, partial_frame: true },
        type_sizes: std::collections::HashMap::new(),
    };
    let mut definitions = Definitions::default();
    let (lines, outcomes) = recover(
        source.lines().map(str::to_owned).collect(),
        &[],
        Some(&oracle),
        &mut definitions,
    );
    let text = lines.join("\n");
    assert!(matches!(outcomes.as_slice(), [("locals", Outcome::Recovered { .. })]), "{outcomes:?}\n{text}");
    // Escaping cell 2 and multi-cell struct 4..=6 (5 has an unwritten read, 6 has a dangling write) stay in locals[].
    assert!(text.contains("VmValue[] locals = new VmValue[8];"), "{text}");
    assert!(text.contains("ref VmValue local_2 = ref locals[2];"), "{text}");
    assert!(text.contains("ref VmValue local_4 = ref locals[4];"), "{text}");
    assert!(text.contains("ref VmValue local_5 = ref locals[5];"), "{text}");
    assert!(text.contains("ref VmValue local_6 = ref locals[6];"), "{text}");
    // Independent cells 0, 1, 3 and addressed-boundary cell 7 become plain scalars.
    assert!(text.contains("VmValue local_0 = default;"), "{text}");
    assert!(text.contains("VmValue local_1 = default;"), "{text}");
    assert!(text.contains("VmValue local_3 = default;"), "{text}");
    assert!(text.contains("VmValue local_7 = default;"), "{text}");
    assert!(!text.contains("ref VmValue local_0"), "{text}");
    assert!(!text.contains("ref VmValue local_1"), "{text}");
    assert!(!text.contains("ref VmValue local_7"), "{text}");
    assert!(text.contains("local_1 = (ulong)as_u32(arg1);"), "{text}");
    assert!(text.contains("local_7 = (ulong)as_u32(arg0);"), "{text}");
}

#[test]
fn box_from_address_is_a_bounded_read_when_type_size_is_known() {
    let body = "local_0 = arg0;\nlocal_1 = arg1;\nVmValue boxed = Vm.Intrinsic(\"box_from_address<Vec2>\", 1, Vm.Address(locals, 0))[0];\nreturn boxed;";
    let source = locals(2, &[0, 1], body);
    let oracle = TestOracle {
        assumptions: stack_sroa::Assumptions::default(),
        type_sizes: std::collections::HashMap::from([("Vec2", 16)]),
    };
    let mut definitions = Definitions::default();
    let (lines, outcomes) = recover(
        source.lines().map(str::to_owned).collect(),
        &[],
        Some(&oracle),
        &mut definitions,
    );
    let text = lines.join("\n");
    assert!(matches!(outcomes.as_slice(), [("locals", Outcome::Recovered { .. })]), "{outcomes:?}\n{text}");
    assert!(!names(&text, "locals"), "{text}");
    assert!(
        text.contains("Vm.Intrinsic(\"box_from_address<Vec2>\", 1, Vm.Address(new VmValues(local_0, local_1), 0))[0]"),
        "{text}"
    );
    // An unknown/ambiguous type size is strictly refused.
    let unknown = source.replace("Vec2", "Ambig");
    let (_, refused_outcomes) = recover(
        unknown.lines().map(str::to_owned).collect(),
        &[],
        Some(&oracle),
        &mut Definitions::default(),
    );
    assert!(matches!(refused_outcomes.as_slice(), [("locals", Outcome::Refused(_))]), "{refused_outcomes:?}");
}
