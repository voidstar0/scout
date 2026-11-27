use super::*;

fn context() -> Context {
    let mut context = Context { program: 0x1111_1111, program_class: "Program_11111111".into(), ..Context::default() };
    context.program_names.insert(0x3333_3333, "shared".into());
    context.local_names.insert(0x10, "Inferred_Helper_000010".into());
    for (name, bits, wide) in [
        ("small", 0x1234_5678, false),
        ("zero", 0, false),
        ("max31", 0x7FFF_FFFF, false),
        ("high", 0x9CD6_0FD8, false),
        ("big", 0xFFFF_FFFF_9CD6_0FD8, true),
        ("edge", 0xFFFF_FFFF_8000_0000, true),
        ("top", 0xFFFF_FFFF_FFFF_FFFF, true),
        ("@base", 0xFFFF_FFFF_C0DE_0001, true),
    ] {
        context.hashes.insert(name.into(), (bits, wide));
    }
    context.value_classes.insert("Natives".into());
    context.value_methods.insert("Touch".into());
    context.value_functions.insert("Local".into());
    context
}

const VALUE: &str = "public static VmValue Run(VmValue arg0, VmValue arg1)";
const VALUES: &str = "public static VmValues Run(VmValue arg0, VmValue arg1)";

fn run_with(context: &Context, signature: &str, body: &[&str]) -> (Vec<String>, String) {
    let mut lines = vec![signature.to_owned(), "{".to_owned()];
    lines.extend(body.iter().map(|line| (*line).to_owned()));
    lines.push("}".to_owned());
    let mut definitions = Definitions::default();
    let output = recover(lines.clone(), context, &mut definitions);
    assert_eq!(output.len(), lines.len());
    assert_eq!((&output[..2], output.last()), (&lines[..2], lines.last()));
    // The pass is idempotent: its own output contains nothing it would rewrite again.
    assert_eq!(recover(output.clone(), context, &mut definitions), output);
    let mut helpers = Vec::new();
    definitions.write(&mut helpers).unwrap();
    (output[2..output.len() - 1].to_vec(), String::from_utf8(helpers).unwrap())
}

fn run(body: &[&str]) -> (Vec<String>, String) {
    run_with(&context(), VALUE, body)
}

fn unchanged(signature: &str, body: &[&str]) {
    let (output, helpers) = run_with(&context(), signature, body);
    assert_eq!(output, body, "{helpers}");
    assert!(helpers.is_empty(), "{helpers}");
}

#[test]
fn truncated_hashes_become_unsigned_keys_only_where_a_value_is_converted_alone() {
    let (output, helpers) = run(&[
        "Natives.Touch((ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.small), (ulong)as_u32(0xFFFFFFFFB84768F9UL));",
        "VmValue local = (ulong)as_u32(Hashes.edge);",
        "view.I32_10 = (ulong)as_u32(0x35A28E98U);",
        "VmValue[] frame = Frame();",
        "frame[Next()] = (ulong)as_u32(Hashes.@base);",
        "pair.Touch((ulong)as_u32(Hashes.top), Local((ulong)as_u32(Hashes.zero)));",
        "Vm.Native(0x1UL, 0x2U, 0, (ulong)as_u32(Hashes.big), new VmValues((ulong)as_u32(Hashes.big)));",
        "return (ulong)as_u32(Hashes.max31);",
    ]);
    assert_eq!(
        output,
        [
            "Natives.Touch(Hash32.big, Hash32.small, 0xB84768F9U);",
            "VmValue local = Hash32.edge;",
            "view.I32_10 = 0x35A28E98U;",
            "VmValue[] frame = Frame();",
            "frame[Next()] = Hash32.@base;",
            "pair.Touch(Hash32.top, Local(Hash32.zero));",
            "Vm.Native(0x1UL, 0x2U, 0, Hash32.big, new VmValues(Hash32.big));",
            "return Hash32.max31;",
        ]
    );
    assert!(helpers.contains("private static class Hash32"), "{helpers}");
    assert!(helpers.contains("public const uint big = unchecked((uint)Hashes.big); // 0x9CD60FD8"), "{helpers}");
    assert!(helpers.contains("public const uint small = Hashes.small; // 0x12345678"), "{helpers}");
    assert!(helpers.contains("public const uint @base = unchecked((uint)Hashes.@base); // 0xC0DE0001"), "{helpers}");
    assert_eq!(helpers.matches("public const uint big ").count(), 1);
}

#[test]
fn truncated_hashes_keep_their_ulong_type_in_every_other_context() {
    unchanged(VALUES, &["return (ulong)as_u32(Hashes.big);"]);
    unchanged(
        VALUE,
        &[
            "var inferred = (ulong)as_u32(Hashes.big);",
            "ulong typed = unchecked((ulong)as_u32(Hashes.big) + 1UL);",
            "VmValue sum = (ulong)as_u32(Hashes.big) + offset;",
            "local += (ulong)as_u32(Hashes.big);",
            "local <<= (ulong)as_u32(Hashes.big);",
            "Other((ulong)as_u32(Hashes.big));",
            "Other.Natives.Poke((ulong)as_u32(Hashes.big));",
            "Vm.Address((ulong)as_u32(Hashes.big), 0);",
            "Vm.Script((ulong)as_u32(Hashes.big), pc, 0);",
            "Generic<VmValue>((ulong)as_u32(Hashes.big));",
            "Natives.Touch((ulong)as_u32(Hashes.unknown));",
            "Natives.Touch((ulong)as_u32(Hashes.big.Member));",
            "Natives.Touch((ulong)as_u32(local));",
            "Natives.Touch((ulong)as_u32(0x1234U));",
            "Natives.Touch(((ulong)as_u32(Hashes.big)));",
            "Natives.Touch(x => (ulong)as_u32(Hashes.big));",
            "Say(\"(ulong)as_u32(Hashes.big)\"); // Natives.Touch((ulong)as_u32(Hashes.big));",
            "Say($\"{Natives.Touch((ulong)as_u32(Hashes.big))}\");",
            "Natives.Touch((ulong)as_u32(Hashes.big) /* note */);",
        ],
    );
    // A function with a nested body may return something other than its declared VmValue.
    unchanged(VALUE, &["Func<ulong> nested = () => 1UL;", "return (ulong)as_u32(Hashes.big);"]);
    unchanged(VALUE, &["static object Nested(VmValue a)", "{", "return (ulong)as_u32(Hashes.big);", "}"]);
    unchanged(VALUE, &["object Nested()", "{", "return (ulong)as_u32(Hashes.big);", "}"]);
    // Ordinary statements that merely start with two names are not declarations.
    let (output, _) = run(&["return Local((ulong)as_u32(Hashes.big));", "return (ulong)as_u32(Hashes.big);"]);
    assert_eq!(output, ["return Local(Hash32.big);", "return Hash32.big;"]);
}

#[test]
fn case_labels_and_unsigned_reads_use_the_same_keys() {
    let (output, helpers) = run(&[
        "case unchecked((uint)Hashes.big):",
        "case unchecked((uint)Hashes.small):",
        "case unchecked((uint)0xFFFFFFFF80000000UL):",
        "if (as_u32(arg0) == as_u32(Hashes.big) && as_u32(Hashes.edge) < as_u32(arg1))",
        "VmValue local = as_u32(0xFFFFFFFF9CD60FD8UL);",
        "bool same = as_u32((ulong)as_u32(Hashes.top)) != as_u32(arg0);",
    ]);
    assert_eq!(
        output,
        [
            "case Hash32.big:",
            "case Hash32.small:",
            "case 0x80000000U:",
            "if (as_u32(arg0) == Hash32.big && Hash32.edge < as_u32(arg1))",
            "VmValue local = 0x9CD60FD8U;",
            "bool same = Hash32.top != as_u32(arg0);",
        ]
    );
    assert_eq!(helpers.matches("public const uint").count(), 4, "{helpers}");
    // Arithmetic on a constant could be folded, and overflow-checked, by the C# compiler.
    unchanged(
        VALUE,
        &[
            "VmValue sum = as_u32(Hashes.big) + 1U;",
            "VmValue product = 2U * as_u32(Hashes.big);",
            "VmValue shifted = as_u32(Hashes.big) >> 3;",
            "VmValue negated = -as_u32(Hashes.big);",
            "VmValue member = Other.as_u32(Hashes.big);",
            "case unchecked((int)Hashes.big):",
            "case unchecked((uint)Hashes.unknown):",
        ],
    );
}

#[test]
fn signed_equality_with_a_constant_becomes_an_unsigned_comparison() {
    let (output, _) = run(&[
        "if (as_i32(sectionKey) == as_i32(Hashes.big))",
        "if (as_i32(Hashes.small) != as_i32(Next()))",
        "if (flag && as_i32(Load(a, b)) == as_i32(0x2223CAD3U) || other)",
        "bool same = as_i32(a) == as_i32((ulong)as_u32(Hashes.edge));",
        "return (as_i32(a) != as_i32(0xFFFFFFFF80000000UL) ? 1U : 0U);",
        "Natives.Touch(as_i32(a) == as_i32(Hashes.top) ? x : y, as_i32(Hashes.big) == as_i32(Hashes.high));",
    ]);
    assert_eq!(
        output,
        [
            "if (as_u32(sectionKey) == Hash32.big)",
            "if (Hash32.small != as_u32(Next()))",
            "if (flag && as_u32(Load(a, b)) == 0x2223CAD3U || other)",
            "bool same = as_u32(a) == Hash32.edge;",
            "return (as_u32(a) != 0x80000000U ? 1U : 0U);",
            "Natives.Touch(as_u32(a) == Hash32.top ? x : y, Hash32.big == Hash32.high);",
        ]
    );
    unchanged(
        VALUE,
        &[
            "if (as_i32(a) == as_i32(b))",
            "if (as_i32(a) < as_i32(Hashes.big))",
            "if (as_u32(a) == as_i32(Hashes.big))",
            "if (as_i32(a) == as_i64(Hashes.big))",
            "if (1 + as_i32(a) == as_i32(Hashes.big))",
            "if (as_i32(a) == as_i32(Hashes.big) + 1)",
            "if (-as_i32(a) == as_i32(Hashes.big))",
            "if (as_i32(a, b) == as_i32(Hashes.big))",
            "if (x.as_i32(a) == as_i32(Hashes.big))",
            "if (as_i32(a) == as_i32(Hashes.big).Value)",
            "if (as_i32(a) == as_i32(4))",
        ],
    );
}

#[test]
fn view_casts_are_dropped_only_before_a_known_value_parameter() {
    let (output, helpers) = run(&[
        "Natives.Touch(((VmValue)view), byte_offset(((VmValue)view), 0x8));",
        "VmValue copy = ((VmValue)view);",
        "target.REF_10 = ((VmValue)view);",
        "Vm.Script(program, pc, 0, ((VmValue)view));",
        "store_ref(((VmValue)view), 0x10, Local(((VmValue)other)));",
        "return ((VmValue)view);",
    ]);
    assert_eq!(
        output,
        [
            "Natives.Touch(view, byte_offset(view, 0x8));",
            "VmValue copy = view;",
            "target.REF_10 = view;",
            "Vm.Script(program, pc, 0, view);",
            "store_ref(view, 0x10, Local(other));",
            "return view;",
        ]
    );
    assert!(helpers.is_empty());
    // Unknown parameters keep the conversion; only the doubled parentheses go.
    let (output, _) = run(&[
        "Other(((VmValue)view), first);",
        "Vm.Address(((VmValue)view), 0);",
        "var inferred = ((VmValue)view);",
        "Vm.Script(((VmValue)view), pc, 0);",
        "Generic<View>(((VmValue)view));",
    ]);
    assert_eq!(
        output,
        [
            "Other((VmValue)view, first);",
            "Vm.Address((VmValue)view, 0);",
            "var inferred = (VmValue)view;",
            "Vm.Script((VmValue)view, pc, 0);",
            "Generic<View>((VmValue)view);",
        ]
    );
    unchanged(
        VALUE,
        &[
            "Use(((VmValue)view).Bits, ((VmValue)view)[0]);",
            "if (((VmValue)view) == other)",
            "Use(((VmValue)view) + 1);",
            "Use(((View)view), ((VmValue)view.Inner), ((VmValue)Make()));",
        ],
    );
    let (output, _) = run_with(&context(), VALUES, &["return ((VmValue)view);"]);
    assert_eq!(output, ["return (VmValue)view;"]);
}

#[test]
fn script_calls_forward_through_one_wrapper_per_shape() {
    let (output, helpers) = run(&[
        "Vm.Script(0x22222222U, 0x024CAF, 0, ped.Word0, Next(), 7); // func_024CAF",
        "VmValue one = Vm.Script(0x22222222U, 0x001BCB, 1, 0xB7DDEBAFU, Other(a, b))[0] /* func_001BCB */;",
        "_ = Vm.Script(0x22222222U, 0x001BCB, 1, a, b)[0] /* func_001BCB */;",
        "VmValues many = Vm.Script(0x22222222U, 0x02ABF2, 17, context.U64_10, load_u64(arg0, 0x8)); // func_02ABF2",
        "VmValues boxed = Vm.Script(0x22222222U, 0x001BCB, 1, a, b); // func_001BCB",
        "Use(Vm.Script(0x22222222U, 0x024CAF, 0, a, b, c), Vm.Script(0x22222222U, 0x02ABF2, 17, a, b)[3]); // func_024CAF",
        "Vm.Script(0x33333333U, 0x30, 0); // func_000031",
        "if (as_u32(Vm.Script(0x11111111U, 0x000010, 1, Vm.Script(0x11111111U, 0x20, 1)[0] /* func_000020 */)[0] /* func_000010 */) != 0)",
        "Vm.Script(0x22222222U, 0x024CAF, 0, a, b); // func_024CAF",
    ]);
    assert_eq!(
        output,
        [
            "Program_22222222.func_024CAF(ped.Word0, Next(), 7);",
            "VmValue one = Program_22222222.func_001BCB(0xB7DDEBAFU, Other(a, b));",
            "_ = Program_22222222.func_001BCB(a, b);",
            "VmValues many = Program_22222222.func_02ABF2(context.U64_10, load_u64(arg0, 0x8));",
            "VmValues boxed = Program_22222222.func_001BCB_Values(a, b);",
            "Use(Program_22222222.func_024CAF_Values(a, b, c), Program_22222222.func_02ABF2(a, b)[3]); // func_024CAF",
            "Program_shared.func_000030(); // func_000031",
            "if (as_u32(ThisProgram.Inferred_Helper_000010(ThisProgram.func_000020())) != 0)",
            "Program_22222222.func_024CAF(a, b);",
        ]
    );
    for expected in [
        "        public static void func_024CAF(VmValue arg0, VmValue arg1, VmValue arg2) =>\n            Vm.Script(0x22222222U, 0x024CAF, 0, arg0, arg1, arg2);",
        "        public static void func_024CAF(VmValue arg0, VmValue arg1) =>\n            Vm.Script(0x22222222U, 0x024CAF, 0, arg0, arg1);",
        "        public static VmValues func_024CAF_Values(VmValue arg0, VmValue arg1, VmValue arg2) =>\n            Vm.Script(0x22222222U, 0x024CAF, 0, arg0, arg1, arg2);",
        "        public static VmValue func_001BCB(VmValue arg0, VmValue arg1) =>\n            Vm.Script(0x22222222U, 0x001BCB, 1, arg0, arg1)[0];",
        "        public static VmValues func_001BCB_Values(VmValue arg0, VmValue arg1) =>\n            Vm.Script(0x22222222U, 0x001BCB, 1, arg0, arg1);",
        "        public static VmValues func_02ABF2(VmValue arg0, VmValue arg1) =>\n            Vm.Script(0x22222222U, 0x02ABF2, 17, arg0, arg1);",
        "    private static class Program_shared\n    {\n        public static void func_000030() =>\n            Vm.Script(0x33333333U, 0x30, 0);",
        "        public static VmValue Inferred_Helper_000010(VmValue arg0) =>\n            Vm.Script(0x11111111U, 0x000010, 1, arg0)[0];",
        "        public static VmValue func_000020() =>\n            Vm.Script(0x11111111U, 0x20, 1)[0];",
    ] {
        assert_eq!(helpers.matches(expected).count(), 1, "{expected}\n{helpers}");
    }
    assert_eq!(helpers.matches("private static class").count(), 3, "{helpers}");
    unchanged(
        VALUE,
        &[
            "Vm.Script(program, 0x10, 0, a);",
            "Vm.Script(0x22222222U, target, 0, a);",
            "Vm.Script(0x22222222U, 0x10, count, a);",
            "Vm.Script(0x2222U, 0x10, 0, a);",
            "Other.Vm.Script(0x22222222U, 0x10, 0, a);",
            "Vm.Script(0x22222222U, 0x10, 0, x => a);",
            "Say(\"Vm.Script(0x22222222U, 0x10, 0, a)\"); // Vm.Script(0x22222222U, 0x10, 0, a);",
        ],
    );
}

#[test]
fn a_conflicting_return_count_gets_its_own_wrapper_name() {
    let (output, helpers) = run(&[
        "VmValues two = Vm.Script(0x22222222U, 0x40, 2, a);",
        "VmValues three = Vm.Script(0x22222222U, 0x40, 3, a);",
    ]);
    assert_eq!(
        output,
        ["VmValues two = Program_22222222.func_000040(a);", "VmValues three = Program_22222222.func_000040_2(a);"]
    );
    assert!(helpers.contains("func_000040_2(VmValue arg0) =>\n            Vm.Script(0x22222222U, 0x40, 3, arg0);"));
}

#[test]
fn virtual_intrinsic_and_allocation_calls_keep_their_descriptors() {
    let (output, helpers) = run(&[
        "VmValue config = Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 0, 1, workspace.Factory, Next())[0];",
        "Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 8, 0, load_u64(target, 0x10), value);",
        "VmValues parts = Vm.Virtual(\"System.Guid\", 12, 2, self);",
        "Vm.Intrinsic(\"copy_bytes\", 0, byte_offset(context, 0x18), Vm.Address(new VmValues(a, b), 0), 136);",
        "view.REF_08 = Vm.Intrinsic(\"box<type_9339B17C1024D264>\", 1, 0x20UL)[0];",
        "VmValues slots = Vm.Intrinsic(\"unbox<Vector3>\", 2, boxed);",
        "workspace.Factory = Vm.NewObject(new VmType(\"type_9932191C0BA89FB9\", 1, 30507U, 0x000C0003U));",
        "VmValue other = Vm.NewObject(new VmType(\"type_9932191C0BA89FB9\", 8, 30507U, 0x000C0003U));",
        "VmValue result = Vm.NewArray(new VmType(\"System.Delegate\", 48, 15U, 0x000C0003U), arg1);",
    ]);
    assert_eq!(
        output,
        [
            "VmValue config = Virtual_type_8B10DEC1CAA1BEE2.Slot0(workspace.Factory, Next());",
            "Virtual_type_8B10DEC1CAA1BEE2.Slot8(load_u64(target, 0x10), value);",
            "VmValues parts = Virtual_System_Guid.Slot12(self);",
            "Intrinsics.copy_bytes(byte_offset(context, 0x18), Vm.Address(new VmValues(a, b), 0), 136);",
            "view.REF_08 = Box.type_9339B17C1024D264(0x20UL);",
            "VmValues slots = Unbox.Vector3(boxed);",
            "workspace.Factory = NewObject.type_9932191C0BA89FB9();",
            "VmValue other = NewObject.type_9932191C0BA89FB9_2();",
            "VmValue result = NewArray.System_Delegate(arg1);",
        ]
    );
    for expected in [
        "public static VmValue Slot0(VmValue receiver, VmValue arg1) =>\n            Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 0, 1, receiver, arg1)[0];",
        "public static void Slot8(VmValue receiver, VmValue arg1) =>\n            Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 8, 0, receiver, arg1);",
        "public static VmValues Slot12(VmValue receiver) =>\n            Vm.Virtual(\"System.Guid\", 12, 2, receiver);",
        "public static void copy_bytes(VmValue arg0, VmValue arg1, VmValue arg2) =>\n            Vm.Intrinsic(\"copy_bytes\", 0, arg0, arg1, arg2);",
        "public static VmValue type_9339B17C1024D264(VmValue arg0) =>\n            Vm.Intrinsic(\"box<type_9339B17C1024D264>\", 1, arg0)[0];",
        "public static VmValues Vector3(VmValue arg0) =>\n            Vm.Intrinsic(\"unbox<Vector3>\", 2, arg0);",
        "public static VmValue type_9932191C0BA89FB9() =>\n            Vm.NewObject(new VmType(\"type_9932191C0BA89FB9\", 1, 30507U, 0x000C0003U));",
        "public static VmValue type_9932191C0BA89FB9_2() =>\n            Vm.NewObject(new VmType(\"type_9932191C0BA89FB9\", 8, 30507U, 0x000C0003U));",
        "public static VmValue System_Delegate(VmValue length) =>\n            Vm.NewArray(new VmType(\"System.Delegate\", 48, 15U, 0x000C0003U), length);",
    ] {
        assert_eq!(helpers.matches(expected).count(), 1, "{expected}\n{helpers}");
    }
    unchanged(
        VALUE,
        &[
            "Vm.Virtual(typeName, 0, 1, self);",
            "Vm.Virtual(\"type\\\"quoted\", 0, 1, self);",
            "Vm.Virtual(\"type_A\", slot, 1, self);",
            "Vm.Intrinsic(name, 0, a);",
            "Vm.Intrinsic(\"copy_bytes\", returns, a);",
            "Vm.NewObject(descriptor);",
            "Vm.NewObject(new VmType(name, 1, 2U, 3U));",
            "Vm.NewObject(new VmType(\"type_A\", Size(), 2U, 3U));",
            "Vm.NewObject(new VmType(\"type_A\", 1, 2U, 3U), extra);",
            // The descriptor is constructed before the length is evaluated; an effectful
            // length therefore stays where it is.
            "Vm.NewArray(new VmType(\"type_A\", 1, 2U, 3U), Next());",
            "Vm.NewArray(new VmType(\"type_A\", 1, 2U, 3U), a + b);",
        ],
    );
}

#[test]
fn global_reads_addresses_and_pure_stores_use_slot_members() {
    let (output, helpers) = run(&[
        "VmValue cached = Vm.Globals(0x11111111U)[0x3];",
        "if (as_u64(Vm.Globals(0x33333333U)[28]) == 0)",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x3), 0, arg0);",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x3), 0, 0);",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x3), 0, Next());",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x3), 8, factory);",
        "Use(byte_offset(Vm.Address(Vm.Globals(0x22222222U), 0x1C), 0), Vm.Globals(0x11111111U)[0x3]);",
    ]);
    assert_eq!(
        output,
        [
            "VmValue cached = Globals_ThisProgram.Slot3;",
            "if (as_u64(Globals_shared.Slot28) == 0)",
            "Globals_ThisProgram.StoreSlot3(arg0);",
            "Globals_ThisProgram.StoreSlot3(0);",
            "store_u64(Globals_ThisProgram.Slot3Address, 0, Next());",
            "store_u64(Globals_ThisProgram.Slot3Address, 8, factory);",
            "Use(byte_offset(Globals_22222222.Slot28Address, 0), Globals_ThisProgram.Slot3);",
        ]
    );
    for expected in [
        "public static VmValue Slot3 => Vm.Globals(0x11111111U)[0x3];",
        "public static VmValue Slot3Address => Vm.Address(Vm.Globals(0x11111111U), 0x3);",
        "public static void StoreSlot3(VmValue value) =>\n            store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x3), 0, value);",
        "public static VmValue Slot28 => Vm.Globals(0x33333333U)[28];",
        "public static VmValue Slot28Address => Vm.Address(Vm.Globals(0x22222222U), 0x1C);",
    ] {
        assert_eq!(helpers.matches(expected).count(), 1, "{expected}\n{helpers}");
    }
    // Writes, references and dynamic indices keep the element form and its evaluation order.
    unchanged(
        VALUE,
        &[
            "Vm.Globals(0x11111111U)[0x3] = Next();",
            "Vm.Globals(0x11111111U)[0x3] += 1;",
            "Vm.Globals(0x11111111U)[0x3]++;",
            "Mutate(ref Vm.Globals(0x11111111U)[0x3]);",
            "Use(Vm.Globals(0x11111111U)[0x3].Bits, Vm.Globals(0x11111111U)[index], Vm.Globals(program)[0x3]);",
            "VmValue[] all = Vm.Globals(0x11111111U);",
            "Use(Vm.Address(Vm.Globals(0x11111111U), index), Vm.Address(frame, 0x3));",
        ],
    );
}

#[test]
fn helper_classes_avoid_names_used_by_the_listing() {
    let mut context = context();
    context.reserved = identifiers(&[vec![
        "VmValue Intrinsics = Vm.NewObject(type);".to_owned(),
        "Program_22222222(Hash32, Box);".to_owned(),
    ]]);
    assert!(context.reserved.contains("Intrinsics") && !context.reserved.contains("NewObject"));
    context.program_class = "ThisProgram".into();
    let (output, helpers) = run_with(
        &context,
        VALUE,
        &[
            "Vm.Intrinsic(\"clear_bytes\", 0, a, 4);",
            "Vm.Script(0x22222222U, 0x10, 0, (ulong)as_u32(Hashes.big));",
            "Vm.Script(0x11111111U, 0x20, 0);",
            "Vm.Intrinsic(\"box<Box>\", 1, a)[0];",
            "Vm.NewObject(new VmType(\"NewObject\", 1, 2U, 3U));",
        ],
    );
    assert_eq!(
        output,
        [
            "Intrinsics_.clear_bytes(a, 4);",
            "Program_22222222_.func_000010(Hash32_.big);",
            "ThisProgram_.func_000020();",
            "Box_.Box(a);",
            "NewObject.NewObject_();",
        ]
    );
    for class in ["Intrinsics_", "Program_22222222_", "Hash32_", "ThisProgram_", "Box_", "NewObject"] {
        assert!(helpers.contains(&format!("private static class {class}\n")), "{class}\n{helpers}");
    }
}

#[test]
fn declared_function_names_come_from_the_emitted_signatures() {
    let functions = vec![
        vec!["// comment".into(), "[VmFunction(0x000010)]".into(), "public static VmValue First(VmValue a)".into()],
        vec!["public static void Second()".into(), "First(1);".into()],
        vec!["public static VmValues Third(VmValue a, VmValue b)".into()],
        vec!["private static int Helper()".into()],
    ];
    let names = declared_functions(&functions);
    assert_eq!(names.len(), 3);
    assert!(["First", "Second", "Third"].iter().all(|name| names.contains(*name)));
}

const CASES: &[&[&str]] = &[
    &[
        "VmValue[] frame = new VmValue[4];",
        "Natives.Touch((ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.small), (ulong)as_u32(0xFFFFFFFFB84768F9UL));",
        "VmValue local = (ulong)as_u32(Hashes.edge);",
        "frame[0] = (ulong)as_u32(Hashes.@base);",
        "frame[1] = unchecked((ulong)as_u32(Hashes.big) + as_u64(arg0));",
        "Natives.Touch(local, frame[0], frame[1]);",
        "Natives.Touch(Local((ulong)as_u32(Hashes.zero)), (ulong)as_u32(Hashes.max31), as_u32(Hashes.high));",
        "return (ulong)as_u32(Hashes.top);",
    ],
    &[
        "switch (as_u32(arg0))",
        "{",
        "case unchecked((uint)Hashes.big):",
        "case unchecked((uint)Hashes.small):",
        "return 1;",
        "case unchecked((uint)Hashes.edge):",
        "return 2;",
        "case unchecked((uint)Hashes.top):",
        "return 3;",
        "case unchecked((uint)0xFFFFFFFFC0DE0001UL):",
        "return 4;",
        "case unchecked((uint)Hashes.zero):",
        "return 5;",
        "default:",
        "return (ulong)as_u32(Hashes.max31);",
        "}",
    ],
    &[
        "VmValue result = 0;",
        "if (as_i32(arg0) == as_i32(Hashes.big)) result = 1;",
        "if (as_i32(Hashes.small) != as_i32(Effect(arg1))) result = unchecked(as_u64(result) + 2UL);",
        "if (as_i32(arg0) == as_i32((ulong)as_u32(Hashes.edge)) || as_i32(arg1) != as_i32(0xFFFFFFFFFFFFFFFFUL)) result = unchecked(as_u64(result) + 4UL);",
        "if (as_i32(arg0) < as_i32(Hashes.big)) result = unchecked(as_u64(result) + 8UL);",
        "if (as_u32(arg0) < as_u32(Hashes.big) && as_u32(Hashes.max31) >= as_u32(arg1)) result = unchecked(as_u64(result) + 16UL);",
        "if (as_i32(arg1) == as_i32(0x80000000U)) result = unchecked(as_u64(result) + 32UL);",
        "Natives.Touch(as_i32(arg0) == as_i32(Hashes.top) ? 1U : 0U, as_u32(arg1) == as_u32(Hashes.zero) ? 1U : 0U, result);",
        "return (as_i32(arg1) != as_i32(Hashes.high) ? 64U : 0U);",
    ],
    &[
        "VmValue[] frame = new VmValue[4];",
        "var view = View.Create(arg0);",
        "Natives.Touch(((VmValue)view), byte_offset(((VmValue)view), 8), Local(((VmValue)view)));",
        "VmValue copy = ((VmValue)view);",
        "frame[1] = ((VmValue)view);",
        "Overloaded(((VmValue)view));",
        "Natives.Touch(copy, frame[1], Vm.Script(0x22222222U, 0x30, 1, ((VmValue)view), arg1)[0] /* func_000030 */);",
        "return ((VmValue)view);",
    ],
    &[
        "Vm.Script(0x22222222U, 0x024CAF, 0, Effect(arg0), arg1, 7); // func_024CAF",
        "VmValue one = Vm.Script(0x22222222U, 0x001BCB, 1, 0xB7DDEBAFU, Effect(arg1))[0] /* func_001BCB */;",
        "_ = Vm.Script(0x33333333U, 0x001BCB, 1, one, Effect(1))[0] /* func_001BCB */;",
        "VmValues many = Vm.Script(0x22222222U, 0x02ABF2, 3, one, Effect(2)); // func_02ABF2",
        "VmValues boxed = Vm.Script(0x22222222U, 0x001BCB, 1, many[2], many[0]); // func_001BCB",
        "Natives.Touch(boxed[0], many[1], Vm.Script(0x11111111U, 0x000010, 1, Vm.Script(0x11111111U, 0x20, 1)[0] /* func_000020 */)[0] /* func_000010 */);",
        "Vm.Script(0x22222222U, 0x40, 0);",
        "return Vm.Script(0x22222222U, 0x02ABF2, 3, Effect(3), Effect(4))[1];",
    ],
    &[
        "var view = View.Create(arg1);",
        "VmValue config = Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 0, 1, Effect(arg0), Effect(arg1))[0];",
        "Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 8, 0, config, ((VmValue)view));",
        "VmValues parts = Vm.Virtual(\"System.Guid\", 12, 2, config);",
        "Natives.Touch(parts[0], parts[1], Vm.Virtual(\"System.Guid\", 12, 1, (ulong)as_u32(Hashes.big))[0]);",
        "return Vm.Virtual(\"type_8B10DEC1CAA1BEE2\", 0, 1, parts[1], (ulong)as_u32(0xFFFFFFFF9A6F4538UL))[0];",
    ],
    &[
        "VmValue[] frame = new VmValue[4];",
        "Vm.Intrinsic(\"copy_bytes\", 0, Vm.Address(frame, 0), Vm.Address(new VmValues(Effect(arg0), arg1), 0), 16);",
        "Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(frame, 1), 4);",
        "frame[2] = Vm.Intrinsic(\"box<type_9339B17C1024D264>\", 1, Effect(0x20UL))[0];",
        "VmValues slots = Vm.Intrinsic(\"unbox<Vector3>\", 2, frame[2]);",
        "Natives.Touch(frame[0], slots[0], slots[1]);",
        "return Vm.Intrinsic(\"box<type_9339B17C1024D264>\", 1, frame[1])[0];",
    ],
    &[
        "VmValue cached = Vm.Globals(0x11111111U)[0x3];",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x3), 0, arg0);",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 0x2), 0, Effect(arg1));",
        "store_u64(Vm.Address(Vm.Globals(0x33333333U), 0x1), 0, 0x77U);",
        "Vm.Globals(0x11111111U)[0x1] = Effect(9);",
        "Natives.Touch(Vm.Globals(0x11111111U)[0x3], Effect(1), Vm.Globals(0x11111111U)[0x2]);",
        "Natives.Touch(cached, load_u64(byte_offset(Vm.Address(Vm.Globals(0x33333333U), 0x1), 0), 0), Vm.Globals(0x11111111U)[0x1]);",
        "if (as_u64(Vm.Globals(0x33333333U)[28]) == 0) return Vm.Globals(0x33333333U)[0x1];",
        "return Vm.Globals(0x11111111U)[0x3];",
    ],
    &[
        "VmValue first = Vm.NewObject(new VmType(\"type_9932191C0BA89FB9\", 1, 30507U, 0x000C0003U));",
        "VmValue second = Vm.NewObject(new VmType(\"type_9932191C0BA89FB9\", 8, 30507U, 0x000C0003U));",
        "VmValue array = Vm.NewArray(new VmType(\"System.Delegate\", 48, 15U, 0x000C0003U), arg0);",
        "VmValue effectful = Vm.NewArray(new VmType(\"System.Delegate\", 48, 15U, 0x000C0003U), Effect(arg1));",
        "Natives.Touch(first, second, array);",
        "return Vm.Script(0x22222222U, 0x40, 1, Vm.Virtual(\"type_A\", 2, 1, Vm.NewObject(new VmType(\"type_A\", 8, 1U, 2U)), (ulong)as_u32(Hashes.big))[0], Vm.Intrinsic(\"box<type_B>\", 1, effectful)[0])[0] /* func_000040 */;",
    ],
];

/// Exports each case before and after the pass with a tracing runtime. Run the generated
/// project with `dotnet run`; it compares results, effect order and exceptions.
#[test]
fn export_compiled_presentation_cases() {
    let context = context();
    let mut code = String::from(RUNTIME);
    let mut calls = String::new();
    for (index, body) in CASES.iter().enumerate() {
        let mut lines = vec![VALUE.to_owned(), "{".to_owned()];
        lines.extend(body.iter().map(|line| (*line).to_owned()));
        lines.push("}".to_owned());
        let mut definitions = Definitions::default();
        let clean = recover(lines.clone(), &context, &mut definitions);
        assert_ne!(clean, lines, "case {index} is not rewritten");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        code.push_str(&format!(
            "static class Raw{index}\n{{\n{}\n}}\nstatic class Clean{index}\n{{\n{}\n{}}}\n",
            lines.join("\n"),
            clean.join("\n"),
            String::from_utf8(helpers).unwrap()
        ));
        calls.push_str(&format!("        Compare({index}, Raw{index}.Run, Clean{index}.Run);\n"));
    }
    code.push_str(&HARNESS.replace("        CALLS\n", &calls));
    let Ok(directory) = std::env::var("SC_PRESENTATION_TEST_DIR") else { return };
    let directory = std::path::Path::new(&directory);
    std::fs::create_dir_all(directory).unwrap();
    std::fs::write(directory.join("Program.cs"), code).unwrap();
    std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net8.0</TargetFramework><OutputType>Exe</OutputType><Nullable>enable</Nullable><NoWarn>0162;0164;0219;8981</NoWarn></PropertyGroup></Project>").unwrap();
    std::fs::write(
        directory.join("NuGet.Config"),
        "<configuration><packageSources><clear /></packageSources></configuration>",
    )
    .unwrap();
}

const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using System.Linq;
using static Vm;
public struct VmValue
{
    public long Bits; public VmValue[]? Buffer; public int Index;
    public static implicit operator VmValue(int v) => new() { Bits = v };
    public static implicit operator VmValue(uint v) => new() { Bits = v };
    public static implicit operator VmValue(long v) => new() { Bits = v };
    public static implicit operator VmValue(ulong v) => new() { Bits = unchecked((long)v) };
}
public class VmValues
{
    private readonly VmValue[] values;
    public VmValues(params VmValue[] values) { this.values = values; }
    public VmValue this[int index] => values[index];
    public VmValue[] Items => values;
}
public class VmType
{
    public readonly string Text;
    public VmType(string name, ulong size, uint index, uint flags) { Text = $"{name}:{size}:{index}:{flags:X}"; Vm.Trace.Add("type:" + Text); }
}
public sealed class View
{
    private readonly VmValue handle;
    private View(VmValue handle) => this.handle = handle;
    public static View Create(VmValue seed) => new View(unchecked(seed.Bits * 3 + 11));
    public static implicit operator VmValue(View view) { Vm.Trace.Add("convert"); return view.handle; }
}
public static class Hashes
{
    public const uint small = 0x12345678U;
    public const uint zero = 0U;
    public const uint max31 = 0x7FFFFFFFU;
    public const uint high = 0x9CD60FD8U;
    public const ulong big = 0xFFFFFFFF9CD60FD8UL;
    public const ulong edge = 0xFFFFFFFF80000000UL;
    public const ulong top = 0xFFFFFFFFFFFFFFFFUL;
    public const ulong @base = 0xFFFFFFFFC0DE0001UL;
    public const uint Inferred_float_pi = 0x40490FDBU;
    public const ulong Inferred_float_minus_pi = 0xFFFFFFFFC0490FDBUL;
}
public static class Natives
{
    public static void Touch(VmValue a, VmValue b, VmValue c) => Vm.Trace.Add($"touch:{a.Bits:X}:{b.Bits:X}:{c.Bits:X}");
}
public static class Vm
{
    public static List<string> Trace = new();
    public static int Mode, Step;
    private static long next;
    private static Dictionary<uint, VmValue[]> globals = new();
    public static void Reset(int mode) { Trace = new(); Mode = mode; Step = 0; next = 100; globals = new(); }
    private static void Count(string what) { Trace.Add(what); if (Mode != 0 && ++Step == Mode) throw new Exception("stop:" + what); }
    private static string Join(VmValue[] args) => string.Join(",", args.Select(arg => arg.Buffer != null ? "@" + arg.Index : arg.Bits.ToString("X")));
    private static VmValues Results(string what, long returns, VmValue[] args)
    {
        Count(what + ":" + returns + ":" + Join(args));
        long seed = what.Aggregate(17L, (sum, c) => unchecked(sum * 31 + c));
        foreach (var arg in args) seed = unchecked(seed * 131 + arg.Bits);
        var result = new VmValue[returns];
        for (int i = 0; i < returns; i++) result[i] = unchecked(seed + i * 7919);
        return new VmValues(result);
    }
    public static VmValues Script(uint program, int pc, int returns, params VmValue[] args) => Results($"script:{program:X}:{pc:X}", returns, args);
    public static VmValues Virtual(string type, ulong method, ulong returns, params VmValue[] args) => Results($"virtual:{type}:{method}", (long)returns, args);
    public static VmValues Native(ulong hash, uint rva, int returns, params VmValue[] args) => Results($"native:{hash:X}:{rva:X}", returns, args);
    public static VmValues Builtin(int type, int method, int returns, params VmValue[] args) => Results($"builtin:{type}:{method}", returns, args);
    public static VmValues Intrinsic(string name, ulong returns, params VmValue[] args)
    {
        if (name == "clear_bytes") args[0].Buffer![args[0].Index] = 0;
        if (name == "copy_bytes") args[0].Buffer![args[0].Index] = args[1].Buffer![args[1].Index];
        return Results("intrinsic:" + name, (long)returns, args);
    }
    public static VmValue[] Globals(uint program)
    {
        Count($"globals:{program:X}");
        if (!globals.TryGetValue(program, out var cells)) { cells = new VmValue[32]; for (int i = 0; i < 32; i++) cells[i] = program + i; globals[program] = cells; }
        return cells;
    }
    public static VmValue Address(object buffer, int index)
    {
        Count("address:" + buffer.GetType().Name + ":" + index);
        return new VmValue { Bits = 1000 + index, Buffer = buffer is VmValues values ? values.Items : (VmValue[])buffer, Index = index };
    }
    public static VmValue NewObject(VmType type) { Count("new:" + type.Text); return ++next; }
    public static VmValue NewArray(VmType type, VmValue length) { Count("array:" + type.Text + ":" + length.Bits); return ++next; }
    public static uint as_u32(VmValue value) => unchecked((uint)value.Bits);
    public static int as_i32(VmValue value) => unchecked((int)value.Bits);
    public static ulong as_u64(VmValue value) => unchecked((ulong)value.Bits);
    public static VmValue byte_offset(VmValue address, ulong offset) { Count($"offset:{address.Bits:X}:{offset}"); return new VmValue { Bits = unchecked(address.Bits + (long)offset), Buffer = address.Buffer, Index = address.Index }; }
    public static VmValue load_u64(VmValue address, ulong offset) { Count($"load:{address.Bits:X}:{offset}"); return address.Buffer![address.Index]; }
    public static void store_u64(VmValue address, ulong offset, VmValue value) { Count($"store:{address.Bits:X}:{offset}:{value.Bits:X}"); address.Buffer![address.Index] = value.Bits; }
    public static VmValue Effect(VmValue value) { Count("effect:" + value.Bits.ToString("X")); return unchecked(value.Bits ^ 0x5A5A); }
    public static VmValue Local(VmValue value) { Count("local:" + value.Bits.ToString("X")); return unchecked(value.Bits + 1); }
    public static void Overloaded(VmValue value) => Count("overload-value:" + value.Bits.ToString("X"));
    public static void Overloaded(View value) => Count("overload-view");
}
"#;

const HARNESS: &str = r#"static class Check
{
    static int count;
    static string Run(Func<VmValue, VmValue, VmValue> function, long a, long b, int mode)
    {
        Vm.Reset(mode);
        string result;
        try { var value = function(new VmValue { Bits = a }, new VmValue { Bits = b }); result = "ok:" + value.Bits.ToString("X") + ":" + value.Index; }
        catch (Exception error) { result = "error:" + error.GetType().Name + ":" + error.Message; }
        return result + "|" + string.Join(";", Vm.Trace);
    }
    static void Compare(int id, Func<VmValue, VmValue, VmValue> raw, Func<VmValue, VmValue, VmValue> clean)
    {
        long[] inputs = { 0, 1, -1, 0x12345678, 0x7FFFFFFF, 0x80000000, 0x9CD60FD8, unchecked((long)0xFFFFFFFF9CD60FD8UL), unchecked((long)0xFFFFFFFF80000000UL), 0xFFFFFFFF, 0xC0DE0001, 0x1_12345678, 28, long.MinValue };
        foreach (long a in inputs) foreach (long b in inputs) for (int mode = 0; mode <= 24; mode++)
        {
            string expected = Run(raw, a, b, mode), actual = Run(clean, a, b, mode);
            if (expected != actual) throw new Exception($"case {id}, a={a:X}, b={b:X}, mode={mode}\nraw:   {expected}\nclean: {actual}");
            count++;
        }
    }
    static void Main()
    {
        CALLS
        Console.WriteLine(count + " compiled presentation comparisons matched, including effect order and exceptions.");
    }
}
"#;

// Audit round 23, presentation findings.

/// P6: a `uint` key in place of the `ulong` converts differently unless the target is VmValue.
#[test]
fn keys_and_view_casts_reach_only_targets_declared_as_values() {
    unchanged(VALUE, &["object boxed = 0UL;", "boxed = (ulong)as_u32(Hashes.big);", "return Vm.Kind(boxed);"]);
    unchanged(
        VALUE,
        &["object[] boxes = new object[2];", "boxes[1] = (ulong)as_u32(Hashes.big);", "return Vm.Kind(boxes[1]);"],
    );
    unchanged(VALUE, &["undeclared = (ulong)as_u32(Hashes.big);", "view.Items[1] = (ulong)as_u32(Hashes.big);"]);
    // P13b: a view assigned through its cast to a variable of another view class.
    let (output, _) =
        run(&["var view = View.Create(arg0);", "View2 other = ((VmValue)view);", "other = ((VmValue)view);"]);
    assert_eq!(output[1..], ["View2 other = (VmValue)view;", "other = (VmValue)view;"]);
    let (output, _) = run(&[
        "VmValue local = arg0;",
        "VmValue[] frame = Frame();",
        "ref VmValue cell = ref frame[1];",
        "local = (ulong)as_u32(Hashes.big);",
        "cell = (ulong)as_u32(Hashes.big);",
        "arg1 = ((VmValue)view);",
        "frame[2] = (ulong)as_u32(Hashes.big);",
        "_ = (ulong)as_u32(Hashes.big);",
        "view.I32_10 = (ulong)as_u32(Hashes.big);",
    ]);
    assert_eq!(
        output[3..],
        [
            "local = Hash32.big;",
            "cell = Hash32.big;",
            "arg1 = view;",
            "frame[2] = Hash32.big;",
            "_ = Hash32.big;",
            "view.I32_10 = Hash32.big;"
        ]
    );
}

/// P3/P4: `default`, `null` or an array as the only variadic argument is the `params` array.
#[test]
fn a_sole_variadic_argument_that_binds_as_the_array_keeps_the_raw_call() {
    unchanged(VALUE, &["return Vm.Script(0x33333333U, 0x000020, 1, default)[0];"]);
    unchanged(VALUE, &["return Vm.Intrinsic(\"probe\", 1, null)[0];"]);
    unchanged(VALUE, &["return Vm.Virtual(\"type_X\", 3, 1, default)[0];"]);
    unchanged(VALUE, &["VmValue[] pack = Pack();", "return Vm.Script(0x33333333U, 0x000020, 1, pack)[0];"]);
    unchanged(VALUE, &["return Vm.Script(0x33333333U, 0x000020, 1, new VmValue[] { arg0, arg1 })[0];"]);
    // With a second argument each one is an element, and a scalar alone is one element too.
    let (output, _) = run(&[
        "VmValue a = Vm.Script(0x33333333U, 0x000020, 1, default, arg0)[0];",
        "return Vm.Script(0x33333333U, 0x000020, 1, a)[0];",
    ]);
    assert_eq!(
        output,
        ["VmValue a = Program_shared.func_000020(default, arg0);", "return Program_shared.func_000020(a);"]
    );
}

/// P7: a key inside a grouping or cast parenthesis would join constant arithmetic outside it.
#[test]
fn a_grouped_unsigned_read_of_a_constant_is_not_made_a_constant() {
    unchanged(VALUE, &["return (as_u32(Hashes.big)) * 3U;"]);
    unchanged(VALUE, &["return unchecked((as_u32(Hashes.big)) * 3U + (as_u32(arg0)));"]);
    unchanged(VALUE, &["return (int)(as_u32(Hashes.big));"]);
    unchanged(VALUE, &["VmValue a = 1U + (as_u32(Hashes.small));"]);
    let (output, _) = run(&["if (as_u32(Hashes.big) == as_u32(arg0)) return Natives.Get(as_u32(Hashes.small));"]);
    assert_eq!(output, ["if (Hash32.big == as_u32(arg0)) return Natives.Get(Hash32.small);"]);
}

/// P1/P2: a wrapper evaluates its argument before the descriptor or the global address; only a
/// VmValue local or a literal needs no conversion that could then be observed in a new place.
#[test]
fn reordering_wrappers_take_only_value_locals_and_literals() {
    // The address member stays where the address was computed; only the store wrapper moves it.
    let (output, _) = run(&[
        "var view = View.Create(arg0);",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 5), 0, view);",
        "store_u64(Vm.Address(Vm.Globals(0x11111111U), 5), 0, undeclared);",
    ]);
    assert_eq!(
        output[1..],
        [
            "store_u64(Globals_ThisProgram.Slot5Address, 0, view);",
            "store_u64(Globals_ThisProgram.Slot5Address, 0, undeclared);"
        ]
    );
    let (output, _) = run(&[
        "var view = View.Create(arg0);",
        "VmValue array = Vm.NewArray(new VmType(\"type_AA\", 8, 3U, 0x000C0003U), view);",
        "VmValue other = Vm.NewArray(new VmType(\"type_AA\", 8, 3U, 0x000C0003U), arg1);",
        "VmValue third = Vm.NewArray(new VmType(\"type_AA\", 8, 3U, 0x000C0003U), 5);",
        "store_u64(Vm.Address(Vm.Globals(0x33333333U), 5), 0, other);",
    ]);
    assert_eq!(
        output[1..],
        [
            "VmValue array = Vm.NewArray(new VmType(\"type_AA\", 8, 3U, 0x000C0003U), view);",
            "VmValue other = NewArray.type_AA(arg1);",
            "VmValue third = NewArray.type_AA(5);",
            "Globals_shared.StoreSlot5(other);"
        ]
    );
}

/// V1e: an argument for a parameter declared with a view class keeps its `(VmValue)` cast,
/// because C# will not chain the two user-defined conversions.
#[test]
fn a_cast_argument_for_a_view_typed_parameter_stays_a_vmvalue() {
    let functions = vec![
        vec![
            "    public static VmValue Typed(Object_AA self, VmValue arg1)".to_owned(),
            "    {".to_owned(),
            "        return arg1;".to_owned(),
            "    }".to_owned(),
        ],
        vec![
            "    public static VmValue Caller(VmValue arg0)".to_owned(),
            "    {".to_owned(),
            "        var other = Object_BB.Create();".to_owned(),
            "        return Typed(((VmValue)other), ((VmValue)other));".to_owned(),
            "    }".to_owned(),
        ],
    ];
    let mut context = context();
    context.value_functions = declared_functions(&functions);
    context.typed_parameters = typed_parameters(&functions);
    assert_eq!(context.typed_parameters, HashSet::from([("Typed".to_owned(), 0)]));
    let mut definitions = Definitions::default();
    let output = recover(functions[1].clone(), &context, &mut definitions);
    assert_eq!(output[3], "        return Typed((VmValue)other, other);");
}

// Single hash class, builtin wrappers and listing-level names (docs/presentation.md).

/// Split `text` into functions at `---` lines, run `recover` on each and then `unify_hashes`.
/// `low_parameters` is computed from the same functions, as `Emitter::present` does.
fn present(context: &mut Context, text: &[&str]) -> (Vec<Vec<String>>, Vec<Vec<String>>, Definitions) {
    let raw: Vec<Vec<String>> =
        text.split(|line| *line == "---").map(|lines| lines.iter().map(|line| (*line).to_owned()).collect()).collect();
    context.low_parameters = low_parameters(&raw);
    let mut definitions = Definitions::default();
    let mut clean: Vec<Vec<String>> =
        raw.iter().map(|lines| recover(lines.clone(), context, &mut definitions)).collect();
    unify_hashes(&mut clean, context, &mut definitions);
    (raw, clean, definitions)
}

/// The constant classes as `write_hash_constants` declares them for this plan.
fn declarations(context: &Context, definitions: &Definitions) -> String {
    let plan = definitions.hash_plan().expect("the unified scheme applies");
    let mut classes: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut members: Vec<_> = context.hashes.iter().collect();
    members.sort();
    for (member, (bits, wide)) in members {
        let class = match &plan.constants_class {
            Some(class) if context.non_hashes.contains(member) => class.as_str(),
            _ => "Hashes",
        };
        let line = if *wide && !plan.narrowed.contains(member) {
            format!("public const ulong {member} = 0x{bits:016X}UL;")
        } else {
            format!("public const uint {member} = 0x{:08X}U;", *bits as u32)
        };
        classes.entry(class).or_default().push(line);
    }
    classes
        .iter()
        .map(|(class, lines)| format!("private static class {class}\n{{\n{}\n}}\n", lines.join("\n")))
        .collect()
}

fn flat(functions: &[Vec<String>]) -> String {
    functions.iter().map(|lines| lines.join("\n")).collect::<Vec<_>>().join("\n")
}

/// Audit PR1: the 64-bit switch recovery writes `case unchecked((ulong)Hashes.X):`. A member
/// declared `uint` must keep a constant form there; the adapter call is not a constant (CS9135).
#[test]
fn a_pushed_use_anywhere_inside_a_case_label_stays_a_constant() {
    let mut context = context();
    let (_, clean, definitions) = present(
        &mut context,
        &[
            VALUE,
            "{",
            "if (as_i32(arg0) == as_i32(Hashes.top)) return 1;",
            "if (as_i32(arg1) == as_i32(Hashes.top)) return 4;",
            "switch (as_u64(arg1))",
            "{",
            "case unchecked((ulong)Hashes.top):",
            "return 2;",
            "case unchecked((ulong)Hashes.small):",
            "return 3;",
            "}",
            "return Hashes.top;",
            "}",
        ],
    );
    assert!(definitions.hash_plan().unwrap().narrowed.contains("top"));
    assert_eq!(clean[0][6], "case unchecked((ulong)(int)Hashes.top):");
    assert_eq!(clean[0][8], "case unchecked((ulong)Hashes.small):");
    assert_eq!(clean[0][11], "return SignExtended(Hashes.top);");
}

#[test]
fn a_key_has_one_name_and_the_rarer_kind_of_use_carries_the_adapter() {
    let mut context = context();
    let (_, clean, definitions) = present(
        &mut context,
        &[
            VALUE,
            "{",
            // big: two 32-bit uses, three pushed uses -> kept as pushed.
            "Natives.Touch((ulong)as_u32(Hashes.big), Hashes.big, Hashes.edge);",
            "VmValue sum = unchecked((ulong)as_u32(Hashes.big) + as_u64(arg0));",
            "VmValue again = Hashes.big;",
            // top: one of each -> declared uint.
            "if (as_i32(arg0) == as_i32(Hashes.top)) return Hashes.top;",
            "if (as_i32(arg1) < as_i32(Hashes.top)) return Hashes.small;",
            // @base: two 32-bit uses, one pushed use in a case label -> declared uint.
            "Natives.Touch((ulong)as_u32(Hashes.@base), (ulong)as_u32(Hashes.@base), 0);",
            "switch (as_u64(arg1))",
            "{",
            "case Hashes.big:",
            "case Hashes.@base:",
            "return (ulong)as_u32(Hashes.small);",
            "}",
            "switch (as_u32(arg1))",
            "{",
            "case unchecked((uint)Hashes.big):",
            "return 1;",
            "}",
            "return Hashes.edge; // Hashes.big stays in a comment",
            "}",
        ],
    );
    assert_eq!(
        clean[0][2..20],
        [
            "Natives.Touch(as_u32(Hashes.big), Hashes.big, Hashes.edge);",
            // Not rewritten by `recover` (arithmetic); the operand of as_u32 needs nothing.
            "VmValue sum = unchecked((ulong)as_u32(Hashes.big) + as_u64(arg0));",
            "VmValue again = Hashes.big;",
            "if (as_u32(arg0) == Hashes.top) return SignExtended(Hashes.top);",
            "if (as_i32(arg1) < as_i32(Hashes.top)) return Hashes.small;",
            "Natives.Touch(Hashes.@base, Hashes.@base, 0);",
            "switch (as_u64(arg1))",
            "{",
            "case Hashes.big:",
            "case unchecked((ulong)(int)Hashes.@base):",
            "return Hashes.small;",
            "}",
            "switch (as_u32(arg1))",
            "{",
            "case unchecked((uint)Hashes.big):",
            "return 1;",
            "}",
            "return Hashes.edge; // Hashes.big stays in a comment",
        ]
    );
    let plan = definitions.hash_plan().unwrap();
    // `edge` has no 32-bit use and `big` has more pushed uses: both keep the pushed `ulong`.
    let mut narrowed: Vec<_> = plan.narrowed.iter().map(String::as_str).collect();
    narrowed.sort_unstable();
    assert_eq!(narrowed, ["@base", "top"]);
    let mut helpers = Vec::new();
    definitions.write(&mut helpers).unwrap();
    let helpers = String::from_utf8(helpers).unwrap();
    assert!(helpers.contains("private static ulong SignExtended(uint key) => unchecked((ulong)(int)key);"));
    assert!(!helpers.contains("Hash32"), "{helpers}");
    let declared = declarations(&context, &definitions);
    assert!(declared.contains("public const uint top = 0xFFFFFFFFU;"));
    assert!(declared.contains("public const ulong big = 0xFFFFFFFF9CD60FD8UL;"));
    assert!(declared.contains("public const ulong edge = 0xFFFFFFFF80000000UL;"));
}

#[test]
fn the_adapter_is_dropped_only_for_parameters_read_as_32_bits() {
    let mut context = context();
    let (raw, clean, _) = present(
        &mut context,
        &[
            "public static VmValue Low(VmValue key, VmValue other)",
            "{",
            "return as_u32(key) == 0x9CD60FD8U ? as_i32(key) : as_u64(other);",
            "}",
            "---",
            "public static VmValue Whole(VmValue key)",
            "{",
            "return key;",
            "}",
            "---",
            "public static VmValue Stored(VmValue key)",
            "{",
            "VmValue copy = key;",
            "return as_u32(copy);",
            "}",
            "---",
            VALUE,
            "{",
            // Enough 32-bit uses that `big` is declared uint and its pushed uses need the adapter.
            "Natives.Touch((ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.big));",
            "Natives.Touch((ulong)as_u32(Hashes.big), Low(Hashes.big, Hashes.big), Whole(Hashes.big));",
            "return Stored(Hashes.big);",
            "}",
        ],
    );
    assert_eq!(
        low_parameters(&raw),
        // `Run` never mentions its parameters, so it cannot observe them either.
        HashSet::from([("Low".to_owned(), 0), ("Run".to_owned(), 0), ("Run".to_owned(), 1)]),
        "only a parameter whose every mention is the operand of as_u32/as_i32 qualifies"
    );
    assert_eq!(
        clean[3][3..5],
        [
            "Natives.Touch(Hashes.big, Low(Hashes.big, SignExtended(Hashes.big)), Whole(SignExtended(Hashes.big)));",
            "return Stored(SignExtended(Hashes.big));",
        ]
    );
    // A member access, a method call on another object and a nested call are not direct calls.
    let (_, clean, _) = present(
        &mut context,
        &[
            "public static VmValue Low(VmValue key)",
            "{",
            "return as_u32(key);",
            "}",
            "---",
            VALUE,
            "{",
            "Natives.Touch((ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.big));",
            "Natives.Touch((ulong)as_u32(Hashes.big), other.Low(Hashes.big), Low(Local(Hashes.big)));",
            "return Low(unchecked(Hashes.big + 1UL));",
            "}",
        ],
    );
    assert_eq!(
        clean[1][3..5],
        [
            "Natives.Touch(Hashes.big, other.Low(SignExtended(Hashes.big)), Low(Local(SignExtended(Hashes.big))));",
            "return Low(unchecked(SignExtended(Hashes.big) + 1UL));",
        ]
    );
}

#[test]
fn constants_that_are_not_hashes_leave_the_hash_class() {
    let mut context = context();
    context.hashes.insert("Inferred_float_pi".into(), (0x4049_0FDB, false));
    context.hashes.insert("Inferred_float_minus_pi".into(), (0xFFFF_FFFF_C049_0FDB, true));
    context.non_hashes = ["Inferred_float_pi", "Inferred_float_minus_pi"].into_iter().map(str::to_owned).collect();
    context.reserved.insert("Constants".into());
    let (_, clean, definitions) = present(
        &mut context,
        &[
            VALUE,
            "{",
            "Natives.Touch(Hashes.Inferred_float_pi, (ulong)as_u32(Hashes.Inferred_float_minus_pi), Hashes.small);",
            "return Hashes.Inferred_float_minus_pi;",
            "}",
        ],
    );
    // The class name avoids an identifier the listing already uses.
    assert_eq!(
        clean[0][2..4],
        [
            "Natives.Touch(Constants_.Inferred_float_pi, Constants_.Inferred_float_minus_pi, Hashes.small);",
            "return SignExtended(Constants_.Inferred_float_minus_pi);",
        ]
    );
    let declared = declarations(&context, &definitions);
    assert!(declared
        .contains("private static class Constants_\n{\npublic const uint Inferred_float_minus_pi = 0xC0490FDBU;"));
    assert!(!declared.contains("class Hashes\n{\npublic const uint Inferred_float"));
}

#[test]
fn the_two_class_form_is_kept_when_a_use_cannot_be_read() {
    for unreadable in [
        "Observe($\"{Hashes.big}\");",
        "Observe(\"caf\u{e9}\", Hashes.big);",
        "Observe(Hashes.unknown_member);",
        "Observe(Hashes.big());",
    ] {
        let mut context = context();
        let (_, clean, definitions) = present(
            &mut context,
            &[VALUE, "{", "Natives.Touch((ulong)as_u32(Hashes.big), Hashes.big, 0);", unreadable, "return 0;", "}"],
        );
        assert!(definitions.hash_plan().is_none(), "{unreadable}");
        assert_eq!(clean[0][2], "Natives.Touch(Hash32.big, Hashes.big, 0);");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        assert!(String::from_utf8(helpers).unwrap().contains("public const uint big = unchecked((uint)Hashes.big);"));
    }
    // No key at all: nothing to plan, nothing emitted.
    let (_, _, definitions) = present(&mut context(), &[VALUE, "{", "return arg0;", "}"]);
    assert!(definitions.hash_plan().is_none());
}

fn builtin_context() -> Context {
    let mut context = context();
    let name = |class: &str, method: &str| BuiltinName {
        class: class.to_owned(),
        method: method.to_owned(),
        comment: format!("{class} wrappers forward the identical Vm.Builtin call."),
    };
    context.builtins.insert((21, 4), name("Builtin_System_Guid", "op_Equality"));
    context.builtins.insert((21, 6), name("Builtin_System_Guid", "NewGuid"));
    context.builtins.insert((2, 0), name("Builtin_System_Delegate", "Ctor"));
    context.builtins.insert((71, 25), name("Builtin71", "CompareExchange_25"));
    context.builtins.insert((71, 36), name("Builtin71", "Method36"));
    context
}

#[test]
fn builtin_calls_use_verified_type_and_method_names() {
    let (output, helpers) = run_with(
        &builtin_context(),
        VALUE,
        &[
            "VmValue equal = Vm.Builtin(21, 4, 1, arg0, arg1, Effect(arg0), Effect(arg1))[0];",
            "Vm.Builtin(2, 0, 0, arg0, arg1, Effect(1));",
            "VmValues pair = Vm.Builtin(21, 6, 2);",
            "Vm.Builtin(71, 36, 0, pair[0], pair[1], equal, 4, 5);",
            "return Vm.Builtin(71, 25, 1, pair[0], pair[1], equal)[0];",
        ],
    );
    assert_eq!(
        output,
        [
            "VmValue equal = Builtin_System_Guid.op_Equality(arg0, arg1, Effect(arg0), Effect(arg1));",
            "Builtin_System_Delegate.Ctor(arg0, arg1, Effect(1));",
            "VmValues pair = Builtin_System_Guid.NewGuid();",
            "Builtin71.Method36(pair[0], pair[1], equal, 4, 5);",
            "return Builtin71.CompareExchange_25(pair[0], pair[1], equal);",
        ]
    );
    assert!(helpers.contains(
        "        public static VmValue op_Equality(VmValue arg0, VmValue arg1, VmValue arg2, VmValue arg3) =>\n            Vm.Builtin(21, 4, 1, arg0, arg1, arg2, arg3)[0];"
    ));
    assert!(helpers.contains("        public static VmValues NewGuid() =>\n            Vm.Builtin(21, 6, 2);"));
    assert!(helpers.contains("Vm.Builtin(2, 0, 0, arg0, arg1, arg2);"));
    // An unresolved builtin, a dynamic index and a sole array argument keep the raw call.
    let mut context = builtin_context();
    context.value_functions.clear();
    for line in ["Vm.Builtin(9, 1, 0, arg0);", "Vm.Builtin(21, Next(), 1, arg0);", "VmValue[] all = Frame();"] {
        let (output, _) = run_with(&context, VALUE, &[line, "return Vm.Builtin(21, 4, 1, all)[0];"]);
        assert_eq!(output[0], line);
        if line.starts_with("VmValue[]") {
            assert_eq!(output[1], "return Vm.Builtin(21, 4, 1, all)[0];");
        }
    }
}

#[test]
fn the_dispatcher_interface_has_one_class() {
    let (output, helpers) = run(&[
        "Dispatchers.Inferred_RegisterFactory(arg0, 1, arg1);",
        "return Vm.Virtual(\"type_3E0AE66C72C1603A\", 11, 1, arg0, 0x10UL)[0];",
    ]);
    assert_eq!(output[1], "return Dispatchers.Slot11(arg0, 0x10UL);");
    // The owner of `Dispatchers` writes the member; this pass must not declare a second class.
    assert!(helpers.is_empty(), "{helpers}");
    let mut definitions = Definitions::default();
    let lines = vec![
        VALUE.to_owned(),
        "{".into(),
        "return Vm.Virtual(\"type_3E0AE66C72C1603A\", 11, 1, arg0, 0x10UL)[0];".into(),
        "}".into(),
    ];
    recover(lines, &context(), &mut definitions);
    assert_eq!(
        definitions.external_members(DISPATCHER_CLASS),
        ["        public static VmValue Slot11(VmValue receiver, VmValue arg1) =>\n            Vm.Virtual(\"type_3E0AE66C72C1603A\", 11, 1, receiver, arg1)[0];"]
    );
    assert!(definitions.external_members("Virtual_type_8B10DEC1CAA1BEE2").is_empty());
}

#[test]
fn type_hashes_in_identifiers_shrink_to_a_unique_prefix_and_strings_keep_them() {
    let text = "\
    // Inferred factory: returns the Object_FA87B110A604127A it allocates. See \"type_FA87B110A604127A\".
    public static VmValue Inferred_Create_Object_FA87B110A604127A_001560(Object_1AC551B4C8F1A02B closure)
    {
        var a = Object_FA87B110A604127A.Create(); // Object_FA87B110A604127A
        var b = Virtual_type_FA87B1100000000F.Slot2(a, 0xFA87B110A604127AUL, sub_FA87B110A604127A);
        var c = NewObject.type_1AC551B4C8F1A02B();
        Observe('\"', Object_1AC551B4C8F1A02B_extra, type_1AC551B4C8F1A02, xtype_1AC551B4C8F1A02B);
        return new VmType(\"type_FA87B110A604127A\", 8, 0U, 2U);
    }";
    let short = shorten_type_hashes(text);
    // FA87B110A604127A and FA87B1100000000F share eight digits: both extend to nine.
    assert!(short.contains("Inferred_Create_Object_FA87B110A_001560(Object_1AC551B4 closure)"), "{short}");
    assert!(short.contains("var a = Object_FA87B110A.Create(); // Object_FA87B110A"));
    assert!(short.contains("Virtual_type_FA87B1100.Slot2(a, 0xFA87B110A604127AUL, sub_FA87B110A604127A)"));
    assert!(short.contains("NewObject.type_1AC551B4()"));
    assert!(short.contains("returns the Object_FA87B110A it allocates. See \"type_FA87B110A604127A\"."));
    assert!(short.contains("new VmType(\"type_FA87B110A604127A\", 8, 0U, 2U)"));
    // Fifteen digits, or a prefix that is not a separate word, is not a type hash.
    assert!(short.contains("Object_1AC551B4_extra, type_1AC551B4C8F1A02, xtype_1AC551B4C8F1A02B"));
    assert_eq!(shorten_type_hashes(&short), short);
    assert_eq!(shorten_type_hashes("no hashes here"), "no hashes here");
    // A short form that already exists as another identifier blocks the renaming of that hash.
    let clash = "Object_AAAAAAAAAAAAAAAA.Create(); Object_AAAAAAAA.Other(); type_BBBBBBBBBBBBBBBB();";
    assert_eq!(
        shorten_type_hashes(clash),
        "Object_AAAAAAAAAAAAAAAA.Create(); Object_AAAAAAAA.Other(); type_BBBBBBBB();"
    );
}

#[test]
fn long_comment_lines_wrap_at_words_and_code_is_untouched() {
    let long = format!("    // {}", ["evidence"; 20].join(" "));
    let code = format!("    Call({});", ["argument"; 20].join(", "));
    let text = format!("{long}\n{code}\n    // short\n");
    let wrapped = wrap_comments(&text, 120);
    let lines: Vec<_> = wrapped.lines().collect();
    assert_eq!(lines.len(), 4);
    assert!(lines[..2].iter().all(|line| line.starts_with("    // evidence") && line.len() <= 120));
    assert_eq!(lines[..2].iter().map(|line| line.matches("evidence").count()).sum::<usize>(), 20);
    assert_eq!((lines[2], lines[3]), (code.as_str(), "    // short"));
    assert!(wrapped.ends_with('\n'));
    assert_eq!(wrap_comments(&wrapped, 120), wrapped);
}

const UNIFIED_CASES: &[&[&str]] = &[
    &[
        VALUE,
        "{",
        "Natives.Touch((ulong)as_u32(Hashes.big), Hashes.big, Hashes.edge);",
        "VmValue sum = unchecked(Hashes.big + as_u64(arg0));",
        "Natives.Touch(sum, Hashes.top, (ulong)as_u32(Hashes.top));",
        "if (as_i32(arg0) == as_i32(Hashes.top)) return Hashes.top;",
        "if (as_i32(arg1) < as_i32(Hashes.top)) return as_i32(arg0) > as_i32(Hashes.big) ? Hashes.big : Hashes.@base;",
        "return as_u32(arg1) == as_u32(Hashes.edge) ? Hashes.edge : Hashes.small;",
        "}",
    ],
    &[
        VALUE,
        "{",
        "Natives.Touch((ulong)as_u32(Hashes.big), (ulong)as_u32(Hashes.edge), (ulong)as_u32(Hashes.@base));",
        "switch (as_u64(arg0))",
        "{",
        "case Hashes.big:",
        "return 1;",
        "case Hashes.edge:",
        "case Hashes.top:",
        "return Hashes.@base;",
        "case Hashes.small:",
        "return Hashes.big;",
        "default:",
        "return Hashes.max31;",
        "}",
        "}",
    ],
    &[
        "public static VmValue Low(VmValue key, VmValue other)",
        "{",
        "Vm.Effect(as_u32(key));",
        "return as_u32(key) == 0x9CD60FD8U ? as_i32(key) : as_u64(other);",
        "}",
        "---",
        "public static VmValue Whole(VmValue key)",
        "{",
        "return Vm.Effect(key);",
        "}",
        "---",
        VALUE,
        "{",
        "Natives.Touch((ulong)as_u32(Hashes.big), Low(Hashes.big, Hashes.big), Whole(Hashes.big));",
        "Natives.Touch(Low(Hashes.top, arg0), Low(arg1, Hashes.top), (ulong)as_u32(Hashes.top));",
        "return Low(Whole(Hashes.big), Hashes.edge);",
        "}",
    ],
    &[
        VALUE,
        "{",
        "Natives.Touch(Hashes.Inferred_float_pi, (ulong)as_u32(Hashes.Inferred_float_minus_pi), Hashes.small);",
        "if (as_i32(arg0) == as_i32(Hashes.Inferred_float_minus_pi)) return Hashes.Inferred_float_pi;",
        "return Hashes.Inferred_float_minus_pi;",
        "}",
    ],
    &[
        VALUE,
        "{",
        "VmValue equal = Vm.Builtin(21, 4, 1, arg0, arg1, Effect(arg0), Effect(arg1))[0];",
        "Vm.Builtin(2, 0, 0, arg0, arg1, Effect(1));",
        "VmValues pair = Vm.Builtin(21, 6, 2);",
        "Vm.Builtin(71, 36, 0, pair[0], pair[1], equal, 4, 5);",
        "Natives.Touch(Vm.Builtin(21, 4, 1, pair[1], Effect(2), pair[0], Hashes.big)[0], (ulong)as_u32(Hashes.big), Vm.Virtual(\"type_3E0AE66C72C1603A\", 11, 1, arg0, 0x10UL)[0]);",
        "return Vm.Builtin(71, 25, 1, pair[0], pair[1], equal)[0];",
        "}",
    ],
];

/// Exports the unified-key and builtin cases before and after `recover` + `unify_hashes`,
/// with the constant classes declared as the plan dictates. Run the generated project with
/// `dotnet run` in both `CheckForOverflowUnderflow` settings.
#[test]
fn export_compiled_unified_cases() {
    let mut code = String::from(RUNTIME);
    code.push_str("public static partial class Extra { }\n");
    let mut calls = String::new();
    for (index, body) in UNIFIED_CASES.iter().enumerate() {
        let mut context = builtin_context();
        context.hashes.insert("Inferred_float_pi".into(), (0x4049_0FDB, false));
        context.hashes.insert("Inferred_float_minus_pi".into(), (0xFFFF_FFFF_C049_0FDB, true));
        context.non_hashes = ["Inferred_float_pi", "Inferred_float_minus_pi"].into_iter().map(str::to_owned).collect();
        context.value_functions = ["Low", "Whole", "Run", "Local"].into_iter().map(str::to_owned).collect();
        let (raw, clean, definitions) = present(&mut context, body);
        assert_ne!(clean, raw, "case {index} is not rewritten");
        assert!(definitions.hash_plan().is_some(), "case {index}");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let dispatchers = definitions.external_members(DISPATCHER_CLASS);
        let dispatchers = if dispatchers.is_empty() {
            String::new()
        } else {
            format!("private static class Dispatchers\n{{\n{}\n}}\n", dispatchers.join("\n"))
        };
        code.push_str(&format!(
            "static class Raw{index}\n{{\n{}\n}}\nstatic class Clean{index}\n{{\n{}\n{}{}{}}}\n",
            flat(&raw),
            flat(&clean),
            String::from_utf8(helpers).unwrap(),
            dispatchers,
            declarations(&context, &definitions),
        ));
        calls.push_str(&format!("        Compare({index}, Raw{index}.Run, Clean{index}.Run);\n"));
    }
    code.push_str(&HARNESS.replace("        CALLS\n", &calls));
    let Ok(directory) = std::env::var("SC_UNIFIED_TEST_DIR") else { return };
    let directory = std::path::Path::new(&directory);
    std::fs::create_dir_all(directory).unwrap();
    std::fs::write(directory.join("Program.cs"), code).unwrap();
    std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net8.0</TargetFramework><OutputType>Exe</OutputType><Nullable>enable</Nullable><NoWarn>0162;0164;0219;8981</NoWarn></PropertyGroup></Project>").unwrap();
    std::fs::write(
        directory.join("NuGet.Config"),
        "<configuration><packageSources><clear /></packageSources></configuration>",
    )
    .unwrap();
}
