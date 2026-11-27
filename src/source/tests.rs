use super::syntax::{parse_body, parse_expression, print_expr, print_stmts};

fn roundtrip(text: &str) -> String {
    print(&parse_body(text).expect("parses"))
}

fn print(body: &[super::syntax::Stmt]) -> String {
    let mut out = Vec::new();
    print_stmts(body, 0, &mut out);
    out.join("\n")
}

#[test]
fn expressions_print_with_minimal_grouping() {
    for (input, expected) in [
        ("(a) + (b * c)", "a + b * c"),
        ("(a + b) * c", "(a + b) * c"),
        ("a - (b - c)", "a - (b - c)"),
        ("(a == 0) || (b == 1)", "a == 0 || b == 1"),
        ("(a || b) && c", "(a || b) && c"),
        ("a || (b && c)", "a || (b && c)"),
        ("(x & 4) != 0", "(x & 4) != 0"),
        ("(ulong)as_u32(x)", "(ulong)as_u32(x)"),
        ("(ulong)(a + b)", "(ulong)(a + b)"),
        ("!(a == b)", "!(a == b)"),
        ("a ? b : (c ? d : e)", "a ? b : c ? d : e"),
        ("(a ? b : c) + 1", "(a ? b : c) + 1"),
        ("unchecked(as_u32(a) | as_u32(2))", "unchecked(as_u32(a) | as_u32(2))"),
        ("new VmValues(a, b)", "new VmValues(a, b)"),
        ("new VmValue[3]", "new VmValue[3]"),
        ("x.y(z)[0].w", "x.y(z)[0].w"),
        ("-(-a)", "-(-a)"),
        ("a << (b + 1)", "a << (b + 1)"),
        ("(a << 2) | b", "(a << 2) | b"),
    ] {
        let parsed = parse_expression(input).unwrap_or_else(|| panic!("parse {input}"));
        assert_eq!(print_expr(&parsed), expected, "{input}");
    }
}

#[test]
fn statements_roundtrip() {
    let text = "VmValue v_1 = load_u64(arg0, 0x8);\nif (as_u32(v_1) == 0) return;\nif (a)\n{\n    b = 1;\n}\nelse if (c)\n{\n    d();\n}\nelse\n{\n    e();\n}\nswitch (k)\n{\n    case 0U:\n    case 1U:\n    {\n        f();\n        break;\n    }\n    default:\n    {\n        return 2;\n    }\n}";
    let printed = roundtrip(text);
    assert!(printed.contains("if (as_u32(v_1) == 0) return;"), "{printed}");
    assert!(printed.contains("else if (c)"), "{printed}");
    assert!(printed.contains("case 1U:"), "{printed}");
    assert!(printed.contains("default:"), "{printed}");
}

#[test]
fn loops_labels_and_gotos_are_read() {
    let text = "for (int i = 0; i < 4; i++)\n{\n    x(i);\n}\nwhile (a)\n{\n    if (b) break;\n    continue;\n}\ndo\n{\n    y();\n}\nwhile (c);\nL_0010:\ngoto L_0010;";
    let printed = roundtrip(text);
    assert!(printed.contains("for (int i = 0; i < 4; i++)"), "{printed}");
    assert!(printed.contains("while (c);"), "{printed}");
    assert!(printed.contains("L_0010:"), "{printed}");
    assert!(printed.contains("goto L_0010;"), "{printed}");
}

#[test]
fn an_unreadable_statement_is_kept_as_text() {
    let printed = roundtrip("a = b is C ? 1 : 2;\nd();");
    assert!(printed.contains("a = b is C ? 1 : 2;"), "{printed}");
    assert!(printed.contains("d();"), "{printed}");
}

#[test]
fn an_unreadable_structure_fails_the_body() {
    assert!(parse_body("try\n{\n    a();\n}\nfinally\n{\n}").is_none());
    assert!(parse_body("void Local()\n{\n    a();\n}").is_none());
}

#[test]
fn repeated_initializer_passes_keep_second_stores_in_statement_order() {
    let mut body = parse_body(
        "var settings = new Settings();\nsettings.field_08 = 2;\nsettings.field_0C = A();\n\
         settings.field_08 = 1;\nsettings.field_0C = B();\nreturn settings;",
    )
    .unwrap();
    super::cleanup::initializers(&mut body);
    let once = print(&body);
    super::cleanup::initializers(&mut body);
    assert_eq!(print(&body), once);
    assert_eq!(
        once,
        "var settings = new Settings { field_08 = 2, field_0C = A() };\n\
         settings.field_08 = 1;\nsettings.field_0C = B();\nreturn settings;"
    );
}

#[test]
fn supplied_names_follow_declaring_types_and_known_receivers() {
    use crate::roles::{FunctionId, InterfaceMapping, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};

    use super::{convert_listing, listing, model::Model, SourceNames};

    let program = 0x12345678;
    let id = |index| TypeId { program, index };
    let handle =
        |pc| MethodHandle { raw: u64::from(pc), target: Some(FunctionId { program, pc }), import: 0, flags: 0 };
    let ty = |index, name_hash, parent, size, methods, interfaces| TypeMetadata {
        id: id(index),
        name_hash,
        name_hash32: 0,
        parent,
        size,
        flags: 0,
        methods,
        interfaces,
    };
    let types = vec![
        ty(0, 0xAAAAAAAA00000000, TypeRef::Builtin(0), 8, vec![handle(0x10)], vec![]),
        ty(
            1,
            0xBBBBBBBB00000000,
            TypeRef::Script(id(0)),
            16,
            vec![handle(0x20), handle(0x30)],
            vec![InterfaceMapping { interface: TypeRef::Script(id(2)), slot_offset: 1 }],
        ),
        ty(2, 0xCCCCCCCC00000000, TypeRef::None, 0, vec![handle(0xFFFF)], vec![]),
    ];
    let mut names = SourceNames::default();
    for (kind, key, text) in [
        ("type", "0xBBBBBBBB00000000", "Child"),
        ("method", "0xAAAAAAAA00000000#0", "Inherited"),
        ("method", "0xCCCCCCCC00000000#0", "Notify"),
        ("field", "0xAAAAAAAA00000000+0x8", "owner"),
        ("function", "0x12345678:0x40", "EntryPoint"),
        ("function", "0xDEADBEEF:0x50", "GetRemote"),
        ("global", "0x12345678@1", "savedValue"),
        ("global", "0xDEADBEEF@2", "remoteValue"),
        ("native", "0x9812345678901234", "Use"),
        ("hash", "0xABCDEF01", r#"Known "key""#),
    ] {
        assert!(names.insert_row(&format!("{kind}\t{key}\t{text}\tR\tfixture")));
    }
    let text = r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static void Virtual0_Type0_000010(Object_AAAAAAAA self)
    {
    }

    [VmFunction(0x000020)]
    public static void Virtual0_Type1_000020(Object_BBBBBBBB self)
    {
        Virtual0_Type0_000010(self);
        store_ref(self, 0x8, 0);
    }

    [VmFunction(0x000030)]
    public static void Virtual1_Type1_000030(Object_BBBBBBBB self)
    {
        Globals_ThisProgram.StoreSlot1(self.REF_08);
    }

    [VmFunction(0x000040)]
    public static void func_000040(Object_BBBBBBBB child, VmValue unknown)
    {
        Virtual_type_BBBBBBBB.Slot0(child);
        Virtual_type_BBBBBBBB.Slot1(child);
        Consume(child.REF_08, load_ref(unknown, 0x8));
        Program_DEADBEEF.func_000050(Globals_DEADBEEF.Slot2);
        Natives.sub_00001234(Hashes.Unknown, Globals_ThisProgram.Slot1);
    }

    public static class Virtual_type_BBBBBBBB
    {
        public static VmValue Slot0(VmValue self) =>
            Vm.Virtual("type_BBBBBBBB00000000", 0, 1, self)[0];
        public static VmValue Slot1(VmValue self) =>
            Vm.Virtual("type_BBBBBBBB00000000", 1, 1, self)[0];
    }

    public static class Hashes
    {
        public const uint Unknown = 0xABCDEF01U;
    }

    public static class Natives
    {
        public static void sub_00001234(VmValue a, VmValue b) =>
            Vm.Native(0x9812345678901234UL, 0x00001234U, 0, a, b);
    }
}
"#;
    let parsed = listing::split(text).expect("listing");
    let roles = RoleIndex::default();
    let model = Model::from_parts(program, types, vec![], &roles, &parsed.functions, &names);
    let (output, stats) = convert_listing(parsed, model);
    for expected in [
        "class Child : Type_AAAAAAAA, Interface_CCCCCCCC",
        "public override void Inherited()",
        "base.Inherited();",
        "void Interface_CCCCCCCC.Notify()",
        "void Notify();",
        "owner = 0;",
        "public Value owner;",
        "EntryPoint(Child child, Value unknown)",
        "child.Inherited();",
        "child.Notify();",
        "Consume(child.owner, unknown.field_08);",
        "Program_DEADBEEF.GetRemote(Program_DEADBEEF.remoteValue);",
        "Program.savedValue = owner;",
        r#"Native.Use("Known \"key\"", Program.savedValue);"#,
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
    assert_eq!(stats.names_used, 10);
}

#[test]
fn source_names_skip_bad_rows_and_use_the_last_name_for_a_key() {
    use super::{names::Key, SourceNames};
    let mut names = SourceNames::default();
    for row in [
        "unknown\t0x00000000\tx\tA\tevidence",
        "native\t0x00000000\tx\tA\tevidence",
        "function\t0x00000000:0x100000000\tx\tA\tevidence",
        "method\t0x0000000000000000#+1\tx\tA\tevidence",
        "global\t0x00000000@0x1\tx\tA\tevidence",
        "hash\t0x00000000\ttext",
    ] {
        assert!(!names.insert_row(row), "{row}");
    }
    assert!(names.insert_row("hash\t0x00000000\tFirst\tA\tevidence"));
    assert!(names.insert_row("hash\t0x00000000\tLast\tV\tnew evidence"));
    assert_eq!(names.get(Key::Hash(0)), Some("Last"));
}

#[test]
fn generic_struct_receiver_reads_the_field_and_preserves_the_argument() {
    use super::fold::generic_receivers;
    use super::listing::{Tables, VirtualInfo};

    // Script 9251454A, function 0x000988. The branch clears flags first and calls
    // a virtual interface method through a scratch copy of the owner's field.
    let before = r#"
VmValue[] locals = new VmValue[1];
ref VmValue local_0 = ref locals[0];
VmValue slot_0 = default;
if (as_u32(unchecked(as_u32(load_i32(arg0, 0x20)) & as_u32(1))) == 0) return 1;
if (as_u32(Virtual_type_AEBA371A.Slot5(load_u64(arg0, 0x8))) != 0)
{
    store_i32(arg0, 0x20, unchecked(as_u32(load_i32(arg0, 0x20)) & as_u32(0xFFFFFFFFFFFFFFFEUL)));
    VmValue v_0009B7_0 = byte_offset(arg0, 0x0);
    store_ref(Vm.Address(locals, 0), 0x0, 0);
    VmValue v_0009C1_0 = local_0;
    slot_0 = v_0009B7_0;
    if (as_u64(v_0009C1_0) == 0)
    {
        local_0 = load_u64(v_0009B7_0, 0x0);
        slot_0 = Vm.Address(locals, 0);
    }
    VmValue v_0009D0_0 = load_i32(arg0, 0x10);
    Virtual_type_915795F6.Slot1(load_u64(slot_0, 0x0), v_0009D0_0);
    Virtual_type_AEBA371A.Slot6(load_u64(arg0, 0x8));
    return 1;
}
return 0;
"#;
    let after = r#"
if (as_u32(unchecked(as_u32(load_i32(arg0, 0x20)) & as_u32(1))) == 0) return 1;
if (as_u32(Virtual_type_AEBA371A.Slot5(load_u64(arg0, 0x8))) != 0)
{
    store_i32(arg0, 0x20, unchecked(as_u32(load_i32(arg0, 0x20)) & as_u32(0xFFFFFFFFFFFFFFFEUL)));
    VmValue v_0009B7_0 = load_u64(arg0, 0x0);
    VmValue v_0009D0_0 = load_i32(arg0, 0x10);
    Virtual_type_915795F6.Slot1(v_0009B7_0, v_0009D0_0);
    Virtual_type_AEBA371A.Slot6(load_u64(arg0, 0x8));
    return 1;
}
return 0;
"#;
    let mut tables = Tables::default();
    tables.virtuals.insert(
        "Virtual_type_915795F6.Slot1".to_string(),
        VirtualInfo { arity: 2, cells: 1, type_name: "type_915795F6".to_string(), slot: 1 },
    );
    let mut body = parse_body(before).unwrap();
    generic_receivers(&mut body, "arg0", &tables);
    assert_eq!(body, parse_body(after).unwrap());

    for different in [
        before.replace("0x0, 0);", "0x0, 1);"),
        before.replace("    return 1;\n}", "    Observe(local_0);\n    return 1;\n}"),
        before.replace("    return 1;\n}", "    Observe(slot_0);\n    return 1;\n}"),
    ] {
        let mut body = parse_body(&different).unwrap();
        let original = body.clone();
        generic_receivers(&mut body, "arg0", &tables);
        assert_eq!(body, original);
    }
}

#[test]
fn packed_cell_writes_become_one_initializer() {
    use super::fold::packed_values;
    // Script 9251454A, function 0x00003C.
    let before = r#"
VmValue local_6 = default;
VmValue local_6_v2 = default;
VmValue local_6_v3 = default;
VmValue local_6_v4 = default;
VmValue local_6_v5 = default;
local_6 = ValueBytes.WithI8(0, 0x3, 1);
local_6_v2 = ValueBytes.WithI8(local_6, 0x0, 1);
local_6_v3 = ValueBytes.WithI8(local_6_v2, 0x1, 1);
local_6_v4 = ValueBytes.WithI8(local_6_v3, 0x2, 1);
local_6_v5 = ValueBytes.WithI8(local_6_v4, 0x6, 3);
Natives.sub_04465B40(v_000046_0, local_6_v5, v_000055_1, v_000055_2, v_000055_3, v_000055_4);
"#;
    let mut body = parse_body(before).unwrap();
    packed_values(&mut body);
    let mut output = Vec::new();
    print_stmts(&body, 0, &mut output);
    assert_eq!(
        output.join("\n"),
        "VmValue local_6_v5 = default;\n\
         local_6_v5 = new Struct8 { byte_3 = 1, byte_0 = 1, byte_1 = 1, byte_2 = 1, byte_6 = 3 };\n\
         Natives.sub_04465B40(v_000046_0, local_6_v5, v_000055_1, v_000055_2, v_000055_3, v_000055_4);"
    );

    for different in
        [before.replace("0x2, 1", "0x1, 1"), before.replace("v_000055_1, v_000055_2", "local_6_v2, v_000055_2")]
    {
        let mut body = parse_body(&different).unwrap();
        let original = body.clone();
        packed_values(&mut body);
        assert_eq!(body, original);
    }
}

#[test]
fn packed_single_writes_keep_low_word_and_reference_content() {
    use super::fold::packed_values;
    // Script 9251454A, functions 0x0009ED and 0x000C71.
    let before = r#"
VmValue local_0 = default;
VmValue slot_0 = default;
local_0 = ValueBytes.WithI32(0xAA6BDEB0U, 0x4, 0x9251454AU);
slot_0 = ValueBytes.WithREF(0, 0x0, self);
"#;
    let mut body = parse_body(before).unwrap();
    packed_values(&mut body);
    let mut output = Vec::new();
    print_stmts(&body, 0, &mut output);
    assert_eq!(
        output.join("\n"),
        "VmValue local_0 = default;\n\
         VmValue slot_0 = default;\n\
         local_0 = new Struct8 { field_00 = 0xAA6BDEB0U, field_04 = 0x9251454AU };\n\
         slot_0 = new Struct8 { ref_00 = self };"
    );
}

#[test]
fn private_boxed_ints_initialize_an_object_array() {
    use super::{fold::boxed_arrays, listing::Tables};

    // Script 9251454A, function 0x00026E.
    let before = r#"
VmValue v_0003F2_1 = Box.System_Int32(load_i32(Globals_08D17348.Slot454Address, 0x0));
VmValue v_000402_1 = NewArray.System_Object(1);
Arrays.SetReference(v_000402_1, 0, v_0003F2_1);
VmValue v_00040D_8 = Virtual_type_5FF3FEE7.Slot1(v_000377_1, 0xFAA4CE6AU, Hashes.low, 0x00001D4CU, 0xFFFFFFFFU, 0x00000008U, 0, v_000402_1);
"#;
    let after = r#"
int v_0003F2_1 = (int)load_i32(Globals_08D17348.Slot454Address, 0x0);
VmValue v_000402_1 = new object[] { v_0003F2_1 };
VmValue v_00040D_8 = Virtual_type_5FF3FEE7.Slot1(v_000377_1, 0xFAA4CE6AU, Hashes.low, 0x00001D4CU, 0xFFFFFFFFU, 0x00000008U, 0, v_000402_1);
"#;
    let mut tables = Tables::default();
    tables.allocations.insert("NewArray.System_Object".to_string(), "System.Object".to_string());
    let mut body = parse_body(before).unwrap();
    boxed_arrays(&mut body, &tables);
    assert_eq!(body, parse_body(after).unwrap());
    for different in [
        before.replace("v_000402_1, 0,", "v_000402_1, 1,"),
        before.replace("NewArray.System_Object(1)", "NewArray.System_Object(2)"),
        format!("{before}\nConsume(v_0003F2_1);"),
    ] {
        let mut body = parse_body(&different).unwrap();
        let original = body.clone();
        boxed_arrays(&mut body, &tables);
        assert_eq!(body, original);
    }
}

#[test]
fn partial_global_view_preserves_width_and_refuses_unknown_aliases() {
    use super::{convert_listing, listing, model::Model, SourceNames};
    use crate::roles::RoleIndex;

    // Low-byte loads and copy from script 9251454A, function 0x00026E.
    // The offset-four load is the other access pattern in script 7598dea6c09fd349.
    let text = r#"
public static class Program_9251454A
{
    [VmFunction(0x00026E)]
    public static void func_00026E(VmValue v_0003BE_1)
    {
        Consume(Intrinsics.load_partial_slot(Globals_08D17348.Slot454Address, 0, 4));
        Intrinsics.copy_bytes(Globals_08D17348.Slot454Address, Vm.Address(new VmValues(v_0003BE_1), 0), 4);
        Consume(load_i32(Globals_08D17348.Slot454Address, 0x0));
        Consume(Intrinsics.load_partial_slot(Globals_08D17348.Slot454Address, 4, 4));
    }

    // Global slots of program 0x08D17348, numbered in decimal. Each member performs the identical Vm.Globals access.
    private static class Globals_08D17348
    {
        public static VmValue Slot454Address => Vm.Address(Vm.Globals(0x08D17348U), 0x1C6);
    }
}
"#;
    let roles = RoleIndex::default();
    let mut names = SourceNames::default();
    assert!(names.insert_row("global\t0x08D17348@454\tstyle\tD\tfixture"));
    let convert = |text| {
        let parsed = listing::split(text).expect("listing");
        let model = Model::from_parts(0x9251454A, vec![], vec![], &roles, &parsed.functions, &names);
        convert_listing(parsed, model).0
    };
    let output = convert(text);
    for expected in [
        "// Program_Shared.style accesses the low 4 bytes of global slot 454.",
        "Consume(Program_Shared.style);",
        "Program_Shared.style = v_0003BE_1;",
        "Consume((int)Program_Shared.style);",
        "Consume(Intrinsics.load_partial_slot(Globals_08D17348.Slot454Address, 4, 4));",
        "public static VmValue Slot454Address => Vm.Address(Vm.Globals(0x08D17348U), 0x1C6);",
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
    let mixed = text.replace("VmValues(v_0003BE_1), 0), 4", "VmValues(v_0003BE_1), 0), 2");
    let output = convert(&mixed);
    assert!(!output.contains("Program_Shared.style"), "{output}");
    assert!(output.contains("Intrinsics.load_partial_slot(Globals_08D17348.Slot454Address, 0, 4)"), "{output}");
    let escaped =
        text.replace("Consume(load_i32", "Escape(Globals_08D17348.Slot454Address);\n        Consume(load_i32");
    assert!(!convert(&escaped).contains("Program_Shared.style"));
}

#[test]
fn bounded_read_of_private_result_copy_uses_a_field_reference() {
    use super::fold::result_addresses;
    // Script 9251454A, function 0x00026E. The imported function's Mod/Ref summary consists
    // of a single eight-byte read through argument zero.
    let before = r#"
VmValues v_000506_3 = Program_08D17348.func_1CF430(Hashes.payandspray_vi_13_sg94240, 1, 0);
VmValue v_000506_4 = v_000506_3[0];
_ = v_000506_3[1];
VmValues buffer_0 = new VmValues(v_000506_4);
_ = Program_08D17348.func_1A6747(Vm.Address(buffer_0, 0));
self.I8_20 = 1;
"#;
    let after = r#"
VmValues v_000506_3 = Program_08D17348.func_1CF430(Hashes.payandspray_vi_13_sg94240, 1, 0);
_ = v_000506_3[1];
_ = Program_08D17348.func_1A6747(ref v_000506_3.field_00);
self.I8_20 = 1;
"#;
    let bounded = |callee: &str, index, arity| callee == "Program_08D17348.func_1A6747" && index == 0 && arity == 1;
    let mut body = parse_body(before).unwrap();
    result_addresses(&mut body, &bounded);
    assert_eq!(body, parse_body(after).unwrap());

    let mut body = parse_body(before).unwrap();
    result_addresses(&mut body, &|_, _, _| false);
    assert_eq!(body, parse_body(before).unwrap());
    for different in [
        before.replace("v_000506_3[0];", "v_000506_3[1];"),
        format!("{before}\nObserve(buffer_0);"),
        format!("{before}\nObserve(v_000506_4);"),
    ] {
        let mut body = parse_body(&different).unwrap();
        let original = body.clone();
        result_addresses(&mut body, &bounded);
        assert_eq!(body, original);
    }
}

#[test]
fn repeated_guarded_assignments_move_to_the_declaring_class() {
    use crate::roles::{FunctionId, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};

    use super::{convert_listing, listing, model::Model, SourceNames};

    let program = 0x9251454A;
    let id = |index| TypeId { program, index };
    let ty = |index, name_hash, parent, size, entries: &[(usize, u32)]| {
        let mut methods = vec![MethodHandle { raw: u64::MAX, target: None, import: 0, flags: 0 }; 14];
        for &(slot, pc) in entries {
            methods[slot] =
                MethodHandle { raw: u64::from(pc), target: Some(FunctionId { program, pc }), import: 0, flags: 0 };
        }
        TypeMetadata { id: id(index), name_hash, name_hash32: 0, parent, size, flags: 0, methods, interfaces: vec![] }
    };
    let types = vec![
        ty(0, 0x07B28667DC773562, TypeRef::Builtin(0), 16, &[(6, 0xCCD), (8, 0xF96)]),
        ty(3, 0x5C31B2CE0014DC7D, TypeRef::Script(id(0)), 40, &[(10, 0x26E)]),
    ];
    let Some(text) = example_listing() else { return };
    let mut listing = listing::split(&text).unwrap();
    listing.functions.retain(|function| matches!(function.pc, 0x26E | 0xCCD | 0xF96));
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(program, types, vec![], &roles, &listing.functions, &names);
    let output = convert_listing(listing, model).0;
    assert_eq!(output.matches("protected void Inlined_1(int inlinedValue)").count(), 1, "{output}");
    for expected in [
        "0x0002EE, 0x00045C, 0x00057D, 0x000F49, 0x0011F8",
        "if (field_10 == inlinedValue) return;",
        "if (field_10 == -1)\n        {\n            Inlined_1(0);",
        "Inlined_1(-1);\n        ",
        "Inlined_1(1);\n                break;",
        "Inlined_1(2);\n                    break;",
        "Inlined_1(3);\n                    break;",
        "field_10 = inlinedValue;",
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
}

#[test]
fn repeated_subscriptions_share_one_type_specialized_helper() {
    use crate::roles::{FunctionId, Metadata, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};

    use super::{convert_listing, listing, model::Model, SourceNames};

    let program = 0x9251454A;
    let library = 0x08D17348;
    let id = |index| TypeId { program: library, index };
    let ty = |id, name_hash, parent, size, methods| TypeMetadata {
        id,
        name_hash,
        name_hash32: 0,
        parent,
        size,
        flags: 0,
        methods,
        interfaces: vec![],
    };
    let abstract_slot = MethodHandle { raw: u64::MAX, target: None, import: 0, flags: 0 };
    let mut methods = vec![abstract_slot; 19];
    for (slot, pc) in [(6, 0xCCD), (8, 0xF96), (14, 0x19), (16, 0x23), (18, 0x2D)] {
        methods[slot] =
            MethodHandle { raw: u64::from(pc), target: Some(FunctionId { program, pc }), import: 0, flags: 0 };
    }
    let local = |index, name_hash, methods| ty(TypeId { program, index }, name_hash, TypeRef::Builtin(0), 16, methods);
    let types = vec![local(0, 0x07B28667DC773562, methods)];
    let parent = TypeRef::Script(id(0x1000));
    let role_types = vec![
        ty(id(0xD8), 0x01E24C6D00000000, TypeRef::Builtin(1), 32, vec![]),
        ty(id(0x155), 0x09605F7C00000000, TypeRef::Builtin(1), 8, vec![]),
        ty(id(0xEC), 0x02F0E42917CAEED4, TypeRef::Builtin(1), 96, vec![]),
        ty(id(0x1000), 0x6C03CB9100000000, TypeRef::Builtin(0), 16, vec![]),
        ty(id(0x1001), 0x6F30E93714C4F956, parent, 16, vec![]),
        ty(id(0x1002), 0x925F02C00830D1CE, parent, 16, vec![]),
        ty(id(0x1003), 0x304567458163749C, parent, 16, vec![]),
        ty(id(0x1004), 0x97CE2746868119CE, TypeRef::Builtin(0), 8, vec![]),
        ty(id(0x1005), 0xA860067F89C0A4FA, TypeRef::Builtin(0), 8, vec![]),
        ty(id(0x1006), 0x27C02D97C64D011F, TypeRef::Builtin(0), 8, vec![]),
    ];
    let roles = RoleIndex::new([Metadata { program: library, main_pc: None, types: role_types }]);
    let mut names = SourceNames::default();
    assert!(names.insert_row("type\t0x02F0E42917CAEED4\tEVENT_PLAYER_PROMPT_TRIGGERED\tV\tfixture"));
    let convert = |text| {
        let mut listing = listing::split(text).unwrap();
        listing
            .functions
            .retain(|function| matches!(function.pc, 0xCCD | 0xF96 | 0xF5 | 0x133 | 0x15E | 0x19 | 0x23 | 0x2D));
        let model = Model::from_parts(
            program,
            types.clone(),
            vec![(0x7500, 0x7700, library)],
            &roles,
            &listing.functions,
            &names,
        );
        convert_listing(listing, model).0
    };
    let Some(text) = example_listing() else { return };
    let output = convert(&text);
    let native_scope =
        super::native_types::BUILTIN.get(0xA3D9B69F43D36D80, 1, 0).map_or("sub_0445E0B0", |row| row.name.as_str());
    for expected in [
        "0x000D21, 0x000DD4, 0x000E64, 0x000FE0, 0x001093, 0x001123",
        "protected Type_6C03CB91 Inlined_1<T>(Value inlinedHandler)",
        "func_3B06B6(typeof(T), Vm.Address(inlinedBuffer, 0))",
        "if (typeof(T) == typeof(Type_01E24C6D))",
        "if (typeof(T) == typeof(Type_09605F7C))",
        "if (typeof(T) == typeof(EVENT_PLAYER_PROMPT_TRIGGERED))",
        "new Type_97CE2746 { field_08 = inlinedHandler }",
        "Hash(0x38D5C031)",
        "if (inlinedGroup < 9)",
        ".Slot0(Inlined_1<Type_01E24C6D>(Method_0000F5));",
        ".Slot1(Inlined_1<Type_01E24C6D>(Method_0000F5));",
        "void Method_0000F5(Type_01E24C6D e)",
        "void Slot14(Type_01E24C6D e)",
        "Slot14(e);",
        &format!("if (e.field_14 != Native.{native_scope}()) return;"),
        "void Method_00015E(EVENT_PLAYER_PROMPT_TRIGGERED e)",
        &format!("e.field_50 != Native.{native_scope}() || e.field_3C != 1"),
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
    assert_eq!(output.matches("(typeof(T), Vm.Address(").count(), 1);
    assert_eq!(output.matches("(Inlined_1<").count(), 6);

    let changed = text.replace("v_001016_3.I32_08 = Hashes.Inferred_event_type_38D5C031", "v_001016_3.I32_08 = 42");
    let output = convert(&changed);
    assert!(!output.contains("protected Type_6C03CB91 Inlined_1<T>"), "{output}");
    assert!(output.contains(".field_08 = 42;"), "{output}");
}

#[test]
fn packed_argument_reads_keep_their_byte_offsets() {
    use crate::roles::RoleIndex;

    use super::{convert_listing, listing, model::Model, SourceNames};

    let text = r#"
public static class Program_9251454A
{
    [VmFunction(0x000133)]
    public static void func_000133(VmValue arg0, VmValue arg1)
    {
        if (as_i32(ValueBytes.I32(arg1, 0x4)) == 6)
        {
            Virtual_type_07B28667.Slot17(arg0, ValueBytes.I32(arg1, 0x0));
        }
    }
}
"#;
    let listing = listing::split(text).unwrap();
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(0x9251454A, vec![], vec![], &roles, &listing.functions, &names);
    let output = convert_listing(listing, model).0;
    assert!(output.contains("if (arg1.field_04 == 6)"), "{output}");
    assert!(output.contains("Virtual_type_07B28667.Slot17(arg0, arg1.field_00);"), "{output}");
}

#[test]
fn inferred_boolean_parameters_returns_and_fields_preserve_other_numbers() {
    use crate::roles::{FunctionId, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};

    use super::{convert_listing, listing, model::Model, SourceNames};

    let program = 0x12345678;
    let id = |index| TypeId { program, index };
    let ty = |index, name_hash, parent, pc| TypeMetadata {
        id: id(index),
        name_hash,
        name_hash32: 0,
        parent,
        size: 8,
        flags: 0,
        methods: vec![MethodHandle {
            raw: u64::from(pc),
            target: Some(FunctionId { program, pc }),
            import: 0,
            flags: 0,
        }],
        interfaces: vec![],
    };
    let types = vec![
        ty(0, 0xAAAAAAAA00000000, TypeRef::Builtin(0), 0x10),
        ty(1, 0xBBBBBBBB00000000, TypeRef::Script(id(0)), 0x20),
    ];
    let text = r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static VmValue Virtual0_Type0_000010(Object_AAAAAAAA self)
    {
        if (as_u32(self.U8_08) == 0)
        {
            self.U8_08 = 1;
            return 0;
        }
        return 1;
    }

    [VmFunction(0x000020)]
    public static VmValue Virtual0_Type1_000020(Object_BBBBBBBB self)
    {
        return 1;
    }

    [VmFunction(0x000030)]
    public static void func_000030(VmValue flag, VmValue key)
    {
        VmValue local_0 = 0;
        if (as_u32(flag) != 0) local_0 = 1;
        if (as_u32(local_0) != 0) Work();
        if (as_u32(key) == Hashes.main) Work();
    }

    [VmFunction(0x000040)]
    public static void func_000040(Object_BBBBBBBB self)
    {
        if (as_u32(Virtual_type_AAAAAAAA.Slot0(self)) == 0) Work();
        func_000030(1, Hashes.main);
    }

    public static class Virtual_type_AAAAAAAA
    {
        public static VmValue Slot0(VmValue self) =>
            Vm.Virtual("type_AAAAAAAA00000000", 0, 1, self)[0];
    }

    public static class Hashes
    {
        public const uint main = 0x27EB33D7U; // hash-matched name "main"
    }
}
"#;
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let convert = |text| {
        let listing = listing::split(text).unwrap();
        let model = Model::from_parts(program, types.clone(), vec![], &roles, &listing.functions, &names);
        convert_listing(listing, model).0
    };
    let output = convert(text);
    for expected in [
        "public bool field_08;",
        "public virtual bool Slot0()",
        "public override bool Slot0()",
        "if (!field_08)",
        "field_08 = true;",
        "if (!self.Slot0())",
        "func_000030(bool flag, HashString key)",
        "bool local_0 = false;",
        "if (flag)",
        "if (local_0)",
        "func_000030(true, \"main\");",
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
    let different = text.replace("self.U8_08 = 1;", "self.U8_08 = 2;").replace("return 1;\n    }", "return 2;\n    }");
    let output = convert(&different);
    assert!(output.contains("public byte field_08;"), "{output}");
    assert!(output.contains("public virtual Value Slot0()"), "{output}");
    assert!(output.contains("public override Value Slot0()"), "{output}");
    assert!(output.contains("if (self.Slot0() == 0)"), "{output}");
}

#[test]
fn delegate_only_closures_become_nested_lambdas_with_captured_values() {
    use crate::roles::{RoleIndex, TypeId, TypeMetadata, TypeRef};

    use super::{convert_listing, listing, model::Model, SourceNames};

    let program = 0x9251454A;
    let ty = |index, name_hash, size| TypeMetadata {
        id: TypeId { program, index },
        name_hash,
        name_hash32: 0,
        parent: TypeRef::Builtin(0),
        size,
        flags: 0,
        methods: vec![],
        interfaces: vec![],
    };
    let types = vec![ty(2, 0x35297A541D48CF26, 24), ty(5, 0x9E9398E3A83A0C02, 72)];
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let convert = |text| {
        let mut listing = listing::split(text).unwrap();
        listing.functions.retain(|function| matches!(function.pc, 0x5F6 | 0x124D | 0x12FD));
        let model = Model::from_parts(program, types.clone(), vec![], &roles, &listing.functions, &names);
        convert_listing(listing, model).0
    };
    let Some(text) = example_listing() else { return };
    let output = convert(&text);
    for expected in [
        "public static void func_0012FD(Value arg0)",
        "int capture4 = 0;",
        "=> // 0x00124D",
        "=> // 0x0005F6",
        "Program_Americas_WorldEvents_OpenWorld.func_012CE8(arg1, arg0)",
        "new Values(captureSource[0], captureSource[1]",
        "Program_Native.func_02A0DD(hashStrings)",
        "Program_ScriptBase.func_0E7678(callback);",
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
    assert!(!output.contains("Value capture3 = arg0;"), "{output}");
    assert!(!output.contains("capture5 = hashStrings;"), "{output}");
    assert!(!output.contains("Callback_00124D("), "{output}");
    assert!(!output.contains("Callback_0005F6("), "{output}");
    assert!(!output.contains("class Type_35297A54"), "{output}");
    assert!(!output.contains("class Type_9E9398E3"), "{output}");

    let different =
        text.replace("v_0005F9_0 = closure.U64_08;", "v_0005F9_0 = closure.U64_08;\n        Observe(closure);");
    let output = convert(&different);
    assert!(output.contains("Observe(closure);"), "{output}");
    assert!(output.contains("Callback_0005F6("), "{output}");
    assert!(output.contains("Callback_00124D("), "{output}");
}

#[test]
fn tail_switch_preserves_nested_loop_returns_and_non_tail_exits() {
    let text = "switch (key) { case 0: { if (flag) return; while (flag) { return; } return; } default: { return; } }";
    let mut body = parse_body(text).unwrap();
    super::cleanup::tail_switch(&mut body);
    let printed = print(&body);
    assert!(printed.contains("if (flag) break;"), "{printed}");
    assert!(printed.contains("while (flag)\n    {\n        return;") || printed.contains("return;"), "{printed}");
    assert!(!printed.contains("default:"), "{printed}");
    let mut body = parse_body(&format!("{text}\nAfter();")).unwrap();
    let original = body.clone();
    super::cleanup::tail_switch(&mut body);
    assert_eq!(original, body);
}

#[test]
fn hash_array_initializer_requires_a_complete_ordered_sequence() {
    let text = r#"Value values = new HashString[2]; Arrays.SetUInt32(values, 0, "main"); Arrays.SetUInt32(values, 1, "intro"); Use(values);"#;
    let mut body = parse_body(text).unwrap();
    super::cleanup::hash_array_initializers(&mut body);
    assert!(print(&body).contains(r#"HashString[] values = new HashString[] { "main", "intro" };"#));
    let mut bad = parse_body(&text.replace("values, 1,", "values, 0,")).unwrap();
    let original = bad.clone();
    super::cleanup::hash_array_initializers(&mut bad);
    assert_eq!(original, bad);
}

#[test]
fn reference_fallback_requires_a_full_width_test_and_private_scratch() {
    let text = "VmValue temp = default; VmValue a = Create(); temp = a; if (as_u64(a) == 0) { temp = Fallback(); } store_ref(self, 8, temp);";
    let mut body = parse_body(text).unwrap();
    super::fold::reference_fallbacks(&mut body, "self");
    assert_eq!(print(&body), "VmValue a = Create();\nstore_ref(self, 8, a ?? Fallback());");
    for text in [text.replace("as_u64", "as_u32"), format!("{text}\nEscape(temp);")] {
        let mut body = parse_body(&text).unwrap();
        let old = body.clone();
        super::fold::reference_fallbacks(&mut body, "self");
        assert_eq!(body, old);
    }
}

#[test]
fn forwarded_results_need_every_cell_in_order_and_single_use() {
    use super::listing::{Tables, VirtualInfo};
    let mut tables = Tables::default();
    tables.virtuals.insert("V.Get".into(), VirtualInfo { arity: 2, cells: 2, type_name: "Test".into(), slot: 0 });
    let text = "VmValues r = V.Get(self); VmValue a = r[0]; VmValue b = r[1]; N.Call(0, a, b, 1);";
    let mut body = parse_body(text).unwrap();
    super::fold::forwarded_results(&mut body, &tables);
    assert_eq!(print(&body), "Struct16 r = V.Get(self);\nN.Call(0, r, 1);");
    for text in [text.replace("a, b", "b, a"), format!("{text}\nEscape(r);")] {
        let mut body = parse_body(&text).unwrap();
        let old = body.clone();
        super::fold::forwarded_results(&mut body, &tables);
        assert_eq!(body, old);
    }
}

#[test]
fn embedded_names_include_recovered_helpers_and_allow_overrides() {
    use super::names::{Key, SourceNames};
    let mut names = SourceNames::builtin();
    let key = Key::InlinedSetter(0x07B28667DC773562, 0x10);
    assert_eq!(names.get(key), Some("SetSubstage"));
    assert_eq!(
        names.get(Key::InlinedSubscription(0x07B28667DC773562, 0x08D17348, 0x3B06B6)),
        Some("BuildSubscription")
    );
    assert!(names.insert_row("inlined-setter\t0x07B28667DC773562+0x10\tOverrideName\tR\ttest"));
    assert_eq!(names.get(key), Some("OverrideName"));
}

#[test]
fn opaque_scalar_calls_only_become_conditions_when_every_use_agrees() {
    use super::{convert_listing, listing, model::Model, SourceNames};
    use crate::roles::RoleIndex;
    let text = r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static VmValue func_000010(VmValue key)
    {
        if (as_u32(Natives.Test(key)) == 0) return 0;
        return 1;
    }
    [VmFunction(0x000020)]
    public static void func_000020(VmValue key)
    {
        if (as_u32(func_000010(key)) != 0) Work();
    }
    public static class Natives
    {
        public static VmValue Test(VmValue arg0) =>
            Vm.Native(0x0123456789ABCDEFUL, 0x00000001U, 1, arg0)[0];
    }
}
"#;
    let render = |text| {
        let listing = listing::split(text).unwrap();
        let roles = RoleIndex::default();
        let names = SourceNames::default();
        let model = Model::from_parts(0x12345678, vec![], vec![], &roles, &listing.functions, &names);
        convert_listing(listing, model).0
    };
    let output = render(text);
    assert!(output.contains("public static bool func_000010"), "{output}");
    assert!(output.contains("return Native.Test(key);"), "{output}");
    let mixed = text.replace("Work();", "Work(Natives.Test(key));");
    let output = render(&mixed);
    assert!(output.contains("if (Native.Test(key) == 0) return false;"), "{output}");
}

#[test]
fn capture_copies_keep_independent_values_and_drop_only_dead_destinations() {
    let text = "Values a = zero_slots(7); Intrinsics.copy_bytes(Vm.Address(a, 0), Vm.Address(capture, 0), 56);
                Values b = zero_slots(7); Intrinsics.copy_bytes(Vm.Address(b, 0), Vm.Address(capture, 0), 56);
                Use(a[0]);";
    let captures = std::collections::HashMap::from([("capture".to_string(), 56)]);
    let mut body = parse_body(text).unwrap();
    super::closures::capture_copies(&mut body, &captures);
    assert_eq!(print(&body), "Struct56 a = capture;\nUse(a[0]);");
    let mut body = parse_body(&text.replace("56);", "48);")).unwrap();
    let original = body.clone();
    super::closures::capture_copies(&mut body, &captures);
    assert_eq!(original, body);
}

#[test]
fn boxed_structs_require_verified_matching_layout_and_slot_order() {
    use super::{fold, listing, model::Model, SourceNames};
    use crate::roles::{RoleIndex, TypeId, TypeMetadata, TypeRef};
    let program = 0x9251454A;
    let ty = TypeMetadata {
        id: TypeId { program, index: 8 },
        name_hash: 0xB01EB2D7874CD49A,
        name_hash32: 0,
        parent: TypeRef::Builtin(1),
        size: 40,
        flags: 0,
        methods: vec![],
        interfaces: vec![],
    };
    let Some(text) = example_listing() else { return };
    let listing = listing::split(&text).unwrap();
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(program, vec![ty], vec![], &roles, &listing.functions, &names);
    let tables = listing::tables(&listing);
    let function = listing.functions.iter().find(|function| function.pc == 0xC71).unwrap();
    let mut body = parse_body(&function.body).unwrap();
    fold::boxed_structs(&mut body, &model, &tables, "self");
    assert_eq!(print(&body), "return new Type_B01EB2D7 { field_00 = self, field_08 = Globals_ThisProgram.Slot0 };");
    let mut body = parse_body(&function.body.replace("slot_0, slot_1,", "slot_1, slot_0,")).unwrap();
    let original = body.clone();
    fold::boxed_structs(&mut body, &model, &tables, "self");
    assert_eq!(original, body);
}

#[test]
fn nested_fields_require_one_covering_local_subclass() {
    use super::{listing, model::Model, rewrite, SourceNames};
    use crate::roles::{RoleIndex, TypeId, TypeMetadata, TypeRef};
    let program = 0x12345678;
    let id = |index| TypeId { program, index };
    let ty = |index, name_hash, parent, size| TypeMetadata {
        id: id(index),
        name_hash,
        name_hash32: 0,
        parent,
        size,
        flags: 0,
        methods: vec![],
        interfaces: vec![],
    };
    let types = vec![
        ty(0, 0xAAAAAAAA00000000, TypeRef::Builtin(0), 8),
        ty(1, 0xBBBBBBBB00000000, TypeRef::Script(id(0)), 24),
        ty(2, 0xCCCCCCCC00000000, TypeRef::Builtin(0), 8),
    ];
    let ambiguous = ty(3, 0xDDDDDDDD00000000, TypeRef::Script(id(0)), 24);
    let program_text = "public static class Program_12345678\n{\n    [VmFunction(0x000010)]\n    public static void func_000010(VmValue self)\n    {\n        Use(this.field_08.field_18);\n    }\n}\n";
    let listing = listing::split(program_text).unwrap();
    let roles = RoleIndex::default();
    let mut names = SourceNames::default();
    assert!(names.insert_row("field\t0xBBBBBBBB00000000+0x18\tservice\tR\ttest"));
    for extra in [false, true] {
        let mut types = types.clone();
        if extra {
            types.push(ambiguous.clone());
        }
        let mut model = Model::from_parts(program, types, vec![], &roles, &listing.functions, &names);
        let class = model.class_of(id(2)).unwrap();
        let label = model.label(id(0));
        model.classes[class].fields.entry(8).or_default().types.insert(label);
        let mut body = parse_body(&listing.functions[0].body).unwrap();
        rewrite::nested_field_names(&model, &mut body, class, &listing.functions[0], &rewrite::field_labels(&model));
        assert_eq!(print(&body), if extra { "Use(this.field_08.field_18);" } else { "Use(this.field_08.service);" });
    }
}

#[test]
fn a_label_keeps_its_empty_statement() {
    assert!(roundtrip("L_0010: ;").ends_with("\n;"));
    assert_eq!(super::syntax::roundtrip("L_0010: ;"), Ok(()));
}

#[test]
fn source_view_preserves_explicit_local_narrowing_and_formats_hash_inputs() {
    use super::{convert_listing, listing, model::Model, SourceNames};
    use crate::roles::RoleIndex;
    let text = r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static void func_000010(VmValue x)
    {
        VmValue result = default;
        result = (int)x;
        Consume(result);
        Natives.Vehicle(0x3658E4C3U);
        Natives.Other(0x3658E4C3U);
        switch (as_u32(x))
        {
            case Hashes.main:
                break;
            case 0x3658E4C3U:
                break;
        }
    }
    public static class Hashes
    {
        public const uint main = 0x27EB33D7U; // hash-matched name "main"
    }
    public static class Natives
    {
        public static void Vehicle(VmValue arg0) =>
            Vm.Native(0xEB4FCC8E8A932C82UL, 0x00000001U, 0, arg0);
        public static void Other(VmValue arg0) =>
            Vm.Native(0x0000000000000001UL, 0x00000002U, 0, arg0);
    }
}
"#;
    let listing = listing::split(text).unwrap();
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(0x12345678, vec![], vec![], &roles, &listing.functions, &names);
    let output = convert_listing(listing, model).0;
    assert!(output.contains("int result = (int)x;"), "{output}");
    assert!(output.contains("Native.Vehicle(Hash(0x3658E4C3));"), "{output}");
    assert!(output.contains("Native.Other(0x3658E4C3);"), "{output}");
    assert!(output.contains("case Hash(0x3658E4C3):"), "{output}");
}

#[test]
fn generated_fallthrough_throw_is_a_readable_statement() {
    let text = r#"throw new InvalidOperationException("Unexpected bytecode fallthrough.");"#;
    assert_eq!(roundtrip(text), text);
    assert!(!super::has_raw(&parse_body(text).unwrap()));
}

#[test]
fn an_opaque_statement_keeps_its_surrounding_vm_locals_and_pc() {
    use super::{convert_listing, listing, model::Model, SourceNames};
    use crate::roles::RoleIndex;
    let text = r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static void func_000010(VmValue x)
    {
        VmValue v_000010_0 = x;
        Unsupported(v_000010_0 => x);
    }
}
"#;
    let listing = listing::split(text).unwrap();
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(0x12345678, vec![], vec![], &roles, &listing.functions, &names);
    let (output, stats) = convert_listing(listing, model);
    assert_eq!(stats.partial, 1);
    assert!(output.contains("func_000010(VmValue x) // 0x000010"), "{output}");
    assert!(output.contains("VmValue v_000010_0 = x;"), "{output}");
    assert!(output.contains("Unsupported(v_000010_0 => x);"), "{output}");
}

#[test]
fn private_parameter_names_qualify_the_destination_field() {
    use super::{
        listing,
        model::{Model, Role},
        signatures::Hints,
        typing, SourceNames,
    };
    use crate::roles::{RoleIndex, TypeId, TypeMetadata, TypeRef};
    let program = 0x12345678;
    let ty = TypeMetadata {
        id: TypeId { program, index: 0 },
        name_hash: 0xAAAAAAAA00000000,
        name_hash32: 0,
        parent: TypeRef::Builtin(0),
        size: 8,
        flags: 0,
        methods: vec![],
        interfaces: vec![],
    };
    let text = "public static class Program_12345678\n{\n    [VmFunction(0x000010)]\n    public static void func_000010(VmValue self, VmValue arg1)\n    {\n        Use(current);\n        current = arg1;\n    }\n}\n";
    let listing = listing::split(text).unwrap();
    let roles = RoleIndex::default();
    let mut names = SourceNames::default();
    assert!(names.insert_row("field\t0xAAAAAAAA00000000+0x08\tcurrent\tR\ttest"));
    let mut model = Model::from_parts(program, vec![ty], vec![], &roles, &listing.functions, &names);
    model.classes[0].fields.entry(8).or_default().widths.insert(listing::Width::W32);
    model.methods[0].class = Some(0);
    model.methods[0].role = Role::Instance;
    let function = &listing.functions[0];
    let mut body = parse_body(&function.body).unwrap();
    let mut hints = Hints::default();
    typing::name_private_parameters(&model, function, 0, &mut body, &mut hints);
    assert_eq!(print(&body), "Use(this.current);\nthis.current = current;");
    assert_eq!(hints.parameters.get(&(0, "arg1".to_string())).map(String::as_str), Some("int"));
    let mut body = parse_body(&format!("Value current = default;\n{}", function.body)).unwrap();
    let original = body.clone();
    typing::name_private_parameters(&model, function, 0, &mut body, &mut Hints::default());
    assert_eq!(original, body);
}

#[test]
fn packed_option_labels_are_arguments_and_their_values_are_visited() {
    let text = "Natives.Guessed_SET_MISSION_SECTION(Hashes.combat, PackedOptions7(option6: penalty));";
    let body = parse_body(text).unwrap();
    let uses = super::fold::name_uses(&body);
    assert_eq!(uses.get("penalty"), Some(&1));
    assert!(!uses.contains_key("option6"));
    assert!(!super::has_raw(&body));
    assert_eq!(print(&body), text);
}

#[test]
fn address_index_includes_nested_storage_but_excludes_plain_reads() {
    let body = parse_body("F(ref x[i], out output); F(Vm.Address(y[j], offset), safe); z = value;").unwrap();
    let actual = super::cleanup::addressed_names(&body);
    let expected = ["x", "i", "output", "y", "j", "offset", "z"].into_iter().map(str::to_string).collect();
    assert_eq!(actual, expected);
}

#[test]
fn storage_copy_respects_width_and_indexed_escapes() {
    let listing = super::listing::Listing::default();
    let helpers = super::storage::Helpers::new(&listing);
    let text = "Values cells = zero_slots(2);\nIntrinsics.copy_bytes(Vm.Address(cells, 0), source(), 16);\nUse(cells[0], cells[1]);";
    let mut body = parse_body(text).unwrap();
    helpers.rewrite(&mut body);
    assert_eq!(print(&body), "Struct16 cells = ReadStruct<Struct16>(source());\nUse(cells[0], cells[1]);");

    for changed in [
        text.replace("source(), 16", "source(), 8"),
        text.replace("cells[1]", "cells[2]"),
        text.replace("cells[1]", "ref cells[1]"),
        text.replace("cells[1]", "cells"),
    ] {
        let mut body = parse_body(&changed).unwrap();
        let baseline = body.clone();
        helpers.rewrite(&mut body);
        assert_eq!(body, baseline);
    }
}

#[test]
fn scratch_factory_keeps_the_header_projection_and_all_other_uses() {
    let text = "var prefix = new FixedBuffers.Buffer32(storage, 2);\n        var output = new FixedBuffers.Buffer160(storage, 6);\n        var workspace = new FixedBuffers.Scratch32(new Value[16384], 1, 0);\n        prefix.CopyFrom(output, workspace);\n        workspace.SlotAsHeader = prefix.Cell0;\n        if (workspace.SlotAsHeaderFactoryKind == 4) { workspace.SlotAsFactory = new A(); }\n        else { workspace.SlotAsFactory = new B(); }\n        return workspace.SlotAsFactory;";
    let mut body = parse_body(text).unwrap();
    super::fixed::lower(&mut body, &["FixedBuffers".to_string()]);
    let rendered = print(&body);
    assert!(rendered.contains("WriteStruct(prefix.Address, ReadStruct<Struct32>(output.Address));"), "{rendered}");
    assert!(rendered.contains("Value factory = HighInt32(scratchValue) == 4 ? new A() : new B();"), "{rendered}");
    assert!(rendered.contains("return factory;"), "{rendered}");
    for changed in [
        text.replace("16384], 1, 0", "16384], 1, 1"),
        text.replace("return workspace.SlotAsFactory;", "return Consume(workspace, workspace.SlotAsFactory);"),
    ] {
        let mut body = parse_body(&changed).unwrap();
        let original = body.clone();
        super::fixed::lower(&mut body, &["FixedBuffers".to_string()]);
        assert_eq!(body, original);
    }
}

#[test]
fn aggregate_struct_keeps_narrow_tag_and_explicit_tail_initialization() {
    let text = "var record = new AggregateValues.Record48(new Value[20], 0);\n        record.TagBits = input;\nrecord.Construct();\nreturn record.ToValues();";
    let mut body = parse_body(text).unwrap();
    super::aggregate::lower(&mut body, &["AggregateValues".into()]);
    assert_eq!(
        print(&body),
        "Struct48 record = default;\nrecord.tagBits = input;\nrecord.tagBits = (uint)record.tagBits;\nrecord.tailBits = 0;\nreturn record;"
    );
    let mut body =
        parse_body(&text.replace("record.Construct();", "Consume(record.Address);\nrecord.Construct();")).unwrap();
    let original = body.clone();
    super::aggregate::lower(&mut body, &["AggregateValues".into()]);
    assert_eq!(body, original);
}

#[test]
fn derived_names_keep_object_nouns_and_predicate_polarity() {
    use super::derived::producer;
    assert_eq!(producer("Native.GET_SCRIPT_NAMED_VEHICLE", false).as_deref(), Some("vehicle"));
    assert_eq!(producer("x.GetX", false).as_deref(), Some("x"));
    assert_eq!(producer("Native.CREATE_ANIM_SCENE", false).as_deref(), Some("animScene"));
    assert_eq!(producer("x.IsDisplaying", true).as_deref(), Some("isDisplaying"));
    assert_eq!(producer("Native.DOES_ENTITY_EXIST", true).as_deref(), Some("doesEntityExist"));
    assert_eq!(producer("x.IsDisplaying", false), None);
    assert_eq!(producer("Native.sub_02345678", false), None);
}

#[test]
fn empty_block_cleanup_retains_memory_reads_and_effectful_conditions() {
    let mut body =
        parse_body("if (as_u32(flag) != 0) { }\nif (Predicate()) { }\nif (flag != 0) { _ = view.Member; }").unwrap();
    super::cleanup::drop_empty_original(&mut body);
    let text = print(&body);
    assert!(!text.contains("as_u32"), "{text}");
    assert!(text.contains("if (Predicate())"), "{text}");
    assert!(text.contains("_ = view.Member;"), "{text}");
}

#[test]
fn bitwise_cast_cleanup_keeps_width_where_it_can_change_the_result() {
    for (text, expected) in [
        ("as_u64(a) | as_u64(b)", "a | b"),
        ("as_u64(a) & ~as_u64(b)", "a & ~b"),
        ("(ulong)a | (ulong)b", "(ulong)a | (ulong)b"),
        ("((uint)x & 4) == 4", "(x & 4) == 4"),
        ("((uint)x & 4) > 4", "((uint)x & 4) > 4"),
        ("((uint)x & 0x100000000) == 0", "((uint)x & 0x100000000) == 0"),
    ] {
        let mut expr = parse_expression(text).unwrap();
        expr.walk_mut(&mut super::cleanup::full_width_bitwise);
        expr.walk_mut(&mut super::cleanup::simplify);
        assert_eq!(print_expr(&expr), expected);
    }
}

#[test]
fn concrete_interface_slot_keeps_its_body_and_address() {
    use crate::roles::{FunctionId, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};

    use super::{convert_listing, listing, model::Model, SourceNames};

    let program = 0x12345678;
    let ty = TypeMetadata {
        id: TypeId { program, index: 0 },
        name_hash: 0xABCDEF0000000000,
        name_hash32: 0,
        parent: TypeRef::None,
        size: 0,
        flags: 0,
        methods: vec![MethodHandle { raw: 0, target: Some(FunctionId { program, pc: 0x10 }), import: 0, flags: 0 }],
        interfaces: vec![],
    };
    let text = "public static class Program_Test\n{\n    [VmFunction(0x000010)]\n    public static VmValue Virtual0_Type0_000010(VmValue self)\n    {\n        return 7U;\n    }\n}\n";
    let listing = listing::split(text).unwrap();
    let roles = RoleIndex::default();
    let names = SourceNames::default();
    let model = Model::from_parts(program, vec![ty], vec![], &roles, &listing.functions, &names);
    let (output, stats) = convert_listing(listing, model);
    assert_eq!(stats.converted, 1);
    assert!(output.contains("interface Interface_ABCDEF00"), "{output}");
    assert!(output.contains("Slot0()") && output.contains("// 0x000010") && output.contains("return 7;"), "{output}");
}

#[test]
fn stable_aliases_preserve_snapshots_of_rebound_locals_and_fields() {
    use super::listing::{Function, Param};
    let function = Function {
        pc: 0x12,
        comments: vec![],
        name: "Example".into(),
        ret: "void".into(),
        params: vec![Param { ty: "VmValue".into(), name: "arg0".into() }],
        lines: vec![],
        body: String::new(),
    };
    let mut body = parse_body(
        "Value copy = arg0;\nValue capture1 = this;\nValue fieldSnapshot = field_08;\n         Change();\nUse(copy, capture1, fieldSnapshot);\n_ = capture1;\n_ = this.field_08;"
    ).unwrap();
    super::cleanup::stable_aliases(&mut body, &function, true);
    assert_eq!(
        print(&body),
        "Value fieldSnapshot = field_08;\nChange();\nUse(arg0, this, fieldSnapshot);\n_ = this.field_08;"
    );

    let mut body = parse_body("Value copy = arg0;\narg0 = 7;\nUse(copy);").unwrap();
    super::cleanup::stable_aliases(&mut body, &function, false);
    assert_eq!(print(&body), "Value copy = arg0;\narg0 = 7;\nUse(copy);");
}

#[test]
fn bounded_arguments_keep_literal_frame_cells_and_reject_escape_or_crossing() {
    use crate::lower::modref::Use;
    let mut body = parse_body(
        "VmValue[] frame = new VmValue[4];\n         Bounded(Vm.Address(frame, 1));\nCrossing(Vm.Address(frame, 1));\n         Unknown(Vm.Address(frame, 2));\nBounded(Vm.Address(frame, 4));"
    ).unwrap();
    super::fold::bounded_frame_arguments(&mut body, &|callee, _, _| match callee {
        "Bounded" => Some(Use::Bounded { lo: 0, hi: 4, reads: false, writes: true }),
        "Crossing" => Some(Use::Bounded { lo: 0, hi: 9, reads: true, writes: false }),
        _ => None,
    });
    let output = print(&body);
    assert!(output.contains("Bounded(ref frame[1]);"), "{output}");
    assert!(output.contains("Crossing(Vm.Address(frame, 1));"), "{output}");
    assert!(output.contains("Unknown(Vm.Address(frame, 2));"), "{output}");
    assert!(output.contains("Bounded(Vm.Address(frame, 4));"), "{output}");
}

#[test]
fn table_parameter_names_must_be_a_final_unambiguous_suffix() {
    use super::names::{Key, Names};
    let mut table = super::SourceNames::default();
    assert!(table.insert_row("function\t0x00000001:0x2\tUse\tR\tAnalysed. params: entity, count"));
    let key = Key::Function(1, 2);
    assert_eq!(Names::new(&table).parameters(key).unwrap(), ["entity", "count"]);
    assert!(table.insert_row("function\t0x00000001:0x2\tUse\tR\tparams: entity Further review."));
    assert_eq!(Names::new(&table).parameters(key), None);
}

#[test]
fn typed_calls_and_table_parameters_name_only_the_bound_variables() {
    use super::{listing, model::Model};
    use crate::roles::RoleIndex;

    let listing = listing::split(
        r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static VmValue func_000010(int count)
    {
        return (int)Consume(count);
    }

    [VmFunction(0x000020)]
    public static void func_000020(VmValue arg0)
    {
        VmValue result = func_000010(arg0);
        Use(result);
    }
}
"#,
    )
    .unwrap();
    let mut names = super::SourceNames::default();
    assert!(names.insert_row("function\t0x12345678:0x10\tMeasure\tR\tFixture. params: limit"));
    let roles = RoleIndex::default();
    let model = Model::from_parts(0x12345678, vec![], vec![], &roles, &listing.functions, &names);
    let (output, stats) = super::convert_listing(listing, model);
    assert_eq!(stats.converted, 2);
    assert!(output.contains("int Measure(int limit)"), "{output}");
    assert!(output.contains("return (int)Consume(limit);"), "{output}");
    assert!(output.contains("void func_000020(int arg0)"), "{output}");
    assert!(output.contains("int result = Measure(arg0);"), "{output}");
}

/// The generated listing of script fd0d11eb4a548c30, which is not distributed with the
/// repository. Tests that need it return early when `examples/` does not hold it.
fn example_listing() -> Option<String> {
    std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/script-fd0d11eb4a548c30.cs")).ok()
}

#[test]
fn verified_type_and_program_names_preserve_the_owner_and_pc() {
    use super::{convert_listing, listing, model::Model, SourceNames};
    use crate::roles::{FunctionId, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};
    let text = r#"
public static class Program_9571600D
{
    [VmFunction(0x000010)]
    public static void func_000010(VmValue self)
    {
        Program_0206057F.func_001234(self);
        Use(Hashes.AddIconVisible, 0xEC71135E530E622FUL);
    }

    private static class Hashes
    {
        public const uint AddIconVisible = 0x724AAA9FU; // hash-matched name "AddIconVisible" (case-sensitive JOAAT)
    }
}
"#;
    let roles = RoleIndex::default();
    let mut names = SourceNames::default();
    assert!(names.insert_row("type\t0x01B04268E11CB637\tInferredCarwash\tA\tfixture"));
    let parsed = listing::split(text).unwrap();
    let owner = TypeId { program: 0x9571600D, index: 0 };
    let carwash = TypeMetadata {
        id: owner,
        name_hash: 0x01B04268E11CB637,
        name_hash32: 0xA07754DA,
        parent: TypeRef::Builtin(0),
        size: 304,
        flags: 0,
        methods: vec![MethodHandle {
            raw: 0x10,
            target: Some(FunctionId { program: owner.program, pc: 0x10 }),
            import: 0,
            flags: 0,
        }],
        interfaces: vec![],
    };
    let model = Model::from_parts(owner.program, vec![carwash], vec![], &roles, &parsed.functions, &names);
    let output = convert_listing(parsed, model).0;
    for expected in [
        "namespace CompoundFinalChapterCarWash;",
        "// Verified type: RSGS.Story000.CompoundFinalChapterCarWash.CarWash",
        "class CarWash",
        "Program_Americas_WorldEvents_OpenWorld.func_001234(this);",
        r#"Use("AddIconVisible", Murmur64("AmbientObjectiveId"));"#,
        "// 0x000010",
    ] {
        assert!(output.contains(expected), "missing {expected:?} in {output}");
    }
    assert!(!output.contains("InferredCarwash"), "{output}");
}

#[test]
fn imported_field_and_renamed_parameter_keep_distinct_receivers() {
    use super::{convert_listing, listing, model::Model, SourceNames};
    use crate::roles::{FunctionId, Metadata, MethodHandle, RoleIndex, TypeId, TypeMetadata, TypeRef};

    let text = r#"
public static class Program_12345678
{
    [VmFunction(0x000010)]
    public static void func_000010(VmValue self, VmValue arg1)
    {
        Observe(load_i32(self.U64_A0, 0x1C), load_i32(arg1, 0x1C));
    }
}
"#;
    let parsed = listing::split(text).unwrap();
    let owner = TypeId { program: 0x12345678, index: 0 };
    let base = TypeId { program: 0x11111111, index: 0 };
    let method =
        MethodHandle { raw: 0x10, target: Some(FunctionId { program: owner.program, pc: 0x10 }), import: 0, flags: 0 };
    let inherited = TypeMetadata {
        id: base,
        name_hash: 0xAAAAAAAA00000000,
        name_hash32: 0,
        parent: TypeRef::Builtin(0),
        size: 0xA0,
        flags: 0,
        methods: vec![MethodHandle { target: None, ..method }],
        interfaces: vec![],
    };
    let local = TypeMetadata {
        id: owner,
        name_hash: 0xBBBBBBBB00000000,
        parent: TypeRef::Script(base),
        methods: vec![method],
        ..inherited.clone()
    };
    let roles = RoleIndex::new([Metadata { program: base.program, main_pc: None, types: vec![inherited] }]);
    let mut names = SourceNames::default();
    assert!(names.insert_row("field\t0xAAAAAAAA00000000+0xA0\tcompoundConfig\tR\ttest"));
    assert!(names
        .insert_row("method\t0xAAAAAAAA00000000#0\tRegisterCompoundComponents\tR\ttest. params: registrationConfig"));
    let model = Model::from_parts(owner.program, vec![local], vec![], &roles, &parsed.functions, &names);
    let output = convert_listing(parsed, model).0;
    assert!(output.contains("RegisterCompoundComponents(Value registrationConfig)"), "{output}");
    assert!(output.contains("Observe(this.compoundConfig.field_1C, registrationConfig.field_1C);"), "{output}");
}
