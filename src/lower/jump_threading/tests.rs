use super::*;

fn lines(text: &str) -> Vec<String> {
    text.lines().map(str::to_owned).collect()
}

fn body(text: &str) -> String {
    format!("public static VmValue f(VmValue arg0, VmValue arg1)\n{{\n{text}\n}}")
}

fn with(text: &str, mode: Threading) -> String {
    run(lines(&body(text)), mode, None).0.join("\n")
}

fn plain(text: &str) -> String {
    with(text, Threading::None)
}

fn model(text: &str) -> Model {
    Model::new(&lines(&body(text))).unwrap()
}

#[test]
fn purity_is_a_whitelist_that_holds_in_checked_and_unchecked_builds() {
    let m = model("VmValue a = default;\nVmValue b = default;\nref VmValue c = ref a;");
    for text in [
        "(ulong)as_u32(Hashes.key)",
        "(as_i32(a) == as_i32(0xE7EF6335U) ? 1U : 0U)",
        "unchecked(as_u64(a) + as_u64(b))",
        "unchecked((long)as_i32(a))",
        "unchecked((uint)as_u64(a))",
        "as_u32(a) != 0 && as_i32(b) < -1",
        "0x3F800000U /* 1.0f bits */",
        "unchecked(~as_u64(a) << 3)",
    ] {
        assert!(pure(text, &m).is_some(), "{text}");
    }
    for text in [
        "as_u64(a) + as_u64(b)",
        "as_i32(a) - 1",
        "(uint)as_u64(a)",
        "(ulong)as_i32(a)",
        "unchecked(as_i32(a) / as_i32(b))",
        "unchecked(as_i32(a) % 2)",
        "load_u64(a, 0x8)",
        "Natives.Get(a)",
        "a.Bits",
        "values[0]",
        "byte_offset(a, 0x10)",
        "Vm.Address(stack, 1)",
        "\"text\"",
        "a = b",
        "unknownName",
        "unchecked(as_u32(a)",
    ] {
        assert!(pure(text, &m).is_none(), "{text}");
    }
    assert_eq!(pure("unchecked(as_u64(a) | as_u64(b))", &m).unwrap().len(), 2);
}

#[test]
fn forwards_parked_constants_and_single_use_values_into_vm_value_destinations() {
    let output = plain(
        "VmValue slot_0 = default;\nVmValue slot_1 = default;\nslot_0 = (ulong)as_u32(Hashes.key);\nVmValue v_000010_0 = Natives.Defined(slot_0, 3);\nslot_1 = (ulong)as_u32(arg1);\nVm.Script(0x10U, 0x20, 0, arg0, slot_1); // func\nstore_i32(arg0, 0x8, slot_0);\nreturn Vm.Native(0x1UL, 0x2U, 1, slot_0)[0];",
    );
    assert!(output.contains("Natives.Defined((ulong)as_u32(Hashes.key), 3);"), "{output}");
    assert!(output.contains("store_i32(arg0, 0x8, (ulong)as_u32(Hashes.key));"), "{output}");
    assert!(output.contains("Vm.Native(0x1UL, 0x2U, 1, (ulong)as_u32(Hashes.key))[0]"), "{output}");
    assert!(output.contains("Vm.Script(0x10U, 0x20, 0, arg0, (ulong)as_u32(arg1)); // func"), "{output}");
    assert!(!output.contains("slot_"), "{output}");
}

#[test]
fn forwarding_respects_destination_types_operand_changes_and_temporaries() {
    // Not a VmValue destination: an offset parameter, a bare condition, a return.
    let source = "VmValue slot_0 = default;\nslot_0 = (ulong)as_u32(Hashes.key);\nNatives.Touch(load_u64(arg0, slot_0));\nif (slot_0) goto L_1;\nL_1:\nreturn slot_0;";
    assert_eq!(plain(source), body(source));
    // The operand changes between the definition and the use.
    let changed = plain("VmValue slot_0 = default;\nslot_0 = (ulong)as_u32(arg0);\narg0 = Natives.Get(arg1);\nNatives.Touch(slot_0);\nreturn arg0;");
    assert!(
        changed.contains("slot_0 = (ulong)as_u32(arg0);") && changed.contains("Natives.Touch(slot_0);"),
        "{changed}"
    );
    // Two uses of a non-constant expression keep the local.
    let twice = plain("VmValue slot_0 = default;\nslot_0 = (ulong)as_u32(arg0);\nNatives.Touch(slot_0);\nNatives.Touch(slot_0);\nreturn 0;");
    assert_eq!(twice.matches("Natives.Touch(slot_0);").count(), 2, "{twice}");
    // Generated temporaries belong to expr_prop.
    let temporary = plain("VmValue v_000010_0 = (ulong)as_u32(arg0);\nNatives.Touch(v_000010_0);\nreturn 0;");
    assert!(temporary.contains("Natives.Touch(v_000010_0);"), "{temporary}");
    // A definition on only one path is not forwarded past the join.
    let joined = plain("VmValue slot_0 = default;\nslot_0 = 5;\nif (as_u32(arg0) == 0) goto L_1;\nslot_0 = (ulong)as_u32(arg1);\nL_1:\nNatives.Touch(slot_0);\nreturn 0;");
    assert!(joined.contains("Natives.Touch(slot_0);"), "{joined}");
    // A low-32-bit reader drops a widening round trip.
    let low = plain("VmValue slot_0 = default;\nslot_0 = (ulong)as_u32(arg0);\nVmValue v_000010_0 = (as_i32(slot_0) == as_i32(7) ? 1U : 0U);\nreturn v_000010_0;");
    assert!(low.contains("(as_i32(arg0) == as_i32(7) ? 1U : 0U)"), "{low}");
    assert_eq!(low_bits_operand("(ulong)as_u32(a) | as_u32(b)"), None);
    assert_eq!(low_bits_operand("(long)as_i32(f(a))"), Some("f(a)"));
}

#[test]
fn removes_only_stores_that_no_path_can_read() {
    let output = plain("VmValue slot_0 = default;\nVmValue slot_1 = default;\nslot_0 = unchecked(as_u64(arg0) | as_u64(arg1));\nslot_1 = Natives.Get(arg0);\nslot_0 = 3;\nNatives.Touch(slot_0);\nreturn 0;");
    assert!(!output.contains("unchecked(as_u64(arg0) | as_u64(arg1))"), "{output}");
    // The call survives as a discard written by copy_prop; the forwarded literal needs no local.
    assert!(output.contains("_ = Natives.Get(arg0);") && output.contains("Natives.Touch(3);"), "{output}");
    // A store read on one path stays.
    let read = plain("VmValue slot_0 = default;\nslot_0 = unchecked(as_u64(arg0) | as_u64(arg1));\nif (as_u32(arg0) == 0) goto L_1;\nslot_0 = Natives.Get(arg1);\nL_1:\nNatives.Touch(slot_0);\nreturn 0;");
    assert!(read.contains("slot_0 = unchecked(as_u64(arg0) | as_u64(arg1));"), "{read}");
    // A pure chain feeding only a dead store disappears with it.
    let chain = plain("VmValue slot_0 = default;\nVmValue slot_1 = default;\nslot_0 = unchecked(as_u64(arg0) | as_u64(arg1));\nslot_1 = unchecked(as_u64(slot_0) & as_u64(arg1));\nslot_1 = unchecked(as_u64(slot_0) ^ as_u64(arg1));\nreturn 0;");
    assert!(!chain.contains("slot_"), "{chain}");
}

const CELLS: &str =
    "VmValue[] stack = new VmValue[4];\nref VmValue slot_0 = ref stack[0];\nref VmValue slot_1 = ref stack[1];\n";

#[test]
fn array_cell_stores_die_only_when_overwritten_before_any_observer() {
    let run_cells = |text: &str| plain(&format!("{CELLS}{text}"));
    // Overwritten with only pure statements between.
    let dead = run_cells("slot_0 = arg0;\nslot_1 = Vm.Address(stack, 2 - 1);\nVmValue v_000010_0 = (ulong)as_u32(arg1);\nslot_0 = v_000010_0;\nslot_1 = 0;\nNatives.Touch(arg0);\nreturn 0;");
    assert!(!dead.contains("slot_0 = arg0;") && !dead.contains("Vm.Address(stack, 2 - 1)"), "{dead}");
    assert!(dead.contains("slot_0 = v_000010_0;") && dead.contains("slot_1 = 0;"), "{dead}");
    // Every statement that can touch memory observes the store.
    for observer in [
        "Natives.Touch(arg1);",
        "v_000020_0 = load_u64(arg1, 0x0);",
        "store_i32(arg1, 0x0, 5);",
        "Array.Copy(stack, 0, stack, 2, 1);",
        "v_000020_0 = stack[0];",
        "v_000020_0 = byte_offset(arg1, 0x8);",
        "arg1 = unchecked(as_u64(arg1) / as_u64(arg0));",
    ] {
        let text = format!("VmValue v_000020_0 = default;\nslot_0 = arg0;\n{observer}\nslot_0 = 1;\nL_9:\nNatives.Touch(v_000020_0);\nreturn 0;");
        assert!(run_cells(&text).contains("slot_0 = arg0;"), "{observer}");
    }
    // The last store before the function ends, and a store overwritten on one path only, stay.
    assert!(run_cells("slot_0 = arg0;\nreturn 0;").contains("slot_0 = arg0;"));
    let one_path = run_cells(
        "slot_0 = arg0;\nif (as_u32(arg1) == 0) goto L_1;\nslot_0 = 1;\nL_1:\nNatives.Touch(arg0);\nreturn 0;",
    );
    assert!(one_path.contains("slot_0 = arg0;"), "{one_path}");
    // Two names for one cell, or a reference of unknown origin, make every store observable.
    let shared = plain("VmValue[] stack = new VmValue[4];\nref VmValue slot_0 = ref stack[0];\nref VmValue other = ref stack[0];\nslot_0 = arg0;\nslot_0 = 1;\nNatives.Touch(other);\nreturn 0;");
    assert!(shared.contains("slot_0 = arg0;"), "{shared}");
    let unknown = plain("VmValue[] stack = new VmValue[4];\nref VmValue slot_0 = ref stack[0];\nref VmValue other = ref Find(arg1);\nslot_0 = arg0;\nVmValue v_000010_0 = other;\nslot_0 = 1;\nNatives.Touch(v_000010_0);\nreturn 0;");
    assert!(unknown.contains("slot_0 = arg0;"), "{unknown}");
    // A dead store of a result keeps the evaluation.
    let discard = run_cells("slot_0 = Natives.Get(arg0);\nslot_0 = 1;\nNatives.Touch(arg0);\nreturn 0;");
    assert!(discard.contains("_ = Natives.Get(arg0);") && !discard.contains("slot_0 = Natives"), "{discard}");
}

#[test]
fn splits_a_reused_local_into_one_variable_per_value() {
    let output = plain("VmValue slot_0 = default;\nslot_0 = Natives.Get(arg0);\nNatives.Touch(slot_0);\nNatives.Touch(slot_0);\nslot_0 = Natives.Get(arg1);\nNatives.Touch(slot_0);\nNatives.Touch(slot_0);\nreturn 0;");
    assert!(output.contains("VmValue slot_0_v2 = default;"), "{output}");
    assert!(
        output.contains("slot_0_v2 = Natives.Get(arg1);\nNatives.Touch(slot_0_v2);\nNatives.Touch(slot_0_v2);"),
        "{output}"
    );
    assert!(output.contains("slot_0 = Natives.Get(arg0);\nNatives.Touch(slot_0);"), "{output}");
    // Values that meet at a join, a loop-carried value and a ref argument stay one variable.
    for kept in [
        "VmValue slot_0 = default;\nslot_0 = Natives.Get(arg0);\nif (as_u32(arg1) == 0) goto L_1;\nslot_0 = Natives.Get(arg1);\nL_1:\nNatives.Touch(slot_0);\nNatives.Touch(slot_0);\nreturn 0;",
        "VmValue slot_0 = default;\nslot_0 = Natives.Get(arg0);\nL_1:\nNatives.Touch(slot_0);\nslot_0 = Natives.Get(slot_0);\nif (as_u32(slot_0) != 0) goto L_1;\nreturn slot_0;",
        "VmValue slot_0 = default;\nslot_0 = Natives.Get(arg0);\nNatives.Fill(ref slot_0);\nslot_0 = Natives.Get(arg1);\nNatives.Fill(ref slot_0);\nreturn slot_0;",
    ] {
        assert!(!plain(kept).contains("_v2"), "{kept}");
    }
    // A name already in use is not taken.
    let taken = plain("VmValue slot_0 = default;\nVmValue slot_0_v2 = Natives.Get(1);\nslot_0 = Natives.Get(arg0);\nNatives.Touch(slot_0);\nNatives.Touch(slot_0);\nslot_0 = Natives.Get(arg1);\nNatives.Touch(slot_0);\nNatives.Touch(slot_0);\nreturn slot_0_v2;");
    assert!(taken.contains("VmValue slot_0_v3 = default;"), "{taken}");
}

#[test]
fn evaluates_tests_with_the_width_and_sign_the_helpers_have() {
    let test = |condition: &str, bits: u64| evaluate_test(&[], condition, "v", bits);
    assert_eq!(test("as_u32(v) == 0", 0x1_0000_0000), Some(true));
    assert_eq!(test("as_u64(v) == 0", 0x1_0000_0000), Some(false));
    assert_eq!(test("as_i32(v) < 0", 0xFFFF_FFFF), Some(true));
    assert_eq!(test("as_u32(v) < 0", 0xFFFF_FFFF), Some(false));
    assert_eq!(test("as_i32(v) == as_i32(0xFFFFFFFFU)", u64::MAX), Some(true));
    assert_eq!(test("as_i64(v) == -1", u64::MAX), Some(true));
    assert_eq!(test("as_u32((as_i32(v) == as_i32(0) ? 1U : 0U)) == 0", 0), Some(false));
    assert_eq!(test("!(as_u32(v) != 0) || as_i32(v) > 5", 3), Some(false));
    assert_eq!(test("as_u32((ulong)as_u32(v)) == 7", 0xF_0000_0007), Some(true));
    // Outside the subset: no decision.
    for condition in
        ["as_u32(v) + 1 == 2", "v == 0", "as_u32(w) == 0", "as_f32(v) == 0", "as_u32((ulong)as_i32(v)) == 0"]
    {
        assert_eq!(test(condition, 1), None, "{condition}");
    }
    let temporaries = vec![("v_000010_0".to_owned(), "(as_i32(v) == as_i32(0) ? 1U : 0U)".to_owned())];
    assert_eq!(evaluate_test(&temporaries, "as_u32(v_000010_0) != 0", "v", 0), Some(true));
    assert_eq!(evaluate_test(&temporaries, "as_u32(v_000010_0) != 0", "v", 9), Some(false));
}

const MATERIALIZED: &str = "VmValue slot_0 = default;\nVmValue v_000010_0 = Natives.Get(arg0);\nif (as_u32(v_000010_0) != 0) goto L_000020;\nslot_0 = 0;\ngoto L_000030;\nL_000020:\nslot_0 = 1;\nL_000030:\nVmValue v_000030_0 = (as_i32(slot_0) == as_i32(0) ? 1U : 0U);\nif (as_u32(v_000030_0) != 0) goto L_000040;\nreturn 1;\nL_000040:\nreturn 0;";

#[test]
fn threads_a_materialized_boolean_and_removes_the_test() {
    let output = with(MATERIALIZED, Threading::All);
    assert!(!output.contains("slot_0") && !output.contains("v_000030_0"), "{output}");
    assert!(
        output.contains(
            "if (as_u32(v_000010_0) != 0) goto L_000020;\ngoto L_000040;\nL_000020:\nreturn 1;\nL_000040:\nreturn 0;"
        ),
        "{output}"
    );
    assert_eq!(output, with(MATERIALIZED, Threading::Complete));
    assert!(plain(MATERIALIZED).contains("slot_0 = 1;"));
}

#[test]
fn threading_needs_a_known_literal_a_dying_test_block_and_plain_jumps() {
    // One way in has an unknown value: threaded only in the mode that allows a partial result.
    let partial = MATERIALIZED.replace("slot_0 = 1;", "slot_0 = Natives.Get(arg1);");
    let all = with(&partial, Threading::All);
    assert!(all.contains("goto L_000040;\nL_000020:\nslot_0 = Natives.Get(arg1);\nVmValue v_000030_0 ="), "{all}");
    assert_eq!(with(&partial, Threading::Complete), plain(&partial));
    // The temporary is read after the block.
    let escaping = MATERIALIZED.replace("return 0;", "return v_000030_0;");
    assert_eq!(with(&escaping, Threading::All), plain(&escaping));
    // The label is the target of something that is not a plain jump.
    let table = MATERIALIZED.replace("return 1;", "switch (as_u32(arg1))\n{\ncase 1U: goto L_000030;\n}\nreturn 1;");
    assert!(with(&table, Threading::All).contains("L_000030:"));
    // A statement between the label and the test that is not a pure temporary.
    let effect = MATERIALIZED.replace("L_000030:\n", "L_000030:\nNatives.Touch(arg1);\n");
    assert_eq!(with(&effect, Threading::All), plain(&effect));
    // The condition also reads another variable.
    let second =
        MATERIALIZED.replace("(as_i32(slot_0) == as_i32(0) ? 1U : 0U)", "(as_i32(slot_0) == as_i32(arg1) ? 1U : 0U)");
    assert_eq!(with(&second, Threading::All), plain(&second));
    // A value assigned before another label is not known at the jump.
    let relabelled = MATERIALIZED.replace("slot_0 = 0;\ngoto L_000030;", "slot_0 = 0;\nL_000015:\ngoto L_000030;");
    let output = with(&relabelled, Threading::All);
    assert!(output.contains("if (as_u32(v_000030_0) != 0) goto L_000040;"), "{output}");
}

#[test]
fn a_cell_is_known_only_across_statements_that_cannot_write_memory() {
    let cells = |between: &str| {
        format!("{CELLS}if (as_u32(arg0) != 0) goto L_000020;\nslot_0 = 0;\n{between}goto L_000030;\nL_000020:\nslot_0 = 1;\nL_000030:\nif (as_u32(slot_0) != 0) goto L_000040;\nNatives.Touch(arg1);\nL_000040:\nreturn load_u64(Vm.Address(stack, 0), 0x0);")
    };
    let threaded = with(&cells(""), Threading::All);
    assert!(
        threaded.contains("slot_0 = 0;\ngoto L_000030_else;") && threaded.contains("slot_0 = 1;\ngoto L_000040;"),
        "{threaded}"
    );
    // The stores stay: the cell is read through its address afterwards.
    assert!(!threaded.contains("L_000030:"), "{threaded}");
    let observed = with(&cells("Natives.Touch(arg0);\n"), Threading::All);
    assert!(observed.contains("Natives.Touch(arg0);\ngoto L_000030;"), "{observed}");
    let pure_between = with(&cells("slot_1 = (ulong)as_u32(arg1);\n"), Threading::All);
    assert!(pure_between.contains("goto L_000030_else;"), "{pure_between}");
}

#[test]
fn jump_bookkeeping_only_touches_jumps_and_labels() {
    let tidy = |text: &str| simplify_jumps(lines(&body(text))).0.join("\n");
    let output = tidy("if (as_u32(arg0) != 0) goto L_1;\nNatives.Touch(arg0);\nL_1:\ngoto L_2;\nL_3:\nNatives.Touch(arg1);\ngoto L_4;\nL_4:\nreturn 0;\nL_2:\nNatives.Touch(1);\ngoto L_3;");
    assert!(
        output.contains(
            "if (as_u32(arg0) != 0) goto L_2;\nNatives.Touch(arg0);\ngoto L_2;\nL_3:\nNatives.Touch(arg1);\nreturn 0;"
        ),
        "{output}"
    );
    // A forwarding cycle is not followed; it only loses the jump to the next statement.
    assert_eq!(tidy("L_1:\ngoto L_2;\nL_2:\ngoto L_1;"), body("L_1:\ngoto L_1;"));
    // A label named outside a jump is left alone.
    let table = tidy("switch (as_u32(arg0))\n{\ncase 1U: goto L_1;\n}\nreturn 1;\nL_1:\ngoto L_2;\nL_2:\nreturn 0;");
    assert!(table.contains("case 1U: goto L_1;") && table.contains("return 1;\nL_1:\nreturn 0;"), "{table}");
}

#[test]
fn a_candidate_that_structures_worse_is_dropped() {
    // Both arms are decided, so the complete candidate applies and structures without a jump.
    let chosen = recover(lines(&body(MATERIALIZED))).join("\n");
    assert!(!chosen.contains("slot_0"), "{chosen}");
    // Structured input is outside the model: nothing changes.
    let structured =
        body("VmValue slot_0 = default;\nif (as_u32(arg0) != 0)\n{\nslot_0 = (ulong)as_u32(arg1);\n}\nreturn slot_0;");
    assert_eq!(recover(lines(&structured)).join("\n"), structured);
}

const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using static Vm;
public struct VmValue {
    public long Bits; public VmValue[] Buffer; public int Index;
    public static implicit operator VmValue(int v) => new() { Bits = v };
    public static implicit operator VmValue(uint v) => new() { Bits = v };
    public static implicit operator VmValue(long v) => new() { Bits = v };
    public static implicit operator VmValue(ulong v) => new() { Bits = unchecked((long)v) };
}
public static class Hashes { public const ulong key = 0xFFFFFFFF9E3779B9UL; public const uint small = 0x45EEBD7DU; }
public static class Vm {
    public static List<string> Trace = new();
    public static int Budget;
    public static VmValue Retained;
    public static void Reset(int budget) { Trace.Clear(); Budget = budget; Retained = default; }
    public static void Event(string text) {
        if (Trace.Count > 3000) throw new Exception("limit");
        Trace.Add(text);
        if (--Budget == 0) throw new Exception("fault");
    }
    // Any call may read every cell of an array whose address it was given earlier.
    public static void Observe() {
        if (Retained.Buffer == null) return;
        var cells = new List<string>();
        foreach (var cell in Retained.Buffer) cells.Add(cell.Buffer != null ? "@" + cell.Index : cell.Bits.ToString());
        Trace.Add("mem:" + string.Join(",", cells));
    }
    public static uint as_u32(VmValue v) => unchecked((uint)v.Bits);
    public static int as_i32(VmValue v) => unchecked((int)v.Bits);
    public static ulong as_u64(VmValue v) => unchecked((ulong)v.Bits);
    public static long as_i64(VmValue v) => v.Bits;
    public static VmValue Address(VmValue[] values, int index) => new() { Buffer = values, Index = index };
    public static VmValue load_u64(VmValue a, ulong o) {
        Observe(); Event("load");
        if (a.Buffer == null) throw new Exception("not an address");
        return a.Buffer[a.Index + (int)o / 8];
    }
    public static void store_u64(VmValue a, ulong o, VmValue v) {
        Observe(); Event("store:" + v.Bits);
        if (a.Buffer == null) throw new Exception("not an address");
        a.Buffer[a.Index + (int)o / 8] = v;
    }
}
public static class Natives {
    public static VmValue Get(VmValue x) { Observe(); Event("get:" + x.Bits); return unchecked(x.Bits * 3 + Trace.Count % 5); }
    public static void Touch(VmValue x) { Observe(); Event("touch:" + (x.Buffer != null ? "@" + x.Index : x.Bits.ToString())); }
    public static void Keep(VmValue p) { Retained = p; Observe(); Event("keep"); }
    public static VmValue Poke(VmValue x) {
        Observe();
        if (Retained.Buffer != null) for (int i = 0; i < Retained.Buffer.Length; i++) Retained.Buffer[i] = unchecked(x.Bits + i + Trace.Count % 3);
        Event("poke:" + x.Bits);
        return x.Bits ^ 5;
    }
}
"#;

const HAND_CASES: [&str; 8] = [
    // Parked constants and a short-circuit condition.
    "VmValue slot_0 = default;\nVmValue slot_2 = default;\nslot_0 = (ulong)as_u32(Hashes.key);\nVmValue v_000010_0 = Natives.Get(slot_0);\nif (as_u32(v_000010_0) == 0) goto L_000050;\nslot_2 = (ulong)as_u32(Hashes.small);\nVmValue v_000020_0 = Natives.Get(slot_2);\nif (as_u32(v_000020_0) == 0) goto L_000050;\nslot_2 = (ulong)as_u32(arg1);\nVmValue v_000030_0 = Natives.Get(slot_2);\nslot_0 = v_000030_0;\ngoto L_000060;\nL_000050:\nslot_0 = 0;\nL_000060:\nslot_0 = (ulong)as_u32(slot_0);\nVmValue v_000060_0 = (as_i32(slot_0) == as_i32(arg0) ? 1U : 0U);\nif (as_u32(v_000060_0) == 0) goto L_000070;\nNatives.Touch(arg0);\nL_000070:\nreturn slot_0;",
    // Two levels of materialized booleans.
    "VmValue slot_0 = default;\nif (as_i32(arg0) > as_i32(0)) goto L_000010;\nslot_0 = 0;\ngoto L_000030;\nL_000010:\nVmValue v_000010_0 = Natives.Get(arg0);\nif (as_i32(v_000010_0) < as_i32(arg1)) goto L_000020;\nslot_0 = 1;\ngoto L_000028;\nL_000020:\nslot_0 = 0;\nL_000028:\nVmValue v_000028_0 = (as_i32(slot_0) == as_i32(0) ? 1U : 0U);\nslot_0 = v_000028_0;\nL_000030:\nif (as_u32(slot_0) == 0) goto L_000040;\nslot_0 = 0;\ngoto L_000060;\nL_000040:\nVmValue v_000040_0 = Natives.Get(arg1);\nif (as_u32(v_000040_0) != 0) goto L_000050;\nslot_0 = 0;\ngoto L_000060;\nL_000050:\nslot_0 = 1;\nL_000060:\nif (as_u32(slot_0) != 0) goto L_000070;\nreturn 5;\nL_000070:\nNatives.Touch(arg0);\nreturn 6;",
    // One arm of the join is not a literal.
    "VmValue slot_0 = default;\nif (as_u32(arg0) != 0) goto L_000010;\nslot_0 = 0;\ngoto L_000020;\nL_000010:\nslot_0 = Natives.Get(arg1);\nL_000020:\nif (as_u32(slot_0) == 0) goto L_000030;\nNatives.Touch(slot_0);\nL_000030:\nNatives.Touch(arg1);\nreturn slot_0;",
    // A reused cell, a loop-carried value and a value changed between definition and use.
    "VmValue slot_0 = default;\nVmValue slot_1 = default;\nslot_0 = Natives.Get(arg0);\nNatives.Touch(slot_0);\nslot_1 = (ulong)as_u32(arg0);\narg0 = Natives.Get(slot_0);\nNatives.Touch(slot_1);\nslot_0 = 3;\nL_000010:\nNatives.Touch(slot_0);\nslot_0 = unchecked(as_u64(slot_0) - 1UL);\nif (as_u32(slot_0) != 0) goto L_000010;\nslot_0 = Natives.Get(arg1);\nreturn unchecked(as_u64(slot_0) ^ as_u64(arg0));",
    // Array cells with an escaped address: stores before and between observers.
    "VmValue[] stack = new VmValue[4];\nref VmValue slot_0 = ref stack[0];\nref VmValue slot_1 = ref stack[1];\nslot_0 = arg0;\nslot_1 = arg1;\nslot_1 = Vm.Address(stack, 2);\nNatives.Keep(slot_1);\nslot_0 = 7;\nslot_0 = (ulong)as_u32(arg1);\nslot_1 = 0;\nVmValue v_000010_0 = Natives.Poke(arg0);\nslot_1 = v_000010_0;\nslot_1 = Natives.Get(slot_0);\nslot_1 = 9;\nslot_0 = 1;\nslot_0 = 2;\nNatives.Touch(arg0);\nslot_0 = 4;\nreturn load_u64(Vm.Address(stack, 1), 0x0);",
    // A cell tested right after a literal store, with the address kept.
    "VmValue[] stack = new VmValue[4];\nref VmValue slot_0 = ref stack[0];\nref VmValue slot_1 = ref stack[1];\nNatives.Keep(Vm.Address(stack, 1));\nif (as_u32(arg0) != 0) goto L_000020;\nslot_0 = 0;\nslot_1 = (ulong)as_u32(arg1);\ngoto L_000030;\nL_000020:\nslot_0 = 1;\nL_000030:\nif (as_u32(slot_0) != 0) goto L_000040;\nNatives.Touch(arg1);\nL_000040:\nNatives.Touch(arg0);\nreturn load_u64(Vm.Address(stack, 0), 0x0);",
    // A loop whose head tests a flag set at the end of the body.
    "VmValue slot_0 = default;\nVmValue slot_1 = default;\nslot_0 = 0;\nslot_1 = 3;\nL_000010:\nif (as_u32(slot_0) != 0) goto L_000040;\nNatives.Touch(slot_1);\nslot_1 = unchecked(as_u64(slot_1) - 1UL);\nif (as_u32(slot_1) != 0) goto L_000030;\nslot_0 = 1;\ngoto L_000010;\nL_000030:\nslot_0 = 0;\ngoto L_000010;\nL_000040:\nreturn slot_1;",
    // Sign and width boundaries decide the threaded test.
    "VmValue slot_0 = default;\nif (as_u32(arg0) != 0) goto L_000010;\nslot_0 = 0xFFFFFFFFU;\ngoto L_000020;\nL_000010:\nslot_0 = -1;\nL_000020:\nVmValue v_000020_0 = (as_i64(slot_0) < 0 ? 1U : 0U);\nif (as_u32(v_000020_0) != 0) goto L_000030;\nNatives.Touch(1);\nL_000030:\nif (as_i32(slot_0) < 0) goto L_000040;\nNatives.Touch(2);\nL_000040:\nif (as_u64(slot_0) == 0xFFFFFFFFUL) goto L_000050;\nNatives.Touch(3);\nL_000050:\nreturn slot_0;",
];

fn random_case(seed: u64) -> String {
    let mut state = seed.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(77);
    let mut next = |bound: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % bound
    };
    let variables = ["slot_0", "slot_1", "local_0", "cell_0", "cell_1", "arg0", "arg1"];
    let targets = ["slot_0", "slot_1", "local_0", "cell_0", "cell_1"];
    let literals = ["0", "1", "2", "0xFFFFFFFFU", "0x80000000U", "0x100000000UL", "-1"];
    let mut case = String::from(
        "VmValue[] stack = new VmValue[3];\nref VmValue cell_0 = ref stack[0];\nref VmValue cell_1 = ref stack[1];\nVmValue slot_0 = default;\nVmValue slot_1 = default;\nVmValue local_0 = default;\nint counter = 2;\nL_loop:\n",
    );
    for i in 0..22 {
        let dst = targets[next(targets.len())];
        let src = variables[next(variables.len())];
        let src2 = variables[next(variables.len())];
        let literal = literals[next(literals.len())];
        let cell = next(3);
        let statement = match next(16) {
            0 | 1 => format!("{dst} = {literal};"),
            2 => format!("{dst} = {src};"),
            3 => format!("{dst} = (ulong)as_u32({src});"),
            4 => format!("{dst} = (as_i32({src}) == as_i32({literal}) ? 1U : 0U);"),
            5 => format!("{dst} = Natives.Get({src});"),
            6 => format!("Natives.Touch({src});"),
            7 => format!("store_u64(Vm.Address(stack, {cell}), 0x0, {src});"),
            8 => format!("{dst} = load_u64(Vm.Address(stack, {cell}), 0x0);"),
            9 => format!("Natives.Keep(Vm.Address(stack, {cell}));"),
            10 => format!("{dst} = Natives.Poke({src});"),
            11 => format!("{dst} = unchecked(as_u64({src}) + as_u64({src2}));"),
            12 => format!("if (as_i32({src}) > 1) goto L_k{i};\n{dst} = {src2};\nL_k{i}:"),
            _ => {
                let test = if next(2) == 0 {
                    format!("if (as_u32({dst}) == 0) goto L_s{i};")
                } else {
                    format!("VmValue v_0000{i:02}_0 = (as_i32({dst}) == as_i32(0) ? 1U : 0U);\nif (as_u32(v_0000{i:02}_0) != 0) goto L_s{i};")
                };
                let other = if next(3) == 0 { format!("Natives.Get({src2})") } else { "1".to_owned() };
                format!("if (as_u32({src}) != 0) goto L_a{i};\n{dst} = 0;\ngoto L_j{i};\nL_a{i}:\n{dst} = {other};\nL_j{i}:\n{test}\nNatives.Touch({literal});\nL_s{i}:")
            }
        };
        case.push_str(&statement);
        case.push('\n');
    }
    case.push_str("counter = counter - 1;\nif (counter > 0) goto L_loop;\nNatives.Touch(slot_0);\nNatives.Touch(slot_1);\nNatives.Touch(local_0);\nNatives.Touch(cell_0);\nNatives.Touch(cell_1);\nreturn load_u64(Vm.Address(stack, 2), 0x0);");
    case
}

/// Writes a C# project comparing every case before and after the pass, in all three threading
/// modes, for boundary inputs and with a fault injected at each successive traced event.
#[test]
fn export_compiled_value_flow_cases() {
    let Ok(directory) = std::env::var("SC_VALUE_FLOW_TEST_DIR") else {
        return;
    };
    let directory = std::path::PathBuf::from(directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0168;0219;1717;8632</NoWarn></PropertyGroup></Project>").unwrap();
    std::fs::write(
        directory.join("NuGet.Config"),
        "<configuration><packageSources><clear /></packageSources></configuration>",
    )
    .unwrap();
    let seeds = std::env::var("SC_VALUE_FLOW_SEEDS").ok().and_then(|text| text.parse().ok()).unwrap_or(150u64);
    let mut cases: Vec<String> = HAND_CASES.iter().map(|case| (*case).to_owned()).collect();
    cases.extend((0..seeds).map(random_case));
    let mut code = format!("{RUNTIME}public static class Check {{\n");
    let mut rewritten = 0;
    for (i, case) in cases.iter().enumerate() {
        let raw = format!("public static VmValue Raw_{i}(VmValue arg0, VmValue arg1)\n{{\n{case}\n}}");
        code.push_str(&raw);
        code.push('\n');
        let mut changed = false;
        for (suffix, mode) in [("None", Threading::None), ("Complete", Threading::Complete), ("All", Threading::All)] {
            let output = run(lines(&raw), mode, None).0.join("\n");
            changed |= output != raw;
            code.push_str(&output.replace(&format!("Raw_{i}("), &format!("{suffix}_{i}(")));
            code.push('\n');
        }
        rewritten += usize::from(changed);
    }
    eprintln!("{rewritten} of {} exported cases were rewritten", cases.len());
    code.push_str("static string Run(Func<VmValue, VmValue, VmValue> f, long a, long b, int budget) {\n    Vm.Reset(budget);\n    string result;\n    try { var v = f(a, b); result = v.Buffer != null ? \"@\" + v.Index : v.Bits.ToString(); }\n    catch (Exception e) { result = \"!\" + e.Message; }\n    return result + \"|\" + string.Join(\";\", Vm.Trace);\n}\n");
    code.push_str("static void Main() {\n    long[] first = { 0, 1, 2, 5, 0xFFFFFFFFL, 0x80000000L, 0x100000000L, -1 };\n    long[] second = { 0, 1, 7 };\n    long runs = 0;\n    var all = new (Func<VmValue, VmValue, VmValue>, Func<VmValue, VmValue, VmValue>[])[] {\n");
    for i in 0..cases.len() {
        code.push_str(&format!(
            "        (Raw_{i}, new Func<VmValue, VmValue, VmValue>[] {{ None_{i}, Complete_{i}, All_{i} }}),\n"
        ));
    }
    code.push_str("    };\n    for (int c = 0; c < all.Length; c++)\n    foreach (var a in first) foreach (var b in second)\n    for (int budget = 0; budget <= 40; budget++) {\n        var expected = Run(all[c].Item1, a, b, budget);\n        for (int m = 0; m < 3; m++) {\n            var actual = Run(all[c].Item2[m], a, b, budget);\n            runs++;\n            if (actual != expected) throw new Exception($\"case {c} mode {m} a={a} b={b} budget={budget}\\nexpected {expected}\\nactual   {actual}\");\n        }\n        if (budget > 0 && !expected.StartsWith(\"!fault\")) break;\n    }\n    Console.WriteLine($\"{runs} raw/value-flow executions matched (results, effect order, memory, faults) across {all.Length} cases.\");\n}\n}\n");
    std::fs::write(directory.join("Check.cs"), code).unwrap();
}

/// Audit X1: a local whose name begins with `return` is assigned, not returned; the stores
/// before it stay live.
#[test]
fn a_local_whose_name_begins_with_return_does_not_end_its_block() {
    let text = "VmValue x = default;\nVmValue returnValue = default;\nx = unchecked(as_u32(arg0) + 1U);\nreturnValue = arg1;\nNatives.Use(x);\nreturn returnValue;";
    for mode in [Threading::None, Threading::Complete, Threading::All] {
        let output = with(text, mode);
        assert!(
            output.contains("Natives.Use(unchecked(as_u32(arg0) + 1U));")
                || output.contains("x = unchecked(as_u32(arg0) + 1U);"),
            "{output}"
        );
        assert!(output.contains("return arg1;") || output.contains("returnValue = arg1;"), "{output}");
    }
}

/// Audit VF1: a store through a reference of unknown referent may hit the tested cell, so
/// the literal stored before it is not known at the test.
#[test]
fn threading_stops_at_a_store_through_a_reference_of_unknown_referent() {
    let text = "VmValue[] stack = new VmValue[16];\nref VmValue slot_0 = ref stack[0];\nref VmValue r = ref stack[as_i32(arg1) & 1];\nslot_0 = 5;\nr = 7;\ngoto L_T;\nL_T:\nif (as_u32(slot_0) == 5) goto L_Y;\nNatives.Use(1, slot_0);\nreturn 10;\nL_Y:\nNatives.Use(2, slot_0);\nreturn 20;";
    for mode in [Threading::Complete, Threading::All] {
        let output = with(text, mode);
        assert!(output.contains("if (as_u32(slot_0) == 5) goto L_Y;"), "{output}");
    }
    // Without the store the same test is decided.
    let decided = with(&text.replace("r = 7;\n", ""), Threading::All);
    assert!(!decided.contains("if (as_u32(slot_0) == 5)"), "{decided}");
}

/// Audit VF2: a compound assignment or a deconstruction this model does not describe keeps
/// the whole function unchanged instead of leaving a literal on its left side.
#[test]
fn unmodelled_writes_keep_the_function_unchanged() {
    for write in ["k <<= 3;", "k >>= 1;", "k >>>= 1;", "k ??= arg0;", "(k, j) = (j, k);"] {
        let text = format!("VmValue k = default;\nVmValue j = default;\nk = 1;\nj = 2;\n{write}\ngoto L_T;\nL_T:\nif (as_u32(k) == 1) goto L_Y;\nreturn j;\nL_Y:\nreturn k;");
        for mode in [Threading::None, Threading::All] {
            assert_eq!(with(&text, mode), body(&text), "{write}");
        }
    }
}
