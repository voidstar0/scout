//! Callee summaries and their use at call sites, on flat text (docs/modref.md).
use std::collections::HashMap;
use std::sync::Arc;

use super::super::frame_sroa;
use super::super::stack_sroa::{self, Assumptions, Callees, Definitions, Outcome, Use};

/// Callees given as flat text: `Vm.Script(0x1U, pc, …)` by index, local calls and natives by name.
#[derive(Default)]
struct Mock {
    scripts: HashMap<u32, (Vec<String>, String)>,
    locals: HashMap<String, u32>,
    natives: HashMap<String, Vec<Use>>,
    builtins: HashMap<(u64, u64), Vec<Use>>,
    /// Summaries that replace the computed ones (seeded defects).
    lies: HashMap<u32, Vec<Use>>,
    assumptions: Assumptions,
    active: std::cell::RefCell<Vec<u32>>,
}

impl Mock {
    fn script(mut self, pc: u32, parameters: &[&str], body: &str) -> Self {
        let signature = parameters.iter().map(|name| format!("VmValue {name}")).collect::<Vec<_>>().join(", ");
        let text = format!("    public static VmValue func_{pc:06X}({signature})\n    {{\n{body}\n    }}");
        self.scripts.insert(pc, (parameters.iter().map(|name| (*name).to_owned()).collect(), text));
        self
    }
    fn local(mut self, name: &str, pc: u32) -> Self {
        self.locals.insert(name.to_owned(), pc);
        self
    }
    fn native(mut self, name: &str, uses: Vec<Use>) -> Self {
        self.natives.insert(name.to_owned(), uses);
        self
    }
    fn builtin_use(mut self, ty: u64, method: u64, uses: Vec<Use>) -> Self {
        self.builtins.insert((ty, method), uses);
        self
    }
    fn summary(&self, pc: u32) -> Option<Vec<Use>> {
        if let Some(lie) = self.lies.get(&pc) {
            return Some(lie.clone());
        }
        let (parameters, text) = self.scripts.get(&pc)?;
        if self.active.borrow().contains(&pc) {
            return None;
        }
        self.active.borrow_mut().push(pc);
        let lines: Vec<String> = text.lines().map(str::to_owned).collect();
        // Summaries never use assumptions.
        let plain = Mock {
            scripts: self.scripts.clone(),
            locals: self.locals.clone(),
            natives: self.natives.clone(),
            builtins: self.builtins.clone(),
            lies: self.lies.clone(),
            assumptions: Assumptions::default(),
            active: std::cell::RefCell::new(self.active.borrow().clone()),
        };
        let uses = stack_sroa::summarize(&lines, parameters, &[], Some(&plain));
        self.active.borrow_mut().pop();
        Some(uses)
    }
}

impl Callees for Mock {
    fn script(&self, program: u32, pc: u32, arguments: usize) -> Option<Arc<Vec<Use>>> {
        (program == 1).then(|| self.summary(pc)).flatten().filter(|uses| uses.len() == arguments).map(Arc::new)
    }
    fn local(&self, name: &str, arguments: usize) -> Option<Arc<Vec<Use>>> {
        self.script(1, *self.locals.get(name)?, arguments)
    }
    fn native(&self, name: &str, arguments: usize) -> Option<Arc<Vec<Use>>> {
        self.natives.get(name).filter(|uses| uses.len() == arguments).cloned().map(Arc::new)
    }
    fn builtin(&self, ty: u64, method: u64, arguments: usize) -> Option<Arc<Vec<Use>>> {
        self.builtins.get(&(ty, method)).filter(|uses| uses.len() == arguments).cloned().map(Arc::new)
    }
    fn assumptions(&self) -> Assumptions {
        self.assumptions
    }
}

const fn bounded(lo: i64, hi: i64, reads: bool, writes: bool) -> Use {
    Use::Bounded { lo, hi, reads, writes }
}
const NONE: Use = bounded(0, 0, false, false);

fn summarize(parameters: &[&str], body: &str, mock: &Mock) -> Vec<Use> {
    Mock::default().script(0x999, parameters, body).scripts.remove(&0x999).map_or(Vec::new(), |(names, text)| {
        let lines: Vec<String> = text.lines().map(str::to_owned).collect();
        stack_sroa::summarize(&lines, &names, &[], Some(mock))
    })
}

/// A caller: evaluation-stack cells `cells`, plain `scalars`, and optionally four frame cells.
fn caller(cells: &[usize], scalars: &[usize], locals: bool, body: &str) -> String {
    let mut text = String::new();
    if locals {
        text.push_str("VmValue[] locals = new VmValue[4];\n");
        for cell in 0..4 {
            text.push_str(&format!("ref VmValue local_{cell} = ref locals[{cell}];\n"));
        }
    }
    if !cells.is_empty() {
        text.push_str("VmValue[] stack = new VmValue[16384];\n");
    }
    for cell in cells {
        text.push_str(&format!("ref VmValue slot_{cell} = ref stack[{cell}];\n"));
    }
    for scalar in scalars {
        text.push_str(&format!("VmValue slot_{scalar} = default;\n"));
    }
    text + body
}

/// Both cell passes, as the emitter runs them. Returns the text and whether each array is gone.
fn rewrite(source: &str, mock: &Mock, definitions: &mut Definitions) -> (String, bool, bool) {
    let lines: Vec<String> = source.lines().map(str::to_owned).collect();
    let (lines, _) = stack_sroa::recover_with_effects(lines, &[], Some(mock), definitions);
    let (lines, _) = frame_sroa::recover(lines, &[], Some(mock), definitions);
    let text = lines.join("\n");
    let names = |array: &str| text.contains(&format!("VmValue[] {array} "));
    let (stack, locals) = (!names("stack"), !names("locals"));
    (text, stack, locals)
}

fn stack_outcome(source: &str, mock: &Mock) -> Outcome {
    let lines: Vec<String> = source.lines().map(str::to_owned).collect();
    stack_sroa::recover_with_effects(lines, &[], Some(mock), &mut Definitions::default()).1
}

const INSERT: &str = "Array.Copy(stack, 0, stack, 2, 1);\nArray.Clear(stack, 0, 1);\nslot_1 = Vm.Address(stack, 0);\n";

#[test]
fn a_summary_states_the_exact_bytes_read_and_written_through_each_parameter() {
    let none = Mock::default();
    assert_eq!(
        summarize(&["arg0", "arg1"], "store_i32(arg1, 0x0, 4);\nreturn 1;", &none),
        [NONE, bounded(0, 4, false, true)]
    );
    assert_eq!(
        summarize(&["arg0"], "VmValue x = load_i16(arg0, 0x6);\nstore_i8(arg0, 0x10, x);\nreturn x;", &none),
        [bounded(6, 17, true, true)]
    );
    // A copy, an offset copy and a join that agrees are followed; block operations count in full.
    let body = "VmValue p = arg0;\nif (as_u32(arg1) != 0) goto L_1;\np = arg0;\nL_1:\nVmValue q = byte_offset(p, 0x8);\nVm.Intrinsic(\"clear_bytes\", 0, q, 12);\nVm.Intrinsic(\"copy_bytes\", 0, arg2, byte_offset(q, 0x8), 16);\nreturn 0;";
    assert_eq!(
        summarize(&["arg0", "arg1", "arg2"], body, &none),
        [bounded(8, 32, true, true), Use::Unbounded, bounded(0, 16, false, true)]
    );
    // A parameter that is never used at all.
    assert_eq!(summarize(&["arg0", "arg1"], "return 7;", &none), [NONE, NONE]);
    // The pointer may sit in an evaluation-stack cell of the callee and be read back from it.
    let parked = "VmValue[] stack = new VmValue[16384];\nref VmValue slot_0 = ref stack[0];\nslot_0 = arg0;\nVmValue p = load_u64(Vm.Address(stack, 0), 0x0);\nstore_u64(p, 0x18, 1);\nreturn 0;";
    assert_eq!(summarize(&["arg0"], parked, &none), [bounded(24, 32, false, true)]);
}

#[test]
fn every_other_use_of_the_pointer_makes_the_parameter_unbounded() {
    let none = Mock::default();
    for body in [
        "return arg0;",
        "store_u64(arg1, 0x0, arg0);\nreturn 0;",
        "if (as_u64(arg0) == 0) goto L_1;\nL_1:\nreturn 0;",
        "VmValue x = unchecked(as_u64(arg0) + 8UL);\nreturn 0;",
        "VmValue x = load_i32(arg0, arg1);\nreturn 0;",
        "Vm.Intrinsic(\"copy_bytes\", 0, arg0, arg1, as_u32(arg1));\nreturn 0;",
        "Unknown(arg0);\nreturn 0;",
        "VmValue x = Vm.Script(0x00000001U, 0x000777, 1, arg0)[0] /* no summary */;\nreturn 0;",
        "Vm.Virtual(\"type_X\", 3, 0, arg0);\nreturn 0;",
        "VmValue x = Vm.Intrinsic(\"array_element_address\", 1, arg0, 0)[0];\nreturn 0;",
        "store_ref(arg1, 0x0, arg0);\nreturn 0;",
    ] {
        assert_eq!(summarize(&["arg0", "arg1"], body, &none)[0], Use::Unbounded, "{body}");
    }
    // A pointer that advances around a loop has no fixed Mod/Ref range: nothing is summarized.
    let walk = "VmValue p = arg0;\nL_1:\nstore_i8(p, 0x0, 0);\np = byte_offset(p, 0x1);\nif (as_u32(arg1) != 0) goto L_1;\nreturn 0;";
    assert_eq!(summarize(&["arg0", "arg1"], walk, &none), [Use::Unbounded, Use::Unbounded]);
    // Statements the proof refuses for the callee's own storage refuse the whole summary.
    let own = "VmValue[] stack = new VmValue[16384];\nref VmValue slot_0 = ref stack[0];\nUnknown(Vm.Address(stack, 0));\nstore_i32(arg0, 0x0, 1);\nreturn 0;";
    assert_eq!(summarize(&["arg0"], own, &none), [Use::Unbounded]);
    // The pointer in a frame cell while an address of that frame is observable.
    let spill = "VmValue[] locals = new VmValue[2];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nlocal_0 = arg0;\nUnknown(Vm.Address(locals, 1));\nstore_i32(arg0, 0x0, 1);\nreturn 0;";
    assert_eq!(summarize(&["arg0"], spill, &none), [Use::Unbounded]);
    // ... or read back from the frame through an address, which is not followed.
    let reread = "VmValue[] locals = new VmValue[2];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nlocal_0 = arg0;\nVmValue p = load_u64(Vm.Address(locals, 0), 0x0);\nstore_i32(p, 0x0, 1);\nreturn 0;";
    assert_eq!(summarize(&["arg0"], reread, &none), [Use::Unbounded]);
}

#[test]
fn the_parameters_array_starts_with_the_callers_pointers() {
    let none = Mock::default();
    let frame = "VmValue[] parameters = new VmValue[] { arg0, arg1 };\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\n";
    assert_eq!(
        summarize(&["arg0", "arg1"], &format!("{frame}store_i32(p1, 0x4, 9);\nreturn 0;"), &none),
        [NONE, bounded(4, 8, false, true)]
    );
    // Reassigned first: the store no longer goes through the caller's pointer.
    assert_eq!(
        summarize(&["arg0", "arg1"], &format!("{frame}p1 = Heap();\nstore_i32(p1, 0x4, 9);\nreturn 0;"), &none),
        [NONE, NONE]
    );
    // The parameter's own address reaching a consumer exposes the pointer stored there.
    assert_eq!(
        summarize(&["arg0", "arg1"], &format!("{frame}Unknown(Vm.Address(parameters, 0));\nreturn 0;"), &none),
        [Use::Unbounded, Use::Unbounded]
    );
    // A cell of the array without an alias could be read without being followed.
    let partial =
        "VmValue[] parameters = new VmValue[] { arg0, arg1 };\nref VmValue p0 = ref parameters[0];\nreturn 0;";
    assert_eq!(summarize(&["arg0", "arg1"], partial, &none), [Use::Unbounded, Use::Unbounded]);
    // Anything but the emitter's declaration is not modelled.
    let odd = "VmValue[] parameters = new VmValue[] { arg1, arg0 };\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\nreturn 0;";
    assert_eq!(summarize(&["arg0", "arg1"], odd, &none), [Use::Unbounded, Use::Unbounded]);
}

#[test]
fn summaries_compose_through_script_local_and_native_callees_and_stop_at_recursion() {
    let mock = Mock::default()
        .script(0x10, &["arg0", "arg1"], "store_i32(arg1, 0x4, arg0);\nreturn 1;")
        .script(
            0x20,
            &["arg0"],
            "VmValue r = Vm.Script(0x00000001U, 0x000020, 1, arg0)[0];\nstore_i8(arg0, 0x0, 1);\nreturn r;",
        )
        .local("func_000010", 0x10)
        .native("Natives.Fill16", vec![bounded(0, 16, false, true), NONE]);
    let forward =
        "VmValue r = Vm.Script(0x00000001U, 0x000010, 1, 5, byte_offset(arg0, 0x10))[0] /* func_000010 */;\nreturn r;";
    assert_eq!(summarize(&["arg0"], forward, &mock), [bounded(20, 24, false, true)]);
    assert_eq!(summarize(&["arg0"], "func_000010(1, arg0);\nreturn 0;", &mock), [bounded(4, 8, false, true)]);
    let native = "VmValue r = Natives.Fill16(byte_offset(arg0, 0x8), 3);\nVmValue x = load_i8(arg0, 0x0);\nreturn r;";
    assert_eq!(summarize(&["arg0"], native, &mock), [bounded(0, 24, true, true)]);
    // Another argument count, an unknown native and a recursive callee give no summary.
    assert_eq!(summarize(&["arg0"], "func_000010(arg0);\nreturn 0;", &mock), [Use::Unbounded]);
    assert_eq!(summarize(&["arg0"], "Natives.Other(arg0, 1);\nreturn 0;", &mock), [Use::Unbounded]);
    assert_eq!(summarize(&["arg0"], "Vm.Script(0x00000001U, 0x000020, 1, arg0);\nreturn 0;", &mock), [Use::Unbounded]);
    assert_eq!(mock.summary(0x20), Some(vec![Use::Unbounded]));
}

#[test]
fn a_stack_address_passed_to_a_summarized_callee_becomes_an_image_assigned_back() {
    let mock = Mock::default()
        .script(0x10, &["arg0", "arg1"], "store_i32(arg1, 0x4, arg0);\nreturn 1;")
        .script(0x30, &["arg0"], "VmValue x = load_i32(arg0, 0x8);\nreturn x;")
        .local("func_000010", 0x10)
        .native("Natives.Fill16", vec![bounded(0, 16, false, true), NONE]);
    let body = format!("slot_0 = a;\n{INSERT}VmValue r = Vm.Script(0x00000001U, 0x000010, 1, b, slot_1)[0] /* func_000010 */;\nreturn Sum(slot_0, r);");
    let (text, stack, _) = rewrite(&caller(&[0, 1, 2], &[], false, &body), &mock, &mut Definitions::default());
    assert!(stack, "{text}");
    assert!(
        text.contains("VmValues buffer_0 = new VmValues(slot_0);\nVmValue r = Vm.Script(0x00000001U, 0x000010, 1, b, Vm.Address(buffer_0, 0))[0] /* func_000010 */;\nslot_0 = buffer_0[0];"),
        "{text}"
    );
    // A callee that only reads: nothing is assigned back. An inner offset keeps its byte offset.
    let body = "slot_0 = a;\nslot_1 = b;\nslot_2 = Vm.Address(stack, 0);\nVmValue q = byte_offset(slot_2, 0x4);\nVmValue r = Vm.Script(0x00000001U, 0x000030, 1, q)[0];\nreturn Sum(slot_1, r);";
    let (text, stack, _) = rewrite(&caller(&[0, 1], &[2], false, body), &mock, &mut Definitions::default());
    assert!(stack, "{text}");
    assert!(text.contains("VmValues buffer_0 = new VmValues(slot_0, slot_1);\nVmValue r = Vm.Script(0x00000001U, 0x000030, 1, byte_offset(Vm.Address(buffer_0, 0), 0x4))[0];\nreturn"), "{text}");
    // Local and native calls, with a trailing comment kept.
    let body = format!("slot_0 = a;\n{INSERT}func_000010(b, slot_1); // note\nslot_1 = b;\nNatives.Fill16(Vm.Address(stack, 0), 3);\nreturn slot_0;");
    let (text, stack, _) = rewrite(&caller(&[0, 1, 2], &[], false, &body), &mock, &mut Definitions::default());
    assert!(stack, "{text}");
    assert!(text.contains("func_000010(b, Vm.Address(buffer_0, 0)); // note\nslot_0 = buffer_0[0];"), "{text}");
    assert!(text.contains("VmValues buffer_1 = new VmValues(slot_0, slot_1);\nNatives.Fill16(Vm.Address(buffer_1, 0), 3);\nslot_0 = buffer_1[0];\nslot_1 = buffer_1[1];"), "{text}");
}

#[test]
fn call_sites_the_summary_does_not_cover_keep_the_function() {
    let mock = Mock::default()
        .script(0x10, &["arg0", "arg1"], "store_i32(arg1, 0x4, arg0);\nreturn 1;")
        .script(0x40, &["arg0", "arg1"], "store_u64(arg0, 0x0, 1);\nstore_u64(arg1, 0x0, 2);\nreturn 0;")
        .script(0x50, &["arg0"], "return arg0;")
        .script(0x60, &["arg0"], "store_u64(arg0, 0x8, 1);\nreturn 0;");
    let call = |callee: &str, args: &str| {
        format!(
            "slot_0 = a;\n{INSERT}VmValue r = Vm.Script(0x00000001U, {callee}, 1, {args})[0];\nreturn Sum(slot_0, r);"
        )
    };
    for (body, reason) in [
        // The pointer is returned by the callee, or the callee is not known at all.
        (call("0x000050", "slot_1"), "address: stack address read by a call, return, expression or memory store"),
        (call("0x000777", "slot_1"), "address: stack address read by a call, return, expression or memory store"),
        // Two buffers over the same cell.
        (call("0x000040", "slot_1, slot_1"), "overlapping call argument buffers"),
        // The callee reaches a cell that has no name.
        (call("0x000060", "Vm.Address(stack, 2)"), "stack cell without a name"),
    ] {
        assert_eq!(stack_outcome(&caller(&[0, 1, 2], &[], false, &body), &mock), Outcome::Refused(reason), "{body}");
    }
    // The buffer would contain a stack address, or the result lands in its own buffer.
    let holds = "slot_0 = Vm.Address(stack, 1);\nslot_2 = Vm.Address(stack, 0);\nVmValue r = Vm.Script(0x00000001U, 0x000010, 1, b, slot_2)[0];\nreturn r;";
    assert_eq!(
        stack_outcome(&caller(&[0, 1, 2], &[], false, holds), &mock),
        Outcome::Refused("address: stack address in a buffer passed to a call")
    );
    let own =
        "slot_1 = Vm.Address(stack, 0);\nslot_0 = Vm.Script(0x00000001U, 0x000010, 1, b, slot_1)[0];\nreturn slot_0;";
    assert_eq!(
        stack_outcome(&caller(&[0, 1], &[], false, own), &mock),
        Outcome::Refused("call result assigned to a cell of its own argument buffer")
    );
    // A typed store has the shape of a local call but is not one.
    let store = format!("slot_0 = a;\n{INSERT}slot_2 = b;\nstore_i32(slot_1, 0x0, slot_2);\nreturn slot_0;");
    let (text, stack, _) = rewrite(&caller(&[0, 1, 2], &[], false, &store), &mock, &mut Definitions::default());
    assert!(stack && !text.contains("buffer_"), "{text}");
}

#[test]
fn a_frame_address_passed_to_a_summarized_callee_is_a_bounded_access_not_an_escape() {
    let mock = Mock::default().script(0x10, &["arg0", "arg1"], "store_i32(arg1, 0x4, arg0);\nreturn 1;").script(
        0x30,
        &["arg0"],
        "VmValue x = load_u64(arg0, 0x8);\nreturn x;",
    );
    // A stack address is parked in local_1 while &local_0 goes to a callee that writes 4 bytes of
    // local_0: the evaluation stack is still private. Without the summary this is the frame rule.
    let parked = format!("slot_0 = a;\n{INSERT}local_1 = slot_1;\nVmValue f = Vm.Address(locals, 0);\nVmValue r = Vm.Script(0x00000001U, 0x000010, 1, b, f)[0];\nstore_i32(local_1, 0x0, r);\nreturn Sum(slot_0, local_0);");
    let source = caller(&[0, 1, 2], &[], true, &parked);
    assert!(matches!(stack_outcome(&source, &mock), Outcome::Recovered { .. }));
    assert_eq!(
        stack_outcome(&source, &Mock::default()),
        Outcome::Refused("address: stack address held in a frame cell while a frame address is observable")
    );
    // The callee's Mod/Ref range covers the cell that holds the stack address.
    let covered = parked.replace("Vm.Address(locals, 0)", "byte_offset(Vm.Address(locals, 0), 0x4)");
    assert_eq!(
        stack_outcome(&caller(&[0, 1, 2], &[], true, &covered), &mock),
        Outcome::Refused("address: frame access overlapping a cell that holds a stack address")
    );
    // A bounded READ of a frame cell that holds a frame address hands that address to the
    // callee: from then on a frame address is observable.
    let reread = format!("slot_0 = a;\n{INSERT}local_1 = Vm.Address(locals, 2);\nVmValue f = Vm.Address(locals, 0);\nVmValue r = Vm.Script(0x00000001U, 0x000030, 1, f)[0];\nlocal_2 = slot_1;\nreturn Sum(slot_0, r);");
    assert_eq!(
        stack_outcome(&caller(&[0, 1, 2], &[], true, &reread), &mock),
        Outcome::Refused("address: stack address held in a frame cell while a frame address is observable")
    );
    // The same read through a plain typed load (no callee): the address is no longer followed.
    let loaded = format!("slot_0 = a;\n{INSERT}local_1 = Vm.Address(locals, 2);\nVmValue g = load_u64(Vm.Address(locals, 0), 0x8);\nlocal_2 = slot_1;\nreturn Sum(slot_0, g);");
    assert_eq!(
        stack_outcome(&caller(&[0, 1, 2], &[], true, &loaded), &mock),
        Outcome::Refused("address: stack address held in a frame cell while a frame address is observable")
    );
    // With every consumer bounded the frame array itself becomes plain locals.
    let frame = "local_0 = a;\nlocal_1 = b;\nVmValue f = Vm.Address(locals, 0);\nVmValue r = Vm.Script(0x00000001U, 0x000010, 1, b, f)[0];\nreturn Sum(local_0, Sum(local_1, r));";
    let (text, _, locals) = rewrite(&caller(&[], &[], true, frame), &mock, &mut Definitions::default());
    assert!(locals, "{text}");
    assert!(
        text.contains("VmValues buffer_0 = new VmValues(local_0);") && text.contains("local_0 = buffer_0[0];"),
        "{text}"
    );
}

#[test]
fn reference_stores_into_stack_cells_keep_their_barrier_on_a_copy() {
    let body = format!("slot_0 = a;\n{INSERT}slot_2 = b;\nstore_ref(slot_1, 0x0, slot_2);\nreturn slot_0;");
    let mut definitions = Definitions::default();
    let (text, stack, _) = rewrite(&caller(&[0, 1, 2], &[], false, &body), &Mock::default(), &mut definitions);
    assert!(stack, "{text}");
    assert!(text.contains("slot_0 = ValueBytes.WithREF(slot_0, 0x0, slot_2);"), "{text}");
    let mut helper = Vec::new();
    definitions.write(&mut helper).unwrap();
    assert!(String::from_utf8(helper).unwrap().contains("store_ref(Vm.Address(copy, 0), byteOffset, value);"));
}

#[test]
fn assumptions_are_off_by_default_apply_only_to_the_listing_and_never_to_summaries() {
    let unknown = format!("slot_0 = a;\n{INSERT}Vm.Virtual(\"type_X\", 3, 0, b, slot_1);\nreturn slot_0;");
    let source = caller(&[0, 1, 2], &[], false, &unknown);
    assert!(matches!(stack_outcome(&source, &Mock::default()), Outcome::Refused(_)));
    let temporaries =
        Mock { assumptions: Assumptions { temporaries: true, scratch_cells: false, partial_frame: false }, ..Mock::default() };
    let (text, stack, _) = rewrite(&source, &temporaries, &mut Definitions::default());
    assert!(stack, "{text}");
    assert!(text.contains("VmValues buffer_0 = new VmValues(slot_0);\nVm.Virtual(\"type_X\", 3, 0, b, Vm.Address(buffer_0, 0));\nslot_0 = buffer_0[0];"), "{text}");
    // Only an address that starts an INSERT temporary has an assumed extent.
    let inner = format!("slot_0 = a;\n{INSERT}Unknown(byte_offset(slot_1, 0x4));\nreturn slot_0;");
    assert!(matches!(stack_outcome(&caller(&[0, 1, 2], &[], false, &inner), &temporaries), Outcome::Refused(_)));
    let other = "slot_0 = a;\nslot_1 = Vm.Address(stack, 0);\nVm.Builtin(21, 1, 0, slot_1);\nreturn slot_0;";
    assert!(matches!(stack_outcome(&caller(&[0, 1], &[], false, other), &temporaries), Outcome::Refused(_)));
    // The scratch-cell half lifts the frame rule and nothing else.
    let parked = format!("slot_0 = a;\n{INSERT}local_1 = slot_1;\nUnknown(Vm.Address(locals, 0));\nstore_i32(local_1, 0x0, b);\nreturn slot_0;");
    let source = caller(&[0, 1, 2], &[], true, &parked);
    assert!(matches!(stack_outcome(&source, &temporaries), Outcome::Refused(_)));
    let scratch =
        Mock { assumptions: Assumptions { temporaries: false, scratch_cells: true, partial_frame: false }, ..Mock::default() };
    assert!(matches!(stack_outcome(&source, &scratch), Outcome::Recovered { .. }));
    // A callee is summarized without assumptions even when the listing has them.
    let both =
        Mock { assumptions: Assumptions { temporaries: true, scratch_cells: true, partial_frame: true }, ..Mock::default() }
        .script(0x70, &["arg0"], "VmValue[] locals = new VmValue[2];\nref VmValue local_0 = ref locals[0];\nref VmValue local_1 = ref locals[1];\nlocal_0 = arg0;\nUnknown(Vm.Address(locals, 1));\nreturn 0;");
    assert_eq!(both.summary(0x70), Some(vec![Use::Unbounded]));
}

/// Callees of the compiled differential test: executable flat text, summarized from that text.
fn compiled_callees() -> Vec<(u32, Vec<&'static str>, &'static str)> {
    vec![
        (0x10, vec!["arg0", "arg1"], "VmValue v = Effect(arg0);\nstore_i32(arg1, 0x4, v);\nVmValue w = Effect(v);\nreturn 1;"),
        (0x20, vec!["arg0"], "VmValue x = load_i16(arg0, 0x2);\nVmValue e = Effect(x);\nstore_i8(arg0, 0x9, x);\nreturn x;"),
        (0x30, vec!["arg0"], "VmValue x = load_u64(arg0, 0x8);\nreturn x;"),
        (0x40, vec!["arg0", "arg1"], "store_u64(arg0, 0x0, 1);\nVmValue y = load_u64(arg1, 0x0);\nstore_u64(arg1, 0x0, Sum(y, 2));\nreturn y;"),
        (0x50, vec!["arg0"], "Kept = arg0;\nreturn 0;"),
        (0x58, vec!["arg0"], "if (Kept.Buffer == null) goto L_1;\nstore_i8(Kept, 0x1, arg0);\nL_1:\nreturn 0;"),
        (0x60, vec!["arg0"], "store_i32(arg0, 0x0, 1);\nVmValue e = Effect(1);\nstore_i8(arg0, 0x8, 2);\nreturn 0;"),
        (0x70, vec!["arg0", "arg1"], "VmValue r = Vm.Script(0x00000001U, 0x000010, 1, arg1, byte_offset(arg0, 0x8))[0];\nreturn r;"),
        (0x80, vec!["arg0", "arg1"], "if (as_u32(arg1) == 0) goto L_1;\nstore_i8(arg0, 0x0, arg1);\nVmValue r = Vm.Script(0x00000001U, 0x000080, 1, arg0, 0)[0];\nL_1:\nreturn 0;"),
        (0x90, vec!["arg0", "arg1"], "store_u64(arg1, 0x0, arg0);\nreturn 0;"),
        (0xA0, vec!["arg0"], "Poke(arg0, 3);\nreturn 0;"),
        // Adversarial set of the round-26 hardening.
        // A parameter reassigned before use: the store goes through the other pointer.
        (0xB0, vec!["arg0", "arg1"], "arg0 = arg1;\nstore_i32(arg0, 0x0, 5);\nreturn 0;"),
        // Reassigned on one path only: the store goes through either pointer.
        (0xB8, vec!["arg0", "arg1"], "if (as_u32(Effect(1)) == 0) goto L_1;\narg0 = arg1;\nL_1:\nstore_i32(arg0, 0x4, 6);\nreturn 0;"),
        // An unaligned store that crosses into the next cell.
        (0xC0, vec!["arg0"], "store_u64(arg0, 0x4, 0x1122334455667788UL);\nreturn 0;"),
        // Faults after the first of two writes (load through a null address).
        (0xC8, vec!["arg0"], "store_i32(arg0, 0x0, 1);\nVmValue e = Effect(2);\nVmValue x = load_i32(default(VmValue), 0x0);\nstore_i32(arg0, 0x8, 3);\nreturn x;"),
        // Stores the pointer into the buffer it points to.
        (0xD0, vec!["arg0"], "store_u64(arg0, 0x0, arg0);\nreturn 0;"),
        // Writes a far cell on one path only.
        (0xD8, vec!["arg0", "arg1"], "if (as_u32(arg1) == 0) goto L_1;\nstore_u64(arg0, 0x10, 9);\nL_1:\nVmValue x = load_i8(arg0, 0x0);\nreturn x;"),
        // Two pointers that may name the same memory: a write through one, a read through the other.
        (0xE8, vec!["arg0", "arg1"], "store_i32(arg0, 0x0, 7);\nVmValue y = load_i32(arg1, 0x0);\nstore_i32(arg1, 0x4, y);\nreturn y;"),
        // Forwards the pointer to the native that keeps it, and to the one with a Mod/Ref summary.
        (0xF0, vec!["arg0"], "VmValue n = Natives.Stash(arg0);\nreturn 0;"),
        (0xF8, vec!["arg0", "arg1"], "VmValue n = Natives.Fill16(byte_offset(arg0, 0x8), arg1);\nreturn n;"),
    ]
}

/// Round-26 adversarial set: what the summaries of those callees must say.
#[test]
fn adversarial_callees_are_summarized_exactly_or_not_at_all() {
    let mut mock = Mock::default().native("Natives.Fill16", vec![bounded(0, 16, false, true), NONE]);
    for (pc, parameters, body) in compiled_callees() {
        mock = mock.script(pc, &parameters, body);
    }
    // Reassigned parameter: nothing through the first pointer, four bytes through the second.
    assert_eq!(mock.summary(0xB0), Some(vec![NONE, bounded(0, 4, false, true)]));
    // Reassigned on one path: the join of two different pointers is not one pointer.
    assert_eq!(mock.summary(0xB8), Some(vec![Use::Unbounded, Use::Unbounded]));
    // The full width of an unaligned store counts.
    assert_eq!(mock.summary(0xC0), Some(vec![bounded(4, 12, false, true)]));
    // Both writes count although a fault lies between them.
    assert_eq!(mock.summary(0xC8).unwrap()[0], bounded(0, 12, false, true));
    // A pointer stored to memory, even its own, is kept by that memory.
    assert_eq!(mock.summary(0xD0), Some(vec![Use::Unbounded]));
    // The far cell written on one path belongs to the Mod/Ref range.
    // (Its second parameter is tested against zero, which a pointer there would not survive.)
    assert_eq!(mock.summary(0xD8), Some(vec![bounded(0, 24, true, true), Use::Unbounded]));
    assert_eq!(mock.summary(0xE8), Some(vec![bounded(0, 4, false, true), bounded(0, 8, true, true)]));
    // Forwarded to a native without a Mod/Ref summary, and to one with a Mod/Ref summary at an offset.
    assert_eq!(mock.summary(0xF0), Some(vec![Use::Unbounded]));
    assert_eq!(mock.summary(0xF8), Some(vec![bounded(8, 24, false, true), NONE]));
    let none = Mock::default();
    for body in [
        // An offset or size that is not a small literal, or whose end overflows.
        "store_i8(arg0, 0xFFFFFFFFFFFFFFFFUL, 1);\nreturn 0;",
        "store_u64(arg0, 0x7FFFFFFFFFFFFFFCUL, 1);\nreturn 0;",
        "VmValue q = byte_offset(arg0, 0xFFFFFFFFFFFFFFF8UL);\nstore_u64(q, 0x0, 1);\nreturn 0;",
        "Vm.Intrinsic(\"clear_bytes\", 0, arg0, 0x7FFFFFFFFFFFFFFFUL);\nreturn 0;",
        // The pointer leaves in a multi-slot result, a ternary or a compound expression.
        "return new VmValues(1, arg0);",
        "VmValue x = (as_u32(arg1) != 0 ? arg0 : arg1);\nstore_i8(x, 0x0, 1);\nreturn 0;",
        "VmValue x = default;\nx = arg0;\nx <<= 1;\nreturn 0;",
        // A narrow read of the parameter cell itself observes pointer bits.
        "VmValue[] parameters = new VmValue[] { arg0, arg1 };\nref VmValue p0 = ref parameters[0];\nref VmValue p1 = ref parameters[1];\nVmValue x = load_i32(Vm.Address(parameters, 0), 0x0);\nreturn x;",
    ] {
        let uses = summarize(&["arg0", "arg1"], body, &none);
        assert!(uses[0] == Use::Unbounded || matches!(uses[0], Use::Bounded { lo, hi, .. } if lo < 0 || hi > 1 << 40), "{body}: {uses:?}");
    }
}

/// Round-26 adversarial set: call sites. Buffers of one call never overlap, also when the
/// two arguments are different addresses inside the same cells.
#[test]
fn aliasing_arguments_of_one_call_are_refused() {
    let mut mock = Mock::default();
    for (pc, parameters, body) in compiled_callees() {
        mock = mock.script(pc, &parameters, body);
    }
    let call = |args: &str| {
        format!("slot_0 = a;\nslot_1 = b;\nslot_2 = Vm.Address(stack, 0);\nVmValue r = Vm.Script(0x00000001U, 0x0000E8, 1, {args})[0];\nreturn Sum(slot_0, Sum(slot_1, r));")
    };
    for args in ["slot_2, slot_2", "slot_2, byte_offset(slot_2, 0x4)", "byte_offset(slot_2, 0x4), slot_2"] {
        assert_eq!(
            stack_outcome(&caller(&[0, 1], &[2], false, &call(args)), &mock),
            Outcome::Refused("overlapping call argument buffers"),
            "{args}"
        );
    }
    // Distinct cells: two images, each assigned back.
    let (text, stack, _) = rewrite(
        &caller(&[0, 1], &[2], false, &call("slot_2, Vm.Address(stack, 1)")),
        &mock,
        &mut Definitions::default(),
    );
    assert!(stack && text.contains("buffer_0") && text.contains("buffer_1"), "{text}");
}

const NATIVES: &str = "    static class Natives {
        public static VmValue Fill16(VmValue p, VmValue v) { Vm.Step(\"fill16\"); store_u64(p, 0, v); Vm.Step(\"half\"); store_u64(p, 8, Sum(v, 1)); return 1; }
        public static VmValue Peek4(VmValue p) { Vm.Step(\"peek4\"); return load_i32(p, 4); }
        public static VmValue Stash(VmValue p) { Vm.Step(\"stash\"); Kept = p; return 0; }
    }
";

/// Exports before/after C# for every call-site form, with callees that write exactly their
/// Mod/Ref range, one cell beyond a smaller one, or keep the pointer. `SC_MODREF_SEED=1..3`
/// replaces one summary by a wrong one; the run must then report a mismatch.
#[test]
fn export_compiled_modref_cases() {
    let Ok(directory) = std::env::var("SC_MODREF_TEST_DIR") else {
        return;
    };
    let mut mock = Mock::default()
        .native("Natives.Fill16", vec![bounded(0, 16, false, true), NONE])
        .native("Natives.Peek4", vec![bounded(4, 8, true, false)])
        .local("func_000010", 0x10)
        .local("func_000060", 0x60);
    for (pc, parameters, body) in compiled_callees() {
        mock = mock.script(pc, &parameters, body);
    }
    match std::env::var("SC_MODREF_SEED").ok().as_deref() {
        // The callee writes a ninth byte; keeps the pointer; writes although declared read-only.
        Some("1") => drop(mock.lies.insert(0x60, vec![bounded(0, 4, false, true)])),
        Some("2") => drop(mock.lies.insert(0x50, vec![bounded(0, 8, true, true)])),
        Some("3") => drop(mock.lies.insert(0x20, vec![bounded(2, 10, true, false)])),
        _ => {}
    }
    let script = |pc: u32, args: &str| format!("Vm.Script(0x00000001U, 0x{pc:06X}, 1, {args})[0]");
    let insert2 = "Array.Copy(stack, 0, stack, 3, 2);\nArray.Clear(stack, 0, 2);\nslot_2 = Vm.Address(stack, 0);\n";
    let mut cases: Vec<(Vec<usize>, Vec<usize>, bool, String)> = Vec::new();
    // Evaluation-stack temporaries passed to callees.
    for (pc, args) in [
        (0x10, "b, slot_2"),
        (0x20, "slot_2"),
        (0x30, "slot_2"),
        (0x60, "slot_2"),
        (0x70, "slot_2, b"),
        (0x80, "slot_2, b"),
        (0xA0, "slot_2"),
        (0x50, "slot_2"),
    ] {
        cases.push((
            vec![0, 1, 2, 3, 4],
            vec![],
            false,
            format!("Kept = default;\nslot_0 = Effect(a);\nslot_1 = Effect(b);\n{insert2}store_u64(slot_2, 0x0, a);\nVmValue r = {};\nVmValue t = {};\nreturn Sum(Sum(slot_0, slot_1), Sum(r, t));", script(pc, args), script(0x58, "b")),
        ));
    }
    // Round-26 adversarial callees on evaluation-stack temporaries (two cells, zeroed, then seeded).
    for (pc, args) in [
        (0xB0, "slot_2, Vm.Address(stack, 1)"),
        (0xB0, "b, slot_2"),
        (0xB8, "slot_2, Vm.Address(stack, 1)"),
        (0xC0, "slot_2"),
        (0xC8, "slot_2"),
        (0xD0, "slot_2"),
        (0xD8, "slot_2, b"),
        (0xE8, "slot_2, Vm.Address(stack, 1)"),
        (0xE8, "slot_2, slot_2"),
        (0xE8, "slot_2, byte_offset(slot_2, 0x4)"),
        (0xF0, "slot_2"),
        (0xF8, "slot_2, b"),
    ] {
        cases.push((
            vec![0, 1, 2, 3, 4],
            vec![],
            false,
            format!("Kept = default;\nslot_0 = Effect(a);\nslot_1 = Effect(b);\n{insert2}store_u64(slot_2, 0x0, a);\nVmValue r = {};\nVmValue t = {};\nreturn Sum(Sum(slot_0, slot_1), Sum(r, t));", script(pc, args), script(0x58, "b")),
        ));
    }
    // A callee called around a back edge with the address of a loop-carried cell.
    cases.push((
        vec![0, 1],
        vec![],
        false,
        format!("Kept = default;\nVmValue n = 3;\nslot_0 = Effect(a);\nL_1:\nslot_1 = Vm.Address(stack, 0);\nVmValue r = {};\nslot_0 = Sum(slot_0, r);\nn = unchecked(as_u32(n) - 1U);\nif (as_u32(n) != 0) goto L_1;\nreturn slot_0;", script(0x20, "slot_1")),
    ));
    // The same callees on frame cells.
    for call in [
        script(0xB0, "Vm.Address(locals, 0), Vm.Address(locals, 2)"),
        script(0xB8, "Vm.Address(locals, 0), Vm.Address(locals, 2)"),
        script(0xC0, "Vm.Address(locals, 1)"),
        script(0xC8, "Vm.Address(locals, 0)"),
        script(0xD0, "Vm.Address(locals, 1)"),
        script(0xD8, "Vm.Address(locals, 0), b"),
        script(0xE8, "Vm.Address(locals, 1), Vm.Address(locals, 1)"),
        script(0xE8, "Vm.Address(locals, 1), byte_offset(Vm.Address(locals, 1), 0x4)"),
        script(0xF0, "Vm.Address(locals, 2)"),
        script(0xF8, "Vm.Address(locals, 0), b"),
    ] {
        cases.push((
            vec![],
            vec![],
            true,
            format!("Kept = default;\nlocal_0 = Effect(a);\nlocal_1 = Effect(b);\nlocal_2 = 0x1122334455667788UL;\nlocal_3 = Sum(a, b);\nVmValue r = {call};\nVmValue t = {};\nreturn Sum(Sum(local_0, local_1), Sum(Sum(local_2, local_3), Sum(r, t)));", script(0x58, "a")),
        ));
    }
    // Two buffers: distinct, the same one twice, and a pointer stored into the other buffer.
    for (pc, args) in [
        (0x40, "slot_2, Vm.Address(stack, 1)"),
        (0x40, "slot_2, slot_2"),
        (0x90, "slot_2, Vm.Address(stack, 1)"),
        (0x90, "b, slot_2"),
    ] {
        cases.push((
            vec![0, 1, 2, 3, 4],
            vec![],
            false,
            format!("Kept = default;\nslot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = Vm.Address(stack, 0);\nVmValue r = {};\nreturn Sum(Sum(slot_0, r), Sum(load_i32(Vm.Address(stack, 1), 0x0), 1));", script(pc, args)),
        ));
    }
    // Local and native calls, a result discarded, a byte offset inside the buffer.
    cases.push((vec![0, 1, 2], vec![], false, "Kept = default;\nslot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = Vm.Address(stack, 0);\nfunc_000010(b, slot_2); // local\nVmValue n = Natives.Fill16(slot_2, a);\nVmValue q = byte_offset(slot_2, 0x8);\nVmValue m = Natives.Peek4(q);\nfunc_000060(Vm.Address(stack, 0));\nreturn Sum(Sum(slot_0, slot_1), Sum(n, m));".to_owned()));
    cases.push((vec![0, 1, 2], vec![], false, "Kept = default;\nslot_0 = Effect(a);\nslot_1 = Effect(b);\nslot_2 = Vm.Address(stack, 0);\nVmValue n = Natives.Stash(slot_2);\nVmValue t = Vm.Script(0x00000001U, 0x000058, 1, b)[0];\nreturn Sum(slot_0, slot_1);".to_owned()));
    // A stack address parked in a frame cell while frame addresses go to callees.
    for call in [
        script(0x10, "b, Vm.Address(locals, 0)"),
        script(0x10, "b, Vm.Address(locals, 1)"),
        script(0x20, "Vm.Address(locals, 0)"),
        script(0x30, "Vm.Address(locals, 2)"),
        script(0x60, "Vm.Address(locals, 2)"),
        script(0x50, "Vm.Address(locals, 0)"),
        script(0xA0, "Vm.Address(locals, 0)"),
        script(0x90, "Vm.Address(locals, 0), Vm.Address(locals, 2)"),
        "Natives.Fill16(Vm.Address(locals, 2), b)".to_owned(),
        "Natives.Fill16(Vm.Address(locals, 0), b)".to_owned(),
    ] {
        cases.push((
            vec![0, 1, 2],
            vec![],
            true,
            format!("Kept = default;\nlocal_0 = Effect(b);\nlocal_2 = 5;\nlocal_3 = Vm.Address(locals, 0);\nslot_0 = Effect(a);\n{INSERT}local_1 = slot_1;\nVmValue r = {call};\nVmValue p = local_1;\nstore_i16(p, 0x2, r);\nVmValue t = {};\nreturn Sum(Sum(slot_0, local_0), Sum(local_2, t));", script(0x58, "b")),
        ));
    }
    // Private frame arrays whose addresses only reach summarized callees (or not).
    for call in [
        script(0x10, "b, Vm.Address(locals, 0)"),
        script(0x20, "Vm.Address(locals, 1)"),
        script(0x60, "Vm.Address(locals, 2)"),
        script(0x40, "Vm.Address(locals, 0), Vm.Address(locals, 3)"),
        script(0x40, "Vm.Address(locals, 1), Vm.Address(locals, 1)"),
        script(0x70, "Vm.Address(locals, 0), b"),
        script(0x80, "Vm.Address(locals, 0), b"),
        script(0x50, "Vm.Address(locals, 3)"),
        "Natives.Fill16(Vm.Address(locals, 1), b)".to_owned(),
        "Natives.Peek4(Vm.Address(locals, 3))".to_owned(),
    ] {
        cases.push((
            vec![],
            vec![],
            true,
            format!("Kept = default;\nlocal_0 = Effect(a);\nlocal_1 = Effect(b);\nlocal_2 = 0x1122334455667788UL;\nlocal_3 = Sum(a, b);\nVmValue r = {call};\nVmValue t = {};\nreturn Sum(Sum(local_0, local_1), Sum(Sum(local_2, local_3), Sum(r, t)));", script(0x58, "a")),
        ));
    }
    let mut methods = String::from("    static VmValue Kept;\n");
    methods.push_str(NATIVES);
    let mut dispatch = String::from("    static VmValue Dispatch(int pc, VmValue[] a) {\n        switch (pc) {\n");
    for (pc, parameters, body) in compiled_callees() {
        let signature = parameters.iter().map(|name| format!("VmValue {name}")).collect::<Vec<_>>().join(", ");
        methods.push_str(&format!("    static VmValue func_{pc:06X}({signature})\n    {{\n{body}\n    }}\n"));
        let args = (0..parameters.len()).map(|index| format!("a[{index}]")).collect::<Vec<_>>().join(", ");
        dispatch.push_str(&format!("            case 0x{pc:X}: return func_{pc:06X}({args});\n"));
    }
    dispatch.push_str("            default: throw new Exception(\"no callee\");\n        }\n    }\n");
    methods.push_str(&dispatch);
    let mut calls = String::from("        Vm.Dispatch = Dispatch;\n");
    let mut helpers = Definitions::default();
    let (mut stack_gone, mut locals_gone, mut kept) = (0, 0, 0);
    for (index, (cells, scalars, locals, body)) in cases.iter().enumerate() {
        let source = caller(cells, scalars, *locals, body);
        let mut definitions = Definitions::default();
        let (output, stack, frame) = rewrite(&source, &mock, &mut definitions);
        stack_gone += usize::from(stack && !cells.is_empty());
        locals_gone += usize::from(frame && *locals);
        kept += usize::from(output == source);
        helpers.merge(definitions);
        for (name, text) in [("Before", &source), ("After", &output)] {
            methods.push_str(&format!(
                "    static VmValue {name}{index}(VmValue a, VmValue b)\n    {{\n        VmValue[] heap = Heap();\n{text}\n    }}\n"
            ));
        }
        calls.push_str(&format!("        Compare({index}, Before{index}, After{index});\n"));
    }
    let mut helper = Vec::new();
    helpers.write(&mut helper).unwrap();
    let runtime = stack_sroa::tests::RUNTIME.replace(
        "public static class Vm {",
        "public static class Vm {\n    public static Func<int, VmValue[], VmValue> Dispatch;\n    public static VmValues Script(uint program, int pc, int returns, params VmValue[] args) { Step(\"script:\" + pc.ToString(\"X\")); return new VmValues(Dispatch(pc, args)); }",
    );
    assert!(runtime.contains("Dispatch(pc, args)"));
    let program = runtime
        .replace("//METHODS", &(methods + std::str::from_utf8(&helper).unwrap()))
        .replace("//CALLS", &calls)
        .replace("//REWRITTEN", &(stack_gone + locals_gone).to_string());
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
    eprintln!(
        "{} exported cases: evaluation stack removed in {stack_gone}, frame array removed in {locals_gone}, {kept} left unchanged",
        cases.len()
    );
}

#[test]
fn verified_builtin_modref_scalarizes_guid_constructor_calls() {
    let mock = Mock::default().builtin_use(21, 1, vec![bounded(0, 16, false, true), NONE, NONE]);
    let body = "Vm.Builtin(21, 1, 0, Vm.Address(locals, 0), a, b);\nreturn Sum(local_0, local_1);";
    let source = caller(&[], &[], true, body);
    let (text, _, locals_gone) = rewrite(&source, &mock, &mut Definitions::default());
    assert!(locals_gone, "{text}");
    assert!(
        text.contains("VmValues buffer_0 = new VmValues(local_0, local_1);\nVm.Builtin(21, 1, 0, Vm.Address(buffer_0, 0), a, b);\nlocal_0 = buffer_0[0];\nlocal_1 = buffer_0[1];"),
        "{text}"
    );
    // Without the verified builtin summary, the call strictly refuses.
    let (_, _, locals_strict) = rewrite(&source, &Mock::default(), &mut Definitions::default());
    assert!(!locals_strict);
}

#[test]
fn address_field_hook_uses_bounded_image_under_temporaries_assumption() {
    let body = "local_0 = a;\nlocal_1 = b;\nVm.Intrinsic(\"address_field_hook\", 0, obj, 0x10, 16, Vm.Address(locals, 0), 0x1CE);\nreturn local_0;";
    let source = caller(&[], &[], true, body);
    let (_, _, strict_gone) = rewrite(&source, &Mock::default(), &mut Definitions::default());
    assert!(!strict_gone);

    let assumed = Mock {
        assumptions: Assumptions { temporaries: true, scratch_cells: false, partial_frame: false },
        ..Mock::default()
    };
    let (text, _, locals_gone) = rewrite(&source, &assumed, &mut Definitions::default());
    assert!(locals_gone, "{text}");
    assert!(
        text.contains("Vm.Intrinsic(\"address_field_hook\", 0, obj, 0x10, 16, Vm.Address(new VmValues(local_0, local_1), 0), 0x1CE);"),
        "{text}"
    );
}
