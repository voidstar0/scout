//! Array value-element loads (`183`): slot counts proven per function by stack balance.
//!
//! Handler `03DE33C5` pops an array and an index and pushes `ceil(array.elementSize / 8)` slots,
//! reading the element size from the array header at run time; no operand names it. The site
//! still has one static stack effect, so the function's own balance equations (every exit
//! leaves exactly the returned slots, every join has one height; `stack_depth`) can fix it.
//!
//! The program is first listed in raw mode with every such site left as its marker. For each
//! function the equations are solved with one unknown per site. A count is used only if those
//! equations determine it uniquely, every equation and height bound of the function holds, and
//! it is at least one slot. Sites that share an equation with another undetermined site, or
//! whose paths end at an instruction that is still unresolved, stay unresolved.
//!
//! One further fact joins sites: the element size belongs to the array object. Sites of one
//! function whose array operand is the same parameter, pushed directly, read the same object
//! as long as the function never stores to that parameter and never takes a parameter address;
//! they therefore share one unknown (`r + r = 4` then gives two slots each).
use std::collections::HashMap;

use super::stack_lift::delta;
use super::stack_depth;
use super::{Emitter, ListingOptions};
use crate::error::{Error, Result};
use crate::instruction::Instruction;
use crate::virtual_signatures::Key;

const ELEMENT_LOAD: u16 = 0x183;

/// The balance identity of one element-load site within a program listing.
fn site(pc: u32) -> Key {
    Key::stack_effect(ELEMENT_LOAD, pc, 2)
}

impl Emitter<'_> {
    /// Slot counts of this program's element loads, keyed by PC.
    pub(super) fn prove_element_slots(
        &mut self,
        instructions: &[Instruction],
        options: ListingOptions,
    ) -> Result<HashMap<u32, u64>> {
        if !instructions.iter().any(|ins| ins.opcode == ELEMENT_LOAD) {
            return Ok(HashMap::new());
        }
        self.probing_elements = true;
        let mut text = Vec::new();
        let listed = self.listing(instructions, &mut text, ListingOptions { raw: true, ..options });
        self.probing_elements = false;
        listed?;
        let text = String::from_utf8(text).map_err(|e| Error::new(format!("listing is not UTF-8: {e}")))?;
        let unknown: HashMap<u32, Key> =
            instructions.iter().filter(|ins| ins.opcode == ELEMENT_LOAD).map(|ins| (ins.pc, site(ins.pc))).collect();
        Ok(prove(&text, &unknown))
    }

    pub(super) fn lower_element_load(&mut self, ins: &Instruction) -> bool {
        if ins.opcode != ELEMENT_LOAD || self.probing_elements {
            return false;
        }
        let Some(&slots) = self.element_slots.get(&ins.pc) else { return false };
        // An out-of-range index yields zeroed slots; the count does not depend on the index.
        self.call(&format!("Vm.Intrinsic(\"array_get_value\", {slots}"), 2, slots, "");
        true
    }
}

/// Solve each function of a raw listing separately and keep the uniquely determined counts.
fn prove(listing: &str, unknown: &HashMap<u32, Key>) -> HashMap<u32, u64> {
    let mut proven = HashMap::new();
    for (_, lines) in stack_depth::functions(listing) {
        let groups = shared_parameter_arrays(&lines, unknown);
        let unknown: HashMap<u32, Key> =
            unknown.iter().map(|(pc, key)| (*pc, groups.get(pc).copied().unwrap_or(*key))).collect();
        let unknown = &unknown;
        let evidence = stack_depth::analyze(&lines, unknown);
        if evidence.keys.is_empty() {
            continue;
        }
        let solution = stack_depth::solve([&evidence]);
        // One contradiction discredits the model for this function: use nothing from it.
        if !solution.rejected.values().all(|reason| *reason == stack_depth::Rejection::Undetermined) {
            continue;
        }
        // Zero slots is not an element; such a solution means the function is not understood.
        if solution.proven.values().any(|proof| proof.returns == 0) {
            continue;
        }
        for (pc, key) in unknown {
            if let Some(proof) = solution.proven.get(key) {
                proven.insert(*pc, proof.returns);
            }
        }
    }
    proven
}

fn marker_pc(line: &str) -> Option<u32> {
    let digits = line.trim().strip_prefix("Unresolved(0x")?.split_once('U')?.0;
    u32::from_str_radix(digits, 16).ok()
}

/// Element-load sites of one raw function whose array operand is the same never-modified
/// parameter, mapped to the identity of the first such site.
fn shared_parameter_arrays(lines: &[String], unknown: &HashMap<u32, Key>) -> HashMap<u32, Key> {
    let mut groups = HashMap::new();
    // Any parameter address may be used to write any parameter cell, and any evaluation-stack
    // address may be used to overwrite the array operand after it was pushed (audit EL1: `1D8`
    // and a store through it). Without such an address a stack cell changes only through the
    // statements that name `stack`, which `array_parameter` inspects.
    if lines.iter().any(|line| line.contains("Vm.Address(parameters") || line.contains("Vm.Address(stack")) {
        return groups;
    }
    let stored = |parameter: u64| {
        let cell = format!("parameters[{parameter}]");
        let alias = format!("p{parameter}");
        lines.iter().any(|line| {
            let text = line.trim();
            // A store, or any use of the `ref` alias beyond its own declaration.
            text.strip_prefix(&cell).is_some_and(|rest| rest.trim_start().starts_with('=') && !rest.contains("=="))
                || (!text.starts_with("ref VmValue ")
                    && super::stack_lift::tokens(text).iter().any(|range| text[range.clone()] == alias))
        })
    };
    let mut first: HashMap<u64, Key> = HashMap::new();
    for (index, line) in lines.iter().enumerate() {
        let Some(key) = marker_pc(line).and_then(|pc| unknown.get(&pc).map(|key| (pc, *key))) else { continue };
        let Some(parameter) = array_parameter(lines, index) else { continue };
        if stored(parameter) {
            continue;
        }
        groups.insert(key.0, *first.entry(parameter).or_insert(key.1));
    }
    groups
}

/// The parameter index pushed as the array operand of the element load at `marker`, if the
/// preceding straight-line code pushes exactly `parameters[k]` into that slot.
fn array_parameter(lines: &[String], marker: usize) -> Option<u64> {
    // Heights relative to the marker: the array is the slot at -2, the index at -1.
    let mut after = 0i64;
    for index in (0..marker).rev() {
        let text = lines[index].trim();
        if text.ends_with(':')
            || text.starts_with("Unresolved(")
            || text.contains("goto ")
            || super::stack_lift::begins_with_keyword(text, "return")
        {
            return None;
        }
        let before = after - delta(text)?;
        if before < -2 {
            return None;
        }
        // Between the push of the array and the load, only pushes may write stack cells: an
        // in-place store, a block move or a clear could replace the array operand.
        if rewrites_stack_cells(text) {
            return None;
        }
        if before == -2 && after == -1 {
            let name = text.strip_prefix("stack[sp++] = ")?.strip_suffix(';')?;
            let definition = format!("VmValue {name} = parameters[");
            let source = lines[..index].iter().rev().take(4).find_map(|line| line.trim().strip_prefix(&definition))?;
            return source.strip_suffix("];")?.parse().ok();
        }
        after = before;
    }
    None
}

/// A raw statement that may change an evaluation-stack cell other than by pushing a value:
/// `stack[...] = ...` that is not `stack[sp++] = ...`, a block operation on the array, or the
/// array passed by reference.
fn rewrites_stack_cells(text: &str) -> bool {
    if let Some(rest) = text.strip_prefix("stack[") {
        let Some((index, value)) = rest.split_once(']') else { return true };
        let assigned = value.trim_start().strip_prefix('=').is_some_and(|rest| !rest.starts_with('='));
        return assigned && index != "sp++";
    }
    ["Array.Copy(", "Array.Clear(", "ref stack", "out stack", "stack.", "(stack,", "(stack)", ", stack,", ", stack)"]
        .iter()
        .any(|form| text.contains(form))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn listing(body: &str) -> String {
        format!("    [VmFunction(0x000010)]\n    public static VmValue f()\n    {{\n{body}    }}\n")
    }

    fn marker(pc: u32) -> String {
        format!("        Unresolved(0x{pc:06X}U, 0x183U, \"\", \"sub_3DE33C5\");\n")
    }

    fn unknown(pcs: &[u32]) -> HashMap<u32, Key> {
        pcs.iter().map(|&pc| (pc, site(pc))).collect()
    }

    const PUSH: &str = "        stack[sp++] = v;\n";

    #[test]
    fn an_exit_fixes_the_only_element_load_of_its_path() {
        // array, index -> r slots; two are dropped, one is returned: r = 3.
        let text = listing(&format!("{PUSH}{PUSH}{}        sp -= 2;\n        return stack[sp - 1];\n", marker(0x20)));
        assert_eq!(prove(&text, &unknown(&[0x20])), HashMap::from([(0x20, 3)]));
    }

    #[test]
    fn two_loads_in_one_equation_stay_unresolved_but_a_loop_can_separate_them() {
        let both = format!(
            "{PUSH}{PUSH}{}{PUSH}{PUSH}{}        sp -= 4;\n        return stack[sp - 1];\n",
            marker(0x20),
            marker(0x30)
        );
        assert!(prove(&listing(&both), &unknown(&[0x20, 0x30])).is_empty());
        // The back edge fixes the first load (two slots consumed per iteration); the exit then
        // fixes the second.
        let looped = format!(
            "    L_000018:\n{PUSH}{PUSH}{}        sp -= 2;\n        if (c) goto L_000018;\n{PUSH}{PUSH}{}        sp -= 2;\n        return stack[sp - 1];\n",
            marker(0x20),
            marker(0x30)
        );
        assert_eq!(prove(&listing(&looped), &unknown(&[0x20, 0x30])), HashMap::from([(0x20, 2), (0x30, 3)]));
    }

    #[test]
    fn loads_from_one_unmodified_parameter_share_their_count() {
        let array = |name: &str, parameter: u32| {
            format!("        VmValue {name} = parameters[{parameter}];\n        stack[sp++] = {name};\n")
        };
        // tmp = a[i]; a[i] = a[j]; a[j] = tmp, with a two-slot element: r + r = 4.
        let swap = |second: u32, extra: &str| {
            format!(
                "{}{PUSH}{}        sp -= 2;\n{PUSH}{PUSH}{}{PUSH}{}        sp -= 4;\n{extra}        return;\n",
                array("a", 0),
                marker(0x20),
                array("b", second),
                marker(0x30)
            )
        };
        let void = |body: &str| listing(body).replace("VmValue f()", "void f()");
        assert_eq!(prove(&void(&swap(0, "")), &unknown(&[0x20, 0x30])), HashMap::from([(0x20, 2), (0x30, 2)]));
        // Different parameters, a store to the parameter, or a parameter address keep them apart.
        assert!(prove(&void(&swap(1, "")), &unknown(&[0x20, 0x30])).is_empty());
        assert!(prove(&void(&swap(0, "        parameters[0] = v;\n")), &unknown(&[0x20, 0x30])).is_empty());
        assert!(prove(&void(&swap(0, "        p0 = v;\n")), &unknown(&[0x20, 0x30])).is_empty());
        let address = swap(0, "        VmValue q = Vm.Address(parameters, 0);\n");
        assert!(prove(&void(&address), &unknown(&[0x20, 0x30])).is_empty());
        // Audit EL1: the pushed array operand may be replaced before the load. A stack address
        // anywhere in the function, an in-place store or a block operation between the push
        // and the load each keep the sites apart.
        let overwritten = |statement: &str| {
            swap(0, "").replacen(
                "        VmValue b = parameters[0];\n        stack[sp++] = b;\n",
                &format!("        VmValue b = parameters[0];\n        stack[sp++] = b;\n        {statement}\n"),
                1,
            )
        };
        for statement in [
            "stack[sp - 1] = parameters[1];",
            "Array.Copy(stack, sp - 2, stack, sp - 1, 1);",
            "Array.Clear(stack, sp - 1, 1);",
            "Shuffle(stack, sp);",
        ] {
            assert!(overwritten(statement).contains(statement));
            assert!(prove(&void(&overwritten(statement)), &unknown(&[0x20, 0x30])).is_empty(), "{statement}");
        }
        let through_address = swap(0, "        VmValue q = Vm.Address(stack, sp - 1);\n");
        assert!(prove(&void(&through_address), &unknown(&[0x20, 0x30])).is_empty());
        // A read of the popped cells and an ordinary push between them change nothing.
        let harmless = overwritten("VmValue seen = stack[sp - 1];");
        assert_eq!(prove(&void(&harmless), &unknown(&[0x20, 0x30])), HashMap::from([(0x20, 2), (0x30, 2)]));
        // The array operand must be the parameter itself, not a value computed from it.
        let computed =
            swap(0, "").replacen("VmValue b = parameters[0];", "VmValue b = load_u64(parameters[0], 0x8);", 1);
        assert!(prove(&void(&computed), &unknown(&[0x20, 0x30])).is_empty());
    }

    #[test]
    fn contradictions_zero_counts_and_other_unresolved_paths_prove_nothing() {
        // Two exits demand different counts.
        let conflict = format!(
            "{PUSH}{PUSH}{}        if (c) goto L_000040;\n        return stack[sp - 1];\n    L_000040:\n        sp -= 1;\n        return stack[sp - 1];\n",
            marker(0x20)
        );
        assert!(prove(&listing(&conflict), &unknown(&[0x20])).is_empty());
        // A count of zero slots is not an element.
        let zero = format!("{PUSH}{PUSH}{PUSH}{}        return stack[sp - 1];\n", marker(0x20));
        assert!(prove(&listing(&zero), &unknown(&[0x20])).is_empty());
        // The only path continues into another unresolved instruction.
        let blocked = format!(
            "{PUSH}{PUSH}{}        Unresolved(0x000030U, 0x0ECU, \"\", \"sub_0\");\n        return stack[sp - 1];\n",
            marker(0x20)
        );
        assert!(prove(&listing(&blocked), &unknown(&[0x20])).is_empty());
    }
}
