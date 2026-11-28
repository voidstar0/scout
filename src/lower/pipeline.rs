//! Multi-stage decompilation pipeline applied to each lowered function and to the finished script.
//!
//! Each function passes through five explicit stages:
//! 1. **Stack lifting & scalarization** (`lift_and_scalarize`): lifts operand-stack traffic into
//!    temporaries, separates non-escaping locals from address-taken frames, runs copy propagation
//!    and dead-store elimination, and applies stack/frame SROA.
//! 2. **Value optimization** (`optimize_values`): jump threading, constant folding, and expression
//!    simplification (including switch recovery and structured control flow).
//! 3. **High-level idiom recovery** (`recover_idioms`): object views, array traversals, records,
//!    scratch/return/registry aggregates, handle pairs, event views, callbacks, and native literals.
//! 4. **Late structuring & finalization** (`structure_and_finalize`): forward substitution of
//!    single-use temporaries, typed locals, and late control-flow cleanup.
//! 5. **Whole-script presentation** (`finish_script`): cross-function parameter views, bound
//!    delegate naming, and wrapper/constant presentation.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::{
    aggregate_scratch, callbacks, collections, const_fold, copy_prop, event_views, expr_prop, expr_simplify,
    frame_escape, frame_sroa, handle_pairs, jump_threading, late_control, late_structure, modref, object_views,
    param_views, records, registry_records, return_records, scratch_values, script_calls, stack_escape, stack_lift,
    stack_sroa, typed_locals, Emitter,
};
use crate::op;

pub(super) const COMMENT_WRAP_WIDTH: usize = 120;
const MAX_INHERITANCE_DEPTH: usize = 64;

impl<'a> Emitter<'a> {
    /// Run the readable lifting, optimization, idiom-recovery, and structuring pipeline on the
    /// active function body (`self.func.lines`).
    pub(super) fn optimize_function(&mut self, entry_pc: u32) {
        let _p_fn = crate::profile::span("pipe.optimize_function");
        let native_effects = {
            let _p = crate::profile::span("pipe.native_output_effects");
            self.native_output_effects()
        };
        let lines = std::mem::take(&mut self.func.lines);

        // Stage 1: Lift evaluation stack, separate non-escaping frame storage, propagate copies.
        let lines = {
            let _p = crate::profile::span("pipe.1_lift_and_flat");
            self.lift_and_prepare_flat(lines, &native_effects)
        };
        if self.flat_only {
            self.func.lines = lines;
            return;
        }

        // Stage 2: Scalar replacement of aggregates (stack & frame SROA).
        let lines = {
            let _p = crate::profile::span("pipe.2a_stack_sroa");
            self.recover_stack_sroa(lines, entry_pc, &native_effects)
        };
        let lines = {
            let _p = crate::profile::span("pipe.2b_frame_sroa");
            self.recover_frame_sroa(lines, entry_pc, &native_effects)
        };

        // Stage 3: Value optimization, constant folding, switch recovery & expression simplification.
        let lines = {
            let _p = crate::profile::span("pipe.3_optimize_values");
            self.optimize_values(lines, entry_pc)
        };

        // Stage 4: High-level idiom & aggregate recovery.
        let lines = {
            let _p = crate::profile::span("pipe.4_recover_idioms");
            self.recover_idioms(lines, entry_pc)
        };

        // Stage 5: Late expression propagation, typed locals & control-flow structuring.
        self.func.lines = {
            let _p = crate::profile::span("pipe.5_structure_finalize");
            self.structure_and_finalize(lines, entry_pc)
        };
    }

    /// Stage 1: Operand-stack lifting, escape-bounded storage separation, and copy propagation/DSE.
    fn lift_and_prepare_flat(
        &self,
        lines: Vec<String>,
        native_effects: &[stack_escape::NativeOutputEffect],
    ) -> Vec<String> {
        let lines = { let _p = crate::profile::span("pipe.1.stack_lift"); stack_lift::simplify(lines) };
        let lines = { let _p = crate::profile::span("pipe.1.flatten_jump_tables"); expr_simplify::flatten_literal_jump_tables(lines) };
        let lines = {
            let _p = crate::profile::span("pipe.1.stack_escape");
            if native_effects.is_empty() {
                stack_escape::recover(lines)
            } else {
                stack_escape::recover_with_effects(lines, native_effects)
            }
        };
        let lines = { let _p = crate::profile::span("pipe.1.frame_escape"); frame_escape::recover(lines) };
        let _p = crate::profile::span("pipe.1.copy_prop");
        copy_prop::simplify(lines)
    }

    /// Stage 3: Jump threading, constant folding, initial object views, and expression simplification.
    fn optimize_values(&mut self, lines: Vec<String>, entry_pc: u32) -> Vec<String> {
        self.sync_hash_bits();
        let lines = if std::env::var_os("SC_NO_VALUE_FLOW").is_none() {
            let _p = crate::profile::span("pipe.3.jump_threading");
            let (lines, summary) = jump_threading::recover_with_summary(lines, &self.helpers.hash_bits_cache);
            if std::env::var_os("SC_VALUE_FLOW_STATS").is_some() && summary != jump_threading::Summary::default() {
                eprintln!("value-flow\t{:08X}\t{:06X}\t{summary:?}", self.context.program.identifier, entry_pc);
            }
            lines
        } else {
            lines
        };
        let lines = { let _p = crate::profile::span("pipe.3.const_fold"); const_fold::simplify(lines) };
        let lines = { let _p = crate::profile::span("pipe.3.object_views"); object_views::recover(lines, &mut self.helpers.object_views) };
        let _p = crate::profile::span("pipe.3.expr_simplify");
        expr_simplify::simplify_with_constants(lines, &self.helpers.hash_bits_cache)
    }

    /// Stage 4: Collections, views, frame-backed records, handle pairs, events, and callbacks.
    fn recover_idioms(&mut self, lines: Vec<String>, entry_pc: u32) -> Vec<String> {
        let lines = { let _p = crate::profile::span("pipe.4.collections"); collections::recover(lines, &mut self.helpers.collections) };
        let lines = {
            let _p = crate::profile::span("pipe.4.obj_views_post");
            let lines = self.helpers.object_views.simplify_values(lines);
            let lines = self.helpers.object_views.simplify_bits(lines);
            self.helpers.object_views.label_control_masks(lines)
        };
        let lines = { let _p = crate::profile::span("pipe.4.records"); records::recover(lines, &mut self.helpers.records) };
        let lines = { let _p = crate::profile::span("pipe.4.scratch_values"); scratch_values::recover(lines, &mut self.helpers.scratch_values) };
        let lines = { let _p = crate::profile::span("pipe.4.aggregate_scratch"); aggregate_scratch::recover(lines, &mut self.helpers.aggregate_scratch) };
        let mut lines = { let _p = crate::profile::span("pipe.4.return_records"); return_records::recover(lines, &mut self.helpers.return_records) };
        if self.function_names.get(&entry_pc) == Some(&format!("Inferred_CreateCompoundLoadConfig_{entry_pc:06X}")) {
            lines = self.helpers.return_records.label_compound_load_fields(lines);
        }
        let registry_outputs = self.registry_outputs();
        let mut lines = { let _p = crate::profile::span("pipe.4.registry_records"); registry_records::recover(lines, &mut self.helpers.registry_records, &registry_outputs) };
        if self.body_hints.get(&entry_pc).is_some_and(|hint| hint.name == "InitializeCompoundFromRegistry") {
            lines = self.helpers.registry_records.label_compound_roles(lines);
        }
        self.register_pair_natives();
        let mut lines = { let _p = crate::profile::span("pipe.4.handle_pairs"); handle_pairs::recover(lines, &mut self.helpers.handle_pairs) };
        if let Some((kind, parameter)) = self.event_view_kind(entry_pc) {
            lines = event_views::recover(lines, &mut self.helpers.event_views, kind, parameter);
        }
        let lines = { let _p = crate::profile::span("pipe.4.placement_outputs"); self.name_placement_outputs(lines) };
        let lines = {
            let _p = crate::profile::span("pipe.4.callbacks");
            let view_handles = self.helpers.object_views.immutable_handles(&lines);
            let lines = callbacks::recover(
                lines,
                &mut self.helpers.callbacks,
                self.context.program.identifier,
                &self.function_names,
                &view_handles,
            );
            callbacks::name_roles(lines)
        };
        let lines = { let _p = crate::profile::span("pipe.4.bit_tests"); const_fold::simplify_bit_tests(lines) };
        let lines = self.name_researched_locals(entry_pc, lines);
        let lines = self.format_native_float_literals(lines);
        let lines = self.helpers.object_views.simplify_slot_stores(lines);
        script_calls::annotate_vehicle_preset_mode5(lines)
    }

    fn event_view_kind(&self, entry_pc: u32) -> Option<(event_views::Kind, &'static str)> {
        let name = self.function_names.get(&entry_pc)?;
        if name == &format!("Inferred_OnAreaMembershipChanged_{entry_pc:06X}") {
            Some((event_views::Kind::Membership, "membershipEvent"))
        } else if name == &format!("Inferred_ConfigureNamedResource_{entry_pc:06X}") {
            Some((event_views::Kind::NamedResource, "resourceEvent"))
        } else {
            None
        }
    }

    /// Stage 5: Forward substitution of single-use temporaries, typed locals, and late structuring.
    fn structure_and_finalize(&self, lines: Vec<String>, entry_pc: u32) -> Vec<String> {
        let lines = { let _p = crate::profile::span("pipe.5.expr_prop"); expr_prop::recover(lines) };
        let lines = { let _p = crate::profile::span("pipe.5.typed_locals"); typed_locals::recover(lines) };
        let lines = { let _p = crate::profile::span("pipe.5.frame_sroa_low"); frame_sroa::simplify_low_reads(lines) };
        let lines = { let _p = crate::profile::span("pipe.5.late_structure"); late_structure::recover(lines) };
        if std::env::var_os("SC_NO_LATE_CONTROL").is_none() {
            let _p = crate::profile::span("pipe.5.late_control");
            let (lines, summary) = late_control::recover_with_summary(lines);
            if std::env::var_os("SC_LATE_CONTROL_STATS").is_some() {
                eprintln!("late-control\t{:08X}\t{:06X}\t{summary:?}", self.context.program.identifier, entry_pc);
            }
            return lines;
        }
        lines
    }

    /// Whole-script readable presentation passes run after every function has been lowered.
    pub(super) fn finish_script(&mut self, functions: &mut [Vec<String>]) {
        if std::env::var_os("SC_NO_PARAM_VIEWS").is_none() {
            let _p = crate::profile::span("pipe.finish.param_views");
            let facts = { let _p = crate::profile::span("pipe.finish.param_view_facts"); self.param_view_facts() };
            let summary = param_views::recover(
                functions,
                &facts,
                &mut self.helpers.object_views,
                &mut self.helpers.callbacks,
            );
            if std::env::var_os("SC_PARAM_VIEW_STATS").is_some() {
                eprintln!("param-views {:08X}: {summary:?}", self.context.program.identifier);
            }
        }
        // Must stay last: it replaces the raw VM call text that earlier passes match.
        if std::env::var_os("SC_NO_PRESENTATION").is_none() {
            let _p = crate::profile::span("pipe.finish.presentation");
            for lines in functions.iter_mut() {
                *lines = callbacks::name_bound_delegates(std::mem::take(lines));
            }
            self.present(functions);
        }
    }

    /// Interprocedural Mod/Ref oracle for the SROA passes. `SC_NO_MODREF` disables it.
    fn callee_oracle(&self) -> Option<modref::Oracle<'_>> {
        let _p = crate::profile::span("pipe.2.callee_oracle");
        if std::env::var_os("SC_NO_MODREF").is_some() {
            return None;
        }
        Some(
            modref::Oracle::new(
                self.context.program,
                self.context.symbols,
                self.context.dependencies,
                &self.local_names,
                &self.helpers.native_modref_cache,
                &self.helpers.boxed_type_sizes,
            )
            .assuming(self.assumptions),
        )
    }

    /// Promote static evaluation-stack arrays into scalar locals (`stack_sroa`), keeping the array
    /// form when a record or registry adapter applies directly to it.
    fn recover_stack_sroa(
        &mut self,
        lines: Vec<String>,
        entry_pc: u32,
        effects: &[stack_escape::NativeOutputEffect],
    ) -> Vec<String> {
        if std::env::var_os("SC_NO_STACK_CELLS").is_some() {
            return lines;
        }
        stack_sroa::set_survey_context(self.context.program.identifier, entry_pc);
        let mut definitions = stack_sroa::Definitions::default();
        self.sync_native_modref();
        let oracle = self.callee_oracle();
        let (cells, mut outcome) = stack_sroa::recover_with_effects(
            lines.clone(),
            effects,
            oracle.as_ref().map(|oracle| oracle as &dyn stack_sroa::Callees),
            &mut definitions,
        );
        drop(oracle);
        let recovered = matches!(outcome, stack_sroa::Outcome::Recovered { .. });
        let adapted = recovered && self.array_form_adapter_applies(lines.clone(), entry_pc);
        if adapted {
            outcome = stack_sroa::Outcome::Refused("a record or registry adapter applies to the array form");
        }
        if std::env::var_os("SC_STACK_CELL_STATS").is_some() && outcome != stack_sroa::Outcome::Skipped {
            eprintln!("stack-cells\t{:08X}\t{entry_pc:06X}\t{outcome:?}", self.context.program.identifier);
        }
        if !recovered || adapted {
            return lines;
        }
        self.helpers.stack_sroa.merge(definitions);
        copy_prop::simplify(cells)
    }

    /// Promote private frame arrays (`locals`, `parameters`) into scalar locals (`frame_sroa`).
    fn recover_frame_sroa(
        &mut self,
        lines: Vec<String>,
        entry_pc: u32,
        effects: &[stack_escape::NativeOutputEffect],
    ) -> Vec<String> {
        if std::env::var_os("SC_NO_FRAME_CELLS").is_some() {
            return lines;
        }
        let mut definitions = stack_sroa::Definitions::default();
        self.sync_native_modref();
        let oracle = self.callee_oracle();
        let (cells, mut outcomes) = frame_sroa::recover(
            lines.clone(),
            effects,
            oracle.as_ref().map(|oracle| oracle as &dyn stack_sroa::Callees),
            &mut definitions,
        );
        drop(oracle);
        let recovered = outcomes.iter().any(|(_, outcome)| matches!(outcome, stack_sroa::Outcome::Recovered { .. }));
        let cells = if recovered { copy_prop::simplify(cells) } else { cells };
        let adapted = recovered && {
            let array = self.array_form_adapter_changes(lines.clone(), entry_pc);
            array.iter().any(|changed| *changed != 0) && {
                let cell = self.array_form_adapter_changes(cells.clone(), entry_pc);
                array.iter().zip(cell).any(|(array, cell)| cell < *array)
            }
        };
        if adapted {
            for (_, outcome) in &mut outcomes {
                *outcome = stack_sroa::Outcome::Refused("a record or registry adapter applies to the array form");
            }
        }
        if std::env::var_os("SC_FRAME_CELL_STATS").is_some() {
            for (array, outcome) in &outcomes {
                eprintln!("frame-cells\t{:08X}\t{entry_pc:06X}\t{array}\t{outcome:?}", self.context.program.identifier);
            }
        }
        if !recovered || adapted {
            return lines;
        }
        self.helpers.stack_sroa.merge(definitions);
        cells
    }

    /// Dry run of the storage adapters on throwaway definitions to decide between array and scalar form.
    fn array_form_adapter_applies(&mut self, lines: Vec<String>, entry_pc: u32) -> bool {
        self.array_form_adapter_changes(lines, entry_pc).iter().any(|changed| *changed != 0)
    }

    /// Line counts rewritten by each array-form adapter (records, aggregate scratch, return records,
    /// registry records). Kept in sync with `recover_idioms`.
    fn array_form_adapter_changes(&mut self, lines: Vec<String>, entry_pc: u32) -> [usize; 4] {
        let _p = crate::profile::span("pipe.2.array_form_adapter");
        // Fast syntactic precondition: none of the four array-form adapters (records,
        // aggregate_scratch, return_records, registry_records) can match without at least one of
        // these markers, and none of the preliminary passes below introduce them.
        let mut has_locals = false;
        let mut has_stack = false;
        let mut has_any_array = false;
        let mut has_clear_bytes_addr = false;
        let mut has_clear_24_40 = false;
        let mut has_return_values = false;
        let mut has_zero_slots_2 = false;
        let mut has_copy_bytes = false;
        let mut maybe_adapted = false;
        for line in &lines {
            let trimmed = line.trim_end();
            if line.contains("Array.Copy(stack,") && trimmed.ends_with(", 5);") {
                maybe_adapted = true;
                break;
            }
            if line.contains("VmValue[] ") {
                has_any_array = true;
                if line.contains("VmValue[] locals = new VmValue[") {
                    has_locals = true;
                } else if line.contains("VmValue[] stack = new VmValue[") {
                    has_stack = true;
                }
            }
            if line.contains("Vm.Intrinsic(\"clear_bytes\", 0, Vm.Address(") {
                has_clear_bytes_addr = true;
                if trimmed.ends_with(", 24);") || trimmed.ends_with(", 40);") {
                    has_clear_24_40 = true;
                }
            }
            if line.contains("return new VmValues(") {
                has_return_values = true;
            }
            if line.contains("zero_slots(2)") {
                has_zero_slots_2 = true;
            }
            if line.contains("\"copy_bytes\"") {
                has_copy_bytes = true;
            }
            if (has_any_array && has_clear_bytes_addr && (has_clear_24_40 || has_return_values))
                || (has_zero_slots_2 && has_copy_bytes)
            {
                maybe_adapted = true;
                break;
            }
        }
        if !maybe_adapted && has_locals && has_stack {
            let registry_outputs = self.registry_outputs();
            if !registry_outputs.is_empty()
                && lines.iter().any(|l| registry_outputs.iter().any(|o| l.contains(o.qualified_name())))
            {
                maybe_adapted = true;
            }
        }
        if !maybe_adapted {
            return [0; 4];
        }
        self.sync_hash_bits();
        let mut saved_views = std::mem::take(&mut self.helpers.object_views);
        let mut probe = object_views::Definitions::default();
        let lines = object_views::recover(const_fold::simplify(lines), &mut probe);
        let lines = expr_simplify::simplify_with_constants(lines, &self.helpers.hash_bits_cache);
        let lines = collections::recover(lines, &mut collections::Definitions::default());
        let lines = probe.simplify_values(lines);
        let lines = probe.simplify_bits(lines);
        let lines = probe.label_control_masks(lines);

        let mut changes = [0; 4];
        let before = lines.clone();
        let lines = records::recover(lines, &mut records::Definitions::default());
        changes[0] = changed_line_count(&before, &lines);

        let lines = scratch_values::recover(lines, &mut scratch_values::Definitions::default());
        let before = lines.clone();
        let lines = aggregate_scratch::recover(lines, &mut aggregate_scratch::Definitions::default());
        changes[1] = changed_line_count(&before, &lines);

        let before = lines.clone();
        let mut return_records = return_records::Definitions::default();
        let mut lines = return_records::recover(lines, &mut return_records);
        if self.function_names.get(&entry_pc) == Some(&format!("Inferred_CreateCompoundLoadConfig_{entry_pc:06X}")) {
            lines = return_records.label_compound_load_fields(lines);
        }
        changes[2] = changed_line_count(&before, &lines);

        let before = lines.clone();
        let registry_outputs = self.registry_outputs();
        let lines = registry_records::recover(lines, &mut registry_records::Definitions::default(), &registry_outputs);
        changes[3] = changed_line_count(&before, &lines);

        std::mem::swap(&mut self.helpers.object_views, &mut saved_views);
        changes
    }

    /// Script-wide evidence for typed parameter views; see `param_views`.
    fn param_view_facts(&self) -> param_views::Facts {
        let program = self.context.program;
        let foreign = self.foreign_references();
        let parents: HashMap<u32, crate::roles::TypeRef> = crate::roles::Metadata::parse(program)
            .map(|metadata| metadata.types.iter().map(|ty| (ty.id.index, ty.parent)).collect())
            .unwrap_or_default();
        let derives = |mut index: u32, base: u32| {
            let mut steps = 0;
            while index != base {
                match parents.get(&index) {
                    Some(crate::roles::TypeRef::Script(id))
                        if id.program == program.identifier && steps < MAX_INHERITANCE_DEPTH =>
                    {
                        index = id.index;
                        steps += 1;
                    }
                    _ => return false,
                }
            }
            true
        };
        let mut functions = HashMap::new();
        for &pc in self.context.function_starts.iter() {
            let role = self.function_roles.get(&pc);
            let owners: BTreeSet<u32> = role
                .map(|role| role.owners.iter().filter(|o| o.owner.program == program.identifier).map(|o| o.owner.index))
                .into_iter()
                .flatten()
                .collect();
            let declaring = owners.iter().copied().find(|&base| owners.iter().all(|&ty| derives(ty, base)));
            functions.insert(
                pc,
                param_views::FunctionFacts {
                    self_type: declaring.and_then(|index| self.type_expression(u64::from(index))),
                    virtual_method: role.is_some_and(|role| !role.owners.is_empty()),
                    closed: role.is_none_or(|role| !role.is_main && role.export_hashes.is_empty())
                        && !foreign.contains(&pc),
                    handle_sites: role.map_or(0, |role| role.handle_sites.len()),
                    direct_callers: role.map(|role| role.direct_callers.clone()).unwrap_or_default(),
                },
            );
        }
        param_views::Facts { program: program.identifier, functions }
    }

    /// PCs of this program named by a call, function handle, or method table of any other linked program.
    fn foreign_references(&self) -> HashSet<u32> {
        let identifier = self.context.program.identifier;
        let mut result = HashSet::new();
        for metadata in self.context.symbols.roles.metadata.values().filter(|m| m.program != identifier) {
            for handle in metadata.types.iter().flat_map(|ty| ty.methods.iter()) {
                if let Some(target) = handle.target.filter(|target| target.program == identifier) {
                    result.insert(target.pc);
                }
            }
        }
        for other in self.context.dependencies.values() {
            if other.identifier == identifier || !other.imports.iter().any(|import| import.program_id == identifier) {
                continue;
            }
            let Ok(instructions) = other.instructions() else {
                result.extend(self.context.function_starts.iter().copied());
                continue;
            };
            for ins in &instructions {
                if (op::is_script_call(ins.opcode) || ins.opcode == op::LOAD_FUNCTION)
                    && other.import_provider(ins.u(0, 1)) == Some(identifier)
                {
                    result.insert(ins.u_from(1) as u32);
                }
            }
        }
        result
    }
}

/// Multiset count of lines in `before` not matched by an identical line in `after`.
fn changed_line_count(before: &[String], after: &[String]) -> usize {
    let mut remaining: HashMap<&str, usize> = HashMap::new();
    for line in after {
        *remaining.entry(line.as_str()).or_default() += 1;
    }
    before
        .iter()
        .filter(|line| match remaining.get_mut(line.as_str()) {
            Some(count) if *count != 0 => {
                *count -= 1;
                false
            }
            _ => true,
        })
        .count()
}
