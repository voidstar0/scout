//! Function entry/exit, jumps, conditional branches and switches.

use super::Emitter;
use crate::analysis::{self, relative_target, returned_slots, ReturnKind};
use crate::instruction::Instruction;
use crate::op;
use crate::text::signed_hex;

impl Emitter<'_> {
    pub(super) fn lower_control(&mut self, ins: &Instruction) -> bool {
        let opcode = ins.opcode;
        if op::is_enter(opcode) || op::is_nop(opcode) {
            return true;
        }
        if op::is_exit(opcode) {
            self.lower_return(ins);
        } else if op::is_jump(opcode) {
            self.jump(relative_target(ins), None);
        } else if let Some(branch) = op::branch(opcode) {
            let items = self.pop(branch.operands);
            let rhs = if branch.operands == 2 { format!("as_{}({})", branch.kind, items[1]) } else { "0".into() };
            let condition = format!("as_{}({}) {} {rhs}", branch.kind, items[0], branch.relation);
            self.jump(relative_target(ins), Some(condition));
        } else if opcode == op::SWITCH {
            self.lower_switch(ins);
        } else {
            return false;
        }
        true
    }

    fn lower_return(&mut self, ins: &Instruction) {
        match self.func.return_kind {
            ReturnKind::Void => {
                self.flush_stack();
                self.write("return;");
            }
            ReturnKind::Value if self.readable => {
                let value = self.pop_one();
                self.flush_stack();
                self.write(format!("return {value};"));
            }
            ReturnKind::Value => self.write("return stack[sp - 1];"),
            ReturnKind::Values => {
                let values = self.pop(returned_slots(ins)).join(", ");
                self.flush_stack();
                self.write(format!("return new VmValues({values});"));
            }
        }
    }

    fn lower_switch(&mut self, ins: &Instruction) {
        let targets = self.branch_targets(ins);
        if targets.len() as u64 != ins.u(0, 4) || !targets.iter().all(|&t| self.in_body(t)) {
            self.unresolved(Some("switch targets"));
            return;
        }
        let selector = self.pop_one();
        self.flush_stack();
        self.write(format!("switch (as_u32({selector}))"));
        self.write("{");
        for (case, target) in targets.iter().enumerate() {
            self.write(format!("    case {case}U: goto L_{target:06X};"));
        }
        self.write("}");
    }

    fn jump(&mut self, target: i64, condition: Option<String>) {
        if !self.in_body(target) {
            self.unresolved(Some(&format!("branch target 0x{} outside function", signed_hex(target))));
            return;
        }
        self.flush_stack();
        let prefix = condition.map_or(String::new(), |c| format!("if ({c}) "));
        self.write(format!("{prefix}goto L_{target:06X};"));
    }

    fn in_body(&self, target: i64) -> bool {
        u32::try_from(target).is_ok_and(|pc| self.func.body_pcs.contains(&pc))
    }

    /// Every PC an instruction may transfer control to.
    pub(super) fn branch_targets(&self, ins: &Instruction) -> Vec<i64> {
        analysis::branch_targets(self.context.program, ins).unwrap_or_default()
    }
}
