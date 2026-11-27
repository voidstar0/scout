//! Recover immediate one-slot value construction from its address-based compiler lowering.
//!
//! INSERT(1,2); STORE leaves a freshly zeroed value, not the temporary address. Folding is allowed
//! only before any evaluation-stack address has escaped and when no edge enters the STORE.
use super::Emitter;
use crate::instruction::Instruction;
use crate::op;

impl Emitter<'_> {
    pub(super) fn fold_value_constructor(&mut self, insert: &Instruction, store: &Instruction) -> bool {
        if !self.readable || self.func.stack_escaped || !is_value_constructor(insert, store) {
            return false;
        }
        let field = op::field_store(store.opcode).unwrap();
        let offset = field.base + store.u_from(0);
        let value = self.pop_one();
        let expression = match field.kind {
            "i8" => format!("unchecked((ulong)(byte)as_u32({value}) << {})", offset * 8),
            "i16" => format!("unchecked((ulong)(ushort)as_u32({value}) << {})", offset * 8),
            "i32" if offset == 0 => format!("(ulong)as_u32({value})"),
            "i32" => format!("unchecked((ulong)as_u32({value}) << {})", offset * 8),
            _ => value,
        };
        self.push(expression);
        true
    }
}

/// The scratch address is consumed by the very next store and cannot be observed outside the
/// pair. Callers must also exclude branch targets at the second instruction. Reference stores
/// are excluded: their VM handlers perform write-barrier bookkeeping not modeled by a pure copy.
pub(super) fn is_value_constructor(insert: &Instruction, store: &Instruction) -> bool {
    if insert.opcode != op::INSERT_SLOTS || insert.u(0, 1) != 1 || insert.u(1, 1) != 2 {
        return false;
    }
    let Some(field) = op::field_store(store.opcode) else {
        return false;
    };
    let width = match field.kind {
        "i8" => 1,
        "i16" => 2,
        "i32" => 4,
        "u64" => 8,
        _ => return false,
    };
    field.base + store.u_from(0) + width <= 8
}

/// An address created later in the instruction stream can survive a backward edge. Therefore
/// escape is a function-wide property, never the lexical position of the first address opcode.
/// If any real address operation remains, even otherwise-foldable pairs retain physical writes.
pub(super) fn requires_physical_stack(body: &[Instruction], labels: &std::collections::HashSet<i64>) -> bool {
    let mut index = 0;
    while index < body.len() {
        let ins = &body[index];
        if let Some(next) = body.get(index + 1) {
            if !labels.contains(&i64::from(next.pc)) && is_value_constructor(ins, next) {
                index += 2;
                continue;
            }
        }
        // Nonpositive DUP_DEPTH can observe popped cells above the logical stack top. Their
        // previous writes remain observable even though no address was explicitly constructed.
        if (ins.opcode == 0x37 && ins.s() <= 0)
            || matches!(ins.opcode, 0x49..=0x4f | 0x170 | 0x171 | 0x1cd..=0x1d0 | 0x1d8 | 0x1f7)
        {
            return true;
        }
        index += 1;
    }
    false
}
