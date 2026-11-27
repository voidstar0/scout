//! Comparisons, arithmetic, unary operators and increments.

use super::Emitter;
use crate::instruction::Instruction;
use crate::op;

impl Emitter<'_> {
    pub(super) fn lower_math(&mut self, ins: &Instruction, slot: u64) -> bool {
        let opcode = ins.opcode;
        if let Some(operation) = op::binary(opcode) {
            let items = self.pop(2);
            let kind = operation.kind;
            let rhs = if operation.is_shift() {
                format!("(int)as_u32({})", items[1])
            } else {
                format!("as_{kind}({})", items[1])
            };
            let expression = format!("as_{kind}({}) {} {rhs}", items[0], operation.operator);
            if operation.is_comparison {
                self.push(format!("({expression} ? 1U : 0U)"));
            } else {
                self.push(format!("unchecked({expression})"));
            }
            return true;
        }
        match opcode {
            // Test against zero.
            0xc5..=0xc8 => {
                let kind = if matches!(opcode, 0xc5 | 0xc7) { "u32" } else { "u64" };
                let relation = if opcode < 0xc7 { "==" } else { "!=" };
                let value = self.pop_one();
                self.push(format!("(as_{kind}({value}) {relation} 0 ? 1U : 0U)"));
            }
            0x126 | 0x127 | 0x12e..=0x131 => {
                let kind = match opcode {
                    0x126 => "u32",
                    0x127 => "u64",
                    0x12e => "i32",
                    0x12f => "i64",
                    0x130 => "f32",
                    _ => "f64",
                };
                let operator = if matches!(opcode, 0x126 | 0x127) { '~' } else { '-' };
                let value = self.pop_one();
                self.push(format!("unchecked({operator}as_{kind}({value}))"));
            }
            0x102 | 0x109 => {
                let sign = if opcode == 0x102 { '+' } else { '-' };
                let value = self.pop_one();
                self.push(format!("unchecked(as_u32({value}) {sign} 1U)"));
            }
            // Increment/decrement a slot in place; the 0x107 family also pushes the old value.
            0x103 | 0x104 | 0x107 | 0x108 | 0x10a | 0x10b | 0x10e | 0x10f => {
                let frame = if matches!(opcode, 0x103 | 0x107 | 0x10a | 0x10e) { "parameters" } else { "locals" };
                let sign = if opcode < 0x10a { '+' } else { '-' };
                if matches!(opcode, 0x107 | 0x108 | 0x10e | 0x10f) {
                    self.push(format!("as_u32({frame}[{slot}])"));
                }
                self.write(format!("{frame}[{slot}] = unchecked(as_u32({frame}[{slot}]) {sign} 1U);"));
            }
            _ => return false,
        }
        true
    }
}
