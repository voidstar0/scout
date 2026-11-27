//! Parameter/local slot traffic, constants and stack manipulation.

use super::Emitter;
use crate::instruction::Instruction;
use crate::op;
use crate::text::ascii_string_literal;

const PARAMETERS: &str = "parameters";
const LOCALS: &str = "locals";

/// Opcodes below 0x0c address the parameter frame; the rest address locals.
fn frame(opcode: u16) -> &'static str {
    if opcode < 0x0c {
        PARAMETERS
    } else {
        LOCALS
    }
}

impl Emitter<'_> {
    pub(super) fn lower_slots(&mut self, ins: &Instruction, slot: u64) -> bool {
        let opcode = ins.opcode;
        match opcode {
            // Load one slot: explicit index (0x01, 0x0c) or implied by the opcode.
            0x01 | 0x0c | 0x02..=0x06 | 0x0d..=0x13 | 0x189 => {
                let index = match opcode {
                    0x02..=0x06 => u64::from(opcode - 0x02),
                    0x0d..=0x13 => u64::from(opcode - 0x0d),
                    // Same operation as 0x0c with a u16 local index.
                    0x189 => ins.u(0, 2),
                    _ => slot,
                };
                self.push(format!("{}[{index}]", frame(opcode)));
            }
            // Load a run of consecutive slots.
            0x07 | 0x08 | 0x14 | 0x15 | 0x1ec | 0x18a => {
                // 0x18a is 0x14 with u16 first slot and u16 count.
                let (slot, count) = match opcode {
                    0x1ec => (slot, 2),
                    0x18a => (ins.u(0, 2), ins.u(2, 2)),
                    _ => (slot, ins.u(1, 1)),
                };
                for index in slot..slot + count {
                    self.push(format!("{}[{index}]", frame(opcode)));
                }
            }
            // Store one slot; 0x20 stores the top of stack without popping it.
            0x09 | 0x17 | 0x20 | 0x18..=0x1e | 0x18c => {
                let frame = if opcode == 0x09 { PARAMETERS } else { LOCALS };
                let index = match opcode {
                    0x18..=0x1e => u64::from(opcode - 0x18),
                    // Same operation as 0x17 with a u16 local index.
                    0x18c => ins.u(0, 2),
                    _ => slot,
                };
                let value = if opcode == 0x20 {
                    if self.readable {
                        self.peek(1)
                    } else {
                        "stack[sp - 1]".to_string()
                    }
                } else {
                    self.pop_one()
                };
                self.write(format!("{frame}[{index}] = {value};"));
            }
            // Store a run of consecutive slots.
            0x0a | 0x1f | 0x1ed | 0x18d => {
                let frame = if opcode == 0x0a { PARAMETERS } else { LOCALS };
                // 0x18d is 0x1f with u16 first slot and u16 count.
                let (slot, count) = match opcode {
                    0x1ed => (slot, 2),
                    0x18d => (ins.u(0, 2), ins.u(2, 2)),
                    _ => (slot, ins.u(1, 1)),
                };
                for (index, value) in (slot..).zip(self.pop(count)) {
                    self.write(format!("{frame}[{index}] = {value};"));
                }
            }
            op::LOAD_PARAM_ADDR | op::LOAD_LOCAL_ADDR | op::LOAD_LOCAL_ADDR_WIDE => {
                let frame = if opcode == op::LOAD_PARAM_ADDR { PARAMETERS } else { LOCALS };
                let slot = if opcode == op::LOAD_LOCAL_ADDR_WIDE { ins.u(0, 2) } else { slot };
                self.push(format!("Vm.Address({frame}, {slot})"));
            }
            _ => return self.lower_constants(ins, slot) || self.lower_stack(ins, slot),
        }
        true
    }

    fn lower_constants(&mut self, ins: &Instruction, value: u64) -> bool {
        match ins.opcode {
            0x21..=0x2a => self.push((ins.opcode - 0x21).to_string()),
            0x2b => self.push("-1"),
            0x2c => self.push("0x3F800000U /* 1.0f bits */"),
            0x2d => self.push(value.to_string()),
            0x2e | 0x2f => {
                let signed = ins.s();
                let bits = if signed < 0 { signed as u64 } else { ins.u_from(0) };
                let literal = self.hash_literal(bits, ins.u_from(0) as u32, signed < 0);
                self.push(literal);
            }
            0x30 => self.push(format!("0x{:016X}UL", ins.u_from(0))),
            0x31 | 0x32 => {
                let width = if ins.opcode == 0x31 { 1 } else { 4 };
                for offset in (0..ins.operands().len()).step_by(width) {
                    let value = ins.u(offset, width);
                    if self.readable && width == 4 {
                        let literal = self.hash_literal(value, value as u32, false);
                        self.push(literal);
                    } else {
                        let name = if width == 4 {
                            self.context.symbols.hash_names.comment(value as u32)
                        } else {
                            String::new()
                        };
                        self.push(format!("0x{value:X}U{name}"));
                    }
                }
            }
            0x33 => self.push(format!("0x{:X}UL", 1u64 << (value & 63))),
            op::PUSH_STRING => self.lower_string(ins),
            _ => return false,
        }
        true
    }

    fn lower_string(&mut self, ins: &Instruction) {
        let raw = match self.context.program.string_literal(ins.u_from(0)) {
            Ok(raw) => raw,
            Err(error) => return self.unresolved(Some(error.message())),
        };
        let expression = std::str::from_utf8(raw).map_or_else(
            |_| {
                let bytes: Vec<String> = raw.iter().map(|b| format!("0x{b:02X}")).collect();
                format!("Vm.StringLiteralBytes(new byte[] {{ {} }})", bytes.join(", "))
            },
            |text| format!("Vm.StringLiteral({})", ascii_string_literal(text)),
        );
        self.push(expression);
    }

    pub(super) fn peek(&mut self, depth: i64) -> String {
        if self.readable && depth > 0 && (depth as usize) <= self.func.virtual_stack.len() {
            return self.func.virtual_stack[self.func.virtual_stack.len() - depth as usize].clone();
        }
        self.flush_stack();
        format!("stack[sp - ({depth})]")
    }

    fn lower_stack(&mut self, ins: &Instruction, count: u64) -> bool {
        match ins.opcode {
            // Duplicate: DUP the top value, DUP_N `count` copies, DUP_AT a value at a signed depth.
            op::DUP..=op::DUP_AT => {
                let copies = if ins.opcode == op::DUP_N { count } else { 1 };
                let depth = if ins.opcode == op::DUP_AT { ins.s() } else { copies as i64 };
                for _ in 0..copies {
                    let value = self.peek(depth);
                    self.push(value);
                }
            }
            op::POP if self.readable => {
                self.pop(1);
            }
            op::POP_N if self.readable => {
                self.pop(count);
            }
            op::POP => self.write("sp -= 1;"),
            op::POP_N => self.write(format!("sp -= {count};")),
            // Rotate the top `count` values so the topmost becomes the deepest.
            op::ROTATE if count == 0 => self.unresolved(Some("zero-sized rotate")),
            op::ROTATE => {
                let mut items = self.pop(count);
                items.rotate_right(1);
                for item in items {
                    self.push(item);
                }
            }
            op::INSERT_SLOTS => self.insert_slots(count, ins.u(1, 1)),
            _ => return false,
        }
        true
    }

    /// Open `zeroed` cleared slots plus an address slot beneath the top `kept - 1` values.
    pub(super) fn insert_slots(&mut self, zeroed: u64, kept: u64) {
        if kept == 0 {
            self.unresolved(Some("zero slots to shift"));
            return;
        }
        let start = format!("sp - {}", kept - 1);
        self.write(format!("Array.Copy(stack, {start}, stack, {start} + {}, {});", zeroed + 1, kept - 1));
        self.write(format!("Array.Clear(stack, {start}, {zeroed});"));
        self.write(format!("stack[{start} + {zeroed}] = Vm.Address(stack, {start});"));
        self.write(format!("sp += {};", zeroed + 1));
    }
}
