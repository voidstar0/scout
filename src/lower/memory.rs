//! Field loads/stores, block copies, arrays and program globals.

use super::Emitter;
use crate::instruction::Instruction;
use crate::op::{self, ARRAY_HEADER_BYTES, OBJECT_HEADER_BYTES, SLOT_BYTES};

impl Emitter<'_> {
    pub(super) fn lower_memory(&mut self, ins: &Instruction, operand: u64) -> bool {
        let opcode = ins.opcode;
        if let Some(field) = op::field_load(opcode) {
            let object = self.pop_one();
            self.push(format!("load_{}({object}, 0x{:X})", field.kind, field.base + ins.u_from(0)));
            return true;
        }
        if let Some(field) = op::field_store(opcode) {
            let items = self.pop(2);
            let offset = field.base + ins.u_from(0);
            self.write(format!("store_{}({}, 0x{offset:X}, {});", field.kind, items[0], items[1]));
            return true;
        }
        match opcode {
            // Fields of the object in parameter 0.
            0x3d | 0x3f | 0x55 | 0x57 => {
                let kind = if matches!(opcode, 0x3d | 0x55) { "i32" } else { "u64" };
                let base = if matches!(opcode, 0x3d | 0x3f) { 8 } else { 0 };
                self.push(format!("load_{kind}(parameters[0], 0x{:X})", operand + base));
            }
            0x41 | 0x59 | 0x19a | 0x1a9 => {
                let base = if matches!(opcode, 0x59 | 0x1a9) { 0 } else { 8 };
                let object = self.pop_one();
                self.push(format!("byte_offset({object}, 0x{:X})", base + ins.u_from(0)));
            }
            0x40 | 0x48 | 0x58 | 0xf3 | 0x199 | 0x1a8 => self.lower_block_load(ins, operand),
            0x49..=0x4e => {
                let address = self.take_stack_address(operand);
                self.push(format!("load_{}({address}, 0x{:X})", op::stack_load_kind(opcode), ins.u(1, 1)));
            }
            op::MOVE_STACK_BLOCK => self.lower_stack_move(ins, operand),
            // 0x78, the inverse copy form, is left unresolved so its operands stay visible.
            0x68 | 0x70 | 0x76 => self.lower_block_store(ins, operand),
            op::CLEAR_BYTES => {
                let destination = self.pop_one();
                self.intrinsic("clear_bytes", false, &[destination, ins.u_from(0).to_string()]);
            }
            0x105 | 0x106 | 0x10c | 0x10d => {
                let object = self.pop_one();
                let offset = operand + if matches!(opcode, 0x105 | 0x10c) { OBJECT_HEADER_BYTES } else { 0 };
                let sign = if opcode < 0x10c { '+' } else { '-' };
                self.write(format!(
                    "store_i32({object}, 0x{offset:X}, unchecked(as_i32(load_i32({object}, 0x{offset:X})) {sign} 1));"
                ));
            }
            0x9a | 0x9b | 0x17e..=0x182 => {
                let name = match opcode {
                    0x9a => "array_get_u64",
                    0x9b => "array_element_address",
                    0x17e => "array_get_i8",
                    0x17f => "array_get_u8",
                    0x180 => "array_get_i16",
                    0x181 => "array_get_u16",
                    _ => "array_get_i32",
                };
                let args = self.pop(2);
                self.intrinsic(name, true, &args);
            }
            op::ARRAY_SET_REF_SHORT | 0x184..=0x187 => {
                let name = match opcode {
                    0x184 => "array_set_u8",
                    0x185 => "array_set_u16",
                    0x186 => "array_set_u32",
                    _ => "array_set_ref",
                };
                let args = self.pop(3);
                self.intrinsic(name, false, &args);
            }
            op::BYTES_EQUAL => {
                let mut args = self.pop(2);
                args.push(ins.u_from(0).to_string());
                self.intrinsic("bytes_equal", true, &args);
            }
            op::ARRAY_INIT => {
                let args = self.pop(2);
                self.intrinsic("initialize_from_constant", false, &args);
            }
            op::ARRAY_LENGTH => {
                let args = self.pop(1);
                self.intrinsic("array_length", true, &args);
            }
            0x05f | 0x060 | 0x061 | 0x07c | 0x07d | 0x1af | 0x1b0 | 0x1b1 | 0x1c1 | 0x1c2 => {
                self.lower_global(ins, operand)
            }
            _ if op::global_load(opcode).is_some() || op::global_store(opcode).is_some() => {
                self.lower_global(ins, operand)
            }
            _ => return false,
        }
        true
    }

    /// Copy `size` bytes from an object field into fresh stack slots.
    fn lower_block_load(&mut self, ins: &Instruction, operand: u64) {
        let base = match ins.opcode {
            0x40 | 0x199 => OBJECT_HEADER_BYTES,
            0x48 => ARRAY_HEADER_BYTES,
            _ => 0,
        };
        let (offset, size) = match ins.opcode {
            0xf3 => (0, ins.u_from(0)),
            0x199 | 0x1a8 => (ins.u(0, 2), ins.u(2, 2)),
            _ => (operand, ins.u(1, 1)),
        };
        let source = self.pop_one();
        self.copy_value_from_address_named(&format!("byte_offset({source}, 0x{:X})", base + offset), size, "v");
    }

    /// Copy `size` bytes from stack slots into an object field.
    fn lower_block_store(&mut self, ins: &Instruction, offset: u64) {
        let base = match ins.opcode {
            0x68 => OBJECT_HEADER_BYTES,
            0x70 => ARRAY_HEADER_BYTES,
            _ => 0,
        };
        let size = ins.u(1, 1);
        let slots = size.div_ceil(SLOT_BYTES);
        let items = self.pop(slots + 1);
        if slots != 0 {
            self.copy_value_to_address(&format!("byte_offset({}, 0x{:X})", items[0], base + offset), &items[1..], size);
        }
    }

    /// Move `size` bytes from `offset` within a stack block down to its start, then keep them.
    fn lower_stack_move(&mut self, ins: &Instruction, depth: u64) {
        let (offset, size) = (ins.u(1, 1), ins.u(2, 1));
        let destination = self.take_stack_address(depth);
        if size != 0 {
            let args = [destination.clone(), format!("byte_offset({destination}, {offset})"), size.to_string()];
            self.intrinsic("move_bytes", false, &args);
            self.write(format!("sp += {};", size.div_ceil(SLOT_BYTES)));
        }
    }

    fn take_stack_address(&mut self, slots: u64) -> String {
        self.write(format!("sp -= {slots};"));
        "Vm.Address(stack, sp)".to_string()
    }

    /// Globals: `import` selects the providing program, then a byte offset into its global block.
    fn lower_global(&mut self, ins: &Instruction, import: u64) {
        let Some(provider) = self.context.program.import_provider(import) else {
            self.unresolved(Some("invalid global reference"));
            return;
        };
        let opcode = ins.opcode;
        let scalar = op::global_load(opcode).map(|s| (s, false)).or(op::global_store(opcode).map(|s| (s, true)));
        // 0x05f..=0x061 and 0x07c/0x07d carry a u8 byte offset; the 0x1af family a u32.
        let width = match scalar {
            Some(((_, width), _)) => width,
            None if matches!(opcode, 0x05f..=0x061 | 0x07c | 0x07d) => 1,
            None => 4,
        };
        let offset = ins.u(1, width);
        let globals = format!("Vm.Globals(0x{provider:08X}U)");
        let slot = format!("0x{:X}", offset / 8);
        let address = format!("Vm.Address({globals}, {slot})");
        let delta = offset % 8;
        match scalar {
            // The handlers read or write exactly the kind's bytes at the global byte offset.
            Some(((kind, _), false)) => return self.push(format!("load_{kind}({address}, {delta})")),
            Some(((kind, _), true)) => {
                let value = self.pop_one();
                return self.write(format!("store_{kind}({address}, {delta}, {value});"));
            }
            None => {}
        }
        match opcode {
            0x1c1 | 0x07c => {
                let kind = if opcode == 0x1c1 { "ref" } else { "u64" };
                let value = self.pop_one();
                self.write(format!("store_{kind}({address}, {delta}, {value});"));
            }
            0x1af | 0x05f if delta != 0 => self.push(format!("load_u64({address}, {delta})")),
            0x1af | 0x05f => self.push(format!("{globals}[{slot}]")),
            0x1b1 | 0x061 if delta != 0 => self.push(format!("byte_offset({address}, {delta})")),
            0x1b1 | 0x061 => self.push(address),
            // memcpy of `size` bytes from the top value slots into the global block; `1C2` is
            // the same with a u32 offset and a u16 size.
            0x07d | 0x1c2 => {
                let size = if opcode == 0x07d { ins.u(2, 1) } else { ins.u(5, 2) };
                let values = self.pop(size.div_ceil(8));
                if size != 0 {
                    let destination = if delta != 0 { format!("byte_offset({address}, {delta})") } else { address };
                    let args =
                        [destination, format!("Vm.Address(new VmValues({}), 0)", values.join(", ")), size.to_string()];
                    self.intrinsic("copy_bytes", false, &args);
                }
            }
            _ => {
                let size = if opcode == 0x060 { ins.u(2, 1) } else { ins.u(5, 2) };
                for base in (0..size).step_by(8) {
                    if delta == 0 && size - base >= 8 {
                        self.push(format!("{globals}[0x{:X}]", (offset + base) / 8));
                    } else {
                        let args = [address.clone(), (delta + base).to_string(), (size - base).min(8).to_string()];
                        self.intrinsic("load_partial_slot", true, &args);
                    }
                }
            }
        }
    }
}
