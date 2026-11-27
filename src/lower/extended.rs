//! Additional semantics recovered from the shipped x64 interpreter.
//!
//! These are byte/slot operations, not guessed source-level vector types. See
//! docs/vm-semantics.md for the handler instructions and remaining uncertainties.
use super::Emitter;
use crate::instruction::Instruction;
use crate::op::{self, ARRAY_HEADER_BYTES, OBJECT_HEADER_BYTES, RUNTIME_SPECIALIZED_FLAG, SLOT_BYTES};

const BLOCK128_BYTES: u64 = 16;

/// The SIMD-backed field forms all copy 16 bytes. The opcode determines the header bias;
/// aligned versus unaligned x64 accesses do not change the byte-level listing semantics.
fn block128(opcode: u16) -> Option<(bool, u64)> {
    match opcode {
        0x1ef => Some((false, OBJECT_HEADER_BYTES)),
        0x1f0 => Some((true, OBJECT_HEADER_BYTES)),
        0x1f1 => Some((false, ARRAY_HEADER_BYTES)),
        0x1f2 => Some((true, ARRAY_HEADER_BYTES)),
        0x1f3 => Some((false, 0)),
        0x1f4 => Some((true, 0)),
        _ => None,
    }
}

impl Emitter<'_> {
    pub(super) fn lower_extended(&mut self, ins: &Instruction) -> bool {
        if let Some((store, bias)) = block128(ins.opcode) {
            let offset = bias + ins.u(0, 1);
            if store {
                let values = self.pop(3);
                let destination = format!("byte_offset({}, 0x{offset:X})", values[0]);
                self.copy_value_to_address(&destination, &values[1..], BLOCK128_BYTES);
            } else {
                let object = self.pop_one();
                self.copy_value_from_address(&format!("byte_offset({object}, 0x{offset:X})"), BLOCK128_BYTES);
            }
            return true;
        }
        match ins.opcode {
            // Select one decoded immediate DWORD using the old low DWORD as the condition.
            // The handler writes only [top-8..top-4): the old upper DWORD remains observable.
            // Pop/push snapshots retain the same physical cell whenever its address can escape.
            0x0eb => {
                let value = self.pop_one();
                let zero = ins.u(0, 4);
                let nonzero = ins.u(4, 4);
                let zero = self.hash_literal(zero, zero as u32, false);
                let nonzero = self.hash_literal(nonzero, nonzero as u32, false);
                self.push(format!(
                    "unchecked((as_u64({value}) & 0xFFFFFFFF00000000UL) | (as_u32({value}) != 0 ? {nonzero} : {zero}))"
                ));
            }
            // Both handlers immediately dispatch the following opcode without touching the stack.
            0x15d | 0x160 => {}
            // MOVSXD rdx,[top-8], then a QWORD store; unlike the narrow conversion family,
            // this explicitly defines all 64 bits and is not an identity on negative i32 values.
            0x161 => {
                let value = self.pop_one();
                self.push(format!("unchecked((long)as_i32({value}))"));
            }
            // MOV edx,[top-8] clears RDX's upper half before the QWORD store.
            0x164 => {
                let value = self.pop_one();
                self.push(format!("(ulong)as_u32({value})"));
            }
            // Two-slot parameter traffic; local equivalents 1EC/1ED already exist in slots.rs.
            0x1ea => {
                let slot = ins.u(0, 1);
                self.push(format!("parameters[{slot}]"));
                self.push(format!("parameters[{}]", slot + 1));
            }
            0x1eb => {
                let slot = ins.u(0, 1);
                let values = self.pop(2);
                self.write(format!("parameters[{slot}] = {};", values[0]));
                self.write(format!("parameters[{}] = {};", slot + 1, values[1]));
            }
            // Store two local slots without consuming the stack values.
            0x1ee => {
                let slot = ins.u(0, 1);
                let first = self.peek(2);
                let second = self.peek(1);
                self.write(format!("locals[{slot}] = {first};"));
                self.write(format!("locals[{}] = {second};", slot + 1));
            }
            // Same program/import-global address resolution as the scalar global forms.
            0x1f5 | 0x1f6 => {
                let import = ins.u(0, 1);
                let Some(provider) = self.context.program.import_provider(import) else {
                    self.unresolved(Some("invalid 128-bit global reference"));
                    return true;
                };
                let offset = ins.u(1, 4);
                let address = format!(
                    "byte_offset(Vm.Address(Vm.Globals(0x{provider:08X}U), 0x{:X}), {})",
                    offset / 8,
                    offset % 8,
                );
                if ins.opcode == 0x1f5 {
                    self.copy_value_from_address(&address, BLOCK128_BYTES);
                } else {
                    let values = self.pop(2);
                    self.copy_value_to_address(&address, &values, BLOCK128_BYTES);
                }
            }
            // Discard a stack block, move its 16-byte field to the base, and retain two slots.
            // Keep the same backing storage: the source and destination can overlap or alias.
            op::MOVE_STACK_BLOCK128 => {
                self.flush_stack();
                self.func.stack_escaped = true;
                self.write(format!("sp -= {};", ins.u(0, 1)));
                let destination = "Vm.Address(stack, sp)".to_string();
                self.intrinsic(
                    "move_bytes",
                    false,
                    &[
                        destination.clone(),
                        format!("byte_offset({destination}, {})", ins.u(1, 1)),
                        BLOCK128_BYTES.to_string(),
                    ],
                );
                self.write("sp += 2;");
            }
            // Copy a value-type payload to the address beneath its slot representation.
            op::STORE_VALUE_TYPED => {
                let index = ins.u_from(0);
                let Some(info) = self.type_info(index) else {
                    self.unresolved(Some(&format!("typed value store type_{index:08X}")));
                    return true;
                };
                if info.flags & RUNTIME_SPECIALIZED_FLAG != 0 {
                    // The handler looks up a replacement runtime descriptor before reading size.
                    self.unresolved(Some(&format!("runtime-specialized value store {}", info.name)));
                    return true;
                }
                let values = self.pop(info.slots() + 1);
                self.copy_value_to_address(&values[0], &values[1..], info.size);
            }
            _ => return false,
        }
        true
    }

    pub(super) fn copy_value_from_address(&mut self, source: &str, size: u64) {
        self.copy_value_from_address_named(source, size, "value");
    }

    pub(super) fn copy_value_from_address_named(&mut self, source: &str, size: u64, temp_prefix: &str) {
        let slots = size.div_ceil(SLOT_BYTES);
        let buffer = self.temporary(temp_prefix);
        self.write(format!("VmValues {buffer} = zero_slots({slots});"));
        if size > 0 {
            self.intrinsic("copy_bytes", false, &[format!("Vm.Address({buffer}, 0)"), source.into(), size.to_string()]);
        }
        for slot in 0..slots {
            self.push(format!("{buffer}[{slot}]"));
        }
    }

    pub(super) fn copy_value_to_address(&mut self, destination: &str, values: &[String], size: u64) {
        if size > 0 {
            self.intrinsic(
                "copy_bytes",
                false,
                &[destination.into(), format!("Vm.Address(new VmValues({}), 0)", values.join(", ")), size.to_string()],
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcodes;

    #[test]
    fn block_forms_match_the_interpreter_handler_families() {
        let cases = [
            (0x1ef, 0x03de2ded, false, 8),
            (0x1f0, 0x03de2b51, true, 8),
            (0x1f1, 0x03de4ee1, false, 24),
            (0x1f2, 0x03de3536, true, 24),
            (0x1f3, 0x03de457a, false, 0),
            (0x1f4, 0x03de6956, true, 0),
        ];
        for (op, rva, store, bias) in cases {
            assert_eq!(opcodes::info(op).unwrap().handler, rva);
            assert_eq!(block128(op), Some((store, bias)));
        }
    }
}
