//! Second batch of operations recovered from the shipped x64 interpreter.
//!
//! Every entry was read from its handler in `game.exe`; docs/vm-semantics.md
//! lists the handler RVA, operand layout and exact stack effect. Operations whose C# spelling
//! could differ from the x64 instruction (truncating float conversions, SIMD approximations,
//! libm calls, integer absolute value) are emitted as named intrinsics with exact arity rather
//! than as C# operators.
use super::Emitter;
use crate::instruction::Instruction;
use crate::op::{self, RUNTIME_SPECIALIZED_FLAG};
use crate::symbols::BUILTIN_TYPE_BASE;

/// A pure stack operation: intrinsic name, slots popped, slots pushed.
pub(crate) fn intrinsic(opcode: u16) -> Option<(&'static str, u64, u64)> {
    Some(match opcode {
        // libm imports, resolved through the import thunk each handler calls.
        0x11e => ("f32_fmod", 2, 1),
        0x11f => ("f64_fmod", 2, 1),
        0x137 => ("i32_pow", 2, 1),
        0x138 => ("i64_pow", 2, 1),
        0x139 => ("f32_pow", 2, 1),
        0x13a => ("f32_sin", 1, 1),
        0x13b => ("f32_asin", 1, 1),
        0x13c => ("f32_cos", 1, 1),
        0x13d => ("f32_acos", 1, 1),
        0x13e => ("f32_tan", 1, 1),
        0x13f => ("f32_atan", 1, 1),
        0x140 => ("f32_atan2", 2, 1),
        // Scalar helpers implemented inline by the handler.
        0x132 => ("i32_abs", 1, 1),
        0x133 => ("i64_abs", 1, 1),
        0x134 => ("f32_abs", 1, 1),
        0x135 => ("f32_sqrt", 1, 1),
        0x136 => ("f32_square", 1, 1),
        0x141 => ("i32_max", 2, 1),
        0x142 => ("u32_max", 2, 1),
        0x143 => ("i64_max", 2, 1),
        0x144 => ("u64_max", 2, 1),
        0x145 => ("f32_max", 2, 1),
        0x146 => ("i32_min", 2, 1),
        0x147 => ("u32_min", 2, 1),
        0x148 => ("i64_min", 2, 1),
        0x149 => ("u64_min", 2, 1),
        0x14a => ("f32_min", 2, 1),
        0x14b => ("f32_floor_plus_half", 1, 1),
        0x14c => ("f32_floor", 1, 1),
        0x14d => ("f32_ceil", 1, 1),
        0x14e => ("i32_clamp", 3, 1),
        0x14f => ("u32_clamp", 3, 1),
        0x150 => ("f32_clamp", 3, 1),
        0x151 => ("f32_lerp", 3, 1),
        0x152 => ("i32_sign", 1, 1),
        0x153 => ("i64_sign", 1, 1),
        0x154 => ("f32_sign", 1, 1),
        // CVTT* conversions return the x64 indefinite integer for NaN and out-of-range input.
        0x15e => ("f32_to_i32_truncate", 1, 1),
        0x15f => ("f64_to_i32_truncate", 1, 1),
        0x162 => ("f32_to_i64_truncate", 1, 1),
        0x163 => ("f64_to_i64_truncate", 1, 1),
        0x168 => ("u64_to_f32", 1, 1),
        // Four packed f32 lanes occupy two slots.
        0x1d9 => ("f32x4_add", 4, 2),
        0x1da => ("f32x4_sub", 4, 2),
        0x1db => ("f32x4_mul", 4, 2),
        0x1dc => ("f32x4_div_reciprocal", 4, 2),
        0x1dd => ("f32x4_min", 4, 2),
        0x1de => ("f32x4_max", 4, 2),
        0x1df => ("f32x4_clamp", 6, 2),
        0x1e0 => ("f32x4_lerp", 6, 2),
        0x1e1 => ("f32x4_scale", 3, 2),
        0x1e2 => ("f32x4_multiply_add", 6, 2),
        0x1e3 => ("f32x4_dot", 4, 1),
        0x1e4 => ("f32x4_normalize", 2, 2),
        0x1e5 => ("f32x4_splat", 1, 2),
        0x1e6 => ("f32x3_dot", 4, 1),
        0x1e7 => ("f32x3_normalize", 2, 2),
        0x1e8 => ("f32x3_from_scalars", 3, 2),
        _ => return None,
    })
}

/// Conversions whose C# cast is the same IEEE/two's-complement operation as the handler.
/// The result follows the listing's existing 32-bit convention: a DWORD (or f32) store is
/// represented by its typed value, as for the arithmetic families.
pub(crate) fn conversion(opcode: u16) -> Option<(&'static str, &'static str)> {
    Some(match opcode {
        0x155 | 0x156 => ("unchecked((int)(sbyte)as_u32(", "))"),
        0x157 | 0x158 => ("unchecked((uint)(byte)as_u32(", "))"),
        0x159 | 0x15a => ("unchecked((int)(short)as_u32(", "))"),
        0x15b | 0x15c => ("unchecked((uint)(ushort)as_u32(", "))"),
        0x165 => ("(float)as_i32(", ")"),
        0x166 => ("(float)as_u32(", ")"),
        0x167 => ("(float)as_i64(", ")"),
        0x169 => ("(float)as_f64(", ")"),
        0x16a => ("(double)as_i32(", ")"),
        0x16b => ("(double)as_u32(", ")"),
        0x16c => ("(double)as_i64(", ")"),
        0x16d => ("(double)as_u64(", ")"),
        0x16e => ("(double)as_f32(", ")"),
        _ => return None,
    })
}

impl Emitter<'_> {
    pub(super) fn lower_recovered(&mut self, ins: &Instruction) -> bool {
        if let Some((name, pops, pushes)) = intrinsic(ins.opcode) {
            self.call(&format!("Vm.Intrinsic(\"{name}\", {pushes}"), pops, pushes, "");
            return true;
        }
        if let Some((prefix, suffix)) = conversion(ins.opcode) {
            let value = self.pop_one();
            self.push(format!("{prefix}{value}{suffix}"));
            return true;
        }
        match ins.opcode {
            // Select by the low DWORD of the first of three slots: zero keeps the second slot,
            // nonzero the third. The whole QWORD of the result is written.
            0x0e9 => {
                let items = self.pop(3);
                self.push(format!("(as_u32({}) != 0 ? {} : {})", items[0], items[2], items[1]));
            }
            // Select one zero-extended operand byte by the low DWORD; the QWORD is replaced.
            0x0ea => {
                let value = self.pop_one();
                self.push(format!("(as_u32({value}) != 0 ? {}UL : {}UL)", ins.u(1, 1), ins.u(0, 1)));
            }
            // Replace the slot `depth` below the top by the QWORD it points to.
            0x0f9 => self.replace_at_depth(ins, ins.u(0, 1), |slot| format!("load_u64({slot}, 0x0)")),
            // Advance a boxed-object handle past its 8-byte header, in place.
            op::UNBOX_ADDR_AT => self.replace_at_depth(ins, ins.u(0, 1), |slot| format!("byte_offset({slot}, 0x8)")),
            op::UNBOX_ADDR => self.replace_at_depth(ins, 1, |slot| format!("byte_offset({slot}, 0x8)")),
            // Box a builtin value type from its slot representation.
            op::BOX_BUILTIN => {
                let index = BUILTIN_TYPE_BASE | ins.u(0, 1);
                match self.type_info(index) {
                    None => self.unresolved(Some(&format!("box builtin type_{index:08X}"))),
                    Some(info) => {
                        let args = self.pop(info.slots());
                        self.intrinsic(&format!("box<{}>", info.name), true, &args);
                    }
                }
            }
            // Allocate builtin type 46 without running a constructor.
            op::NEW_BUILTIN_46 => match self.type_expression(BUILTIN_TYPE_BASE | 46) {
                None => self.unresolved(Some("allocation of builtin type 46")),
                Some(object_type) => self.push(format!("Vm.NewObject({object_type})")),
            },
            // Box from an address: allocate the type, copy its payload from the pointed-to
            // bytes, and replace the pointer slot by the new handle.
            op::BOX_FROM_ADDR => {
                let index = ins.u(0, 4);
                match self.type_info(index) {
                    None => self.unresolved(Some(&format!("box from address type_{index:08X}"))),
                    // The handler replaces such descriptors through a runtime map first.
                    Some(info) if info.flags & RUNTIME_SPECIALIZED_FLAG != 0 => {
                        self.unresolved(Some(&format!("runtime-specialized box from address {}", info.name)))
                    }
                    Some(info) => {
                        self.record_boxed_type_size(&info.name, info.size);
                        self.replace_at_depth(ins, ins.u(4, 1), |slot| {
                            format!("Vm.Intrinsic(\"box_from_address<{}>\", 1, {slot})[0]", info.name)
                        });
                    }
                }
            }
            // Same as BOX_FROM_ADDR for a builtin value type: u8 type, then u8 depth.
            op::BOX_FROM_ADDR_BUILTIN => {
                let index = BUILTIN_TYPE_BASE | ins.u(0, 1);
                match self.type_info(index) {
                    None => self.unresolved(Some(&format!("box from address builtin type_{index:08X}"))),
                    Some(info) => {
                        self.record_boxed_type_size(&info.name, info.size);
                        self.replace_at_depth(ins, ins.u(1, 1), |slot| {
                            format!("Vm.Intrinsic(\"box_from_address<{}>\", 1, {slot})[0]", info.name)
                        });
                    }
                }
            }
            // Unbox a builtin value type by its static payload size. The handler has cases only
            // for 1, 2, 4, 8 and 16 bytes; any other size leaves the handle on the stack.
            op::UNBOX_BUILTIN => {
                let index = BUILTIN_TYPE_BASE | ins.u(0, 1);
                match self.type_info(index).map(|info| info.size) {
                    None => self.unresolved(Some(&format!("unbox builtin type_{index:08X}"))),
                    Some(size @ (1 | 2 | 4 | 8)) => {
                        let kind = match size {
                            1 => "u8",
                            2 => "u16",
                            4 => "i32",
                            _ => "u64",
                        };
                        let object = self.pop_one();
                        self.push(format!("load_{kind}({object}, 0x8)"));
                    }
                    Some(16) => {
                        let object = self.pop_one();
                        self.push(format!("load_u64({object}, 0x8)"));
                        self.push(format!("load_u64({object}, 0x10)"));
                    }
                    Some(_) => {}
                }
            }
            // Reserve zeroed bytes after the frame's locals: the size slot is replaced by the
            // aligned address, and the frame pointer the exit opcodes restore is advanced.
            0x1d6 => {
                let size = self.pop_one();
                self.intrinsic("frame_alloc_zeroed", true, &[size, ins.u(0, 1).to_string()]);
            }
            // Store `count` value slots into an array element; an out-of-range index stores nothing.
            0x188 => {
                let args = self.pop(ins.u(0, 1) + 2);
                self.intrinsic("array_set_value", false, &args);
            }
            // Element address through a pointer cell: *(u64*)cell + (u32)(stride * index).
            0x1d7 => {
                let items = self.pop(2);
                self.push(format!(
                    "byte_offset(load_u64({}, 0x0), unchecked((uint)({} * as_i32({}))))",
                    items[0],
                    ins.u(0, 1),
                    items[1]
                ));
            }
            // Three immediate f32 lanes and a zero fourth lane: two slots.
            0x1e9 => {
                self.push(format!("0x{:016X}UL", ins.u(0, 8)));
                self.push(format!("0x{:016X}UL", ins.u(8, 4)));
            }
            // Copy `size` bytes of value slots to an object field; the write uses the managed
            // write barrier for heap destinations exactly like the narrow block stores.
            0x1b7 | 0x1bd => {
                let base = if ins.opcode == 0x1b7 { 8 } else { 0 };
                let (offset, size) = (ins.u(0, 2), ins.u(2, 2));
                let values = self.pop(size.div_ceil(8) + 1);
                let destination = format!("byte_offset({}, 0x{:X})", values[0], base + offset);
                self.copy_value_to_address(&destination, &values[1..], size);
            }
            // Program statics: `[imported program + 0x158] + offset`.
            0x1c3..=0x1cb | 0x1f8 => self.lower_static(ins),
            // Replace an object handle by the zero-extended DWORD at `object + 8` (full QWORD).
            0x1cc => {
                let object = self.pop_one();
                self.push(format!("(ulong)as_u32(load_i32({object}, 0x8))"));
            }
            0x1cd..=0x1d0 => self.lower_field_hook(ins),
            // Push the address of the evaluation-stack cell `depth` below the top.
            0x1d8 => self.push(format!("Vm.Address(stack, sp - {})", ins.u(0, 1))),
            // Store the low DWORDs of `count` value slots as consecutive 4-byte fields.
            0x069 | 0x077 => {
                let base = if ins.opcode == 0x069 { 8 } else { 0 };
                let (offset, count) = (ins.u(0, 1), ins.u(1, 1));
                let items = self.pop(count + 1);
                for (index, value) in items[1..].iter().enumerate() {
                    self.write(format!("store_i32({}, 0x{:X}, {value});", items[0], base + offset + 4 * index as u64));
                }
            }
            // Method handle of a virtual slot, resolved on the receiver's own descriptor; the
            // receiver slot is replaced by the handle. `190` carries a u16 slot.
            0x07f | 0x190 => {
                let index = ins.u(0, 4);
                let method = ins.u(4, if ins.opcode == 0x07f { 1 } else { 2 });
                let type_name = self.type_info(index).map_or_else(|| format!("type_{index:08X}"), |t| t.name);
                let receiver = self.pop_one();
                self.push(format!(
                    "Vm.Intrinsic(\"virtual_function_handle<{type_name}>\", 1, {receiver}, {method})[0]"
                ));
            }
            // Allocate an instance from the type's descriptor without running a constructor.
            0x099 => {
                let index = ins.u(0, 4);
                match self.type_info(index) {
                    None => self.unresolved(Some(&format!("instance type_{index:08X}"))),
                    Some(info) => self.push(format!("Vm.Intrinsic(\"allocate_instance<{}>\", 1)[0]", info.name)),
                }
            }
            0x171 => self.lower_value_constructor(ins),
            0x062 => self.lower_runtime_constant(ins),
            _ => return false,
        }
        true
    }

    /// `1C3..1C8` load i8, u8, i16, u16, i32, u64; `1C9` loads a block, `1CA` pushes the
    /// address, `1CB` stores a block and `1F8` loads 16 bytes. Operands: import u8, byte offset
    /// u32, and a u16 size for the block forms. The block is per program, not per execution
    /// state: no handler remaps it the way the global forms do.
    fn lower_static(&mut self, ins: &Instruction) {
        let Some(provider) = self.context.program.import_provider(ins.u(0, 1)) else {
            self.unresolved(Some("invalid static reference"));
            return;
        };
        let offset = ins.u(1, 4);
        let size = match ins.opcode {
            0x1c3 | 0x1c4 => 1,
            0x1c5 | 0x1c6 => 2,
            0x1c7 => 4,
            0x1c8 => 8,
            0x1c9 | 0x1cb => ins.u(5, 2),
            0x1f8 => 16,
            _ => 0,
        };
        // Header field 0x128 of the providing program is the block's byte size; an access
        // outside a known block is not lowered.
        let program = if provider == self.context.program.identifier {
            Some(self.context.program)
        } else {
            self.context.dependencies.get(&provider).map(|program| program.as_ref())
        };
        if program.is_some_and(|program| offset + size > program.statics_size()) {
            self.unresolved(Some("static access outside the program's static block"));
            return;
        }
        let slot = format!("Vm.Address(Vm.Statics(0x{provider:08X}U), 0x{:X})", offset / 8);
        let delta = offset % 8;
        let address = if delta == 0 { slot.clone() } else { format!("byte_offset({slot}, {delta})") };
        match ins.opcode {
            0x1c3..=0x1c8 => {
                let kind = ["i8", "u8", "i16", "u16", "i32", "u64"][usize::from(ins.opcode - 0x1c3)];
                self.push(format!("load_{kind}({slot}, {delta})"));
            }
            0x1ca => self.push(address),
            0x1c9 | 0x1f8 => {
                let slots = size.div_ceil(8);
                let buffer = self.temporary("v");
                self.write(format!("VmValues {buffer} = zero_slots({slots});"));
                if size != 0 {
                    self.intrinsic(
                        "copy_bytes",
                        false,
                        &[format!("Vm.Address({buffer}, 0)"), address, size.to_string()],
                    );
                }
                for slot in 0..slots {
                    self.push(format!("{buffer}[{slot}]"));
                }
            }
            // A zero size still consumes one slot (`cmovne` in the handler).
            _ => {
                let values = self.pop(size.div_ceil(8).max(1));
                self.copy_value_to_address(&address, &values, size);
            }
        }
    }

    /// `1CD`/`1CF` (object handle, field offset past the 8-byte header) and `1CE`/`1D0`
    /// (address inside a managed object): the handler calls the host hook at
    /// `[[state + 8] + 0x240]`, if installed, with the target, the u16 offset, the opcode and a
    /// pointer to the value slots on the evaluation stack; `1CD`/`1CE` first compare the current
    /// field bytes with the value and skip the hook when they are equal. Nothing is popped or
    /// pushed. Operands: u16 offset, u16 size. `1CF`/`1D0` have no value slots: the target is
    /// the top slot and the pointer is the cell above it.
    fn lower_field_hook(&mut self, ins: &Instruction) {
        let (offset, size) = (ins.u(0, 2), ins.u(2, 2));
        let slots = if matches!(ins.opcode, 0x1cf | 0x1d0) { 0 } else { size.div_ceil(8) };
        let name = if matches!(ins.opcode, 0x1cd | 0x1cf) { "object_field_hook" } else { "address_field_hook" };
        self.write(format!(
            "Vm.Intrinsic(\"{name}\", 0, stack[sp - {}], {offset}, {size}, Vm.Address(stack, sp - {slots}), 0x{:X});",
            slots + 1,
            ins.opcode
        ));
    }

    /// Construct a builtin value type in place: reserve its zeroed slots beneath the explicit
    /// constructor arguments, pass their address as `this`, call the builtin method and pop
    /// `this` and the arguments. Operands: method u8, builtin type u8 (as `16F`).
    ///
    /// The handler sizes the reservation from the type recorded in the method record
    /// (`+0x1c`), which is filled in at run time. The reviewed balance table must therefore
    /// prove the pushed count for this (type, method), and it must equal the operand type's
    /// own slot count; otherwise the site stays unresolved.
    fn lower_value_constructor(&mut self, ins: &Instruction) {
        let (method, builtin) = (ins.u(0, 1), ins.u(1, 1));
        let signature = self.context.symbols.builtins.get(&(builtin, method)).copied();
        let slots = self.type_info(BUILTIN_TYPE_BASE | builtin).map(|info| info.slots());
        let (Some(signature), Some(slots)) = (signature, slots) else {
            self.unresolved(Some(&format!("builtin value constructor {builtin}, method {method}")));
            return;
        };
        if signature.arguments == 0 || signature.returns != 0 {
            self.unresolved(Some(&format!("builtin value constructor {builtin}, method {method} signature")));
            return;
        }
        let key = crate::virtual_signatures::Key::stack_effect(
            0x171,
            (builtin << 8 | method) as u32,
            (signature.arguments - 1) as u32,
        );
        if self.context.symbols.proven_virtuals.get(key) != Some(slots) {
            self.unknown_virtuals.push((ins.pc, key));
            self.unresolved(Some(&format!("builtin value constructor {builtin}, method {method} size")));
            return;
        }
        self.insert_slots(slots, signature.arguments);
        self.call(&format!("Vm.Builtin({builtin}, {method}, 0"), signature.arguments, 0, "");
    }

    /// Push the bytes of runtime constant `index` (handler `03DE3DFF`: descriptor
    /// `[0x098C4EC0 + 8 * index]`, `size` bytes copied from a host table). The descriptors are
    /// created at run time, so the slot count comes from the reviewed balance table only.
    fn lower_runtime_constant(&mut self, ins: &Instruction) {
        let index = ins.u(0, 1);
        let key = crate::virtual_signatures::Key::stack_effect(0x062, index as u32, 0);
        match self.context.symbols.proven_virtuals.get(key) {
            None => {
                self.unknown_virtuals.push((ins.pc, key));
                self.unresolved(None);
            }
            Some(slots) => self.call(&format!("Vm.Intrinsic(\"runtime_constant_{index}\", {slots}"), 0, slots, ""),
        }
    }

    /// Rewrite the slot `depth` below the top (1 = top) and leave the slots above it unchanged.
    fn replace_at_depth(&mut self, _ins: &Instruction, depth: u64, expression: impl Fn(&str) -> String) {
        if depth == 0 {
            // The handler would address the cell above the top of stack.
            self.unresolved(Some("in-place slot operation at depth zero"));
            return;
        }
        let items = self.pop(depth);
        self.push(expression(&items[0]));
        for item in &items[1..] {
            self.push(item);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcodes;

    #[test]
    fn recovered_operations_are_tied_to_their_interpreter_handlers() {
        let cases: &[(u16, u32, &str, u64, u64)] = &[
            (0x141, 0x03de_79bf, "i32_max", 2, 1),
            (0x134, 0x03de_8373, "f32_abs", 1, 1),
            (0x135, 0x03de_7403, "f32_sqrt", 1, 1),
            (0x150, 0x03de_3553, "f32_clamp", 3, 1),
            (0x151, 0x03de_3d7b, "f32_lerp", 3, 1),
            (0x15e, 0x03de_3113, "f32_to_i32_truncate", 1, 1),
            (0x1d9, 0x03de_296c, "f32x4_add", 4, 2),
            (0x1da, 0x03de_2b85, "f32x4_sub", 4, 2),
            (0x1df, 0x03de_8507, "f32x4_clamp", 6, 2),
            (0x1e1, 0x03de_8eaf, "f32x4_scale", 3, 2),
            (0x1e5, 0x03de_2db1, "f32x4_splat", 1, 2),
            (0x1e6, 0x03de_3137, "f32x3_dot", 4, 1),
            (0x1e8, 0x03de_5a32, "f32x3_from_scalars", 3, 2),
        ];
        for &(op, rva, name, pops, pushes) in cases {
            assert_eq!(opcodes::info(op).unwrap().handler, rva, "{op:03X}");
            assert_eq!(intrinsic(op), Some((name, pops, pushes)));
        }
        for (op, rva) in [(0x157, 0x03de_8a33), (0x16e, 0x03de_84ba), (0x165, 0x03de_919c), (0x169, 0x03de_2c47)] {
            assert_eq!(opcodes::info(op).unwrap().handler, rva);
            assert!(conversion(op).is_some());
        }
        // Identity conversions and the two explicit widenings stay with extended.rs.
        for op in [0x15d, 0x160, 0x161, 0x164] {
            assert!(intrinsic(op).is_none() && conversion(op).is_none());
        }
    }
}
