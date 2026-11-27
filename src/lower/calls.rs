//! Script, native, builtin, virtual and delegate calls; object, array and type operations.

use super::Emitter;
use crate::analysis::Signature;
use crate::instruction::Instruction;
use crate::op;
use crate::symbols::{VirtualKey, BUILTIN_TYPE_BASE};

impl Emitter<'_> {
    pub(super) fn lower_call(&mut self, ins: &Instruction, operand: u64) -> bool {
        match ins.opcode {
            op::LOAD_FUNCTION => self.lower_function_handle(ins, operand),
            op::CALL_BUILTIN | op::NEW_BUILTIN_OBJECT => self.lower_builtin(ins, operand),
            op::CALL_NATIVE => self.lower_native(ins),
            op::CALL_DELEGATE => {
                let (arguments, returns) = (ins.u(0, 2), ins.u(2, 2));
                self.call(&format!("Vm.Intrinsic(\"invoke_delegate\", {returns}"), arguments, returns, "");
            }
            op::TRY_CAST | op::TRY_CAST_BUILTIN => self.lower_cast(ins, operand),
            op::CALL_SCRIPT | op::CALL_SCRIPT_SHORT => self.lower_script_call(ins, operand),
            op::CALL_VIRTUAL | op::CALL_VIRTUAL_SHORT | op::CALL_VIRTUAL_BUILTIN | op::CALL_VIRTUAL_WIDE => {
                self.lower_virtual(ins, operand)
            }
            op::UNBOX => self.lower_unbox(ins),
            op::NEW_ARRAY_BUILTIN | op::NEW_ARRAY => {
                let index = if ins.opcode == op::NEW_ARRAY_BUILTIN { BUILTIN_TYPE_BASE | operand } else { ins.u_from(0) };
                match self.type_expression(index) {
                    None => self.unresolved(Some(&format!("array element type_{index:08X}"))),
                    Some(element) => {
                        let length = self.pop_one();
                        self.push(format!("Vm.NewArray({element}, {length})"));
                    }
                }
            }
            op::BOX => self.lower_box(ins),
            op::NEW_OBJECT => self.lower_new_object(ins),
            _ => return false,
        }
        true
    }

    fn lower_function_handle(&mut self, ins: &Instruction, import: u64) {
        match self.context.program.import_provider(import) {
            None => self.unresolved(Some(&format!("invalid function-handle import {import}"))),
            Some(provider) => self.push(format!("Vm.Function(0x{provider:08X}U, 0x{:06X})", ins.u_from(1))),
        }
    }

    /// 0x8a calls a builtin method; 0x16f constructs a builtin object and runs its constructor.
    fn lower_builtin(&mut self, ins: &Instruction, method: u64) {
        let builtin = ins.u(1, 1);
        let Some(signature) = self.context.symbols.builtins.get(&(builtin, method)).copied() else {
            self.unresolved(Some(&format!("builtin {builtin}, method {method}")));
            return;
        };
        let Signature { arguments, returns } = signature;
        if ins.opcode == 0x8a {
            self.call(&format!("Vm.Builtin({builtin}, {method}, {returns}"), arguments, returns, "");
            return;
        }
        match self.type_expression(BUILTIN_TYPE_BASE | builtin) {
            Some(object_type) if arguments != 0 && returns == 0 => {
                let args = self.pop(arguments - 1);
                self.push(format!("Vm.NewObject({object_type})"));
                let receiver = if self.readable { self.peek(1) } else { "stack[sp - 1]".to_string() };
                let mut call_args = vec![receiver];
                call_args.extend(args);
                self.write(format!("Vm.Builtin({builtin}, {method}, 0, {});", call_args.join(", ")));
            }
            _ => self.unresolved(Some(&format!("builtin constructor type_{builtin:04X}, method {method}"))),
        }
    }

    /// Operands: handler RVA (u32), argument count (u8), returned slots (u8).
    fn lower_native(&mut self, ins: &Instruction) {
        let (rva, arguments, returns) = (ins.u(0, 4), ins.u(4, 1), ins.u(5, 1));
        let (hash, name) = self.context.symbols.native(rva);
        if self.readable {
            self.named_native(rva, hash, &name, arguments, returns);
            return;
        }
        let expression = format!("Vm.Native(0x{hash:016X}UL, 0x{rva:08X}U, {returns}");
        self.call(&expression, arguments, returns, &format!(" // {name}"));
    }

    fn lower_cast(&mut self, ins: &Instruction, operand: u64) {
        let index = if ins.opcode == 0x8d { ins.u(0, 4) } else { BUILTIN_TYPE_BASE | operand };
        let flags = ins.operands().last().copied().unwrap_or(0);
        match self.type_info(index) {
            // Handler 03DE3A2C tests only flag bit 1; bit 0 does not change the operation.
            // With bit 1 set the cast succeeds only for a runtime type-20 object whose inner
            // descriptor (`object + 0x20`) is, or converts to, the target; any other object
            // becomes null. Both forms replace the one slot.
            Some(target) => {
                let operation = if flags & 2 == 0 { "try_cast" } else { "try_cast_inner" };
                let args = self.pop(1);
                self.intrinsic(&format!("{operation}<{}>", target.name), true, &args);
            }
            _ => self.unresolved(Some(&format!("cast type_{index:08X} flags {flags:#x}"))),
        }
    }

    fn lower_script_call(&mut self, ins: &Instruction, import: u64) {
        let target = ins.u_from(1);
        let Some(provider) = self.context.program.import_provider(import) else {
            self.unresolved(Some(&format!("import {import} outside table")));
            return;
        };
        let signature = if import == 0 {
            u32::try_from(target).ok().and_then(|pc| self.context.local_signatures.get(&pc).copied())
        } else {
            self.context.symbols.scripts.get(&(u64::from(provider), target)).copied()
        };
        match signature {
            None => self.unresolved(Some(&format!("program_{provider:08X}.func_{target:06X} signature"))),
            Some(Signature { arguments, returns })
                if self.readable && import == 0 && self.emitted_functions.contains(&(target as u32)) =>
            {
                let name =
                    self.function_names.get(&(target as u32)).cloned().unwrap_or_else(|| format!("func_{target:06X}"));
                let args = self.pop(arguments).join(", ");
                let call = format!("{name}({args})");
                match returns {
                    0 => self.write(format!("{call};")),
                    1 => self.push(call),
                    _ => {
                        let value = self.temporary("result");
                        self.write(format!("VmValues {value} = {call};"));
                        for slot in 0..returns {
                            self.push(format!("{value}[{slot}]"));
                        }
                    }
                }
            }
            Some(Signature { arguments, returns }) => {
                if self.readable && self.named_import_call(provider, target, arguments, returns) {
                    return;
                }
                self.call(
                    &format!("Vm.Script(0x{provider:08X}U, 0x{target:06X}, {returns}"),
                    arguments,
                    returns,
                    &format!(" // func_{target:06X}"),
                );
            }
        }
    }

    /// Operands: argument count (u8), type index (width varies by opcode), method index.
    fn lower_virtual(&mut self, ins: &Instruction, arguments: u64) {
        let index_width = match ins.opcode {
            0x88 => 2,
            0x89 => 1,
            _ => 4,
        };
        let builtin = if ins.opcode == 0x89 { BUILTIN_TYPE_BASE } else { 0 };
        let index = ins.u(1, index_width) | builtin;
        let method = ins.u(index_width + 1, if ins.opcode == 0x18f { 2 } else { 1 });
        let type_name = self.type_info(index).map_or_else(|| format!("type_{index:08X}"), |t| t.name);
        let key = VirtualKey { type_name, method, arguments };
        let returns = self
            .context
            .symbols
            .virtuals
            .get(&key)
            .copied()
            .or_else(|| {
                let crate::roles::TypeRef::Script(id) = crate::roles::resolve_type(self.context.program, index as u32)
                else {
                    return None;
                };
                let metadata = self.context.symbols.roles.type_metadata(id)?;
                let original = VirtualKey { type_name: format!("type_{:016X}", metadata.name_hash), method, arguments };
                self.context.symbols.virtuals.get(&original).copied()
            })
            .or_else(|| {
                let crate::roles::TypeRef::Script(id) = crate::roles::resolve_type(self.context.program, index as u32)
                else {
                    return None;
                };
                self.context
                    .symbols
                    .roles
                    .virtual_signature(id, method as u32, arguments, &self.context.symbols.scripts)
                    .map(|signature| signature.returns)
            });
        // Last: the reviewed corpus-wide stack-balance table, keyed by the declared type's
        // 64-bit name hash. A call that stays unresolved is recorded under that identity so
        // `sc-arity` can relate its marker to balance constraints.
        let proven = self.proven_virtual_key(index, method, arguments);
        let returns = returns.or_else(|| self.context.symbols.proven_virtuals.get(proven?));
        match returns {
            None => {
                if let Some(key) = proven {
                    self.unknown_virtuals.push((ins.pc, key));
                }
                self.unresolved(Some(&format!("virtual {}.Method_{method}, argc {arguments}", key.type_name)))
            }
            Some(returns) => {
                if self.readable {
                    if let Some(operation) =
                        super::named::dispatcher_operation(&key.type_name, method, arguments, returns)
                    {
                        self.helpers.dispatcher_methods.insert(method);
                        let args = self.pop(arguments).join(", ");
                        self.write(format!("Dispatchers.{operation}({args});"));
                        return;
                    }
                }
                let expression = format!("Vm.Virtual(\"{}\", {method}, {returns}", key.type_name);
                self.call(&expression, arguments, returns, "");
            }
        }
    }

    fn proven_virtual_key(&self, index: u64, method: u64, arguments: u64) -> Option<crate::virtual_signatures::Key> {
        let context = &self.context;
        // Runtime builtin types have no serialized name hash; their index (0x8000_00NN) is the
        // same in every program and cannot be confused with a 64-bit name hash in practice.
        let type_hash = if index >= crate::symbols::BUILTIN_TYPE_BASE && index <= u64::from(u32::MAX) {
            index
        } else {
            context.symbols.type_name_hash(context.program, index, context.dependencies)?
        };
        Some(crate::virtual_signatures::Key {
            type_hash,
            slot: u32::try_from(method).ok()?,
            arguments: u32::try_from(arguments).ok()?,
        })
    }

    fn lower_unbox(&mut self, ins: &Instruction) {
        let index = ins.u_from(0);
        match self.type_info(index) {
            None => self.unresolved(Some(&format!("unbox type_{index:08X}"))),
            Some(info) => {
                let slots = info.slots().max(1);
                self.call(&format!("Vm.Intrinsic(\"unbox<{}>\", {slots}", info.name), 1, slots, "");
            }
        }
    }

    fn lower_box(&mut self, ins: &Instruction) {
        let index = ins.u(0, 4);
        match self.type_info(index) {
            None => self.unresolved(Some(&format!("object type_{index:08X}"))),
            Some(info) => {
                let args = self.pop(info.slots());
                self.intrinsic(&format!("box<{}>", info.name), true, &args);
            }
        }
    }

    /// Operands: type index (u32), constructor argument count including `this` (u8).
    fn lower_new_object(&mut self, ins: &Instruction) {
        let index = ins.u(0, 4);
        let Some(object_type) = self.type_expression(index) else {
            self.unresolved(Some(&format!("object type_{index:08X}")));
            return;
        };
        let arguments = ins.u(4, 1);
        if arguments == 0 {
            self.unresolved(Some("constructor argument count zero"));
            return;
        }
        let items = self.pop(arguments - 1);
        self.push(format!("Vm.NewObject({object_type})"));
        let receiver = if self.readable { self.peek(1) } else { "stack[sp - 1]".to_string() };
        self.push(receiver);
        for item in items {
            self.push(item);
        }
    }
}
