//! CIL-to-v0x6F bytecode lowering with symbolic type-stack tracking.
//!
//! Translates every CIL method body in a `CliAssembly` into a v0x6F `AsmFunction` with exact
//! typed opcodes, multi-slot value-type handling, field/global/static addressing, arrays,
//! strings, virtual dispatch, delegates/closures, builtins, natives, and script imports.

use std::collections::{HashMap, VecDeque};

use crate::compile::encode::{AsmFunction, AsmOp, FuncId, LabelId};
use crate::compile::layout::{CallTarget, CompiledModel, PrimKind, ResolvedMethodSig, VmType};
use crate::compile::pe_cli::{CilInsn, CilOp, CliAssembly, MemberRefParent, MethodBody};
use crate::error::{bail, Error, Result};
use crate::names::joaat;
use crate::op;
use crate::symbols::BUILTIN_TYPE_BASE;

/// Symbolic type of one logical value on the CIL evaluation stack.
#[derive(Clone, Debug, PartialEq, Eq)]
enum StackKind {
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
    Ref,
    ByRef(VmType),
    Value(VmType),
    /// `ldtoken <field>` pushed just before `RuntimeHelpers.InitializeArray`.
    FieldToken(u32),
    /// String literal pushed by `ldstr` (allows compile-time `HashString.Joaat("...")` folding).
    StringLit(String),
}

impl StackKind {
    fn from_vm_type(ty: &VmType) -> Option<Self> {
        Some(match ty {
            VmType::Void => return None,
            VmType::Prim(p) => Self::from_prim(*p),
            VmType::LocalStruct { enum_prim: Some(p), .. } => Self::from_prim(*p),
            VmType::ByRef(inner) | VmType::Ptr(inner) => Self::ByRef((**inner).clone()),
            VmType::BuiltinValue { .. } | VmType::LocalStruct { .. } | VmType::Imported { is_value: true, .. } => {
                Self::Value(ty.clone())
            }
            VmType::String
            | VmType::Object
            | VmType::Delegate
            | VmType::Array(_)
            | VmType::BuiltinRef { .. }
            | VmType::LocalClass { .. }
            | VmType::LocalInterface { .. }
            | VmType::Imported { is_value: false, .. } => Self::Ref,
        })
    }

    fn from_prim(p: PrimKind) -> Self {
        match p {
            PrimKind::Bool | PrimKind::U8 | PrimKind::U16 | PrimKind::Char | PrimKind::U32 => Self::U32,
            PrimKind::I8 | PrimKind::I16 | PrimKind::I32 => Self::I32,
            PrimKind::I64 | PrimKind::IntPtr => Self::I64,
            PrimKind::U64 | PrimKind::UIntPtr => Self::U64,
            PrimKind::F32 => Self::F32,
            PrimKind::F64 => Self::F64,
        }
    }

    fn slots(&self) -> u64 {
        match self {
            Self::Value(ty) => ty.slots(),
            _ => 1,
        }
    }

    fn is_64bit(&self) -> bool {
        matches!(self, Self::I64 | Self::U64 | Self::F64 | Self::Ref | Self::ByRef(_) | Self::StringLit(_))
    }
}

/// Lower every compiled method in `model` (plus a synthetic startup wrapper when needed).
pub fn lower_all(asm: &CliAssembly, model: &mut CompiledModel) -> Result<Vec<AsmFunction>> {
    let mut out = Vec::with_capacity(model.compiled_methods.len() + 1);
    for &(md, fid) in &model.compiled_methods {
        let Some(body) = asm.method_body(md)? else {
            bail!("MethodDef {md} ({}) has no CIL body", model.func_names[&fid]);
        };
        let sig = model.md_sigs[&md].clone();
        let name = model.func_names[&fid].clone();
        let func = lower_method(asm, model, fid, &name, &sig, &body)?;
        out.push(func);
    }

    // If multiple .cctors exist, synthesize a single startup function that calls them all in order.
    if model.cctors.len() > 1 {
        let startup_id = FuncId(out.len() as u32);
        let mut ops = vec![AsmOp::Raw { opcode: op::ENTER, operands: vec![0] }];
        for &cctor in &model.cctors {
            ops.push(AsmOp::CallLocal(cctor));
        }
        ops.push(AsmOp::Raw { opcode: op::LEAVE, operands: vec![] });
        out.push(AsmFunction { id: startup_id, name: "__Startup".into(), ops });
        if model.main_func.is_none() || model.cctors.iter().any(|c| Some(*c) == model.main_func) {
            model.main_func = Some(startup_id);
        }
    }

    Ok(out)
}

fn lower_method(
    asm: &CliAssembly,
    model: &CompiledModel,
    fid: FuncId,
    name: &str,
    sig: &ResolvedMethodSig,
    body: &MethodBody,
) -> Result<AsmFunction> {
    // Compute VM parameter slot offsets.
    let mut param_types = Vec::new();
    if let Some(ref this_ty) = sig.this_ty {
        param_types.push(this_ty.clone());
    }
    param_types.extend(sig.params.iter().cloned());

    let mut param_slots = Vec::with_capacity(param_types.len());
    let mut next_pslot = 0u16;
    for ty in &param_types {
        param_slots.push(next_pslot);
        next_pslot = next_pslot
            .checked_add(ty.slots() as u16)
            .ok_or_else(|| Error::new(format!("{name}: parameter slots overflow")))?;
    }
    let total_param_slots = next_pslot;

    // Compute VM local slot offsets.
    let mut local_types = Vec::with_capacity(body.locals.len());
    for lsig in &body.locals {
        local_types.push(model.resolve_sig_type(asm, lsig)?);
    }
    let mut local_slots = Vec::with_capacity(local_types.len());
    let mut next_lslot = 0u16;
    for ty in &local_types {
        local_slots.push(next_lslot);
        next_lslot = next_lslot
            .checked_add(ty.slots() as u16)
            .ok_or_else(|| Error::new(format!("{name}: local slots overflow")))?;
    }

    // Collect all CIL branch targets and assign LabelIds.
    let mut offset_to_label: HashMap<u32, LabelId> = HashMap::new();
    let mut next_label = 0u32;
    let mut mark_target = |off: u32| {
        offset_to_label.entry(off).or_insert_with(|| {
            let id = LabelId(next_label);
            next_label += 1;
            id
        });
    };
    for ins in &body.instructions {
        match &ins.op {
            CilOp::Br(t)
            | CilOp::BrFalse(t)
            | CilOp::BrTrue(t)
            | CilOp::Beq(t)
            | CilOp::BneUn(t)
            | CilOp::Bge(t)
            | CilOp::BgeUn(t)
            | CilOp::Bgt(t)
            | CilOp::BgtUn(t)
            | CilOp::Ble(t)
            | CilOp::BleUn(t)
            | CilOp::Blt(t)
            | CilOp::BltUn(t)
            | CilOp::Leave(t) => {
                mark_target(*t);
            }
            CilOp::Switch(targets) => {
                for &t in targets {
                    mark_target(t);
                }
            }
            _ => {}
        }
    }

    // Map CIL offset -> instruction index for fast dataflow stack typing.
    let offset_to_idx: HashMap<u32, usize> =
        body.instructions.iter().enumerate().map(|(i, ins)| (ins.offset, i)).collect();

    // Forward type-stack propagation so every basic block knows its exact entry stack types.
    let entry_stacks = compute_entry_stacks(asm, model, &param_types, &local_types, &body.instructions, &offset_to_idx)?;

    let mut ctx = MethodLowerer {
        asm,
        model,
        name,
        sig,
        param_types: &param_types,
        param_slots: &param_slots,
        local_types: &local_types,
        local_slots: &local_slots,
        next_scratch_local: next_lslot,
        offset_to_label: &offset_to_label,
        ops: Vec::with_capacity(body.instructions.len() * 2 + 4),
        stack: Vec::new(),
        constrained_prefix: None,
    };

    // Reserve slot 0 for ENTER (patched once final scratch local count is known).
    ctx.ops.push(AsmOp::Raw { opcode: op::NOP, operands: vec![] });

    for (idx, ins) in body.instructions.iter().enumerate() {
        if let Some(&lbl) = offset_to_label.get(&ins.offset) {
            ctx.ops.push(AsmOp::Label(lbl));
        }
        // Reset stack from dataflow at every reachable instruction (handles dead code & joins cleanly).
        if let Some(st) = entry_stacks.get(&idx) {
            ctx.stack = st.clone();
        } else {
            // Unreachable CIL instruction after an unconditional branch/ret: skip safely.
            continue;
        }
        ctx.lower_insn(ins)?;
    }

    // Patch ENTER prologue at index 0.
    let total_locals = ctx.next_scratch_local;
    ctx.ops[0] = make_enter(total_param_slots, total_locals)?;

    Ok(AsmFunction { id: fid, name: name.to_owned(), ops: ctx.ops })
}

fn make_enter(param_slots: u16, local_slots: u16) -> Result<AsmOp> {
    if param_slots <= 15 && local_slots <= 15 {
        let packed = ((param_slots as u8) << 4) | (local_slots as u8);
        Ok(AsmOp::Raw { opcode: op::ENTER, operands: vec![packed] })
    } else if param_slots <= 255 {
        let mut operands = Vec::with_capacity(4);
        operands.push(param_slots as u8);
        operands.extend_from_slice(&local_slots.to_le_bytes());
        operands.push(0); // alignment exponent
        Ok(AsmOp::Raw { opcode: op::ENTER_WIDE, operands })
    } else {
        bail!("Function parameter slot count {param_slots} exceeds v0x6F maximum of 255");
    }
}

/// Forward dataflow pass computing the entry `Vec<StackKind>` of each reachable CIL instruction.
fn compute_entry_stacks(
    asm: &CliAssembly,
    model: &CompiledModel,
    param_types: &[VmType],
    local_types: &[VmType],
    insns: &[CilInsn],
    offset_to_idx: &HashMap<u32, usize>,
) -> Result<HashMap<usize, Vec<StackKind>>> {
    let mut entry: HashMap<usize, Vec<StackKind>> = HashMap::new();
    if insns.is_empty() {
        return Ok(entry);
    }
    let mut worklist = VecDeque::new();
    entry.insert(0, Vec::new());
    worklist.push_back(0usize);

    while let Some(idx) = worklist.pop_front() {
        let mut st = entry[&idx].clone();
        let ins = &insns[idx];
        let mut constrained: Option<u32> = None;
        if idx > 0 {
            if let CilOp::Constrained(tok) = insns[idx - 1].op {
                constrained = Some(tok);
            }
        }
        let succs = simulate_stack(asm, model, param_types, local_types, ins, &mut st, constrained)?;
        for target_off in succs {
            if let Some(&next_idx) = offset_to_idx.get(&target_off) {
                if !entry.contains_key(&next_idx) {
                    entry.insert(next_idx, st.clone());
                    worklist.push_back(next_idx);
                }
            }
        }
    }
    Ok(entry)
}

/// Simulate one CIL instruction's symbolic stack effect and return successor CIL offsets.
fn simulate_stack(
    asm: &CliAssembly,
    model: &CompiledModel,
    param_types: &[VmType],
    local_types: &[VmType],
    ins: &CilInsn,
    st: &mut Vec<StackKind>,
    _constrained: Option<u32>,
) -> Result<Vec<u32>> {
    let fallthrough = ins.next_offset;
    let pop1 = |st: &mut Vec<StackKind>| -> Result<StackKind> {
        st.pop().ok_or_else(|| Error::new(format!("CIL stack underflow at IL_{:04X} ({:?})", ins.offset, ins.op)))
    };

    match &ins.op {
        CilOp::Nop | CilOp::Break | CilOp::Readonly | CilOp::Volatile | CilOp::Tail | CilOp::Constrained(_) => {}
        CilOp::LdNull => st.push(StackKind::Ref),
        CilOp::LdcI4(_) => st.push(StackKind::I32),
        CilOp::LdcI8(_) => st.push(StackKind::I64),
        CilOp::LdcR4(_) => st.push(StackKind::F32),
        CilOp::LdcR8(_) => st.push(StackKind::F64),
        CilOp::LdStr(tok) => {
            let s = asm.user_string(*tok)?;
            st.push(StackKind::StringLit(s));
        }
        CilOp::Dup => {
            let top = pop1(st)?;
            st.push(top.clone());
            st.push(top);
        }
        CilOp::Pop => {
            pop1(st)?;
        }
        CilOp::LdArg(i) => {
            let ty = param_types
                .get(*i as usize)
                .ok_or_else(|| Error::new(format!("ldarg {i} out of bounds at IL_{:04X}", ins.offset)))?;
            if let Some(k) = StackKind::from_vm_type(ty) {
                st.push(k);
            }
        }
        CilOp::LdArga(i) => {
            let ty = param_types[*i as usize].clone();
            st.push(StackKind::ByRef(ty));
        }
        CilOp::StArg(_) => {
            pop1(st)?;
        }
        CilOp::LdLoc(i) => {
            let ty = local_types
                .get(*i as usize)
                .ok_or_else(|| Error::new(format!("ldloc {i} out of bounds at IL_{:04X}", ins.offset)))?;
            if let Some(k) = StackKind::from_vm_type(ty) {
                st.push(k);
            }
        }
        CilOp::LdLoca(i) => {
            let ty = local_types[*i as usize].clone();
            st.push(StackKind::ByRef(ty));
        }
        CilOp::StLoc(_) => {
            pop1(st)?;
        }
        CilOp::LdFld(tok) => {
            let _obj = pop1(st)?;
            let fty = resolve_field_type(asm, model, *tok)?;
            if let Some(k) = StackKind::from_vm_type(&fty) {
                st.push(k);
            }
        }
        CilOp::LdFlda(tok) => {
            let _obj = pop1(st)?;
            let fty = resolve_field_type(asm, model, *tok)?;
            st.push(StackKind::ByRef(fty));
        }
        CilOp::StFld(_) => {
            pop1(st)?;
            pop1(st)?;
        }
        CilOp::LdSfld(tok) => {
            let fty = resolve_field_type(asm, model, *tok)?;
            if let Some(k) = StackKind::from_vm_type(&fty) {
                st.push(k);
            }
        }
        CilOp::LdSflda(tok) => {
            let fty = resolve_field_type(asm, model, *tok)?;
            st.push(StackKind::ByRef(fty));
        }
        CilOp::StSfld(_) => {
            pop1(st)?;
        }
        CilOp::LdToken(tok) => {
            if (*tok >> 24) == 0x04 {
                st.push(StackKind::FieldToken(*tok & 0x00ff_ffff));
            } else {
                st.push(StackKind::Ref);
            }
        }
        CilOp::LdFtn(_) => st.push(StackKind::U64),
        CilOp::LdVirtFtn(_) => {
            pop1(st)?;
            st.push(StackKind::U64);
        }
        CilOp::NewObj(tok) => {
            let target = model.resolve_call_target(asm, *tok)?;
            match target {
                CallTarget::DelegateCtor => {
                    pop1(st)?; // fn ptr
                    pop1(st)?; // target obj
                    st.push(StackKind::Ref);
                }
                CallTarget::NoOp => {
                    st.push(StackKind::Ref);
                }
                CallTarget::Local { sig, .. } | CallTarget::Builtin { sig, .. } => {
                    for _ in 0..sig.params.len() {
                        pop1(st)?;
                    }
                    let constructed = match &sig.this_ty {
                        Some(VmType::ByRef(inner)) => (**inner).clone(),
                        Some(other) => other.clone(),
                        None => VmType::Object,
                    };
                    if let Some(k) = StackKind::from_vm_type(&constructed) {
                        st.push(k);
                    }
                }
                _ => bail!("Unsupported newobj target {target:?}"),
            }
        }
        CilOp::NewArr(_) => {
            pop1(st)?;
            st.push(StackKind::Ref);
        }
        CilOp::LdLen => {
            pop1(st)?;
            st.push(StackKind::U32);
        }
        CilOp::LdElemI1 | CilOp::LdElemI2 | CilOp::LdElemI4 => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::I32);
        }
        CilOp::LdElemU1 | CilOp::LdElemU2 | CilOp::LdElemU4 => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::U32);
        }
        CilOp::LdElemI8 => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::I64);
        }
        CilOp::LdElemR4 => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::F32);
        }
        CilOp::LdElemR8 => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::F64);
        }
        CilOp::LdElemRef => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::Ref);
        }
        CilOp::LdElem(tok) => {
            pop1(st)?;
            pop1(st)?;
            let ty = model.resolve_type_token(asm, *tok)?;
            if let Some(k) = StackKind::from_vm_type(&ty) {
                st.push(k);
            }
        }
        CilOp::LdElema(tok) => {
            pop1(st)?;
            pop1(st)?;
            let ty = model.resolve_type_token(asm, *tok)?;
            st.push(StackKind::ByRef(ty));
        }
        CilOp::StElemI1
        | CilOp::StElemI2
        | CilOp::StElemI4
        | CilOp::StElemI8
        | CilOp::StElemR4
        | CilOp::StElemR8
        | CilOp::StElemRef
        | CilOp::StElem(_) => {
            pop1(st)?;
            pop1(st)?;
            pop1(st)?;
        }
        CilOp::LdIndI1 | CilOp::LdIndI2 | CilOp::LdIndI4 => {
            pop1(st)?;
            st.push(StackKind::I32);
        }
        CilOp::LdIndU1 | CilOp::LdIndU2 | CilOp::LdIndU4 => {
            pop1(st)?;
            st.push(StackKind::U32);
        }
        CilOp::LdIndI8 => {
            pop1(st)?;
            st.push(StackKind::I64);
        }
        CilOp::LdIndR4 => {
            pop1(st)?;
            st.push(StackKind::F32);
        }
        CilOp::LdIndR8 => {
            pop1(st)?;
            st.push(StackKind::F64);
        }
        CilOp::LdIndRef => {
            pop1(st)?;
            st.push(StackKind::Ref);
        }
        CilOp::StIndI1
        | CilOp::StIndI2
        | CilOp::StIndI4
        | CilOp::StIndI8
        | CilOp::StIndR4
        | CilOp::StIndR8
        | CilOp::StIndRef
        | CilOp::StObj(_)
        | CilOp::CpObj(_) => {
            pop1(st)?;
            pop1(st)?;
        }
        CilOp::LdObj(tok) => {
            pop1(st)?;
            let ty = model.resolve_type_token(asm, *tok)?;
            if let Some(k) = StackKind::from_vm_type(&ty) {
                st.push(k);
            }
        }
        CilOp::InitObj(_) => {
            pop1(st)?;
        }
        CilOp::Box(_) | CilOp::IsInst(_) | CilOp::CastClass(_) => {
            pop1(st)?;
            st.push(StackKind::Ref);
        }
        CilOp::Unbox(tok) => {
            pop1(st)?;
            let ty = model.resolve_type_token(asm, *tok)?;
            st.push(StackKind::ByRef(ty));
        }
        CilOp::UnboxAny(tok) => {
            pop1(st)?;
            let ty = model.resolve_type_token(asm, *tok)?;
            if let Some(k) = StackKind::from_vm_type(&ty) {
                st.push(k);
            }
        }
        CilOp::Call(tok) | CilOp::CallVirt(tok) => {
            if matches!(ins.op, CilOp::CallVirt(_)) {
                if let Some(vinfo) = model.resolve_virtual_slot(asm, *tok)? {
                    let n = vinfo.sig.params.len() + usize::from(vinfo.sig.has_this);
                    for _ in 0..n {
                        pop1(st)?;
                    }
                    if let Some(k) = StackKind::from_vm_type(&vinfo.sig.ret) {
                        st.push(k);
                    }
                    return Ok(vec![fallthrough]);
                }
            }
            let target = model.resolve_call_target(asm, *tok)?;
            match target {
                CallTarget::NoOp => {
                    pop1(st)?; // pops `this` for base `Object..ctor()`
                }
                CallTarget::InitializeArray => {
                    pop1(st)?; // field token
                    pop1(st)?; // array
                }
                CallTarget::JoaatHash => {
                    pop1(st)?; // string literal
                    st.push(StackKind::U32);
                }
                CallTarget::Local { sig, .. }
                | CallTarget::ImportedScript { sig, .. }
                | CallTarget::Native { sig, .. }
                | CallTarget::Builtin { sig, .. }
                | CallTarget::Intrinsic { sig, .. }
                | CallTarget::DelegateInvoke { sig } => {
                    let n = sig.params.len() + usize::from(sig.has_this);
                    for _ in 0..n {
                        pop1(st)?;
                    }
                    if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                        st.push(k);
                    }
                }
                CallTarget::DelegateCtor => {
                    pop1(st)?;
                    pop1(st)?;
                    pop1(st)?;
                }
            }
        }
        CilOp::Ret => {
            return Ok(Vec::new());
        }
        CilOp::Throw => {
            pop1(st)?;
            return Ok(Vec::new());
        }
        CilOp::Br(t) | CilOp::Leave(t) => {
            return Ok(vec![*t]);
        }
        CilOp::BrFalse(t) | CilOp::BrTrue(t) => {
            pop1(st)?;
            return Ok(vec![fallthrough, *t]);
        }
        CilOp::Beq(t)
        | CilOp::BneUn(t)
        | CilOp::Bge(t)
        | CilOp::BgeUn(t)
        | CilOp::Bgt(t)
        | CilOp::BgtUn(t)
        | CilOp::Ble(t)
        | CilOp::BleUn(t)
        | CilOp::Blt(t)
        | CilOp::BltUn(t) => {
            pop1(st)?;
            pop1(st)?;
            return Ok(vec![fallthrough, *t]);
        }
        CilOp::Switch(targets) => {
            pop1(st)?;
            let mut succs = vec![fallthrough];
            succs.extend(targets.iter().copied());
            return Ok(succs);
        }
        CilOp::Add
        | CilOp::Sub
        | CilOp::Mul
        | CilOp::Div
        | CilOp::DivUn
        | CilOp::Rem
        | CilOp::RemUn
        | CilOp::And
        | CilOp::Or
        | CilOp::Xor => {
            let rhs = pop1(st)?;
            let lhs = pop1(st)?;
            let res = merge_numeric_kind(&lhs, &rhs);
            st.push(res);
        }
        CilOp::Shl | CilOp::Shr | CilOp::ShrUn => {
            let _amt = pop1(st)?;
            let lhs = pop1(st)?;
            st.push(lhs);
        }
        CilOp::Neg | CilOp::Not => {
            let v = pop1(st)?;
            st.push(v);
        }
        CilOp::ConvI1 | CilOp::ConvI2 | CilOp::ConvI4 => {
            pop1(st)?;
            st.push(StackKind::I32);
        }
        CilOp::ConvU1 | CilOp::ConvU2 | CilOp::ConvU4 => {
            pop1(st)?;
            st.push(StackKind::U32);
        }
        CilOp::ConvI8 | CilOp::ConvI => {
            pop1(st)?;
            st.push(StackKind::I64);
        }
        CilOp::ConvU8 | CilOp::ConvU => {
            pop1(st)?;
            st.push(StackKind::U64);
        }
        CilOp::ConvR4 | CilOp::ConvRUn => {
            pop1(st)?;
            st.push(StackKind::F32);
        }
        CilOp::ConvR8 => {
            pop1(st)?;
            st.push(StackKind::F64);
        }
        CilOp::Ceq | CilOp::Cgt | CilOp::CgtUn | CilOp::Clt | CilOp::CltUn => {
            pop1(st)?;
            pop1(st)?;
            st.push(StackKind::I32);
        }
        CilOp::SizeOf(_) => st.push(StackKind::U32),
        CilOp::LocAlloc => {
            pop1(st)?;
            st.push(StackKind::ByRef(VmType::Prim(PrimKind::U8)));
        }
    }
    Ok(vec![fallthrough])
}

fn merge_numeric_kind(a: &StackKind, b: &StackKind) -> StackKind {
    match (a, b) {
        (StackKind::F64, _) | (_, StackKind::F64) => StackKind::F64,
        (StackKind::F32, _) | (_, StackKind::F32) => StackKind::F32,
        (StackKind::U64, _) | (_, StackKind::U64) => StackKind::U64,
        (StackKind::I64, _) | (_, StackKind::I64) => StackKind::I64,
        (StackKind::ByRef(t), _) | (_, StackKind::ByRef(t)) => StackKind::ByRef(t.clone()),
        (StackKind::U32, StackKind::U32) => StackKind::U32,
        _ => StackKind::I32,
    }
}

fn resolve_field_type(asm: &CliAssembly, model: &CompiledModel, token: u32) -> Result<VmType> {
    let table = token >> 24;
    let row = token & 0x00ff_ffff;
    match table {
        0x04 => {
            if let Some(fi) = model.instance_fields.get(&row) {
                return Ok(fi.ty.clone());
            }
            if let Some(sf) = model.static_fields.get(&row) {
                return Ok(sf.ty.clone());
            }
            let frow = &asm.fields[row as usize - 1];
            let sig = asm.field_sig(frow.signature)?;
            model.resolve_sig_type(asm, &sig)
        }
        0x0a => {
            let mr = &asm.member_refs[row as usize - 1];
            let sig = asm.field_sig(mr.signature)?;
            model.resolve_sig_type(asm, &sig)
        }
        _ => bail!("Unexpected field metadata token {token:#x}"),
    }
}

struct MethodLowerer<'a> {
    asm: &'a CliAssembly,
    model: &'a CompiledModel,
    name: &'a str,
    sig: &'a ResolvedMethodSig,
    param_types: &'a [VmType],
    param_slots: &'a [u16],
    local_types: &'a [VmType],
    local_slots: &'a [u16],
    next_scratch_local: u16,
    offset_to_label: &'a HashMap<u32, LabelId>,
    ops: Vec<AsmOp>,
    stack: Vec<StackKind>,
    constrained_prefix: Option<u32>,
}

impl<'a> MethodLowerer<'a> {
    fn emit(&mut self, opcode: u16, operands: &[u8]) {
        self.ops.push(AsmOp::Raw { opcode, operands: operands.to_vec() });
    }

    fn emit_op(&mut self, op: AsmOp) {
        self.ops.push(op);
    }

    fn alloc_scratch_local(&mut self, slots: u16) -> u16 {
        let base = self.next_scratch_local;
        self.next_scratch_local += slots;
        base
    }

    fn pop_kind(&mut self, ins: &CilInsn) -> Result<StackKind> {
        self.stack
            .pop()
            .ok_or_else(|| Error::new(format!("{}: stack underflow at IL_{:04X}", self.name, ins.offset)))
    }

    fn label_of(&self, target: u32) -> Result<LabelId> {
        self.offset_to_label
            .get(&target)
            .copied()
            .ok_or_else(|| Error::new(format!("{}: missing label for IL_{target:04X}", self.name)))
    }

    fn lower_insn(&mut self, ins: &CilInsn) -> Result<()> {
        // Consume `constrained.` prefix on the following callvirt.
        let constrained = if matches!(ins.op, CilOp::CallVirt(_)) {
            self.constrained_prefix.take()
        } else {
            if !matches!(ins.op, CilOp::Constrained(_)) {
                self.constrained_prefix = None;
            }
            None
        };

        match &ins.op {
            CilOp::Nop | CilOp::Break | CilOp::Readonly | CilOp::Volatile | CilOp::Tail => {}
            CilOp::Constrained(tok) => {
                self.constrained_prefix = Some(*tok);
            }
            CilOp::LdNull => {
                self.emit(0x21, &[]); // push 0
                self.stack.push(StackKind::Ref);
            }
            CilOp::LdcI4(val) => {
                self.emit_push_i32(*val);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdcI8(val) => {
                self.emit(0x30, &val.to_le_bytes());
                self.stack.push(StackKind::I64);
            }
            CilOp::LdcR4(val) => {
                let bits = val.to_bits();
                if bits == 0x3f80_0000 {
                    self.emit(0x2c, &[]); // push 1.0f
                } else {
                    self.emit(0x2f, &bits.to_le_bytes());
                }
                self.stack.push(StackKind::F32);
            }
            CilOp::LdcR8(val) => {
                self.emit(0x30, &val.to_bits().to_le_bytes());
                self.stack.push(StackKind::F64);
            }
            CilOp::LdStr(tok) => {
                let s = self.asm.user_string(*tok)?;
                self.emit_op(AsmOp::PushString(s.clone()));
                self.stack.push(StackKind::StringLit(s));
            }
            CilOp::Dup => {
                let top = self.pop_kind(ins)?;
                let slots = top.slots();
                if slots == 1 {
                    self.emit(0x35, &[]);
                } else {
                    self.emit(0x36, &[slots as u8]);
                }
                self.stack.push(top.clone());
                self.stack.push(top);
            }
            CilOp::Pop => {
                let top = self.pop_kind(ins)?;
                let slots = top.slots();
                if slots == 1 {
                    self.emit(0x80, &[]);
                } else {
                    self.emit(0x81, &[slots as u8]);
                }
            }
            CilOp::LdArg(i) => {
                let idx = *i as usize;
                let slot = self.param_slots[idx];
                let ty = &self.param_types[idx];
                self.emit_load_param(slot, ty.slots() as u16)?;
                if let Some(k) = StackKind::from_vm_type(ty) {
                    self.stack.push(k);
                }
            }
            CilOp::LdArga(i) => {
                let idx = *i as usize;
                let slot = self.param_slots[idx];
                if slot > 255 {
                    bail!("{}: parameter slot {slot} > 255 for ldarga", self.name);
                }
                self.emit(0x0b, &[slot as u8]);
                self.stack.push(StackKind::ByRef(self.param_types[idx].clone()));
            }
            CilOp::StArg(i) => {
                let _v = self.pop_kind(ins)?;
                let idx = *i as usize;
                let slot = self.param_slots[idx];
                let ty = &self.param_types[idx];
                self.emit_store_param(slot, ty.slots() as u16)?;
            }
            CilOp::LdLoc(i) => {
                let idx = *i as usize;
                let slot = self.local_slots[idx];
                let ty = &self.local_types[idx];
                self.emit_load_local(slot, ty.slots() as u16);
                if let Some(k) = StackKind::from_vm_type(ty) {
                    self.stack.push(k);
                }
            }
            CilOp::LdLoca(i) => {
                let idx = *i as usize;
                let slot = self.local_slots[idx];
                self.emit_addr_local(slot);
                self.stack.push(StackKind::ByRef(self.local_types[idx].clone()));
            }
            CilOp::StLoc(i) => {
                let _v = self.pop_kind(ins)?;
                let idx = *i as usize;
                let slot = self.local_slots[idx];
                let ty = &self.local_types[idx];
                self.emit_store_local(slot, ty.slots() as u16);
            }
            CilOp::LdFld(tok) => {
                let fi = self.lookup_instance_field(*tok)?;
                let base_kind = self.pop_kind(ins)?;
                match base_kind {
                    StackKind::Value(struct_ty) => {
                        self.emit_stack_block_field_load(struct_ty.slots() as u8, fi.offset, &fi.ty)?;
                    }
                    StackKind::ByRef(_) => {
                        self.emit_mem_load(fi.offset, &fi.ty, false)?;
                    }
                    _ => {
                        // Object handle -> +8 header bias for reference-type fields!
                        self.emit_mem_load(fi.offset, &fi.ty, !fi.owner_is_value_type)?;
                    }
                }
                if let Some(k) = StackKind::from_vm_type(&fi.ty) {
                    self.stack.push(k);
                }
            }
            CilOp::LdFlda(tok) => {
                let fi = self.lookup_instance_field(*tok)?;
                let base_kind = self.pop_kind(ins)?;
                let biased = !fi.owner_is_value_type && !matches!(base_kind, StackKind::ByRef(_));
                self.emit_field_addr(fi.offset, biased)?;
                self.stack.push(StackKind::ByRef(fi.ty.clone()));
            }
            CilOp::StFld(tok) => {
                let fi = self.lookup_instance_field(*tok)?;
                let _val = self.pop_kind(ins)?;
                let base_kind = self.pop_kind(ins)?;
                let biased = !fi.owner_is_value_type && !matches!(base_kind, StackKind::ByRef(_));
                self.emit_mem_store(fi.offset, &fi.ty, biased)?;
            }
            CilOp::LdSfld(tok) => {
                let sf = self.lookup_static_field(*tok)?;
                if sf.is_program_static {
                    self.emit_static_load(sf.import_slot, sf.offset, &sf.ty)?;
                } else {
                    self.emit_global_load(sf.import_slot, sf.offset, &sf.ty)?;
                }
                if let Some(k) = StackKind::from_vm_type(&sf.ty) {
                    self.stack.push(k);
                }
            }
            CilOp::LdSflda(tok) => {
                let sf = self.lookup_static_field(*tok)?;
                if sf.is_program_static {
                    let mut opnd = [0u8; 5];
                    opnd[0] = sf.import_slot;
                    opnd[1..5].copy_from_slice(&sf.offset.to_le_bytes());
                    self.emit(0x1ca, &opnd);
                } else if sf.offset <= 0xff {
                    self.emit(0x61, &[sf.import_slot, sf.offset as u8]);
                } else {
                    let mut opnd = [0u8; 5];
                    opnd[0] = sf.import_slot;
                    opnd[1..5].copy_from_slice(&sf.offset.to_le_bytes());
                    self.emit(0x1b1, &opnd);
                }
                self.stack.push(StackKind::ByRef(sf.ty.clone()));
            }
            CilOp::StSfld(tok) => {
                let _val = self.pop_kind(ins)?;
                let sf = self.lookup_static_field(*tok)?;
                if sf.is_program_static {
                    self.emit_static_store(sf.import_slot, sf.offset, &sf.ty)?;
                } else {
                    self.emit_global_store(sf.import_slot, sf.offset, &sf.ty)?;
                }
            }
            CilOp::LdToken(tok) => {
                let table = *tok >> 24;
                let row = *tok & 0x00ff_ffff;
                if table == 0x04 {
                    if let Some(blob) = self.model.field_rva_blobs.get(&row) {
                        self.emit_op(AsmOp::PushArrayInitIndex(blob.clone()));
                        self.stack.push(StackKind::FieldToken(row));
                    } else {
                        bail!("{}: ldtoken field {row} has no FieldRVA initializer blob", self.name);
                    }
                } else {
                    let ty = self.model.resolve_type_token(self.asm, *tok)?;
                    let idx = ty.vm_type_index().unwrap_or(0);
                    self.emit(0x2e, &idx.to_le_bytes());
                    self.stack.push(StackKind::Ref);
                }
            }
            CilOp::LdFtn(tok) => {
                let target = self.model.resolve_call_target(self.asm, *tok)?;
                match target {
                    CallTarget::Local { func, .. } => self.emit_op(AsmOp::LoadLocalFunc(func)),
                    CallTarget::ImportedScript { import_slot, pc, .. } => {
                        let mut opnd = [0u8; 5];
                        opnd[0] = import_slot;
                        opnd[1..5].copy_from_slice(&pc.to_le_bytes());
                        self.emit(0x7e, &opnd);
                    }
                    _ => bail!("{}: unsupported ldftn target {target:?}", self.name),
                }
                self.stack.push(StackKind::U64);
            }
            CilOp::LdVirtFtn(tok) => {
                let _recv = self.pop_kind(ins)?;
                let Some(vinfo) = self.model.resolve_virtual_slot(self.asm, *tok)? else {
                    bail!("{}: ldvirtftn token {tok:#x} is not virtual", self.name);
                };
                if vinfo.slot <= 255 {
                    let mut opnd = [0u8; 5];
                    opnd[0..4].copy_from_slice(&vinfo.declaring_type_idx.to_le_bytes());
                    opnd[4] = vinfo.slot as u8;
                    self.emit(0x7f, &opnd);
                } else {
                    let mut opnd = [0u8; 6];
                    opnd[0..4].copy_from_slice(&vinfo.declaring_type_idx.to_le_bytes());
                    opnd[4..6].copy_from_slice(&vinfo.slot.to_le_bytes());
                    self.emit(0x190, &opnd);
                }
                self.stack.push(StackKind::U64);
            }
            CilOp::NewObj(tok) => {
                let target = self.model.resolve_call_target(self.asm, *tok)?;
                match target {
                    CallTarget::DelegateCtor => {
                        let _fn_ptr = self.pop_kind(ins)?;
                        let _target_obj = self.pop_kind(ins)?;
                        // 0x16F [method=0 (.ctor), builtin=2 (System.Delegate)]
                        self.emit(0x16f, &[0, 2]);
                        self.stack.push(StackKind::Ref);
                    }
                    CallTarget::NoOp => {
                        // `new object()` -> allocate_instance<System.Object>
                        let obj_idx = BUILTIN_TYPE_BASE as u32;
                        self.emit(0x99, &obj_idx.to_le_bytes());
                        self.stack.push(StackKind::Ref);
                    }
                    CallTarget::Builtin { builtin_type, method, sig } => {
                        for _ in 0..sig.params.len() {
                            self.pop_kind(ins)?;
                        }
                        let constructed = match &sig.this_ty {
                            Some(VmType::ByRef(inner)) => (**inner).clone(),
                            Some(other) => other.clone(),
                            None => VmType::BuiltinRef { index: builtin_type },
                        };
                        if constructed.is_value_type() {
                            // Value-type builtin constructor: reserve zeroed slots + address, then call builtin ctor
                            self.emit(0x170, &[constructed.slots() as u8, sig.arg_slots() as u8]);
                            self.emit(0x8a, &[method, builtin_type]);
                        } else {
                            self.emit(0x16f, &[method, builtin_type]);
                        }
                        if let Some(k) = StackKind::from_vm_type(&constructed) {
                            self.stack.push(k);
                        }
                    }
                    CallTarget::Local { func, sig, .. } => {
                        for _ in 0..sig.params.len() {
                            self.pop_kind(ins)?;
                        }
                        let constructed = match &sig.this_ty {
                            Some(VmType::ByRef(inner)) => (**inner).clone(),
                            Some(other) => other.clone(),
                            None => VmType::Object,
                        };
                        let argc = sig.arg_slots() as u8;
                        if constructed.is_value_type() {
                            self.emit(0x170, &[constructed.slots() as u8, argc]);
                            self.emit_op(AsmOp::CallLocal(func));
                        } else {
                            let type_idx = constructed
                                .vm_type_index()
                                .ok_or_else(|| Error::new(format!("{}: newobj has no type index", self.name)))?;
                            let mut opnd = [0u8; 5];
                            opnd[0..4].copy_from_slice(&type_idx.to_le_bytes());
                            opnd[4] = argc;
                            self.emit(0x97, &opnd);
                            self.emit_op(AsmOp::CallLocal(func));
                        }
                        if let Some(k) = StackKind::from_vm_type(&constructed) {
                            self.stack.push(k);
                        }
                    }
                    _ => bail!("{}: unsupported newobj target {target:?}", self.name),
                }
            }
            CilOp::NewArr(tok) => {
                let _len = self.pop_kind(ins)?;
                let elem = self.model.resolve_type_token(self.asm, *tok)?;
                let idx = elem
                    .vm_type_index()
                    .ok_or_else(|| Error::new(format!("{}: newarr element {elem:?} has no type index", self.name)))?;
                if idx >= BUILTIN_TYPE_BASE as u32 {
                    self.emit(0x93, &[(idx & 0xff) as u8]);
                } else {
                    self.emit(0x17b, &idx.to_le_bytes());
                }
                self.stack.push(StackKind::Ref);
            }
            CilOp::LdLen => {
                let _arr = self.pop_kind(ins)?;
                self.emit(0x17d, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdElemI1 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x17e, &[]);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdElemU1 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x17f, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdElemI2 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x180, &[]);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdElemU2 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x181, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdElemI4 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x182, &[]);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdElemU4 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x182, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdElemI8 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x9a, &[]);
                self.stack.push(StackKind::I64);
            }
            CilOp::LdElemR4 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x182, &[]);
                self.stack.push(StackKind::F32);
            }
            CilOp::LdElemR8 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x9a, &[]);
                self.stack.push(StackKind::F64);
            }
            CilOp::LdElemRef => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x9a, &[]);
                self.stack.push(StackKind::Ref);
            }
            CilOp::LdElem(tok) => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                if let Some(p) = ty.scalar_prim() {
                    let op = match p {
                        PrimKind::I8 => 0x17e,
                        PrimKind::Bool | PrimKind::U8 => 0x17f,
                        PrimKind::I16 => 0x180,
                        PrimKind::U16 | PrimKind::Char => 0x181,
                        PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x182,
                        PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x9a,
                    };
                    self.emit(op, &[]);
                } else if ty.is_gc_ref() {
                    self.emit(0x9a, &[]);
                } else {
                    // Use ldelema (0x9B) + explicit sized load (0xF3) so slot count is statically known!
                    self.emit(0x9b, &[]);
                    self.emit_mem_load(0, &ty, false)?;
                }
                if let Some(k) = StackKind::from_vm_type(&ty) {
                    self.stack.push(k);
                }
            }
            CilOp::LdElema(tok) => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit(0x9b, &[]);
                self.stack.push(StackKind::ByRef(ty));
            }
            CilOp::StElemI1 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x184, &[]);
            }
            CilOp::StElemI2 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x185, &[]);
            }
            CilOp::StElemI4 | CilOp::StElemR4 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x186, &[]);
            }
            CilOp::StElemI8 | CilOp::StElemR8 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x94, &[]);
            }
            CilOp::StElemRef => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x187, &[]);
            }
            CilOp::StElem(tok) => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                if let Some(p) = ty.scalar_prim() {
                    let op = match p.size() {
                        1 => 0x184,
                        2 => 0x185,
                        4 => 0x186,
                        _ => 0x94,
                    };
                    self.emit(op, &[]);
                } else if ty.is_gc_ref() {
                    self.emit(0x187, &[]);
                } else {
                    self.emit(0x188, &[ty.slots() as u8]);
                }
            }
            CilOp::LdIndI1 => {
                self.pop_kind(ins)?;
                self.emit(0xed, &[]);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdIndU1 => {
                self.pop_kind(ins)?;
                self.emit(0xee, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdIndI2 => {
                self.pop_kind(ins)?;
                self.emit(0xef, &[]);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdIndU2 => {
                self.pop_kind(ins)?;
                self.emit(0xf0, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdIndI4 => {
                self.pop_kind(ins)?;
                self.emit(0xf1, &[]);
                self.stack.push(StackKind::I32);
            }
            CilOp::LdIndU4 => {
                self.pop_kind(ins)?;
                self.emit(0xf1, &[]);
                self.stack.push(StackKind::U32);
            }
            CilOp::LdIndI8 => {
                self.pop_kind(ins)?;
                self.emit(0xf2, &[]);
                self.stack.push(StackKind::I64);
            }
            CilOp::LdIndR4 => {
                self.pop_kind(ins)?;
                self.emit(0xf1, &[]);
                self.stack.push(StackKind::F32);
            }
            CilOp::LdIndR8 => {
                self.pop_kind(ins)?;
                self.emit(0xf2, &[]);
                self.stack.push(StackKind::F64);
            }
            CilOp::LdIndRef => {
                self.pop_kind(ins)?;
                self.emit(0xf2, &[]);
                self.stack.push(StackKind::Ref);
            }
            CilOp::StIndI1 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0xf4, &[]);
            }
            CilOp::StIndI2 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0xf5, &[]);
            }
            CilOp::StIndI4 | CilOp::StIndR4 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0xf6, &[]);
            }
            CilOp::StIndI8 | CilOp::StIndR8 => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0xf7, &[]);
            }
            CilOp::StIndRef => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0xf8, &[]);
            }
            CilOp::LdObj(tok) => {
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit_mem_load(0, &ty, false)?;
                if let Some(k) = StackKind::from_vm_type(&ty) {
                    self.stack.push(k);
                }
            }
            CilOp::StObj(tok) => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit_mem_store(0, &ty, false)?;
            }
            CilOp::CpObj(tok) => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit_mem_load(0, &ty, false)?;
                self.emit_mem_store(0, &ty, false)?;
            }
            CilOp::InitObj(tok) => {
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit(0x179, &ty.storage_size().to_le_bytes());
            }
            CilOp::Box(tok) => {
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                if ty.is_value_type() {
                    let idx = ty
                        .vm_type_index()
                        .ok_or_else(|| Error::new(format!("{}: box type {ty:?} has no index", self.name)))?;
                    if idx >= BUILTIN_TYPE_BASE as u32 {
                        self.emit(0x95, &[(idx & 0xff) as u8]);
                    } else {
                        self.emit(0x96, &idx.to_le_bytes());
                    }
                }
                self.stack.push(StackKind::Ref);
            }
            CilOp::Unbox(tok) => {
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit(0x174, &[]);
                self.stack.push(StackKind::ByRef(ty));
            }
            CilOp::UnboxAny(tok) => {
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                let idx = ty
                    .vm_type_index()
                    .ok_or_else(|| Error::new(format!("{}: unbox.any type {ty:?} has no index", self.name)))?;
                if ty.is_value_type() {
                    if idx >= BUILTIN_TYPE_BASE as u32 {
                        self.emit(0x172, &[(idx & 0xff) as u8]);
                    } else {
                        self.emit(0x173, &idx.to_le_bytes());
                    }
                } else {
                    self.emit_cast(idx);
                }
                if let Some(k) = StackKind::from_vm_type(&ty) {
                    self.stack.push(k);
                }
            }
            CilOp::IsInst(tok) | CilOp::CastClass(tok) => {
                self.pop_kind(ins)?;
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                let idx = ty
                    .vm_type_index()
                    .ok_or_else(|| Error::new(format!("{}: cast type {ty:?} has no index", self.name)))?;
                self.emit_cast(idx);
                self.stack.push(StackKind::Ref);
            }
            CilOp::Call(tok) => self.lower_call(ins, *tok, false, None)?,
            CilOp::CallVirt(tok) => self.lower_call(ins, *tok, true, constrained)?,
            CilOp::Ret => {
                let ret_slots = self.sig.ret_slots();
                if ret_slots > 0 {
                    self.pop_kind(ins)?;
                }
                match ret_slots {
                    0 => self.emit(op::LEAVE, &[]),
                    1 => self.emit(op::LEAVE_ONE, &[]),
                    n => self.emit(op::LEAVE_N, &[n as u8]),
                }
            }
            CilOp::Br(t) | CilOp::Leave(t) => {
                let lbl = self.label_of(*t)?;
                self.emit_op(AsmOp::Jump(lbl));
            }
            CilOp::BrFalse(t) => {
                let k = self.pop_kind(ins)?;
                let lbl = self.label_of(*t)?;
                let opcode = if k.is_64bit() { 0xa1 } else { 0x9f };
                self.emit_op(AsmOp::Branch { opcode, target: lbl });
            }
            CilOp::BrTrue(t) => {
                let k = self.pop_kind(ins)?;
                let lbl = self.label_of(*t)?;
                let opcode = if k.is_64bit() { 0xa4 } else { 0xa2 };
                self.emit_op(AsmOp::Branch { opcode, target: lbl });
            }
            CilOp::Beq(t) => self.lower_cmp_branch(ins, CmpOp::Eq, false, *t)?,
            CilOp::BneUn(t) => self.lower_cmp_branch(ins, CmpOp::Ne, true, *t)?,
            CilOp::Bgt(t) => self.lower_cmp_branch(ins, CmpOp::Gt, false, *t)?,
            CilOp::BgtUn(t) => self.lower_cmp_branch(ins, CmpOp::Gt, true, *t)?,
            CilOp::Bge(t) => self.lower_cmp_branch(ins, CmpOp::Ge, false, *t)?,
            CilOp::BgeUn(t) => self.lower_cmp_branch(ins, CmpOp::Ge, true, *t)?,
            CilOp::Blt(t) => self.lower_cmp_branch(ins, CmpOp::Lt, false, *t)?,
            CilOp::BltUn(t) => self.lower_cmp_branch(ins, CmpOp::Lt, true, *t)?,
            CilOp::Ble(t) => self.lower_cmp_branch(ins, CmpOp::Le, false, *t)?,
            CilOp::BleUn(t) => self.lower_cmp_branch(ins, CmpOp::Le, true, *t)?,
            CilOp::Switch(targets) => {
                self.pop_kind(ins)?;
                let mut labels = Vec::with_capacity(targets.len());
                for &t in targets {
                    labels.push(self.label_of(t)?);
                }
                self.emit_op(AsmOp::Switch { targets: labels });
            }
            CilOp::Add => self.lower_arith(ins, 0xfa)?,
            CilOp::Sub => self.lower_arith(ins, 0xfe)?,
            CilOp::Mul => self.lower_arith(ins, 0x110)?,
            CilOp::Div => self.lower_div(ins, false)?,
            CilOp::DivUn => self.lower_div(ins, true)?,
            CilOp::Rem => self.lower_rem(ins, false)?,
            CilOp::RemUn => self.lower_rem(ins, true)?,
            CilOp::And => self.lower_bitwise(ins, 0x120)?,
            CilOp::Or => self.lower_bitwise(ins, 0x122)?,
            CilOp::Xor => self.lower_bitwise(ins, 0x124)?,
            CilOp::Shl => {
                let _amt = self.pop_kind(ins)?;
                let lhs = self.pop_kind(ins)?;
                self.emit(if lhs.is_64bit() { 0x129 } else { 0x128 }, &[]);
                self.stack.push(lhs);
            }
            CilOp::Shr => {
                let _amt = self.pop_kind(ins)?;
                let lhs = self.pop_kind(ins)?;
                self.emit(if lhs.is_64bit() { 0x12c } else { 0x12a }, &[]);
                self.stack.push(lhs);
            }
            CilOp::ShrUn => {
                let _amt = self.pop_kind(ins)?;
                let lhs = self.pop_kind(ins)?;
                self.emit(if lhs.is_64bit() { 0x12d } else { 0x12b }, &[]);
                self.stack.push(lhs);
            }
            CilOp::Neg => {
                let v = self.pop_kind(ins)?;
                let opcode = match v {
                    StackKind::F64 => 0x131,
                    StackKind::F32 => 0x130,
                    StackKind::I64 | StackKind::U64 => 0x12f,
                    _ => 0x12e,
                };
                self.emit(opcode, &[]);
                self.stack.push(v);
            }
            CilOp::Not => {
                let v = self.pop_kind(ins)?;
                self.emit(if v.is_64bit() { 0x127 } else { 0x126 }, &[]);
                self.stack.push(v);
            }
            CilOp::ConvI1 => self.lower_conv(ins, PrimKind::I8)?,
            CilOp::ConvU1 => self.lower_conv(ins, PrimKind::U8)?,
            CilOp::ConvI2 => self.lower_conv(ins, PrimKind::I16)?,
            CilOp::ConvU2 => self.lower_conv(ins, PrimKind::U16)?,
            CilOp::ConvI4 => self.lower_conv(ins, PrimKind::I32)?,
            CilOp::ConvU4 => self.lower_conv(ins, PrimKind::U32)?,
            CilOp::ConvI8 | CilOp::ConvI => self.lower_conv(ins, PrimKind::I64)?,
            CilOp::ConvU8 | CilOp::ConvU => self.lower_conv(ins, PrimKind::U64)?,
            CilOp::ConvR4 => self.lower_conv(ins, PrimKind::F32)?,
            CilOp::ConvR8 => self.lower_conv(ins, PrimKind::F64)?,
            CilOp::ConvRUn => {
                let src = self.pop_kind(ins)?;
                if src.is_64bit() {
                    self.emit(0x16d, &[]);
                    self.stack.push(StackKind::F64);
                } else {
                    self.emit(0x166, &[]);
                    self.stack.push(StackKind::F32);
                }
            }
            CilOp::Ceq => self.lower_cmp_val(ins, CmpOp::Eq, false)?,
            CilOp::Cgt => self.lower_cmp_val(ins, CmpOp::Gt, false)?,
            CilOp::CgtUn => self.lower_cmp_val(ins, CmpOp::Gt, true)?,
            CilOp::Clt => self.lower_cmp_val(ins, CmpOp::Lt, false)?,
            CilOp::CltUn => self.lower_cmp_val(ins, CmpOp::Lt, true)?,
            CilOp::SizeOf(tok) => {
                let ty = self.model.resolve_type_token(self.asm, *tok)?;
                self.emit_push_i32(i32::from(ty.storage_size()));
                self.stack.push(StackKind::U32);
            }
            CilOp::LocAlloc => {
                let _sz = self.pop_kind(ins)?;
                // 0x1D6 frame_alloc_zeroed with alignment exponent 3 (8 bytes)
                self.emit(0x1d6, &[3]);
                self.stack.push(StackKind::ByRef(VmType::Prim(PrimKind::U8)));
            }
            CilOp::Throw => {
                // RAGE scripts do not use managed exception throwing; pop and leave cleanly if unreachable.
                let _ex = self.pop_kind(ins)?;
                self.emit(0x80, &[]);
                self.emit(op::LEAVE, &[]);
            }
        }
        Ok(())
    }

    fn lower_call(&mut self, ins: &CilInsn, tok: u32, is_virt: bool, constrained: Option<u32>) -> Result<()> {
        // Handle `constrained. T` + `callvirt`
        if let Some(con_tok) = constrained {
            let con_ty = self.model.resolve_type_token(self.asm, con_tok)?;
            if let Some(vinfo) = self.model.resolve_virtual_slot(self.asm, tok)? {
                let argc_slots = vinfo.argc;
                // Check if a local struct implements the method directly (call directly with &struct).
                if let VmType::LocalStruct { td, .. } = con_ty {
                    if let Some(direct_func) = self.find_struct_method_override(td, tok)? {
                        for _ in 0..(vinfo.sig.params.len() + 1) {
                            self.pop_kind(ins)?;
                        }
                        self.emit_op(AsmOp::CallLocal(direct_func));
                        if let Some(k) = StackKind::from_vm_type(&vinfo.sig.ret) {
                            self.stack.push(k);
                        }
                        return Ok(());
                    }
                }
                if con_ty.is_value_type() {
                    let idx = con_ty
                        .vm_type_index()
                        .ok_or_else(|| Error::new(format!("{}: constrained type has no index", self.name)))?;
                    if idx >= BUILTIN_TYPE_BASE as u32 {
                        self.emit(0x175, &[(idx & 0xff) as u8, argc_slots]);
                    } else {
                        let mut opnd = [0u8; 5];
                        opnd[0..4].copy_from_slice(&idx.to_le_bytes());
                        opnd[4] = argc_slots;
                        self.emit(0x176, &opnd);
                    }
                } else {
                    self.emit(0x0f9, &[argc_slots]);
                }
                for _ in 0..(vinfo.sig.params.len() + 1) {
                    self.pop_kind(ins)?;
                }
                self.emit_virtual_call(vinfo.argc, vinfo.declaring_type_idx, vinfo.slot);
                if let Some(k) = StackKind::from_vm_type(&vinfo.sig.ret) {
                    self.stack.push(k);
                }
                return Ok(());
            }
        }

        if is_virt {
            if let Some(vinfo) = self.model.resolve_virtual_slot(self.asm, tok)? {
                let n = vinfo.sig.params.len() + usize::from(vinfo.sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                self.emit_virtual_call(vinfo.argc, vinfo.declaring_type_idx, vinfo.slot);
                if let Some(k) = StackKind::from_vm_type(&vinfo.sig.ret) {
                    self.stack.push(k);
                }
                return Ok(());
            }
        }

        let target = self.model.resolve_call_target(self.asm, tok)?;
        match target {
            CallTarget::NoOp => {
                // Pop `this` pushed for `base..ctor()` on `System.Object`.
                let _this = self.pop_kind(ins)?;
                self.emit(0x80, &[]);
            }
            CallTarget::InitializeArray => {
                let _ftok = self.pop_kind(ins)?;
                let _arr = self.pop_kind(ins)?;
                self.emit(0x17c, &[]);
            }
            CallTarget::JoaatHash => {
                let arg = self.pop_kind(ins)?;
                if let StackKind::StringLit(text) = arg {
                    // Replace the just-emitted PushString with the constant JOAAT hash!
                    if matches!(self.ops.last(), Some(AsmOp::PushString(_))) {
                        self.ops.pop();
                    } else {
                        self.emit(0x80, &[]);
                    }
                    let h = joaat(text.as_bytes());
                    self.emit(0x2e, &h.to_le_bytes());
                    self.stack.push(StackKind::U32);
                } else {
                    bail!("{}: HashString.Joaat(...) requires a compile-time string literal", self.name);
                }
            }
            CallTarget::Local { func, sig, .. } => {
                let n = sig.params.len() + usize::from(sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                self.emit_op(AsmOp::CallLocal(func));
                if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                    self.stack.push(k);
                }
            }
            CallTarget::ImportedScript { import_slot, pc, sig } => {
                let n = sig.params.len() + usize::from(sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                let mut opnd = [0u8; 5];
                opnd[0] = import_slot;
                opnd[1..5].copy_from_slice(&pc.to_le_bytes());
                self.emit(op::CALL_SCRIPT, &opnd);
                if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                    self.stack.push(k);
                }
            }
            CallTarget::Native { rva, argc, retc, sig } => {
                let n = sig.params.len() + usize::from(sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                let mut opnd = [0u8; 6];
                opnd[0..4].copy_from_slice(&rva.to_le_bytes());
                opnd[4] = argc;
                opnd[5] = retc;
                self.emit(op::CALL_NATIVE, &opnd);
                if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                    self.stack.push(k);
                }
            }
            CallTarget::Builtin { builtin_type, method, sig } => {
                let n = sig.params.len() + usize::from(sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                self.emit(0x8a, &[method, builtin_type]);
                if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                    self.stack.push(k);
                }
            }
            CallTarget::Intrinsic { opcode, sig, .. } => {
                let n = sig.params.len() + usize::from(sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                self.emit(opcode, &[]);
                if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                    self.stack.push(k);
                }
            }
            CallTarget::DelegateInvoke { sig } => {
                let n = sig.params.len() + usize::from(sig.has_this);
                for _ in 0..n {
                    self.pop_kind(ins)?;
                }
                let mut opnd = [0u8; 4];
                opnd[0..2].copy_from_slice(&(sig.arg_slots() as u16).to_le_bytes());
                opnd[2..4].copy_from_slice(&(sig.ret_slots() as u16).to_le_bytes());
                self.emit(0x8c, &opnd);
                if let Some(k) = StackKind::from_vm_type(&sig.ret) {
                    self.stack.push(k);
                }
            }
            CallTarget::DelegateCtor => {
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.pop_kind(ins)?;
                self.emit(0x8a, &[0, 2]);
            }
        }
        Ok(())
    }

    fn find_struct_method_override(&self, struct_td: u32, tok: u32) -> Result<Option<FuncId>> {
        let target_name = match tok >> 24 {
            0x06 => self.asm.methods[(tok & 0x00ff_ffff) as usize - 1].name.clone(),
            0x0a => self.asm.member_refs[(tok & 0x00ff_ffff) as usize - 1].name.clone(),
            _ => return Ok(None),
        };
        for md in self.asm.type_methods(struct_td) {
            if self.asm.methods[md as usize - 1].name == target_name {
                if let Some(&fid) = self.model.md_to_func.get(&md) {
                    return Ok(Some(fid));
                }
            }
        }
        Ok(None)
    }

    fn emit_virtual_call(&mut self, argc: u8, type_idx: u32, slot: u16) {
        if type_idx >= BUILTIN_TYPE_BASE as u32 && slot <= 255 {
            self.emit(0x89, &[argc, (type_idx & 0xff) as u8, slot as u8]);
        } else if type_idx <= 0xffff && slot <= 255 {
            let mut opnd = [0u8; 4];
            opnd[0] = argc;
            opnd[1..3].copy_from_slice(&(type_idx as u16).to_le_bytes());
            opnd[3] = slot as u8;
            self.emit(0x88, &opnd);
        } else if slot <= 255 {
            let mut opnd = [0u8; 6];
            opnd[0] = argc;
            opnd[1..5].copy_from_slice(&type_idx.to_le_bytes());
            opnd[5] = slot as u8;
            self.emit(0x87, &opnd);
        } else {
            let mut opnd = [0u8; 7];
            opnd[0] = argc;
            opnd[1..5].copy_from_slice(&type_idx.to_le_bytes());
            opnd[5..7].copy_from_slice(&slot.to_le_bytes());
            self.emit(0x18f, &opnd);
        }
    }

    fn emit_cast(&mut self, type_idx: u32) {
        if type_idx >= BUILTIN_TYPE_BASE as u32 {
            self.emit(0x8e, &[(type_idx & 0xff) as u8, 0]);
        } else {
            let mut opnd = [0u8; 5];
            opnd[0..4].copy_from_slice(&type_idx.to_le_bytes());
            opnd[4] = 0;
            self.emit(0x8d, &opnd);
        }
    }

    fn emit_push_i32(&mut self, val: i32) {
        match val {
            0..=9 => self.emit(0x21 + val as u16, &[]),
            -1 => self.emit(0x2b, &[]),
            10..=255 => self.emit(0x2d, &[val as u8]),
            _ => self.emit(0x2e, &val.to_le_bytes()),
        }
    }

    fn emit_load_param(&mut self, slot: u16, count: u16) -> Result<()> {
        if slot > 255 {
            bail!("{}: parameter slot {slot} exceeds 255", self.name);
        }
        match count {
            1 if slot <= 4 => self.emit(0x02 + slot, &[]),
            1 => self.emit(0x01, &[slot as u8]),
            2 => self.emit(0x1ea, &[slot as u8]),
            n => self.emit(0x07, &[slot as u8, n as u8]),
        }
        Ok(())
    }

    fn emit_store_param(&mut self, slot: u16, count: u16) -> Result<()> {
        if slot > 255 {
            bail!("{}: parameter slot {slot} exceeds 255", self.name);
        }
        match count {
            1 => self.emit(0x09, &[slot as u8]),
            2 => self.emit(0x1eb, &[slot as u8]),
            n => self.emit(0x0a, &[slot as u8, n as u8]),
        }
        Ok(())
    }

    fn emit_load_local(&mut self, slot: u16, count: u16) {
        if slot <= 255 && count <= 255 {
            match count {
                1 if slot <= 6 => self.emit(0x0d + slot, &[]),
                1 => self.emit(0x0c, &[slot as u8]),
                2 => self.emit(0x1ec, &[slot as u8]),
                n => self.emit(0x14, &[slot as u8, n as u8]),
            }
        } else if count == 1 {
            self.emit(0x189, &slot.to_le_bytes());
        } else {
            let mut opnd = [0u8; 4];
            opnd[0..2].copy_from_slice(&slot.to_le_bytes());
            opnd[2..4].copy_from_slice(&count.to_le_bytes());
            self.emit(0x18a, &opnd);
        }
    }

    fn emit_store_local(&mut self, slot: u16, count: u16) {
        if slot <= 255 && count <= 255 {
            match count {
                1 if slot <= 6 => self.emit(0x18 + slot, &[]),
                1 => self.emit(0x17, &[slot as u8]),
                2 => self.emit(0x1ed, &[slot as u8]),
                n => self.emit(0x1f, &[slot as u8, n as u8]),
            }
        } else if count == 1 {
            self.emit(0x18c, &slot.to_le_bytes());
        } else {
            let mut opnd = [0u8; 4];
            opnd[0..2].copy_from_slice(&slot.to_le_bytes());
            opnd[2..4].copy_from_slice(&count.to_le_bytes());
            self.emit(0x18d, &opnd);
        }
    }

    fn emit_addr_local(&mut self, slot: u16) {
        if slot <= 255 {
            self.emit(0x16, &[slot as u8]);
        } else {
            self.emit(0x18b, &slot.to_le_bytes());
        }
    }

    fn emit_field_addr(&mut self, offset: u32, biased: bool) -> Result<()> {
        if offset == 0 && !biased {
            return Ok(());
        }
        if offset <= 0xff {
            self.emit(if biased { 0x41 } else { 0x59 }, &[offset as u8]);
        } else if offset <= 0xffff {
            self.emit(if biased { 0x19a } else { 0x1a9 }, &(offset as u16).to_le_bytes());
        } else {
            bail!("{}: field offset {offset:#x} exceeds u16", self.name);
        }
        Ok(())
    }

    fn emit_mem_load(&mut self, offset: u32, ty: &VmType, biased: bool) -> Result<()> {
        if let Some(p) = ty.scalar_prim() {
            if offset == 0 && !biased {
                let op = match p {
                    PrimKind::I8 => 0xed,
                    PrimKind::Bool | PrimKind::U8 => 0xee,
                    PrimKind::I16 => 0xef,
                    PrimKind::U16 | PrimKind::Char => 0xf0,
                    PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0xf1,
                    PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0xf2,
                };
                self.emit(op, &[]);
                return Ok(());
            }
            if offset <= 0xff {
                let op = if biased {
                    match p {
                        PrimKind::I8 => 0x38,
                        PrimKind::Bool | PrimKind::U8 => 0x39,
                        PrimKind::I16 => 0x3a,
                        PrimKind::U16 | PrimKind::Char => 0x3b,
                        PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x3c,
                        PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x3e,
                    }
                } else {
                    match p {
                        PrimKind::I8 => 0x50,
                        PrimKind::Bool | PrimKind::U8 => 0x51,
                        PrimKind::I16 => 0x52,
                        PrimKind::U16 | PrimKind::Char => 0x53,
                        PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x54,
                        PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x56,
                    }
                };
                self.emit(op, &[offset as u8]);
            } else {
                let op = if biased {
                    match p {
                        PrimKind::I8 => 0x193,
                        PrimKind::Bool | PrimKind::U8 => 0x194,
                        PrimKind::I16 => 0x195,
                        PrimKind::U16 | PrimKind::Char => 0x196,
                        PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x197,
                        PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x198,
                    }
                } else {
                    match p {
                        PrimKind::I8 => 0x1a2,
                        PrimKind::Bool | PrimKind::U8 => 0x1a3,
                        PrimKind::I16 => 0x1a4,
                        PrimKind::U16 | PrimKind::Char => 0x1a5,
                        PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x1a6,
                        PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x1a7,
                    }
                };
                self.emit(op, &(offset as u16).to_le_bytes());
            }
            return Ok(());
        }
        if ty.is_gc_ref() || matches!(ty, VmType::ByRef(_) | VmType::Ptr(_)) {
            if offset == 0 && !biased {
                self.emit(0xf2, &[]);
            } else if offset <= 0xff {
                self.emit(if biased { 0x3e } else { 0x56 }, &[offset as u8]);
            } else {
                self.emit(if biased { 0x198 } else { 0x1a7 }, &(offset as u16).to_le_bytes());
            }
            return Ok(());
        }
        // Struct block load
        let size = ty.storage_size();
        if size == 16 && offset <= 0xff {
            self.emit(if biased { 0x1ef } else { 0x1f3 }, &[offset as u8]);
        } else if offset == 0 && !biased {
            self.emit(0xf3, &size.to_le_bytes());
        } else if offset <= 0xff && size <= 0xff {
            self.emit(if biased { 0x40 } else { 0x58 }, &[offset as u8, size as u8]);
        } else {
            let mut opnd = [0u8; 4];
            opnd[0..2].copy_from_slice(&(offset as u16).to_le_bytes());
            opnd[2..4].copy_from_slice(&size.to_le_bytes());
            self.emit(if biased { 0x199 } else { 0x1a8 }, &opnd);
        }
        Ok(())
    }

    fn emit_mem_store(&mut self, offset: u32, ty: &VmType, biased: bool) -> Result<()> {
        if let Some(p) = ty.scalar_prim() {
            if offset == 0 && !biased {
                let op = match p.size() {
                    1 => 0xf4,
                    2 => 0xf5,
                    4 => 0xf6,
                    _ => 0xf7,
                };
                self.emit(op, &[]);
                return Ok(());
            }
            if offset <= 0xff {
                let op = if biased {
                    match p.size() {
                        1 => 0x63,
                        2 => 0x64,
                        4 => 0x65,
                        _ => 0x66,
                    }
                } else {
                    match p.size() {
                        1 => 0x71,
                        2 => 0x72,
                        4 => 0x73,
                        _ => 0x74,
                    }
                };
                self.emit(op, &[offset as u8]);
            } else {
                let op = if biased {
                    match p.size() {
                        1 => 0x1b2,
                        2 => 0x1b3,
                        4 => 0x1b4,
                        _ => 0x1b5,
                    }
                } else {
                    match p.size() {
                        1 => 0x1b8,
                        2 => 0x1b9,
                        4 => 0x1ba,
                        _ => 0x1bb,
                    }
                };
                self.emit(op, &(offset as u16).to_le_bytes());
            }
            return Ok(());
        }
        if ty.is_gc_ref() {
            if offset == 0 && !biased {
                self.emit(0xf8, &[]);
            } else if offset <= 0xff {
                self.emit(if biased { 0x67 } else { 0x75 }, &[offset as u8]);
            } else {
                self.emit(if biased { 0x1b6 } else { 0x1bc }, &(offset as u16).to_le_bytes());
            }
            return Ok(());
        }
        if matches!(ty, VmType::ByRef(_) | VmType::Ptr(_)) {
            if offset == 0 && !biased {
                self.emit(0xf7, &[]);
            } else if offset <= 0xff {
                self.emit(if biased { 0x66 } else { 0x74 }, &[offset as u8]);
            } else {
                self.emit(if biased { 0x1b5 } else { 0x1bb }, &(offset as u16).to_le_bytes());
            }
            return Ok(());
        }
        // Struct block store
        let size = ty.storage_size();
        if size == 16 && offset <= 0xff {
            self.emit(if biased { 0x1f0 } else { 0x1f4 }, &[offset as u8]);
        } else if offset == 0 && !biased {
            if let Some(idx) = ty.vm_type_index() {
                if idx < BUILTIN_TYPE_BASE as u32 {
                    self.emit(0x177, &idx.to_le_bytes());
                    return Ok(());
                }
            }
            let mut opnd = [0u8; 4];
            opnd[2..4].copy_from_slice(&size.to_le_bytes());
            self.emit(0x1bd, &opnd);
        } else if offset <= 0xff && size <= 0xff {
            self.emit(if biased { 0x68 } else { 0x76 }, &[offset as u8, size as u8]);
        } else {
            let mut opnd = [0u8; 4];
            opnd[0..2].copy_from_slice(&(offset as u16).to_le_bytes());
            opnd[2..4].copy_from_slice(&size.to_le_bytes());
            self.emit(if biased { 0x1b7 } else { 0x1bd }, &opnd);
        }
        Ok(())
    }

    fn emit_stack_block_field_load(&mut self, struct_slots: u8, offset: u32, field_ty: &VmType) -> Result<()> {
        if offset > 0xff {
            // Spill struct to a scratch local and read via address!
            let scratch = self.alloc_scratch_local(u16::from(struct_slots));
            self.emit_store_local(scratch, u16::from(struct_slots));
            self.emit_addr_local(scratch);
            return self.emit_mem_load(offset, field_ty, false);
        }
        if let Some(p) = field_ty.scalar_prim() {
            let op = match p {
                PrimKind::I8 => 0x49,
                PrimKind::Bool | PrimKind::U8 => 0x4a,
                PrimKind::I16 => 0x4b,
                PrimKind::U16 | PrimKind::Char => 0x4c,
                PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x4d,
                PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x4e,
            };
            self.emit(op, &[struct_slots, offset as u8]);
            return Ok(());
        }
        if field_ty.is_gc_ref() || matches!(field_ty, VmType::ByRef(_) | VmType::Ptr(_)) {
            self.emit(0x4e, &[struct_slots, offset as u8]);
            return Ok(());
        }
        let size = field_ty.storage_size();
        if size == 16 {
            self.emit(0x1f7, &[struct_slots, offset as u8]);
        } else if size <= 0xff {
            self.emit(0x4f, &[struct_slots, offset as u8, size as u8]);
        } else {
            let scratch = self.alloc_scratch_local(u16::from(struct_slots));
            self.emit_store_local(scratch, u16::from(struct_slots));
            self.emit_addr_local(scratch);
            self.emit_mem_load(offset, field_ty, false)?;
        }
        Ok(())
    }

    fn emit_global_load(&mut self, import_slot: u8, offset: u32, ty: &VmType) -> Result<()> {
        if let Some(p) = ty.scalar_prim() {
            if offset <= 0xff {
                let op = match p {
                    PrimKind::I8 => 0x5a,
                    PrimKind::Bool | PrimKind::U8 => 0x5b,
                    PrimKind::I16 => 0x5c,
                    PrimKind::U16 | PrimKind::Char => 0x5d,
                    PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x5e,
                    PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x5f,
                };
                self.emit(op, &[import_slot, offset as u8]);
            } else {
                let op = match p {
                    PrimKind::I8 => 0x1aa,
                    PrimKind::Bool | PrimKind::U8 => 0x1ab,
                    PrimKind::I16 => 0x1ac,
                    PrimKind::U16 | PrimKind::Char => 0x1ad,
                    PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x1ae,
                    PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x1af,
                };
                let mut opnd = [0u8; 5];
                opnd[0] = import_slot;
                opnd[1..5].copy_from_slice(&offset.to_le_bytes());
                self.emit(op, &opnd);
            }
            return Ok(());
        }
        if ty.is_gc_ref() || matches!(ty, VmType::ByRef(_) | VmType::Ptr(_)) {
            if offset <= 0xff {
                self.emit(0x5f, &[import_slot, offset as u8]);
            } else {
                let mut opnd = [0u8; 5];
                opnd[0] = import_slot;
                opnd[1..5].copy_from_slice(&offset.to_le_bytes());
                self.emit(0x1af, &opnd);
            }
            return Ok(());
        }
        let size = ty.storage_size();
        if size == 16 {
            let mut opnd = [0u8; 5];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            self.emit(0x1f5, &opnd);
        } else if offset <= 0xff && size <= 0xff {
            self.emit(0x60, &[import_slot, offset as u8, size as u8]);
        } else {
            let mut opnd = [0u8; 7];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            opnd[5..7].copy_from_slice(&size.to_le_bytes());
            self.emit(0x1b0, &opnd);
        }
        Ok(())
    }

    fn emit_global_store(&mut self, import_slot: u8, offset: u32, ty: &VmType) -> Result<()> {
        if let Some(p) = ty.scalar_prim() {
            if offset <= 0xff {
                let op = match p.size() {
                    1 => 0x79,
                    2 => 0x7a,
                    4 => 0x7b,
                    _ => 0x7c,
                };
                self.emit(op, &[import_slot, offset as u8]);
            } else {
                let op = match p.size() {
                    1 => 0x1be,
                    2 => 0x1bf,
                    4 => 0x1c0,
                    _ => 0x1c1,
                };
                let mut opnd = [0u8; 5];
                opnd[0] = import_slot;
                opnd[1..5].copy_from_slice(&offset.to_le_bytes());
                self.emit(op, &opnd);
            }
            return Ok(());
        }
        if ty.is_gc_ref() || matches!(ty, VmType::ByRef(_) | VmType::Ptr(_)) {
            if offset <= 0xff && !ty.is_gc_ref() {
                self.emit(0x7c, &[import_slot, offset as u8]);
            } else {
                let mut opnd = [0u8; 5];
                opnd[0] = import_slot;
                opnd[1..5].copy_from_slice(&offset.to_le_bytes());
                self.emit(0x1c1, &opnd);
            }
            return Ok(());
        }
        let size = ty.storage_size();
        if size == 16 {
            let mut opnd = [0u8; 5];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            self.emit(0x1f6, &opnd);
        } else if offset <= 0xff && size <= 0xff {
            self.emit(0x7d, &[import_slot, offset as u8, size as u8]);
        } else {
            let mut opnd = [0u8; 7];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            opnd[5..7].copy_from_slice(&size.to_le_bytes());
            self.emit(0x1c2, &opnd);
        }
        Ok(())
    }

    fn emit_static_load(&mut self, import_slot: u8, offset: u32, ty: &VmType) -> Result<()> {
        if let Some(p) = ty.scalar_prim() {
            let op = match p {
                PrimKind::I8 => 0x1c3,
                PrimKind::Bool | PrimKind::U8 => 0x1c4,
                PrimKind::I16 => 0x1c5,
                PrimKind::U16 | PrimKind::Char => 0x1c6,
                PrimKind::I32 | PrimKind::U32 | PrimKind::F32 => 0x1c7,
                PrimKind::I64 | PrimKind::U64 | PrimKind::F64 | PrimKind::IntPtr | PrimKind::UIntPtr => 0x1c8,
            };
            let mut opnd = [0u8; 5];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            self.emit(op, &opnd);
            return Ok(());
        }
        if ty.is_gc_ref() || matches!(ty, VmType::ByRef(_) | VmType::Ptr(_)) {
            let mut opnd = [0u8; 5];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            self.emit(0x1c8, &opnd);
            return Ok(());
        }
        let size = ty.storage_size();
        if size == 16 {
            let mut opnd = [0u8; 5];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            self.emit(0x1f8, &opnd);
        } else {
            let mut opnd = [0u8; 7];
            opnd[0] = import_slot;
            opnd[1..5].copy_from_slice(&offset.to_le_bytes());
            opnd[5..7].copy_from_slice(&size.to_le_bytes());
            self.emit(0x1c9, &opnd);
        }
        Ok(())
    }

    fn emit_static_store(&mut self, import_slot: u8, offset: u32, ty: &VmType) -> Result<()> {
        let size = ty.storage_size();
        let mut opnd = [0u8; 7];
        opnd[0] = import_slot;
        opnd[1..5].copy_from_slice(&offset.to_le_bytes());
        opnd[5..7].copy_from_slice(&size.to_le_bytes());
        self.emit(0x1cb, &opnd);
        Ok(())
    }

    fn lookup_instance_field(&self, tok: u32) -> Result<&'a crate::compile::layout::FieldInfo> {
        let table = tok >> 24;
        let row = tok & 0x00ff_ffff;
        if table == 0x04 {
            return self
                .model
                .instance_fields
                .get(&row)
                .ok_or_else(|| Error::new(format!("{}: unknown instance field token {tok:#x}", self.name)));
        }
        if table == 0x0a {
            let mr = &self.asm.member_refs[row as usize - 1];
            if let MemberRefParent::TypeDef(td) = mr.class {
                for fd in self.asm.type_fields(td) {
                    if self.asm.fields[fd as usize - 1].name == mr.name {
                        if let Some(fi) = self.model.instance_fields.get(&fd) {
                            return Ok(fi);
                        }
                    }
                }
            }
        }
        bail!("{}: unsupported external instance field token {tok:#x}", self.name)
    }

    fn lookup_static_field(&self, tok: u32) -> Result<&'a crate::compile::layout::StaticFieldInfo> {
        let table = tok >> 24;
        let row = tok & 0x00ff_ffff;
        if table == 0x04 {
            return self
                .model
                .static_fields
                .get(&row)
                .ok_or_else(|| Error::new(format!("{}: unknown static field token {tok:#x}", self.name)));
        }
        bail!("{}: unsupported external static field token {tok:#x}", self.name)
    }

    fn lower_arith(&mut self, ins: &CilInsn, base_op: u16) -> Result<()> {
        let rhs = self.pop_kind(ins)?;
        let lhs = self.pop_kind(ins)?;
        let res = merge_numeric_kind(&lhs, &rhs);
        let delta = match res {
            StackKind::F64 => 3,
            StackKind::F32 => 2,
            StackKind::I64 | StackKind::U64 | StackKind::ByRef(_) => 1,
            _ => 0,
        };
        self.emit(base_op + delta, &[]);
        self.stack.push(res);
        Ok(())
    }

    fn lower_div(&mut self, ins: &CilInsn, unsigned: bool) -> Result<()> {
        let rhs = self.pop_kind(ins)?;
        let lhs = self.pop_kind(ins)?;
        let res = merge_numeric_kind(&lhs, &rhs);
        let op = match res {
            StackKind::F64 => 0x119,
            StackKind::F32 => 0x118,
            StackKind::I64 | StackKind::U64 if unsigned => 0x117,
            StackKind::I64 | StackKind::U64 => 0x116,
            _ if unsigned => 0x115,
            _ => 0x114,
        };
        self.emit(op, &[]);
        self.stack.push(res);
        Ok(())
    }

    fn lower_rem(&mut self, ins: &CilInsn, unsigned: bool) -> Result<()> {
        let rhs = self.pop_kind(ins)?;
        let lhs = self.pop_kind(ins)?;
        let res = merge_numeric_kind(&lhs, &rhs);
        let op = match res {
            StackKind::F64 => 0x11f,
            StackKind::F32 => 0x11e,
            StackKind::I64 | StackKind::U64 if unsigned => 0x11d,
            StackKind::I64 | StackKind::U64 => 0x11c,
            _ if unsigned => 0x11b,
            _ => 0x11a,
        };
        self.emit(op, &[]);
        self.stack.push(res);
        Ok(())
    }

    fn lower_bitwise(&mut self, ins: &CilInsn, base_op: u16) -> Result<()> {
        let rhs = self.pop_kind(ins)?;
        let lhs = self.pop_kind(ins)?;
        let res = merge_numeric_kind(&lhs, &rhs);
        self.emit(if res.is_64bit() { base_op + 1 } else { base_op }, &[]);
        self.stack.push(res);
        Ok(())
    }

    fn lower_conv(&mut self, ins: &CilInsn, dst: PrimKind) -> Result<()> {
        let src = self.pop_kind(ins)?;
        match dst {
            PrimKind::I8 => {
                if src == StackKind::F32 {
                    self.emit(0x15e, &[]);
                } else if src == StackKind::F64 {
                    self.emit(0x15f, &[]);
                }
                self.emit(0x155, &[]);
                self.stack.push(StackKind::I32);
            }
            PrimKind::U8 | PrimKind::Bool => {
                if src == StackKind::F32 {
                    self.emit(0x15e, &[]);
                } else if src == StackKind::F64 {
                    self.emit(0x15f, &[]);
                }
                self.emit(0x157, &[]);
                self.stack.push(StackKind::U32);
            }
            PrimKind::I16 => {
                if src == StackKind::F32 {
                    self.emit(0x15e, &[]);
                } else if src == StackKind::F64 {
                    self.emit(0x15f, &[]);
                }
                self.emit(0x159, &[]);
                self.stack.push(StackKind::I32);
            }
            PrimKind::U16 | PrimKind::Char => {
                if src == StackKind::F32 {
                    self.emit(0x15e, &[]);
                } else if src == StackKind::F64 {
                    self.emit(0x15f, &[]);
                }
                self.emit(0x15b, &[]);
                self.stack.push(StackKind::U32);
            }
            PrimKind::I32 | PrimKind::U32 => {
                match src {
                    StackKind::F32 => self.emit(0x15e, &[]),
                    StackKind::F64 => self.emit(0x15f, &[]),
                    _ => {} // low 32 bits already in place
                }
                self.stack.push(if dst == PrimKind::U32 { StackKind::U32 } else { StackKind::I32 });
            }
            PrimKind::I64 | PrimKind::IntPtr => {
                match src {
                    StackKind::I32 => self.emit(0x161, &[]),
                    StackKind::U32 => self.emit(0x164, &[]),
                    StackKind::F32 => self.emit(0x162, &[]),
                    StackKind::F64 => self.emit(0x163, &[]),
                    _ => {}
                }
                self.stack.push(StackKind::I64);
            }
            PrimKind::U64 | PrimKind::UIntPtr => {
                match src {
                    StackKind::I32 => self.emit(0x161, &[]),
                    StackKind::U32 => self.emit(0x164, &[]),
                    StackKind::F32 => self.emit(0x162, &[]),
                    StackKind::F64 => self.emit(0x163, &[]),
                    _ => {}
                }
                self.stack.push(StackKind::U64);
            }
            PrimKind::F32 => {
                match src {
                    StackKind::I32 => self.emit(0x165, &[]),
                    StackKind::U32 => self.emit(0x166, &[]),
                    StackKind::I64 => self.emit(0x167, &[]),
                    StackKind::U64 => self.emit(0x168, &[]),
                    StackKind::F64 => self.emit(0x169, &[]),
                    _ => {}
                }
                self.stack.push(StackKind::F32);
            }
            PrimKind::F64 => {
                match src {
                    StackKind::I32 => self.emit(0x16a, &[]),
                    StackKind::U32 => self.emit(0x16b, &[]),
                    StackKind::I64 => self.emit(0x16c, &[]),
                    StackKind::U64 => self.emit(0x16d, &[]),
                    StackKind::F32 => self.emit(0x16e, &[]),
                    _ => {}
                }
                self.stack.push(StackKind::F64);
            }
        }
        Ok(())
    }

    fn lower_cmp_val(&mut self, ins: &CilInsn, cmp: CmpOp, unsigned: bool) -> Result<()> {
        let rhs = self.pop_kind(ins)?;
        let lhs = self.pop_kind(ins)?;
        let kind = cmp_numeric_kind(&lhs, &rhs);
        let opcode = match cmp {
            CmpOp::Eq => match kind {
                NumKind::I32 | NumKind::U32 => 0xc9,
                NumKind::I64 | NumKind::U64 => 0xca,
                NumKind::F32 => 0xcb,
                NumKind::F64 => 0xcc,
            },
            CmpOp::Gt => {
                let idx = match kind {
                    NumKind::I32 if unsigned => 1,
                    NumKind::I32 => 0,
                    NumKind::U32 => 1,
                    NumKind::I64 if unsigned => 3,
                    NumKind::I64 => 2,
                    NumKind::U64 => 3,
                    NumKind::F32 => 4,
                    NumKind::F64 => 5,
                };
                0xcd + idx
            }
            CmpOp::Lt => {
                let idx = match kind {
                    NumKind::I32 if unsigned => 1,
                    NumKind::I32 => 0,
                    NumKind::U32 => 1,
                    NumKind::I64 if unsigned => 3,
                    NumKind::I64 => 2,
                    NumKind::U64 => 3,
                    NumKind::F32 => 4,
                    NumKind::F64 => 5,
                };
                0xd3 + idx
            }
            _ => unreachable!(),
        };
        self.emit(opcode, &[]);
        self.stack.push(StackKind::I32);
        Ok(())
    }

    fn lower_cmp_branch(&mut self, ins: &CilInsn, cmp: CmpOp, unsigned: bool, target: u32) -> Result<()> {
        let rhs = self.pop_kind(ins)?;
        let lhs = self.pop_kind(ins)?;
        let lbl = self.label_of(target)?;
        let kind = cmp_numeric_kind(&lhs, &rhs);

        // Special case: v0x6F has no direct `beq f64` opcode (0xA8 shares handler with 0xAC `f64 !=`).
        if cmp == CmpOp::Eq && kind == NumKind::F64 {
            self.emit(0xcc, &[]); // f64 ==
            self.emit_op(AsmOp::Branch { opcode: 0xa2, target: lbl }); // brtrue u32
            return Ok(());
        }

        let opcode = match cmp {
            CmpOp::Eq => match kind {
                NumKind::I32 | NumKind::U32 => 0xa5,
                NumKind::I64 | NumKind::U64 => 0xa6,
                NumKind::F32 => 0xa7,
                NumKind::F64 => unreachable!(),
            },
            CmpOp::Ne => match kind {
                NumKind::I32 | NumKind::U32 => 0xa9,
                NumKind::I64 | NumKind::U64 => 0xaa,
                NumKind::F32 => 0xab,
                NumKind::F64 => 0xac,
            },
            CmpOp::Gt | CmpOp::Ge | CmpOp::Lt | CmpOp::Le => {
                let base = match cmp {
                    CmpOp::Gt => 0xad,
                    CmpOp::Ge => 0xb3,
                    CmpOp::Lt => 0xb9,
                    CmpOp::Le => 0xbf,
                    _ => unreachable!(),
                };
                let idx = match kind {
                    NumKind::I32 if unsigned => 1,
                    NumKind::I32 => 0,
                    NumKind::U32 => 1,
                    NumKind::I64 if unsigned => 3,
                    NumKind::I64 => 2,
                    NumKind::U64 => 3,
                    NumKind::F32 => 4,
                    NumKind::F64 => 5,
                };
                base + idx
            }
        };
        self.emit_op(AsmOp::Branch { opcode, target: lbl });
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CmpOp {
    Eq,
    Ne,
    Gt,
    Ge,
    Lt,
    Le,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NumKind {
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
}

fn cmp_numeric_kind(a: &StackKind, b: &StackKind) -> NumKind {
    match (a, b) {
        (StackKind::F64, _) | (_, StackKind::F64) => NumKind::F64,
        (StackKind::F32, _) | (_, StackKind::F32) => NumKind::F32,
        (StackKind::Ref | StackKind::ByRef(_) | StackKind::StringLit(_) | StackKind::U64, _)
        | (_, StackKind::Ref | StackKind::ByRef(_) | StackKind::StringLit(_) | StackKind::U64) => NumKind::U64,
        (StackKind::I64, _) | (_, StackKind::I64) => NumKind::I64,
        (StackKind::U32, StackKind::U32) => NumKind::U32,
        _ => NumKind::I32,
    }
}
