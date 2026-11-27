//! Where hash constants go: follow each pushed constant forward through the VM stack until an
//! instruction consumes it, and describe that use site.
//!
//! The simulation is local and conservative. It starts at the push with nothing known below,
//! models each instruction's stack effect, and stops at control transfers or at instructions
//! whose effect it does not know. Hashes used at the same kind of site (the same argument of the
//! same native, compared with the result of the same native, ...) usually share a namespace.

use std::collections::HashMap;
use std::fmt;

use crate::analysis::Signature;
use crate::instruction::Instruction;
use crate::op;
use crate::program::Program;
use crate::symbols::{Dependencies, Symbols, VirtualKey, BUILTIN_TYPE_BASE};

/// Instructions followed after a push before giving up.
const MAX_STEPS: usize = 64;

/// What produced a value on the simulated stack, when that matters for describing a site.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Origin {
    Native { hash: u64, slot: u64 },
    Script { program: u32, pc: u64, slot: u64 },
}

impl fmt::Display for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Origin::Native { hash, slot } => write!(f, "native 0x{hash:016X} result {slot}"),
            Origin::Script { program, pc, slot } => write!(f, "script 0x{program:08X}:0x{pc:06X} result {slot}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Target,
    Constant(u32),
    Value(Origin),
    /// The address of the stack slot at this index (made by the insert-slots opcode).
    SlotAddress(usize),
    Unknown,
}

/// How a traced constant is consumed.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Site {
    Native {
        hash: u64,
        arg: u64,
        args: u64,
    },
    Script {
        program: u32,
        pc: u64,
        arg: u64,
        args: u64,
    },
    Builtin {
        kind: u64,
        method: u64,
        arg: u64,
    },
    Virtual {
        type_name: String,
        method: u64,
        arg: u64,
    },
    Delegate {
        arg: u64,
    },
    /// Compared (`==`, `!=`, ...) with a value described by `other`.
    Compare {
        operator: String,
        other: String,
    },
    StoreGlobal {
        program: u32,
        offset: u64,
    },
    StoreField {
        offset: u64,
    },
    StoreLocal,
    Return,
    Other {
        opcode: u16,
    },
}

impl Site {
    /// Generic sites (comparisons with an unknown value, local and field stores, returns, other
    /// opcodes) say little on their own; within one function they usually form one namespace.
    pub fn qualified(self, function: (u32, u32)) -> QualifiedSite {
        let generic = match &self {
            Site::Compare { other, .. } => other == "?",
            Site::StoreLocal | Site::StoreField { .. } | Site::Return | Site::Other { .. } => true,
            _ => false,
        };
        QualifiedSite { site: self, function: generic.then_some(function) }
    }
}

/// A site, scoped to a function when it is generic.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct QualifiedSite {
    pub site: Site,
    pub function: Option<(u32, u32)>,
}

impl fmt::Display for QualifiedSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.function {
            Some((program, pc)) => write!(f, "{} in 0x{program:08X}:0x{pc:06X}", self.site),
            None => write!(f, "{}", self.site),
        }
    }
}

impl fmt::Display for Site {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Site::Native { hash, arg, args } => write!(f, "native 0x{hash:016X} arg {arg}/{args}"),
            Site::Script { program, pc, arg, args } => write!(f, "script 0x{program:08X}:0x{pc:06X} arg {arg}/{args}"),
            Site::Builtin { kind, method, arg } => write!(f, "builtin {kind}.{method} arg {arg}"),
            Site::Virtual { type_name, method, arg } => write!(f, "virtual {type_name}.{method} arg {arg}"),
            Site::Delegate { arg } => write!(f, "delegate arg {arg}"),
            Site::Compare { operator, other } => write!(f, "compare {operator} {other}"),
            Site::StoreGlobal { program, offset } => write!(f, "global 0x{program:08X}+0x{offset:X}"),
            Site::StoreField { offset } => write!(f, "field +0x{offset:X}"),
            Site::StoreLocal => write!(f, "local"),
            Site::Return => write!(f, "return"),
            Site::Other { opcode } => write!(f, "opcode 0x{opcode:03X}"),
        }
    }
}

/// Program-wide information needed to know call stack effects.
pub struct Context<'a> {
    pub program: &'a Program,
    pub symbols: &'a Symbols,
    pub dependencies: &'a Dependencies,
    pub local_signatures: &'a HashMap<u32, Signature>,
    /// Native wrapper RVA → native hash.
    pub native_hashes: &'a HashMap<u64, u64>,
}

/// A stack effect: values popped (bottom first), and what replaces them.
enum Effect {
    /// Pops `pops` values and pushes `pushes` unknown values (or call results).
    Simple {
        pops: u64,
        pushes: u64,
        site: Option<SiteKind>,
        results: Option<OriginKind>,
    },
    /// Pops `pops` values; what follows is unknown, so tracing stops after recording the site.
    Terminal {
        pops: u64,
        site: Option<SiteKind>,
    },
    Special,
    Unknown,
}

/// A site whose argument index is filled in from where the target was popped.
#[derive(Clone)]
enum SiteKind {
    Native { hash: u64, args: u64 },
    Script { program: u32, pc: u64, args: u64 },
    Builtin { kind: u64, method: u64, offset: u64 },
    Virtual { type_name: String, method: u64 },
    Delegate,
    Compare(String),
    StoreGlobal { program: u32, offset: u64 },
    StoreField { offset: u64 },
    StoreLocal,
    Return,
    Other(u16),
}

#[derive(Clone)]
enum OriginKind {
    Native(u64),
    Script { program: u32, pc: u64 },
}

impl SiteKind {
    fn site(&self, arg: u64, popped: &[Token]) -> Site {
        match self.clone() {
            SiteKind::Native { hash, args } => Site::Native { hash, arg, args },
            SiteKind::Script { program, pc, args } => Site::Script { program, pc, arg, args },
            SiteKind::Builtin { kind, method, offset } => Site::Builtin { kind, method, arg: arg + offset },
            SiteKind::Virtual { type_name, method } => Site::Virtual { type_name, method, arg },
            SiteKind::Delegate => Site::Delegate { arg },
            SiteKind::Compare(operator) => {
                let other = popped.iter().enumerate().find(|&(i, _)| i as u64 != arg).map(|(_, t)| t);
                let other = match other {
                    Some(Token::Constant(value)) => format!("const 0x{value:08X}"),
                    Some(Token::Value(origin)) => origin.to_string(),
                    Some(Token::Target) => "itself".to_string(),
                    _ => "?".to_string(),
                };
                Site::Compare { operator, other }
            }
            SiteKind::StoreGlobal { program, offset } => Site::StoreGlobal { program, offset },
            SiteKind::StoreField { offset } => Site::StoreField { offset },
            SiteKind::StoreLocal => Site::StoreLocal,
            SiteKind::Return => Site::Return,
            SiteKind::Other(opcode) => Site::Other { opcode },
        }
    }
}

fn slots(bytes: u64) -> u64 {
    bytes.div_ceil(8)
}

impl Context<'_> {
    fn script_signature(&self, import: u64, target: u64) -> Option<(u32, Signature)> {
        let provider = self.program.import_provider(import)?;
        let signature = if import == 0 {
            self.local_signatures.get(&u32::try_from(target).ok()?).copied()
        } else {
            self.symbols.scripts.get(&(u64::from(provider), target)).copied()
        };
        signature.map(|s| (provider, s))
    }

    fn type_slots(&self, index: u64) -> Option<u64> {
        self.symbols.type_info(self.program, index, self.dependencies).map(|t| t.slots())
    }

    fn effect(&self, ins: &Instruction) -> Effect {
        let (opcode, u) = (ins.opcode, ins.u(0, 1));
        let simple = |pops, pushes| Effect::Simple { pops, pushes, site: None, results: None };
        let store = |pops, site| Effect::Simple { pops, pushes: 0, site: Some(site), results: None };
        if op::is_enter(opcode) || op::is_nop(opcode) {
            return simple(0, 0);
        }
        if op::is_exit(opcode) {
            return Effect::Terminal { pops: crate::analysis::returned_slots(ins), site: Some(SiteKind::Return) };
        }
        if op::is_jump(opcode) {
            return Effect::Terminal { pops: 0, site: None };
        }
        if let Some(branch) = op::branch(opcode) {
            let site = (branch.operands == 2).then(|| SiteKind::Compare(branch.relation.to_string()));
            return Effect::Simple { pops: branch.operands, pushes: 0, site, results: None };
        }
        if let Some(binary) = op::binary(opcode) {
            let site = binary.is_comparison.then(|| SiteKind::Compare(binary.operator.to_string()));
            return Effect::Simple { pops: 2, pushes: 1, site, results: None };
        }
        if op::field_load(opcode).is_some() {
            return simple(1, 1);
        }
        if let Some((_, pops, pushes)) = crate::lower::recovered_intrinsic(opcode) {
            return simple(pops, pushes);
        }
        if crate::lower::recovered_conversion(opcode).is_some() {
            return simple(1, 1);
        }
        if op::field_store(opcode).is_some() {
            return Effect::Special;
        }
        match opcode {
            op::SWITCH => Effect::Terminal { pops: 1, site: None },
            0x01 | 0x0c | 0x02..=0x06 | 0x0d..=0x13 | 0x0b | 0x16 | 0x189 | 0x18b => simple(0, 1),
            0x07 | 0x08 | 0x14 | 0x15 => simple(0, ins.u(1, 1)),
            0x18a => simple(0, ins.u(2, 2)),
            0x18c => store(1, SiteKind::StoreLocal),
            0x18d => store(ins.u(2, 2), SiteKind::StoreLocal),
            // In-place rewrites of one slot below the top; see `step`.
            0x0f9 | 0x08f | 0x174 => Effect::Special,
            0x176 => match self.symbols.type_info(self.program, ins.u(0, 4), self.dependencies) {
                Some(info) if info.flags & 0x8000_0000 == 0 && ins.u(4, 1) != 0 => Effect::Special,
                _ => Effect::Unknown,
            },
            0x175 => match self.type_slots(BUILTIN_TYPE_BASE | u) {
                Some(_) if ins.u(1, 1) != 0 => Effect::Special,
                _ => Effect::Unknown,
            },
            0x172 => match self.symbols.type_info(self.program, BUILTIN_TYPE_BASE | u, self.dependencies) {
                Some(info) if matches!(info.size, 1 | 2 | 4 | 8) => simple(1, 1),
                Some(info) if info.size == 16 => simple(1, 2),
                Some(_) => simple(0, 0),
                None => Effect::Unknown,
            },
            0x1d6 => simple(1, 1),
            _ if op::global_load(opcode).is_some() => simple(0, 1),
            _ if op::global_store(opcode).is_some() => match self.program.import_provider(u) {
                Some(program) => {
                    let width = op::global_store(opcode).map_or(1, |(_, width)| width);
                    store(1, SiteKind::StoreGlobal { program, offset: ins.u(1, width) })
                }
                None => Effect::Unknown,
            },
            0x0e9 => simple(3, 1),
            0x0ea => simple(1, 1),
            0x095 => match self.type_slots(BUILTIN_TYPE_BASE | u) {
                Some(slots) => simple(slots, 1),
                None => Effect::Unknown,
            },
            0x098 => match self.type_slots(BUILTIN_TYPE_BASE | 46) {
                Some(_) => simple(0, 1),
                None => Effect::Unknown,
            },
            0x188 => store(u + 2, SiteKind::Other(opcode)),
            0x1d7 => simple(2, 1),
            0x1e9 => simple(0, 2),
            0x1b7 | 0x1bd => {
                let bias = if opcode == 0x1b7 { 8 } else { 0 };
                store(slots(ins.u(2, 2)) + 1, SiteKind::StoreField { offset: ins.u(0, 2) + bias })
            }
            0x1a8 => simple(1, slots(ins.u(2, 2))),
            0x060 => simple(0, slots(ins.u(2, 1))),
            0x061 => simple(0, 1),
            0x07d => match self.program.import_provider(u) {
                Some(program) => store(slots(ins.u(2, 1)), SiteKind::StoreGlobal { program, offset: ins.u(1, 1) }),
                None => Effect::Unknown,
            },
            0x1ea | 0x1ec => simple(0, 2),
            0x09 | 0x17 | 0x18..=0x1e => store(1, SiteKind::StoreLocal),
            0x0a | 0x1f => store(ins.u(1, 1), SiteKind::StoreLocal),
            0x1eb | 0x1ed => store(2, SiteKind::StoreLocal),
            0x1ee => Effect::Special,
            // The low-32 condition is consumed, not forwarded as an identifier. Values below
            // the replaced cell retain their positions; upper-cell bits are outside this tracer.
            0x0eb => simple(1, 1),
            0x15d | 0x160 | 0x161 | 0x164 => Effect::Special,
            0x20 | 0x2e | 0x2f | 0x31 | 0x32 | 0x35..=0x37 | 0x82 | 0x170 | 0x97 => Effect::Special,
            0x21..=0x2d | 0x30 | 0x33 | op::PUSH_STRING => simple(0, 1),
            0x80 => simple(1, 0),
            0x81 => simple(u, 0),
            0x3d | 0x3f | 0x55 | 0x57 => simple(0, 1),
            0x41 | 0x59 | 0x19a | 0x1a9 => simple(1, 1),
            0x40 | 0x48 | 0x58 => simple(1, slots(ins.u(1, 1))),
            0xf3 => simple(1, slots(ins.u_from(0))),
            0x199 => simple(1, slots(ins.u(2, 2))),
            0x1ef | 0x1f1 | 0x1f3 => simple(1, 2),
            0x1f0 | 0x1f2 | 0x1f4 => {
                let bias = match opcode {
                    0x1f0 => 8,
                    0x1f2 => 24,
                    _ => 0,
                };
                store(3, SiteKind::StoreField { offset: u + bias })
            }
            0x1f7 => simple(u, 2),
            0x49..=0x4e => simple(u, 1),
            0x4f => simple(u, slots(ins.u(2, 1))),
            0x68 | 0x70 | 0x76 => store(slots(ins.u(1, 1)) + 1, SiteKind::StoreField { offset: u }),
            0x179 | 0x105 | 0x106 | 0x10c | 0x10d => simple(1, 0),
            0x9a | 0x9b | 0x17e..=0x182 | 0x17a => simple(2, 1),
            0x94 | 0x184..=0x187 => store(3, SiteKind::Other(opcode)),
            0x17c => simple(2, 0),
            0x17d | 0x8d | 0x8e | 0x93 | 0x17b => simple(1, 1),
            0x1c1 | 0x07c | 0x1f6 => match self.program.import_provider(u) {
                Some(program) => {
                    let offset = ins.u(1, if opcode == 0x07c { 1 } else { 4 });
                    store(if opcode == 0x1f6 { 2 } else { 1 }, SiteKind::StoreGlobal { program, offset })
                }
                None => Effect::Unknown,
            },
            0x1af | 0x05f | 0x1b1 => simple(0, 1),
            0x1b0 => simple(0, slots(ins.u(5, 2))),
            0x1f5 => simple(0, 2),
            0x177 => match self.symbols.type_info(self.program, ins.u_from(0), self.dependencies) {
                Some(info) if info.flags & 0x8000_0000 == 0 => {
                    store(info.slots() + 1, SiteKind::StoreField { offset: 0 })
                }
                _ => Effect::Unknown,
            },
            0xc5..=0xc8 | 0x126 | 0x127 | 0x12e..=0x131 | 0x102 | 0x109 => simple(1, 1),
            0x107 | 0x108 | 0x10e | 0x10f => simple(0, 1),
            0x103 | 0x104 | 0x10a | 0x10b => simple(0, 0),
            0x7e => simple(0, 1),
            0x8a => match self.symbols.builtins.get(&(ins.u(1, 1), u)) {
                Some(s) => Effect::Simple {
                    pops: s.arguments,
                    pushes: s.returns,
                    site: Some(SiteKind::Builtin { kind: ins.u(1, 1), method: u, offset: 0 }),
                    results: None,
                },
                None => Effect::Unknown,
            },
            0x16f => match self.symbols.builtins.get(&(ins.u(1, 1), u)) {
                Some(s) if s.arguments > 0 => Effect::Simple {
                    pops: s.arguments - 1,
                    pushes: 1,
                    site: Some(SiteKind::Builtin { kind: BUILTIN_TYPE_BASE | ins.u(1, 1), method: u, offset: 1 }),
                    results: None,
                },
                _ => Effect::Unknown,
            },
            op::CALL_NATIVE => {
                let (rva, args, returns) = (ins.u(0, 4), ins.u(4, 1), ins.u(5, 1));
                let hash = self.native_hashes.get(&rva).copied().unwrap_or(rva);
                Effect::Simple {
                    pops: args,
                    pushes: returns,
                    site: Some(SiteKind::Native { hash, args }),
                    results: Some(OriginKind::Native(hash)),
                }
            }
            0x8c => {
                Effect::Simple { pops: ins.u(0, 2), pushes: ins.u(2, 2), site: Some(SiteKind::Delegate), results: None }
            }
            op::CALL_SCRIPT | op::CALL_SCRIPT_SHORT => {
                let target = ins.u_from(1);
                match self.script_signature(u, target) {
                    Some((program, s)) => Effect::Simple {
                        pops: s.arguments,
                        pushes: s.returns,
                        site: Some(SiteKind::Script { program, pc: target, args: s.arguments }),
                        results: Some(OriginKind::Script { program, pc: target }),
                    },
                    None => Effect::Unknown,
                }
            }
            0x87 | 0x88 | 0x89 | 0x18f => {
                let width = match opcode {
                    0x88 => 2,
                    0x89 => 1,
                    _ => 4,
                };
                let index = ins.u(1, width) | if opcode == 0x89 { BUILTIN_TYPE_BASE } else { 0 };
                let method = ins.u(width + 1, if opcode == 0x18f { 2 } else { 1 });
                let type_name = self
                    .symbols
                    .type_info(self.program, index, self.dependencies)
                    .map_or_else(|| format!("type_{index:08X}"), |t| t.name);
                let site = Some(SiteKind::Virtual { type_name: type_name.clone(), method });
                let key = VirtualKey { type_name, method, arguments: u };
                match self.symbols.virtuals.get(&key) {
                    Some(&returns) => Effect::Simple { pops: u, pushes: returns, site, results: None },
                    None => Effect::Terminal { pops: u, site },
                }
            }
            0x173 => match self.type_slots(ins.u_from(0)) {
                Some(n) => simple(1, n.max(1)),
                None => Effect::Unknown,
            },
            0x96 => match self.type_slots(ins.u(0, 4)) {
                Some(n) => simple(n, 1),
                None => Effect::Unknown,
            },
            _ => Effect::Unknown,
        }
    }

    /// Every site where the value pushed by `body[start]` (equal to `target`) is consumed.
    pub fn trace(&self, body: &[Instruction], start: usize, target: u32) -> Vec<Site> {
        let mut stack: Vec<Token> = Vec::new();
        let mut sites = Vec::new();
        for (step, ins) in body[start..].iter().enumerate() {
            if step >= MAX_STEPS || (step > 0 && !stack.contains(&Token::Target)) {
                break;
            }
            let continues = self.step(ins, target, &mut stack, &mut sites);
            if !continues {
                break;
            }
        }
        sites
    }

    fn step(&self, ins: &Instruction, target: u32, stack: &mut Vec<Token>, sites: &mut Vec<Site>) -> bool {
        let constant = |value: u32| if value == target { Token::Target } else { Token::Constant(value) };
        match self.effect(ins) {
            Effect::Simple { pops, pushes, site, results } => {
                let popped = pop(stack, pops);
                record(site.as_ref(), ins.opcode, &popped, sites);
                for slot in 0..pushes {
                    stack.push(match &results {
                        Some(OriginKind::Native(hash)) => Token::Value(Origin::Native { hash: *hash, slot }),
                        Some(OriginKind::Script { program, pc }) => {
                            Token::Value(Origin::Script { program: *program, pc: *pc, slot })
                        }
                        None => Token::Unknown,
                    });
                }
                true
            }
            Effect::Terminal { pops, site } => {
                let popped = pop(stack, pops);
                record(site.as_ref(), ins.opcode, &popped, sites);
                false
            }
            Effect::Unknown => false,
            Effect::Special => {
                match ins.opcode {
                    // Widening preserves the traced 32-bit identifier, including sign-extended hashes.
                    0x15d | 0x160 | 0x161 | 0x164 => {}
                    // One slot below the top is replaced; the slots above it keep their identity.
                    0x0f9 | 0x08f | 0x174 | 0x175 | 0x176 => {
                        let depth = match ins.opcode {
                            0x174 => 1,
                            0x175 => ins.u(1, 1) as usize,
                            0x176 => ins.u(4, 1) as usize,
                            _ => ins.u(0, 1) as usize,
                        };
                        if depth == 0 {
                            return false;
                        }
                        if let Some(index) = stack.len().checked_sub(depth) {
                            stack[index] = Token::Unknown;
                        }
                    }
                    0x1ee => {
                        let start = stack.len().saturating_sub(2);
                        if stack[start..].contains(&Token::Target) {
                            sites.push(Site::StoreLocal);
                        }
                    }
                    0x2e | 0x2f => stack.push(constant(ins.u_from(0) as u32)),
                    0x31 => stack.extend((0..ins.operands().len()).map(|i| constant(ins.u(i, 1) as u32))),
                    0x32 => stack.extend((0..4).map(|i| constant(ins.u(4 * i, 4) as u32))),
                    0x20 => {
                        if stack.last() == Some(&Token::Target) {
                            sites.push(Site::StoreLocal);
                        }
                    }
                    0x35 => {
                        let top = stack.last().cloned().unwrap_or(Token::Unknown);
                        stack.push(top);
                    }
                    0x36 => {
                        let n = ins.u(0, 1) as usize;
                        for _ in 0..n {
                            let item = stack.len().checked_sub(n).map_or(Token::Unknown, |i| stack[i].clone());
                            stack.push(item);
                        }
                    }
                    0x37 => {
                        let depth = ins.s();
                        let item = usize::try_from(depth)
                            .ok()
                            .and_then(|d| stack.len().checked_sub(d))
                            .map_or(Token::Unknown, |i| stack[i].clone());
                        stack.push(item);
                    }
                    0x82 => {
                        let mut items = pop(stack, ins.u(0, 1));
                        items.rotate_right(1);
                        stack.extend(items);
                    }
                    0x170 => {
                        let (zeroed, kept) = (ins.u(0, 1) as usize, ins.u(1, 1));
                        if kept == 0 {
                            return false;
                        }
                        let above = pop(stack, kept - 1);
                        let start = stack.len();
                        stack.extend(std::iter::repeat_n(Token::Unknown, zeroed));
                        stack.push(Token::SlotAddress(start));
                        stack.extend(above);
                    }
                    0x97 => {
                        let arguments = ins.u(4, 1);
                        if arguments == 0 {
                            return false;
                        }
                        let items = pop(stack, arguments - 1);
                        stack.extend([Token::Unknown, Token::Unknown]);
                        stack.extend(items);
                    }
                    _ => {
                        // Field store: (address, value). A store of the target into a slot made
                        // by 0x170 wraps it in a one-field struct, which stays on the stack.
                        let popped = pop(stack, 2);
                        match (&popped[0], &popped[1]) {
                            (Token::SlotAddress(index), value) if *index < stack.len() => {
                                stack[*index] = value.clone();
                            }
                            (_, Token::Target) => sites.push(Site::StoreField { offset: ins.u_from(0) }),
                            _ => {}
                        }
                    }
                }
                true
            }
        }
    }
}

/// Pop `count` values, bottom first; values below the known stack are unknown.
fn pop(stack: &mut Vec<Token>, count: u64) -> Vec<Token> {
    let count = count as usize;
    let available = count.min(stack.len());
    let mut popped = vec![Token::Unknown; count - available];
    popped.extend(stack.drain(stack.len() - available..));
    popped
}

fn record(site: Option<&SiteKind>, opcode: u16, popped: &[Token], sites: &mut Vec<Site>) {
    for (arg, token) in popped.iter().enumerate() {
        if *token == Token::Target {
            sites.push(match site {
                Some(kind) => kind.site(arg as u64, popped),
                None => Site::Other { opcode },
            });
        }
    }
}
