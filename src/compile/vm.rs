//! Faithful v0x6F bytecode interpreter and structural/decompiler verifier.
//!
//! Used by `--verify` and the test suite to:
//! 1. Verify that compiled `.t59` binaries pass `Program::parse`, `Metadata::parse`,
//!    `sc-decompiler` (0 unresolved sites in raw & readable modes), `stack_depth`
//!    (0 stack-balance violations), and `game_scarlett_master.exe` loader invariants.
//! 2. Execute compiled v0x6F bytecode directly to test semantic equivalence with C#/.NET.

use std::collections::HashMap;
use std::sync::Arc;

use crate::analysis::Frame;
use crate::builtins;
use crate::error::{bail, Error, Result};
use crate::instruction::Instruction;
use crate::lower::{Emitter, ListingOptions};
use crate::op;
use crate::program::{read_u32, Program};
use crate::roles::{Metadata, TypeRef};
use crate::symbols::{Dependencies, Symbols, BUILTIN_TYPE_BASE};

/// Report from static verification of a compiled v0x6F binary.
#[derive(Clone, Debug)]
pub struct VerifyReport {
    pub instruction_count: usize,
    pub function_count: usize,
    pub raw_unresolved: usize,
    pub readable_unresolved: usize,
    pub source_converted: usize,
    pub balance_exits_checked: usize,
    pub balance_joins_checked: usize,
}

/// Statically verify a compiled v0x6F payload against the parser, loader invariants,
/// decompiler (raw, readable, and source views), and stack-balance solver.
pub fn verify_program(bytes: &[u8], deps: &[Arc<Program>]) -> Result<VerifyReport> {
    let program = Program::parse(bytes.to_vec())?;
    let instructions = program.instructions()?;
    let _meta = Metadata::parse(&program)?;

    // Check loader invariants verified from `03E091C0` / `03E09470` / `053F3510`:
    let tc_a = read_u32(program.data(), 0x28)?;
    let tc_b = read_u32(program.data(), 0x2c)?;
    if tc_a != tc_b {
        bail!("Header type count mismatch: +0x28={tc_a} != +0x2c={tc_b}");
    }
    let ic_a = read_u32(program.data(), 0x140)?;
    let ic_b = read_u32(program.data(), 0x144)?;
    if ic_a != ic_b || ic_a as usize != program.imports.len() {
        bail!("Header import count mismatch: +0x140={ic_a}, +0x144={ic_b}");
    }
    // External imports (slot 1..) must be sorted ascending by program_id and type_end.
    for w in program.imports.iter().skip(1).collect::<Vec<_>>().windows(2) {
        if w[0].program_id >= w[1].program_id {
            bail!("Imports not strictly sorted by program_id: 0x{:08X} >= 0x{:08X}", w[0].program_id, w[1].program_id);
        }
        if w[0].type_end > w[1].type_start {
            bail!("Import type ranges overlap: {} > {}", w[0].type_end, w[1].type_start);
        }
    }

    // Link symbols + executable-verified builtin table.
    let mut symbols = Symbols::default();
    builtins::install(&mut symbols);
    let mut dep_map = Dependencies::new();
    symbols.add_program(&program, &instructions);
    for d in deps {
        if let Ok(di) = d.instructions() {
            symbols.add_program(d, &di);
            dep_map.insert(d.identifier, Arc::clone(d));
        }
    }
    symbols.finalize_roles();

    // 1. Raw listing + stack-balance verification.
    let mut raw_emitter = Emitter::new(&program, &symbols, &dep_map);
    let mut raw_buf = Vec::new();
    raw_emitter.listing(&instructions, &mut raw_buf, ListingOptions { raw: true, ..Default::default() })?;
    let raw_unresolved = raw_emitter.unresolved_sites();
    let raw_text = String::from_utf8(raw_buf).map_err(|e| Error::new(e.to_string()))?;

    let unknown_virtuals: HashMap<_, _> = raw_emitter.unknown_virtuals().iter().copied().collect();
    let mut exits = 0usize;
    let mut joins = 0usize;
    let mut violations = Vec::new();
    for (pc, lines) in crate::lower::stack_depth::functions(&raw_text) {
        let evidence = crate::lower::stack_depth::analyze(&lines, &unknown_virtuals);
        if evidence.status == crate::lower::stack_depth::Status::Violation {
            violations.push(format!("0x{pc:06X}"));
        }
        exits += evidence.exits;
        joins += evidence.joins;
    }
    if !violations.is_empty() {
        bail!("Stack-balance violation(s) in compiled bytecode at functions: {:?}", violations);
    }

    // 2. Readable listing check.
    let mut read_emitter = Emitter::new(&program, &symbols, &dep_map);
    let mut read_buf = Vec::new();
    read_emitter.listing(&instructions, &mut read_buf, ListingOptions::default())?;
    let readable_unresolved = read_emitter.unresolved_sites();

    // 3. Source view check (ensures `--source` renders cleanly without panicking).
    let mut src_emitter = Emitter::new(&program, &symbols, &dep_map);
    let mut src_in = Vec::new();
    src_emitter.listing(
        &instructions,
        &mut src_in,
        ListingOptions { source_input: true, ..Default::default() },
    )?;
    let src_in_str = String::from_utf8(src_in).map_err(|e| Error::new(e.to_string()))?;
    let (_src_out, src_stats) = crate::source::convert(&src_in_str, &program, &symbols.roles);

    let starts = crate::analysis::entry_points(&program, &instructions);
    Ok(VerifyReport {
        instruction_count: instructions.len(),
        function_count: starts.len(),
        raw_unresolved,
        readable_unresolved,
        source_converted: src_stats.converted,
        balance_exits_checked: exits,
        balance_joins_checked: joins,
    })
}

/// Callback invoked by `Vm::call` whenever opcode `0x08B` (`CALL_NATIVE`) executes.
pub type NativeFn = Box<dyn Fn(&mut Vm, &[u64]) -> Result<Vec<u64>>>;

const STACK_BASE: usize = 0x0001_0000;
const FRAME_BASE: usize = 0x0005_0000;
const GLOBALS_BASE: usize = 0x0009_0000;
const STATICS_BASE: usize = 0x000B_0000;
const CONST_BASE: usize = 0x000D_0000;
const HEAP_BASE: usize = 0x0010_0000;
const INITIAL_MEM: usize = 0x0020_0000;

struct CallFrame {
    ret_prog: usize,
    ret_pc: usize,
    params_addr: usize,
    locals_addr: usize,
    saved_frame_ptr: usize,
}

struct LoadedProgram {
    program: Program,
    meta: Metadata,
    insns: Vec<Instruction>,
    pc_to_idx: HashMap<u32, usize>,
    globals_addr: usize,
    statics_addr: usize,
    const_addr: usize,
    /// Map local import slot -> index into `Vm.programs`.
    import_prog_idx: Vec<Option<usize>>,
}

/// Executing interpreter for v0x6F SC bytecode.
pub struct Vm {
    pub mem: Vec<u8>,
    heap_ptr: usize,
    sp: usize,
    frame_ptr: usize,
    programs: Vec<LoadedProgram>,
    natives: HashMap<u32, NativeFn>,
    step_limit: usize,
}

impl Vm {
    /// Load a primary program and any imported dependency programs into a fresh VM.
    pub fn new(primary: Program, deps: Vec<Program>) -> Result<Self> {
        let mut mem = vec![0u8; INITIAL_MEM];
        let mut all_raw = vec![primary];
        all_raw.extend(deps);

        let mut globals_cur = GLOBALS_BASE;
        let mut statics_cur = STATICS_BASE;
        let mut const_cur = CONST_BASE;
        let mut id_to_idx = HashMap::new();
        for (i, p) in all_raw.iter().enumerate() {
            id_to_idx.insert(p.identifier, i);
        }

        let mut programs = Vec::with_capacity(all_raw.len());
        for (i, p) in all_raw.into_iter().enumerate() {
            let meta = Metadata::parse(&p)?;
            let insns = p.instructions()?;
            let pc_to_idx: HashMap<u32, usize> = insns.iter().enumerate().map(|(k, ins)| (ins.pc, k)).collect();

            let gsize = read_u32(p.data(), 0x124).unwrap_or(0) as usize;
            let globals_addr = globals_cur;
            globals_cur = (globals_cur + gsize.max(64) + 15) & !15;

            let ssize = p.statics_size() as usize;
            let statics_addr = statics_cur;
            statics_cur = (statics_cur + ssize.max(64) + 15) & !15;

            let cbytes = p.constants();
            let const_addr = const_cur;
            if const_addr + cbytes.len() >= HEAP_BASE {
                bail!("Constant pool exceeds VM test memory map");
            }
            mem[const_addr..const_addr + cbytes.len()].copy_from_slice(cbytes);
            const_cur = (const_cur + cbytes.len() + 15) & !15;

            let mut import_prog_idx = Vec::with_capacity(p.imports.len());
            for (slot, imp) in p.imports.iter().enumerate() {
                if slot == 0 {
                    import_prog_idx.push(Some(i));
                } else {
                    import_prog_idx.push(id_to_idx.get(&imp.program_id).copied());
                }
            }
            programs.push(LoadedProgram {
                program: p,
                meta,
                insns,
                pc_to_idx,
                globals_addr,
                statics_addr,
                const_addr,
                import_prog_idx,
            });
        }

        Ok(Self {
            mem,
            heap_ptr: HEAP_BASE,
            sp: STACK_BASE,
            frame_ptr: FRAME_BASE,
            programs,
            natives: HashMap::new(),
            step_limit: 2_000_000,
        })
    }

    pub fn register_native(&mut self, rva: u32, handler: NativeFn) {
        self.natives.insert(rva, handler);
    }

    /// Run `main_pc` (static constructors) if present in the primary program.
    pub fn run_startup(&mut self) -> Result<()> {
        if let Some(pc) = self.programs[0].program.main_pc() {
            let _ = self.call_pc(0, pc, &[])?;
        }
        Ok(())
    }

    /// Invoke a function in the primary program by PC with raw 64-bit argument slots.
    pub fn call_pc(&mut self, prog_idx: usize, pc: u32, args: &[u64]) -> Result<Vec<u64>> {
        let base_sp = self.sp;
        for &a in args {
            self.push_u64(a);
        }
        let mut cur_prog = prog_idx;
        let mut idx = *self.programs[cur_prog]
            .pc_to_idx
            .get(&pc)
            .ok_or_else(|| Error::new(format!("PC {pc:#x} not found in program {cur_prog}")))?;

        let mut frames = vec![CallFrame {
            ret_prog: usize::MAX,
            ret_pc: usize::MAX,
            params_addr: self.sp,
            locals_addr: self.frame_ptr,
            saved_frame_ptr: self.frame_ptr,
        }];

        let mut steps = 0usize;
        loop {
            steps += 1;
            if steps > self.step_limit {
                bail!("VM execution exceeded step limit ({})", self.step_limit);
            }
            let ins = self.programs[cur_prog].insns[idx];
            let next_idx = idx + 1;

            match ins.opcode {
                op::NOP | op::NOP_ALT | 0x15d | 0x160 => idx = next_idx,

                // ENTER / ENTER_ALT / ENTER_WIDE
                op::ENTER | op::ENTER_ALT | op::ENTER_WIDE => {
                    let f = Frame::of(&ins);
                    let frame = frames.last_mut().unwrap();
                    frame.params_addr -= (f.parameters as usize) * 8;
                    let align = 1usize << (f.alignment as usize);
                    let aligned = (self.frame_ptr + align * 8 - 1) & !(align * 8 - 1);
                    let lbytes = (f.reserved_locals as usize) * 8;
                    self.ensure_mem(aligned + lbytes);
                    self.mem[self.frame_ptr..aligned + lbytes].fill(0);
                    frame.locals_addr = aligned;
                    self.frame_ptr = aligned + lbytes;
                    idx = next_idx;
                }

                // LEAVE / LEAVE_ONE / LEAVE_N
                op::LEAVE | op::LEAVE_ONE | op::LEAVE_N => {
                    let ret_n = match ins.opcode {
                        op::LEAVE => 0usize,
                        op::LEAVE_ONE => 1,
                        _ => ins.u(0, 1) as usize,
                    };
                    let frame = frames.pop().unwrap();
                    let mut ret_vals = Vec::with_capacity(ret_n);
                    for i in 0..ret_n {
                        ret_vals.push(self.read_u64(self.sp - (ret_n - i) * 8));
                    }
                    self.sp = frame.params_addr;
                    for v in &ret_vals {
                        self.push_u64(*v);
                    }
                    self.frame_ptr = frame.saved_frame_ptr;
                    if frame.ret_prog == usize::MAX {
                        let out_slots = (self.sp - base_sp) / 8;
                        let mut out = Vec::with_capacity(out_slots);
                        for i in 0..out_slots {
                            out.push(self.read_u64(base_sp + i * 8));
                        }
                        self.sp = base_sp;
                        return Ok(out);
                    }
                    cur_prog = frame.ret_prog;
                    idx = frame.ret_pc;
                }

                // Parameter loads / stores / address
                0x01..=0x06 => {
                    let slot = if ins.opcode == 0x01 { ins.u(0, 1) } else { u64::from(ins.opcode - 0x02) } as usize;
                    let addr = frames.last().unwrap().params_addr + slot * 8;
                    let v = self.read_u64(addr);
                    self.push_u64(v);
                    idx = next_idx;
                }
                0x07 | 0x08 | 0x1ea => {
                    let (slot, cnt) = if ins.opcode == 0x1ea {
                        (ins.u(0, 1) as usize, 2usize)
                    } else {
                        (ins.u(0, 1) as usize, ins.u(1, 1) as usize)
                    };
                    let base = frames.last().unwrap().params_addr + slot * 8;
                    for i in 0..cnt {
                        let v = self.read_u64(base + i * 8);
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }
                0x09 => {
                    let slot = ins.u(0, 1) as usize;
                    let v = self.pop_u64();
                    let addr = frames.last().unwrap().params_addr + slot * 8;
                    self.write_u64(addr, v);
                    idx = next_idx;
                }
                0x0a | 0x1eb => {
                    let (slot, cnt) = if ins.opcode == 0x1eb {
                        (ins.u(0, 1) as usize, 2usize)
                    } else {
                        (ins.u(0, 1) as usize, ins.u(1, 1) as usize)
                    };
                    let base = frames.last().unwrap().params_addr + slot * 8;
                    let vals = self.pop_n(cnt);
                    for (i, v) in vals.into_iter().enumerate() {
                        self.write_u64(base + i * 8, v);
                    }
                    idx = next_idx;
                }
                0x0b => {
                    let slot = ins.u(0, 1) as usize;
                    let addr = frames.last().unwrap().params_addr + slot * 8;
                    self.push_u64(addr as u64);
                    idx = next_idx;
                }

                // Local loads / stores / address
                0x0c..=0x13 | 0x189 => {
                    let slot = match ins.opcode {
                        0x0c => ins.u(0, 1) as usize,
                        0x189 => ins.u(0, 2) as usize,
                        op => (op - 0x0d) as usize,
                    };
                    let addr = frames.last().unwrap().locals_addr + slot * 8;
                    let v = self.read_u64(addr);
                    self.push_u64(v);
                    idx = next_idx;
                }
                0x14 | 0x15 | 0x1ec | 0x18a => {
                    let (slot, cnt) = match ins.opcode {
                        0x1ec => (ins.u(0, 1) as usize, 2usize),
                        0x18a => (ins.u(0, 2) as usize, ins.u(2, 2) as usize),
                        _ => (ins.u(0, 1) as usize, ins.u(1, 1) as usize),
                    };
                    let base = frames.last().unwrap().locals_addr + slot * 8;
                    for i in 0..cnt {
                        let v = self.read_u64(base + i * 8);
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }
                0x16 | 0x18b => {
                    let slot = if ins.opcode == 0x18b { ins.u(0, 2) } else { ins.u(0, 1) } as usize;
                    let addr = frames.last().unwrap().locals_addr + slot * 8;
                    self.push_u64(addr as u64);
                    idx = next_idx;
                }
                0x17..=0x1e | 0x20 | 0x18c => {
                    let slot = match ins.opcode {
                        0x17 | 0x20 => ins.u(0, 1) as usize,
                        0x18c => ins.u(0, 2) as usize,
                        op => (op - 0x18) as usize,
                    };
                    let v = if ins.opcode == 0x20 { self.read_u64(self.sp - 8) } else { self.pop_u64() };
                    let addr = frames.last().unwrap().locals_addr + slot * 8;
                    self.write_u64(addr, v);
                    idx = next_idx;
                }
                0x1f | 0x1ed | 0x18d => {
                    let (slot, cnt) = match ins.opcode {
                        0x1ed => (ins.u(0, 1) as usize, 2usize),
                        0x18d => (ins.u(0, 2) as usize, ins.u(2, 2) as usize),
                        _ => (ins.u(0, 1) as usize, ins.u(1, 1) as usize),
                    };
                    let base = frames.last().unwrap().locals_addr + slot * 8;
                    let vals = self.pop_n(cnt);
                    for (i, v) in vals.into_iter().enumerate() {
                        self.write_u64(base + i * 8, v);
                    }
                    idx = next_idx;
                }
                0x1ee => {
                    let slot = ins.u(0, 1) as usize;
                    let v0 = self.read_u64(self.sp - 16);
                    let v1 = self.read_u64(self.sp - 8);
                    let base = frames.last().unwrap().locals_addr + slot * 8;
                    self.write_u64(base, v0);
                    self.write_u64(base + 8, v1);
                    idx = next_idx;
                }

                // Constants
                0x21..=0x2a => {
                    self.push_u64(u64::from(ins.opcode - 0x21));
                    idx = next_idx;
                }
                0x2b => {
                    self.push_u64((-1i64) as u64);
                    idx = next_idx;
                }
                0x2c => {
                    self.push_u64(0x3f80_0000);
                    idx = next_idx;
                }
                0x2d => {
                    self.push_u64(ins.u(0, 1));
                    idx = next_idx;
                }
                0x2e | 0x2f => {
                    self.push_u64(ins.u(0, 4));
                    idx = next_idx;
                }
                0x30 => {
                    self.push_u64(ins.u(0, 8));
                    idx = next_idx;
                }
                0x33 => {
                    self.push_u64(1u64 << (ins.u(0, 1) & 63));
                    idx = next_idx;
                }
                op::PUSH_STRING => {
                    let off = ins.u(0, 4) as usize;
                    let addr = self.programs[cur_prog].const_addr + off;
                    self.write_u64(addr, BUILTIN_TYPE_BASE | 6);
                    self.write_u64(addr + 0x20, BUILTIN_TYPE_BASE | 18);
                    self.push_u64(addr as u64);
                    idx = next_idx;
                }

                // Stack manipulation
                0x35 => {
                    let v = self.read_u64(self.sp - 8);
                    self.push_u64(v);
                    idx = next_idx;
                }
                0x36 => {
                    let n = ins.u(0, 1) as usize;
                    let start = self.sp - n * 8;
                    for i in 0..n {
                        let v = self.read_u64(start + i * 8);
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }
                0x37 => {
                    let depth = ins.s();
                    let v = self.read_u64((self.sp as i64 - depth * 8) as usize);
                    self.push_u64(v);
                    idx = next_idx;
                }
                0x80 => {
                    self.sp -= 8;
                    idx = next_idx;
                }
                0x81 => {
                    self.sp -= (ins.u(0, 1) as usize) * 8;
                    idx = next_idx;
                }
                0x82 => {
                    let n = ins.u(0, 1) as usize;
                    let mut vals = self.pop_n(n);
                    vals.rotate_right(1);
                    for v in vals {
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }
                0x170 => {
                    let zeroed = ins.u(0, 1) as usize;
                    let kept = ins.u(1, 1) as usize;
                    let moved = kept - 1;
                    let saved = self.pop_n(moved);
                    let addr = self.sp;
                    for _ in 0..zeroed {
                        self.push_u64(0);
                    }
                    self.push_u64(addr as u64);
                    for v in saved {
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }
                0x1d8 => {
                    let depth = ins.u(0, 1) as usize;
                    let addr = self.sp - depth * 8;
                    self.push_u64(addr as u64);
                    idx = next_idx;
                }
                0x1d6 => {
                    let align = 1usize << (ins.u(0, 1) as usize);
                    let size = self.pop_u64() as usize;
                    let aligned = (self.frame_ptr + align - 1) & !(align - 1);
                    let rounded = (size + 7) & !7;
                    self.ensure_mem(aligned + rounded);
                    self.mem[aligned..aligned + rounded].fill(0);
                    self.frame_ptr = aligned + rounded;
                    self.push_u64(aligned as u64);
                    idx = next_idx;
                }
                0x0f9 => {
                    let depth = ins.u(0, 1) as usize;
                    let slot_addr = self.sp - depth * 8;
                    let ptr = self.read_u64(slot_addr) as usize;
                    let val = self.read_u64(ptr);
                    self.write_u64(slot_addr, val);
                    idx = next_idx;
                }
                0x08f => {
                    let depth = ins.u(0, 1) as usize;
                    let slot_addr = self.sp - depth * 8;
                    let h = self.read_u64(slot_addr);
                    self.write_u64(slot_addr, h + 8);
                    idx = next_idx;
                }
                0x174 => {
                    let h = self.pop_u64();
                    self.push_u64(h + 8);
                    idx = next_idx;
                }

                // Field loads & stores (object-biased and unbiased)
                op_code if op::field_load(op_code).is_some() => {
                    let fl = op::field_load(op_code).unwrap();
                    let obj = self.pop_u64() as usize;
                    let addr = obj + (fl.base + ins.u_from(0)) as usize;
                    let val = self.read_typed(addr, fl.kind);
                    self.push_u64(val);
                    idx = next_idx;
                }
                op_code if op::field_store(op_code).is_some() => {
                    let fs = op::field_store(op_code).unwrap();
                    let val = self.pop_u64();
                    let obj = self.pop_u64() as usize;
                    let addr = obj + (fs.base + ins.u_from(0)) as usize;
                    self.write_typed(addr, fs.kind, val);
                    idx = next_idx;
                }
                0x41 | 0x59 | 0x19a | 0x1a9 => {
                    let base = if matches!(ins.opcode, 0x59 | 0x1a9) { 0 } else { 8 };
                    let obj = self.pop_u64();
                    self.push_u64(obj + base + ins.u_from(0));
                    idx = next_idx;
                }
                0x40 | 0x48 | 0x58 | 0xf3 | 0x199 | 0x1a8 | 0x1ef | 0x1f1 | 0x1f3 => {
                    let base = match ins.opcode {
                        0x40 | 0x199 | 0x1ef => 8,
                        0x48 | 0x1f1 => 24,
                        _ => 0,
                    };
                    let (off, size) = match ins.opcode {
                        0x1ef | 0x1f1 | 0x1f3 => (ins.u(0, 1) as usize, 16usize),
                        0xf3 => (0, ins.u(0, 2) as usize),
                        0x199 | 0x1a8 => (ins.u(0, 2) as usize, ins.u(2, 2) as usize),
                        _ => (ins.u(0, 1) as usize, ins.u(1, 1) as usize),
                    };
                    let src = self.pop_u64() as usize + base + off;
                    let slots = size.div_ceil(8);
                    let mut tmp = vec![0u8; slots * 8];
                    tmp[..size].copy_from_slice(&self.mem[src..src + size]);
                    for s in 0..slots {
                        self.push_u64(u64::from_le_bytes(tmp[s * 8..s * 8 + 8].try_into().unwrap()));
                    }
                    idx = next_idx;
                }
                0x68 | 0x70 | 0x76 | 0x1b7 | 0x1bd | 0x1f0 | 0x1f2 | 0x1f4 => {
                    let base = match ins.opcode {
                        0x68 | 0x1b7 | 0x1f0 => 8,
                        0x70 | 0x1f2 => 24,
                        _ => 0,
                    };
                    let (off, size) = match ins.opcode {
                        0x1f0 | 0x1f2 | 0x1f4 => (ins.u(0, 1) as usize, 16usize),
                        0x1b7 | 0x1bd => (ins.u(0, 2) as usize, ins.u(2, 2) as usize),
                        _ => (ins.u(0, 1) as usize, ins.u(1, 1) as usize),
                    };
                    let slots = size.div_ceil(8);
                    let vals = self.pop_n(slots);
                    let dst = self.pop_u64() as usize + base + off;
                    let mut raw = Vec::with_capacity(slots * 8);
                    for v in vals {
                        raw.extend_from_slice(&v.to_le_bytes());
                    }
                    self.mem[dst..dst + size].copy_from_slice(&raw[..size]);
                    idx = next_idx;
                }
                0x177 => {
                    let type_idx = ins.u(0, 4) as u32;
                    let size = self.type_size(cur_prog, type_idx)?;
                    let slots = size.div_ceil(8);
                    let vals = self.pop_n(slots);
                    let dst = self.pop_u64() as usize;
                    let mut raw = Vec::with_capacity(slots * 8);
                    for v in vals {
                        raw.extend_from_slice(&v.to_le_bytes());
                    }
                    self.mem[dst..dst + size].copy_from_slice(&raw[..size]);
                    idx = next_idx;
                }
                0x179 => {
                    let size = ins.u(0, 2) as usize;
                    let dst = self.pop_u64() as usize;
                    self.mem[dst..dst + size].fill(0);
                    idx = next_idx;
                }

                // Stack-block field reads (0x49..0x4F, 0x1F7)
                0x49..=0x4e => {
                    let depth = ins.u(0, 1) as usize;
                    let off = ins.u(1, 1) as usize;
                    self.sp -= depth * 8;
                    let val = self.read_typed(self.sp + off, op::stack_load_kind(ins.opcode));
                    self.push_u64(val);
                    idx = next_idx;
                }
                0x4f | 0x1f7 => {
                    let depth = ins.u(0, 1) as usize;
                    let off = ins.u(1, 1) as usize;
                    let size = if ins.opcode == 0x1f7 { 16 } else { ins.u(2, 1) as usize };
                    self.sp -= depth * 8;
                    let base = self.sp;
                    let mut tmp = vec![0u8; size];
                    tmp.copy_from_slice(&self.mem[base + off..base + off + size]);
                    let slots = size.div_ceil(8);
                    self.mem[base..base + slots * 8].fill(0);
                    self.mem[base..base + size].copy_from_slice(&tmp);
                    self.sp += slots * 8;
                    idx = next_idx;
                }

                // Globals & Statics
                op_code if op::global_load(op_code).is_some() => {
                    let (kind, width) = op::global_load(op_code).unwrap();
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, width) as usize;
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let val = self.read_typed(self.programs[p].globals_addr + off, kind);
                    self.push_u64(val);
                    idx = next_idx;
                }
                op_code if op::global_store(op_code).is_some() => {
                    let (kind, width) = op::global_store(op_code).unwrap();
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, width) as usize;
                    let val = self.pop_u64();
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    self.write_typed(self.programs[p].globals_addr + off, kind, val);
                    idx = next_idx;
                }
                0x5f | 0x1af => {
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, if ins.opcode == 0x5f { 1 } else { 4 }) as usize;
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let v = self.read_u64(self.programs[p].globals_addr + off);
                    self.push_u64(v);
                    idx = next_idx;
                }
                0x7c | 0x1c1 => {
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, if ins.opcode == 0x7c { 1 } else { 4 }) as usize;
                    let v = self.pop_u64();
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    self.write_u64(self.programs[p].globals_addr + off, v);
                    idx = next_idx;
                }
                0x61 | 0x1b1 => {
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, if ins.opcode == 0x61 { 1 } else { 4 }) as usize;
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    self.push_u64((self.programs[p].globals_addr + off) as u64);
                    idx = next_idx;
                }
                0x60 | 0x1b0 | 0x1f5 => {
                    let imp = ins.u(0, 1) as usize;
                    let (off, size) = match ins.opcode {
                        0x60 => (ins.u(1, 1) as usize, ins.u(2, 1) as usize),
                        0x1b0 => (ins.u(1, 4) as usize, ins.u(5, 2) as usize),
                        _ => (ins.u(1, 4) as usize, 16),
                    };
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let src = self.programs[p].globals_addr + off;
                    let slots = size.div_ceil(8);
                    let mut tmp = vec![0u8; slots * 8];
                    tmp[..size].copy_from_slice(&self.mem[src..src + size]);
                    for s in 0..slots {
                        self.push_u64(u64::from_le_bytes(tmp[s * 8..s * 8 + 8].try_into().unwrap()));
                    }
                    idx = next_idx;
                }
                0x7d | 0x1c2 | 0x1f6 => {
                    let imp = ins.u(0, 1) as usize;
                    let (off, size) = match ins.opcode {
                        0x7d => (ins.u(1, 1) as usize, ins.u(2, 1) as usize),
                        0x1c2 => (ins.u(1, 4) as usize, ins.u(5, 2) as usize),
                        _ => (ins.u(1, 4) as usize, 16),
                    };
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let dst = self.programs[p].globals_addr + off;
                    let slots = size.div_ceil(8);
                    let vals = self.pop_n(slots);
                    let mut raw = Vec::with_capacity(slots * 8);
                    for v in vals {
                        raw.extend_from_slice(&v.to_le_bytes());
                    }
                    self.mem[dst..dst + size].copy_from_slice(&raw[..size]);
                    idx = next_idx;
                }
                0x1c3..=0x1c8 => {
                    let kind = ["i8", "u8", "i16", "u16", "i32", "u64"][usize::from(ins.opcode - 0x1c3)];
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, 4) as usize;
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let v = self.read_typed(self.programs[p].statics_addr + off, kind);
                    self.push_u64(v);
                    idx = next_idx;
                }
                0x1c9 | 0x1f8 => {
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, 4) as usize;
                    let size = if ins.opcode == 0x1f8 { 16 } else { ins.u(5, 2) as usize };
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let src = self.programs[p].statics_addr + off;
                    let slots = size.div_ceil(8);
                    let mut tmp = vec![0u8; slots * 8];
                    tmp[..size].copy_from_slice(&self.mem[src..src + size]);
                    for s in 0..slots {
                        self.push_u64(u64::from_le_bytes(tmp[s * 8..s * 8 + 8].try_into().unwrap()));
                    }
                    idx = next_idx;
                }
                0x1ca => {
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, 4) as usize;
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    self.push_u64((self.programs[p].statics_addr + off) as u64);
                    idx = next_idx;
                }
                0x1cb => {
                    let imp = ins.u(0, 1) as usize;
                    let off = ins.u(1, 4) as usize;
                    let size = ins.u(5, 2) as usize;
                    let p = self.programs[cur_prog].import_prog_idx[imp].unwrap();
                    let dst = self.programs[p].statics_addr + off;
                    let slots = size.div_ceil(8).max(1);
                    let vals = self.pop_n(slots);
                    let mut raw = Vec::with_capacity(slots * 8);
                    for v in vals {
                        raw.extend_from_slice(&v.to_le_bytes());
                    }
                    self.mem[dst..dst + size].copy_from_slice(&raw[..size]);
                    idx = next_idx;
                }

                // Arrays
                0x93 | 0x17b => {
                    let elem_idx = if ins.opcode == 0x93 { BUILTIN_TYPE_BASE | ins.u(0, 1) } else { ins.u(0, 4) };
                    let elem_size = self.array_elem_size(cur_prog, elem_idx as u32)?;
                    let len = self.pop_u64() as u32;
                    let total = 24 + (len as usize) * elem_size;
                    let addr = self.alloc_heap(total);
                    self.write_u64(addr, BUILTIN_TYPE_BASE | 20);
                    self.write_u32(addr + 8, len);
                    self.write_u32(addr + 16, elem_size as u32);
                    self.push_u64(addr as u64);
                    idx = next_idx;
                }
                0x17d => {
                    let arr = self.pop_u64() as usize;
                    let len = self.read_u32(arr + 8);
                    self.push_u64(u64::from(len));
                    idx = next_idx;
                }
                0x17c => {
                    let init_idx = self.pop_u64();
                    let arr = self.pop_u64() as usize;
                    let bytes = self.programs[cur_prog]
                        .program
                        .array_initializer(init_idx)
                        .ok_or_else(|| Error::new(format!("Invalid array initializer index {init_idx}")))?
                        .to_vec();
                    self.mem[arr + 24..arr + 24 + bytes.len()].copy_from_slice(&bytes);
                    idx = next_idx;
                }
                0x9b => {
                    let i = self.pop_u64() as u32 as usize;
                    let arr = self.pop_u64() as usize;
                    let esize = self.read_u32(arr + 16) as usize;
                    self.push_u64((arr + 24 + i * esize) as u64);
                    idx = next_idx;
                }
                0x9a | 0x17e..=0x182 => {
                    let i = self.pop_u64() as u32 as usize;
                    let arr = self.pop_u64() as usize;
                    let esize = self.read_u32(arr + 16) as usize;
                    let kind = match ins.opcode {
                        0x17e => "i8",
                        0x17f => "u8",
                        0x180 => "i16",
                        0x181 => "u16",
                        0x182 => "i32",
                        _ => "u64",
                    };
                    let val = self.read_typed(arr + 24 + i * esize, kind);
                    self.push_u64(val);
                    idx = next_idx;
                }
                0x94 | 0x184..=0x187 => {
                    let val = self.pop_u64();
                    let i = self.pop_u64() as u32 as usize;
                    let arr = self.pop_u64() as usize;
                    let len = self.read_u32(arr + 8) as usize;
                    let esize = self.read_u32(arr + 16) as usize;
                    if i < len {
                        let kind = match ins.opcode {
                            0x184 => "i8",
                            0x185 => "i16",
                            0x186 => "i32",
                            _ => "u64",
                        };
                        self.write_typed(arr + 24 + i * esize, kind, val);
                    }
                    idx = next_idx;
                }
                0x188 => {
                    let slots = ins.u(0, 1) as usize;
                    let vals = self.pop_n(slots);
                    let i = self.pop_u64() as u32 as usize;
                    let arr = self.pop_u64() as usize;
                    let len = self.read_u32(arr + 8) as usize;
                    let esize = self.read_u32(arr + 16) as usize;
                    if i < len {
                        let mut raw = Vec::with_capacity(slots * 8);
                        for v in vals {
                            raw.extend_from_slice(&v.to_le_bytes());
                        }
                        self.mem[arr + 24 + i * esize..arr + 24 + (i + 1) * esize].copy_from_slice(&raw[..esize]);
                    }
                    idx = next_idx;
                }

                // Objects, Boxing, Unboxing, Casting
                0x97 => {
                    let type_idx = ins.u(0, 4) as u32;
                    let argc = ins.u(4, 1) as usize;
                    let saved = self.pop_n(argc - 1);
                    let obj = self.alloc_object(cur_prog, type_idx)?;
                    self.push_u64(obj);
                    self.push_u64(obj);
                    for v in saved {
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }
                0x99 => {
                    let type_idx = ins.u(0, 4) as u32;
                    let obj = self.alloc_object(cur_prog, type_idx)?;
                    self.push_u64(obj);
                    idx = next_idx;
                }
                0x95 | 0x96 => {
                    let type_idx = if ins.opcode == 0x95 { BUILTIN_TYPE_BASE | ins.u(0, 1) } else { ins.u(0, 4) };
                    let size = self.type_size(cur_prog, type_idx as u32)?;
                    let slots = size.div_ceil(8).max(1);
                    let vals = self.pop_n(slots);
                    let obj = self.alloc_object(cur_prog, type_idx as u32)?;
                    let mut raw = Vec::with_capacity(slots * 8);
                    for v in vals {
                        raw.extend_from_slice(&v.to_le_bytes());
                    }
                    self.mem[obj as usize + 8..obj as usize + 8 + size].copy_from_slice(&raw[..size]);
                    self.push_u64(obj);
                    idx = next_idx;
                }
                0x175 | 0x176 => {
                    let (type_idx, depth) = if ins.opcode == 0x175 {
                        ((BUILTIN_TYPE_BASE | ins.u(0, 1)) as u32, ins.u(1, 1) as usize)
                    } else {
                        (ins.u(0, 4) as u32, ins.u(4, 1) as usize)
                    };
                    let size = self.type_size(cur_prog, type_idx)?;
                    let slot_addr = self.sp - depth * 8;
                    let ptr = self.read_u64(slot_addr) as usize;
                    let obj = self.alloc_object(cur_prog, type_idx)?;
                    let payload = self.mem[ptr..ptr + size].to_vec();
                    self.mem[obj as usize + 8..obj as usize + 8 + size].copy_from_slice(&payload);
                    self.write_u64(slot_addr, obj);
                    idx = next_idx;
                }
                0x172 | 0x173 => {
                    let type_idx = if ins.opcode == 0x172 { BUILTIN_TYPE_BASE | ins.u(0, 1) } else { ins.u(0, 4) };
                    let size = self.type_size(cur_prog, type_idx as u32)?;
                    let obj = self.pop_u64() as usize;
                    let slots = size.div_ceil(8).max(1);
                    let mut tmp = vec![0u8; slots * 8];
                    tmp[..size].copy_from_slice(&self.mem[obj + 8..obj + 8 + size]);
                    for s in 0..slots {
                        self.push_u64(u64::from_le_bytes(tmp[s * 8..s * 8 + 8].try_into().unwrap()));
                    }
                    idx = next_idx;
                }
                0x8d | 0x8e => {
                    let target = if ins.opcode == 0x8e { BUILTIN_TYPE_BASE | ins.u(0, 1) } else { ins.u(0, 4) } as u32;
                    let obj = self.pop_u64();
                    let kept = if obj == 0 {
                        0
                    } else if self.is_instance_of(cur_prog, obj, target) {
                        obj
                    } else {
                        0
                    };
                    self.push_u64(kept);
                    idx = next_idx;
                }

                // Function handles, Calls, Virtual Calls, Delegates, Builtins, Natives
                0x7e => {
                    let imp = ins.u(0, 1) as usize;
                    let pc = ins.u(1, 4);
                    let target_prog = self.programs[cur_prog].import_prog_idx[imp].unwrap() as u64;
                    self.push_u64((target_prog << 32) | pc);
                    idx = next_idx;
                }
                0x7f | 0x190 => {
                    let decl_idx = ins.u(0, 4) as u32;
                    let slot = ins.u(4, if ins.opcode == 0x7f { 1 } else { 2 }) as u32;
                    let recv = self.pop_u64();
                    let (target_prog, target_pc, _unbox) = self.resolve_virtual(cur_prog, recv, decl_idx, slot)?;
                    self.push_u64(((target_prog as u64) << 32) | u64::from(target_pc));
                    idx = next_idx;
                }
                op::CALL_SCRIPT | op::CALL_SCRIPT_SHORT => {
                    let imp = ins.u(0, 1) as usize;
                    let pc = ins.u_from(1) as u32;
                    let target_prog = self.programs[cur_prog].import_prog_idx[imp]
                        .ok_or_else(|| Error::new(format!("Unresolved import slot {imp}")))?;
                    let target_idx = *self.programs[target_prog]
                        .pc_to_idx
                        .get(&pc)
                        .ok_or_else(|| Error::new(format!("Call target PC {pc:#x} not found")))?;
                    frames.push(CallFrame {
                        ret_prog: cur_prog,
                        ret_pc: next_idx,
                        params_addr: self.sp,
                        locals_addr: self.frame_ptr,
                        saved_frame_ptr: self.frame_ptr,
                    });
                    cur_prog = target_prog;
                    idx = target_idx;
                }
                0x87 | 0x88 | 0x89 | 0x18f => {
                    let argc = ins.u(0, 1) as usize;
                    let (decl_idx, slot) = match ins.opcode {
                        0x89 => ((BUILTIN_TYPE_BASE | ins.u(1, 1)) as u32, ins.u(2, 1) as u32),
                        0x88 => (ins.u(1, 2) as u32, ins.u(3, 1) as u32),
                        0x87 => (ins.u(1, 4) as u32, ins.u(5, 1) as u32),
                        _ => (ins.u(1, 4) as u32, ins.u(5, 2) as u32),
                    };
                    let recv_slot_addr = self.sp - argc * 8;
                    let recv = self.read_u64(recv_slot_addr);
                    if recv == 0 {
                        bail!("NullReferenceException on virtual call slot {slot} at PC {:#x}", ins.pc);
                    }
                    let (target_prog, target_pc, unbox) = self.resolve_virtual(cur_prog, recv, decl_idx, slot)?;
                    if unbox {
                        self.write_u64(recv_slot_addr, recv + 8);
                    }
                    if target_prog == usize::MAX {
                        // Builtin virtual method
                        let btype = ((target_pc >> 8) & 0xff) as u8;
                        let method = (target_pc & 0xff) as u8;
                        self.exec_builtin(btype, method, argc)?;
                        idx = next_idx;
                    } else {
                        let target_idx = *self.programs[target_prog]
                            .pc_to_idx
                            .get(&target_pc)
                            .ok_or_else(|| Error::new(format!("Virtual target PC {target_pc:#x} not found")))?;
                        frames.push(CallFrame {
                            ret_prog: cur_prog,
                            ret_pc: next_idx,
                            params_addr: self.sp,
                            locals_addr: self.frame_ptr,
                            saved_frame_ptr: self.frame_ptr,
                        });
                        cur_prog = target_prog;
                        idx = target_idx;
                    }
                }
                0x8c => {
                    // Delegate invoke: u16 argc (including delegate), u16 retc
                    let argc = ins.u(0, 2) as usize;
                    let del_slot_addr = self.sp - argc * 8;
                    let del_obj = self.read_u64(del_slot_addr) as usize;
                    if del_obj == 0 {
                        bail!("NullReferenceException invoking delegate at PC {:#x}", ins.pc);
                    }
                    let target_obj = self.read_u64(del_obj + 8);
                    let handle = self.read_u64(del_obj + 16);
                    let target_prog = (handle >> 32) as usize;
                    let target_pc = handle as u32;
                    let target_idx = *self.programs[target_prog]
                        .pc_to_idx
                        .get(&target_pc)
                        .ok_or_else(|| Error::new(format!("Delegate target PC {target_pc:#x} not found")))?;
                    if target_obj != 0 {
                        // Instance/closure delegate: replace delegate slot with target_obj (`this`).
                        self.write_u64(del_slot_addr, target_obj);
                    } else {
                        // Static delegate: remove delegate slot and shift arguments down by 1 slot.
                        for k in 0..(argc - 1) {
                            let v = self.read_u64(del_slot_addr + (k + 1) * 8);
                            self.write_u64(del_slot_addr + k * 8, v);
                        }
                        self.sp -= 8;
                    }
                    frames.push(CallFrame {
                        ret_prog: cur_prog,
                        ret_pc: next_idx,
                        params_addr: self.sp,
                        locals_addr: self.frame_ptr,
                        saved_frame_ptr: self.frame_ptr,
                    });
                    cur_prog = target_prog;
                    idx = target_idx;
                }
                0x8a => {
                    let method = ins.u(0, 1) as u8;
                    let btype = ins.u(1, 1) as u8;
                    let sig = builtins::table()
                        .methods
                        .iter()
                        .find(|(k, _)| *k == (u64::from(btype), u64::from(method)))
                        .map(|(_, s)| *s)
                        .ok_or_else(|| Error::new(format!("Unknown builtin ({btype}, {method})")))?;
                    self.exec_builtin(btype, method, sig.arguments as usize)?;
                    idx = next_idx;
                }
                0x16f => {
                    let method = ins.u(0, 1) as u8;
                    let btype = ins.u(1, 1) as u8;
                    let sig = builtins::table()
                        .methods
                        .iter()
                        .find(|(k, _)| *k == (u64::from(btype), u64::from(method)))
                        .map(|(_, s)| *s)
                        .ok_or_else(|| Error::new(format!("Unknown builtin ctor ({btype}, {method})")))?;
                    let saved = self.pop_n(sig.arguments as usize - 1);
                    let obj = self.alloc_object(cur_prog, (BUILTIN_TYPE_BASE as u32) | u32::from(btype))?;
                    self.push_u64(obj);
                    self.push_u64(obj);
                    for v in saved {
                        self.push_u64(v);
                    }
                    self.exec_builtin(btype, method, sig.arguments as usize)?;
                    idx = next_idx;
                }
                op::CALL_NATIVE => {
                    let rva = ins.u(0, 4) as u32;
                    let argc = ins.u(4, 1) as usize;
                    let retc = ins.u(5, 1) as usize;
                    let args = self.pop_n(argc);
                    let handler = self.natives.remove(&rva);
                    let result = if let Some(h) = handler {
                        let r = h(self, &args);
                        self.natives.insert(rva, h);
                        r?
                    } else {
                        vec![0u64; retc]
                    };
                    if result.len() != retc {
                        bail!("Native 0x{rva:08X} returned {} slots, expected {retc}", result.len());
                    }
                    for v in result {
                        self.push_u64(v);
                    }
                    idx = next_idx;
                }

                // Control flow
                op::JUMP | op::JUMP_ALT => {
                    let target_pc = (i64::from(ins.pc) + 2 + ins.s()) as u32;
                    idx = self.programs[cur_prog].pc_to_idx[&target_pc];
                }
                op::SWITCH => {
                    let count = ins.u(0, 4) as usize;
                    let off = ins.u(4, 4) as usize;
                    let sel = self.pop_u64() as u32 as usize;
                    if sel < count {
                        let table = &self.programs[cur_prog].program.constants()[off..off + count * 4];
                        let delta = i32::from_le_bytes(table[sel * 4..sel * 4 + 4].try_into().unwrap());
                        let target_pc = (i64::from(ins.pc) + 2 + i64::from(delta)) as u32;
                        idx = self.programs[cur_prog].pc_to_idx[&target_pc];
                    } else {
                        idx = next_idx;
                    }
                }
                op_code if op::branch(op_code).is_some() => {
                    let br = op::branch(op_code).unwrap();
                    let taken = if br.operands == 1 {
                        let a = self.pop_u64();
                        eval_cmp(br.kind, br.relation, a, 0)
                    } else {
                        let b = self.pop_u64();
                        let a = self.pop_u64();
                        eval_cmp(br.kind, br.relation, a, b)
                    };
                    if taken {
                        let target_pc = (i64::from(ins.pc) + 2 + ins.s()) as u32;
                        idx = self.programs[cur_prog].pc_to_idx[&target_pc];
                    } else {
                        idx = next_idx;
                    }
                }

                // Comparisons & Arithmetic
                op_code if op::binary(op_code).is_some() => {
                    let bin = op::binary(op_code).unwrap();
                    let b = self.pop_u64();
                    let a = self.pop_u64();
                    let res = if bin.is_comparison {
                        u64::from(eval_cmp(bin.kind, bin.operator, a, b))
                    } else {
                        eval_arith(bin.kind, bin.operator, a, b)
                    };
                    self.push_u64(res);
                    idx = next_idx;
                }
                0xc5..=0xc8 => {
                    let a = self.pop_u64();
                    let kind = if matches!(ins.opcode, 0xc5 | 0xc7) { "u32" } else { "u64" };
                    let rel = if ins.opcode < 0xc7 { "==" } else { "!=" };
                    self.push_u64(u64::from(eval_cmp(kind, rel, a, 0)));
                    idx = next_idx;
                }
                0x126 => {
                    let a = self.pop_u64() as u32;
                    self.push_u64(u64::from(!a));
                    idx = next_idx;
                }
                0x127 => {
                    let a = self.pop_u64();
                    self.push_u64(!a);
                    idx = next_idx;
                }
                0x12e => {
                    let a = (self.pop_u64() as i32).wrapping_neg();
                    self.push_u64(u64::from(a as u32));
                    idx = next_idx;
                }
                0x12f => {
                    let a = (self.pop_u64() as i64).wrapping_neg();
                    self.push_u64(a as u64);
                    idx = next_idx;
                }
                0x130 => {
                    let a = -f32::from_bits(self.pop_u64() as u32);
                    self.push_u64(u64::from(a.to_bits()));
                    idx = next_idx;
                }
                0x131 => {
                    let a = -f64::from_bits(self.pop_u64());
                    self.push_u64(a.to_bits());
                    idx = next_idx;
                }

                // Conversions
                0x155..=0x16e => {
                    let a = self.pop_u64();
                    let res = eval_conv(ins.opcode, a);
                    self.push_u64(res);
                    idx = next_idx;
                }

                // Math & Vector Intrinsics
                0x11e | 0x11f | 0x132..=0x154 | 0x1d9..=0x1e8 => {
                    self.exec_intrinsic(ins.opcode)?;
                    idx = next_idx;
                }

                other => bail!("VM does not implement opcode {other:#05x} at PC {:#x}", ins.pc),
            }
        }
    }

    /// Read a NUL-terminated UTF-8 string from a `System.String` object handle.
    pub fn read_string(&self, handle: u64) -> String {
        if handle == 0 {
            return String::new();
        }
        let h = handle as usize;
        let len = self.read_u32(h + 8) as usize;
        String::from_utf8_lossy(&self.mem[h + 0x28..h + 0x28 + len]).into_owned()
    }

    fn alloc_string(&mut self, text: &str) -> u64 {
        let raw = text.as_bytes();
        let addr = self.alloc_heap(0x28 + raw.len() + 1);
        self.write_u64(addr, BUILTIN_TYPE_BASE | 6);
        self.write_u32(addr + 8, raw.len() as u32);
        self.write_u32(addr + 12, (raw.len() + 1) as u32);
        self.write_u32(addr + 16, 1);
        self.write_u64(addr + 0x20, BUILTIN_TYPE_BASE | 18);
        self.mem[addr + 0x28..addr + 0x28 + raw.len()].copy_from_slice(raw);
        self.mem[addr + 0x28 + raw.len()] = 0;
        addr as u64
    }

    fn exec_builtin(&mut self, btype: u8, method: u8, argc: usize) -> Result<()> {
        let args = self.pop_n(argc);
        match (btype, method) {
            // System.Object: ToString, GetHashCode, Equals
            (0, 2) => {
                let s = self.alloc_string("System.Object");
                self.push_u64(s);
            }
            (0, 4) => self.push_u64(args[0] & 0xffff_ffff),
            (0, 6) | (0, 5) => self.push_u64(u64::from(args[0] == args[1])),
            // System.Delegate..ctor(this, target, fn_handle)
            (2, 0) => {
                let obj = args[0] as usize;
                self.write_u64(obj + 8, args[1]);
                self.write_u64(obj + 16, args[2]);
            }
            // System.String: Concat (1/2/3/4 args), get_Length, op_Equality, op_Inequality
            (6, _) => {
                let btable = builtins::table();
                let mname = btable
                    .method_names
                    .iter()
                    .find(|(k, _)| *k == (6, u64::from(method)))
                    .map(|(_, n)| *n)
                    .unwrap_or("");
                match mname {
                    "Concat" => {
                        let mut joined = String::new();
                        for &a in &args {
                            joined.push_str(&self.read_string(a));
                        }
                        let s = self.alloc_string(&joined);
                        self.push_u64(s);
                    }
                    "get_Length" => {
                        let len = self.read_u32(args[0] as usize + 8);
                        self.push_u64(u64::from(len));
                    }
                    "op_Equality" => {
                        let eq = self.read_string(args[0]) == self.read_string(args[1]);
                        self.push_u64(u64::from(eq));
                    }
                    "op_Inequality" => {
                        let ne = self.read_string(args[0]) != self.read_string(args[1]);
                        self.push_u64(u64::from(ne));
                    }
                    _ => bail!("VM unimplemented System.String.{mname} (method {method})"),
                }
            }
            // System.Guid: op_Equality (4), op_Inequality (5)
            (21, 4) => self.push_u64(u64::from(args[0] == args[2] && args[1] == args[3])),
            (21, 5) => self.push_u64(u64::from(args[0] != args[2] || args[1] != args[3])),
            // System.Array: Clear (1), get_Length (4)
            (20, 1) => {
                let arr = args[0] as usize;
                let start = args[1] as u32 as usize;
                let count = args[2] as u32 as usize;
                let esize = self.read_u32(arr + 16) as usize;
                self.mem[arr + 24 + start * esize..arr + 24 + (start + count) * esize].fill(0);
            }
            (20, 4) => self.push_u64(u64::from(self.read_u32(args[0] as usize + 8))),
            _ => bail!("VM unimplemented builtin ({btype}, {method})"),
        }
        Ok(())
    }

    fn exec_intrinsic(&mut self, opcode: u16) -> Result<()> {
        let f32_of = |v: u64| f32::from_bits(v as u32);
        let to_f32 = |v: f32| u64::from(v.to_bits());
        match opcode {
            0x11e => {
                let b = f32_of(self.pop_u64());
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a % b));
            }
            0x11f => {
                let b = f64::from_bits(self.pop_u64());
                let a = f64::from_bits(self.pop_u64());
                self.push_u64((a % b).to_bits());
            }
            0x132 => {
                let a = self.pop_u64() as i32;
                self.push_u64(u64::from(a.wrapping_abs() as u32));
            }
            0x133 => {
                let a = self.pop_u64() as i64;
                self.push_u64(a.wrapping_abs() as u64);
            }
            0x134 => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.abs()));
            }
            0x135 => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.sqrt()));
            }
            0x136 => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a * a));
            }
            0x139 => {
                let b = f32_of(self.pop_u64());
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.powf(b)));
            }
            0x13a => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.sin()));
            }
            0x13b => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.asin()));
            }
            0x13c => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.cos()));
            }
            0x13d => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.acos()));
            }
            0x13e => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.tan()));
            }
            0x13f => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.atan()));
            }
            0x140 => {
                let x = f32_of(self.pop_u64());
                let y = f32_of(self.pop_u64());
                self.push_u64(to_f32(y.atan2(x)));
            }
            0x141 => {
                let (b, a) = (self.pop_u64() as i32, self.pop_u64() as i32);
                self.push_u64(u64::from(a.max(b) as u32));
            }
            0x142 => {
                let (b, a) = (self.pop_u64() as u32, self.pop_u64() as u32);
                self.push_u64(u64::from(a.max(b)));
            }
            0x143 => {
                let (b, a) = (self.pop_u64() as i64, self.pop_u64() as i64);
                self.push_u64(a.max(b) as u64);
            }
            0x144 => {
                let (b, a) = (self.pop_u64(), self.pop_u64());
                self.push_u64(a.max(b));
            }
            0x145 => {
                let (b, a) = (f32_of(self.pop_u64()), f32_of(self.pop_u64()));
                self.push_u64(to_f32(if a > b { a } else { b }));
            }
            0x146 => {
                let (b, a) = (self.pop_u64() as i32, self.pop_u64() as i32);
                self.push_u64(u64::from(a.min(b) as u32));
            }
            0x147 => {
                let (b, a) = (self.pop_u64() as u32, self.pop_u64() as u32);
                self.push_u64(u64::from(a.min(b)));
            }
            0x148 => {
                let (b, a) = (self.pop_u64() as i64, self.pop_u64() as i64);
                self.push_u64(a.min(b) as u64);
            }
            0x149 => {
                let (b, a) = (self.pop_u64(), self.pop_u64());
                self.push_u64(a.min(b));
            }
            0x14a => {
                let (b, a) = (f32_of(self.pop_u64()), f32_of(self.pop_u64()));
                self.push_u64(to_f32(if a < b { a } else { b }));
            }
            0x14c => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.floor()));
            }
            0x14d => {
                let a = f32_of(self.pop_u64());
                self.push_u64(to_f32(a.ceil()));
            }
            0x14e => {
                let (hi, lo, x) = (self.pop_u64() as i32, self.pop_u64() as i32, self.pop_u64() as i32);
                self.push_u64(u64::from(x.clamp(lo, hi) as u32));
            }
            0x14f => {
                let (hi, lo, x) = (self.pop_u64() as u32, self.pop_u64() as u32, self.pop_u64() as u32);
                self.push_u64(u64::from(x.clamp(lo, hi)));
            }
            0x150 => {
                let (hi, lo, x) = (f32_of(self.pop_u64()), f32_of(self.pop_u64()), f32_of(self.pop_u64()));
                self.push_u64(to_f32(x.clamp(lo, hi)));
            }
            0x151 => {
                let (t, b, a) = (f32_of(self.pop_u64()), f32_of(self.pop_u64()), f32_of(self.pop_u64()));
                self.push_u64(to_f32(a + (b - a) * t));
            }
            0x152 => {
                let a = self.pop_u64() as i32;
                self.push_u64(u64::from(a.signum() as u32));
            }
            0x153 => {
                let a = self.pop_u64() as i64;
                self.push_u64(u64::from(a.signum() as i32 as u32));
            }
            0x154 => {
                let a = f32_of(self.pop_u64());
                let s: i32 = if a > 0.0 { 1 } else if a < 0.0 { -1 } else { 0 };
                self.push_u64(u64::from(s as u32));
            }
            0x1d9 | 0x1da | 0x1db => {
                let b = pop_f32x4(self);
                let a = pop_f32x4(self);
                let out = [0, 1, 2, 3].map(|i| match opcode {
                    0x1d9 => a[i] + b[i],
                    0x1da => a[i] - b[i],
                    _ => a[i] * b[i],
                });
                push_f32x4(self, out);
            }
            0x1e1 => {
                let v = pop_f32x4(self);
                let s = f32_of(self.pop_u64());
                push_f32x4(self, [v[0] * s, v[1] * s, v[2] * s, v[3] * s]);
            }
            0x1e3 => {
                let b = pop_f32x4(self);
                let a = pop_f32x4(self);
                self.push_u64(to_f32(a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]));
            }
            0x1e5 => {
                let s = f32_of(self.pop_u64());
                push_f32x4(self, [s, s, s, s]);
            }
            0x1e6 => {
                let b = pop_f32x4(self);
                let a = pop_f32x4(self);
                self.push_u64(to_f32(a[0] * b[0] + a[1] * b[1] + a[2] * b[2]));
            }
            0x1e8 => {
                let z = f32_of(self.pop_u64());
                let y = f32_of(self.pop_u64());
                let x = f32_of(self.pop_u64());
                push_f32x4(self, [x, y, z, 0.0]);
            }
            _ => bail!("VM unimplemented intrinsic opcode {opcode:#05x}"),
        }
        Ok(())
    }

    fn resolve_virtual(&self, caller_prog: usize, recv: u64, decl_idx: u32, slot: u32) -> Result<(usize, u32, bool)> {
        let tag = self.read_u64(recv as usize);
        if (tag & BUILTIN_TYPE_BASE) != 0 {
            // Builtin runtime object
            let btype = (tag & 0xff) as u8;
            let method = match (btype, slot) {
                (0, 1) => 2,
                (0, 2) => 4,
                (0, 3) => 6,
                _ => slot as u8,
            };
            return Ok((usize::MAX, (u32::from(btype) << 8) | u32::from(method), false));
        }
        let runtime_prog = (tag >> 32) as usize;
        let runtime_local_idx = tag as u32;
        let rty = &self.programs[runtime_prog].meta.types[runtime_local_idx as usize];

        let decl_ref = crate::roles::resolve_type(&self.programs[caller_prog].program, decl_idx);
        let adjustment = if let TypeRef::Script(id) = decl_ref {
            if id.program == self.programs[runtime_prog].program.identifier && id.index == runtime_local_idx {
                0
            } else {
                rty.interfaces
                    .iter()
                    .find(|im| im.interface == decl_ref)
                    .map(|im| im.slot_offset)
                    .unwrap_or(0)
            }
        } else {
            rty.interfaces
                .iter()
                .find(|im| im.interface == decl_ref)
                .map(|im| im.slot_offset)
                .unwrap_or(0)
        };

        let effective_slot = (slot + adjustment) as usize;
        let mh = *rty
            .methods
            .get(effective_slot)
            .ok_or_else(|| Error::new(format!("Virtual slot {effective_slot} out of bounds on type {runtime_local_idx}")))?;
        let unbox = (mh.flags & 1) != 0;
        if mh.is_builtin() {
            Ok((usize::MAX, (mh.raw & 0xffff) as u32, unbox))
        } else {
            let tprog = self.programs[runtime_prog].import_prog_idx[mh.import as usize]
                .ok_or_else(|| Error::new("Unresolved virtual target import"))?;
            Ok((tprog, mh.raw as u32, unbox))
        }
    }

    fn is_instance_of(&self, caller_prog: usize, obj: u64, target_idx: u32) -> bool {
        let tag = self.read_u64(obj as usize);
        let target_ref = crate::roles::resolve_type(&self.programs[caller_prog].program, target_idx);
        if (tag & BUILTIN_TYPE_BASE) != 0 {
            let b = (tag & 0x7fff_ffff) as u32;
            return target_ref == TypeRef::Builtin(b) || target_ref == TypeRef::Builtin(0);
        }
        let rprog = (tag >> 32) as usize;
        let ridx = tag as u32;
        if let TypeRef::Script(id) = target_ref {
            if id.program == self.programs[rprog].program.identifier && id.index == ridx {
                return true;
            }
        }
        let rty = &self.programs[rprog].meta.types[ridx as usize];
        rty.interfaces.iter().any(|im| im.interface == target_ref)
    }

    fn alloc_object(&mut self, cur_prog: usize, type_idx: u32) -> Result<u64> {
        let size = self.type_size(cur_prog, type_idx)?;
        let addr = self.alloc_heap(8 + size);
        let tag = if (type_idx & 0x8000_0000) != 0 {
            u64::from(type_idx)
        } else {
            let (p_idx, local_idx) = self.resolve_script_type(cur_prog, type_idx)?;
            ((p_idx as u64) << 32) | u64::from(local_idx)
        };
        self.write_u64(addr, tag);
        Ok(addr as u64)
    }

    fn type_size(&self, cur_prog: usize, type_idx: u32) -> Result<usize> {
        if (type_idx & 0x8000_0000) != 0 {
            let b = u64::from(type_idx & 0x7fff_ffff);
            let sz = builtins::table().types.iter().find(|(i, _)| *i == b).map_or(8, |(_, t)| t.size as usize);
            return Ok(sz);
        }
        let (p_idx, local_idx) = self.resolve_script_type(cur_prog, type_idx)?;
        let ti = self.programs[p_idx]
            .program
            .type_info(u64::from(local_idx))
            .ok_or_else(|| Error::new(format!("Type {type_idx} not found")))?;
        Ok(ti.size as usize)
    }

    fn array_elem_size(&self, cur_prog: usize, type_idx: u32) -> Result<usize> {
        if (type_idx & 0x8000_0000) != 0 {
            let b = u64::from(type_idx & 0x7fff_ffff);
            let info = builtins::table().types.iter().find(|(i, _)| *i == b);
            return Ok(match info {
                Some((_, t)) if (t.flags & 0x4) != 0 => (t.size as usize).max(1),
                _ => 8, // reference type array element = 8-byte handle
            });
        }
        let (p_idx, local_idx) = self.resolve_script_type(cur_prog, type_idx)?;
        let ti = self.programs[p_idx]
            .program
            .type_info(u64::from(local_idx))
            .ok_or_else(|| Error::new(format!("Array element type {type_idx} not found")))?;
        Ok(if (ti.flags & 0x4) != 0 { (ti.size as usize).max(1) } else { 8 })
    }

    fn resolve_script_type(&self, cur_prog: usize, type_idx: u32) -> Result<(usize, u32)> {
        let p = &self.programs[cur_prog];
        if type_idx < p.program.type_count {
            return Ok((cur_prog, type_idx));
        }
        for (slot, imp) in p.program.imports.iter().enumerate().skip(1) {
            if imp.provides_type(u64::from(type_idx)) {
                let tprog = p.import_prog_idx[slot]
                    .ok_or_else(|| Error::new(format!("Missing imported program 0x{:08X}", imp.program_id)))?;
                return Ok((tprog, type_idx - imp.type_start));
            }
        }
        bail!("Cannot resolve type index {type_idx:#x}")
    }

    fn alloc_heap(&mut self, bytes: usize) -> usize {
        let addr = (self.heap_ptr + 15) & !15;
        let end = addr + bytes.max(8);
        self.ensure_mem(end);
        self.mem[addr..end].fill(0);
        self.heap_ptr = end;
        addr
    }

    fn ensure_mem(&mut self, need: usize) {
        if need > self.mem.len() {
            self.mem.resize((need * 2).max(self.mem.len() * 2), 0);
        }
    }

    fn push_u64(&mut self, v: u64) {
        self.write_u64(self.sp, v);
        self.sp += 8;
    }

    fn pop_u64(&mut self) -> u64 {
        self.sp -= 8;
        self.read_u64(self.sp)
    }

    fn pop_n(&mut self, n: usize) -> Vec<u64> {
        let start = self.sp - n * 8;
        let out = (0..n).map(|i| self.read_u64(start + i * 8)).collect();
        self.sp = start;
        out
    }

    pub fn read_u32(&self, addr: usize) -> u32 {
        u32::from_le_bytes(self.mem[addr..addr + 4].try_into().unwrap())
    }

    pub fn read_u64(&self, addr: usize) -> u64 {
        u64::from_le_bytes(self.mem[addr..addr + 8].try_into().unwrap())
    }

    pub fn write_u32(&mut self, addr: usize, v: u32) {
        self.mem[addr..addr + 4].copy_from_slice(&v.to_le_bytes());
    }

    pub fn write_u64(&mut self, addr: usize, v: u64) {
        self.mem[addr..addr + 8].copy_from_slice(&v.to_le_bytes());
    }

    fn read_typed(&self, addr: usize, kind: &str) -> u64 {
        match kind {
            "i8" => (self.mem[addr] as i8 as i32 as u32) as u64,
            "u8" => u64::from(self.mem[addr]),
            "i16" => (i16::from_le_bytes(self.mem[addr..addr + 2].try_into().unwrap()) as i32 as u32) as u64,
            "u16" => u64::from(u16::from_le_bytes(self.mem[addr..addr + 2].try_into().unwrap())),
            "i32" => u64::from(self.read_u32(addr)),
            _ => self.read_u64(addr),
        }
    }

    fn write_typed(&mut self, addr: usize, kind: &str, v: u64) {
        match kind {
            "i8" => self.mem[addr] = v as u8,
            "i16" => self.mem[addr..addr + 2].copy_from_slice(&(v as u16).to_le_bytes()),
            "i32" => self.mem[addr..addr + 4].copy_from_slice(&(v as u32).to_le_bytes()),
            _ => self.mem[addr..addr + 8].copy_from_slice(&v.to_le_bytes()),
        }
    }
}

fn pop_f32x4(vm: &mut Vm) -> [f32; 4] {
    let hi = vm.pop_u64();
    let lo = vm.pop_u64();
    [
        f32::from_bits(lo as u32),
        f32::from_bits((lo >> 32) as u32),
        f32::from_bits(hi as u32),
        f32::from_bits((hi >> 32) as u32),
    ]
}

fn push_f32x4(vm: &mut Vm, v: [f32; 4]) {
    let lo = u64::from(v[0].to_bits()) | (u64::from(v[1].to_bits()) << 32);
    let hi = u64::from(v[2].to_bits()) | (u64::from(v[3].to_bits()) << 32);
    vm.push_u64(lo);
    vm.push_u64(hi);
}

fn eval_cmp(kind: &str, rel: &str, a: u64, b: u64) -> bool {
    match kind {
        "i32" => {
            let (x, y) = (a as i32, b as i32);
            match rel {
                "==" => x == y,
                "!=" => x != y,
                ">" => x > y,
                ">=" => x >= y,
                "<" => x < y,
                "<=" => x <= y,
                _ => false,
            }
        }
        "u32" => {
            let (x, y) = (a as u32, b as u32);
            match rel {
                "==" => x == y,
                "!=" => x != y,
                ">" => x > y,
                ">=" => x >= y,
                "<" => x < y,
                "<=" => x <= y,
                _ => false,
            }
        }
        "i64" => {
            let (x, y) = (a as i64, b as i64);
            match rel {
                "==" => x == y,
                "!=" => x != y,
                ">" => x > y,
                ">=" => x >= y,
                "<" => x < y,
                "<=" => x <= y,
                _ => false,
            }
        }
        "u64" => match rel {
            "==" => a == b,
            "!=" => a != b,
            ">" => a > b,
            ">=" => a >= b,
            "<" => a < b,
            "<=" => a <= b,
            _ => false,
        },
        "f32" => {
            let (x, y) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
            match rel {
                "==" => x == y,
                "!=" => x != y,
                ">" => x > y,
                ">=" => x >= y,
                "<" => x < y,
                "<=" => x <= y,
                _ => false,
            }
        }
        "f64" => {
            let (x, y) = (f64::from_bits(a), f64::from_bits(b));
            match rel {
                "==" => x == y,
                "!=" => x != y,
                ">" => x > y,
                ">=" => x >= y,
                "<" => x < y,
                "<=" => x <= y,
                _ => false,
            }
        }
        _ => false,
    }
}

fn eval_arith(kind: &str, op_str: &str, a: u64, b: u64) -> u64 {
    match kind {
        "i32" => {
            let (x, y) = (a as i32, b as i32);
            let r = match op_str {
                "+" => x.wrapping_add(y),
                "-" => x.wrapping_sub(y),
                "*" => x.wrapping_mul(y),
                "/" => x.wrapping_div(y),
                "%" => x.wrapping_rem(y),
                "<<" => x.wrapping_shl(b as u32),
                ">>" => x.wrapping_shr(b as u32),
                _ => 0,
            };
            u64::from(r as u32)
        }
        "u32" => {
            let (x, y) = (a as u32, b as u32);
            let r = match op_str {
                "/" => x / y,
                "%" => x % y,
                "&" => x & y,
                "|" => x | y,
                "^" => x ^ y,
                ">>" => x.wrapping_shr(b as u32),
                _ => 0,
            };
            u64::from(r)
        }
        "i64" => {
            let (x, y) = (a as i64, b as i64);
            let r = match op_str {
                "+" => x.wrapping_add(y),
                "-" => x.wrapping_sub(y),
                "*" => x.wrapping_mul(y),
                "/" => x.wrapping_div(y),
                "%" => x.wrapping_rem(y),
                "<<" => x.wrapping_shl(b as u32),
                ">>" => x.wrapping_shr(b as u32),
                _ => 0,
            };
            r as u64
        }
        "u64" => match op_str {
            "/" => a / b,
            "%" => a % b,
            "&" => a & b,
            "|" => a | b,
            "^" => a ^ b,
            ">>" => a.wrapping_shr(b as u32),
            _ => 0,
        },
        "f32" => {
            let (x, y) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
            let r = match op_str {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => x / y,
                _ => 0.0,
            };
            u64::from(r.to_bits())
        }
        "f64" => {
            let (x, y) = (f64::from_bits(a), f64::from_bits(b));
            let r = match op_str {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => x / y,
                _ => 0.0,
            };
            r.to_bits()
        }
        _ => 0,
    }
}

fn eval_conv(opcode: u16, a: u64) -> u64 {
    match opcode {
        0x155 | 0x156 => u64::from((a as u8 as i8 as i32) as u32),
        0x157 | 0x158 => u64::from(a as u8),
        0x159 | 0x15a => u64::from((a as u16 as i16 as i32) as u32),
        0x15b | 0x15c => u64::from(a as u16),
        0x15e => u64::from((f32::from_bits(a as u32) as i32) as u32),
        0x15f => u64::from((f64::from_bits(a) as i32) as u32),
        0x161 => (a as i32 as i64) as u64,
        0x162 => (f32::from_bits(a as u32) as i64) as u64,
        0x163 => (f64::from_bits(a) as i64) as u64,
        0x164 => u64::from(a as u32),
        0x165 => u64::from(((a as i32) as f32).to_bits()),
        0x166 => u64::from(((a as u32) as f32).to_bits()),
        0x167 => u64::from(((a as i64) as f32).to_bits()),
        0x168 => u64::from((a as f32).to_bits()),
        0x169 => u64::from((f64::from_bits(a) as f32).to_bits()),
        0x16a => ((a as i32) as f64).to_bits(),
        0x16b => ((a as u32) as f64).to_bits(),
        0x16c => ((a as i64) as f64).to_bits(),
        0x16d => (a as f64).to_bits(),
        0x16e => (f32::from_bits(a as u32) as f64).to_bits(),
        _ => a,
    }
}
