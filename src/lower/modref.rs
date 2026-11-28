//! Interprocedural Mod/Ref summaries of script callees (docs/modref.md).
//!
//! `stack_sroa` and `frame_sroa` refuse a function as soon as an address reaches a script call,
//! because an unknown callee may read or write anything it can reach from that address. Most
//! callees do far less: they load or store a few bytes through the pointer and return. A callee's
//! *summary* states that for each parameter: `Use::Bounded { lo, hi, reads, writes }` when every
//! use of the pointer the caller passed is a typed load, typed store or literal-size block
//! operation inside `[lo, hi)`, or a pass to another callee whose own summary bounds it; the
//! pointer is never stored to memory that outlives the call, returned, compared, used in
//! arithmetic or handed to a consumer that is not followed.
//!
//! A summary is computed from the callee's bytecode: the callee is lowered to the same flat
//! statement form the cell passes work on, and the `stack_sroa` dataflow runs on it in summary
//! mode with each parameter seeded as a pointer of its own (see `stack_sroa::summarize`).
//! Recursion and unavailable programs give no summary; every refusal of the dataflow makes all
//! parameters `Unbounded`. Summaries are cached per linked program set in `Symbols`.
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

pub use super::stack_sroa::Use;
use super::stack_sroa::{self, Callees};
use super::Emitter;
use crate::analysis::{self, Signature};
use crate::instruction::Instruction;
use crate::program::Program;
use crate::symbols::{Dependencies, Symbols};

/// Callee chains deeper than this are not followed.
const MAX_DEPTH: usize = 24;

/// Decoded form of one linked program, shared by every summary of its functions.
struct Prepared {
    instructions: Vec<Instruction>,
    starts: Arc<HashSet<u32>>,
    signatures: Arc<HashMap<u32, Signature>>,
    /// Entry PC -> instruction range of the function body.
    bodies: HashMap<u32, (usize, usize)>,
}

/// Summaries and decoded programs of one linked program set.
#[derive(Default)]
pub struct Cache {
    summaries: Mutex<HashMap<(u32, u32), Arc<Vec<Use>>>>,
    programs: Mutex<HashMap<u32, Option<Arc<Prepared>>>>,
}

impl std::fmt::Debug for Cache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("modref::Cache")
    }
}

impl Clone for Cache {
    /// A cloned symbol table may be linked differently: it starts without summaries.
    fn clone(&self) -> Self {
        Cache::default()
    }
}

thread_local! {
    /// Functions whose summary is being computed on this thread, innermost last.
    static ACTIVE: RefCell<Vec<(u32, u32)>> = const { RefCell::new(Vec::new()) };
}

fn prepared(cache: &Cache, program: &Program) -> Option<Arc<Prepared>> {
    if let Some(known) = cache.programs.lock().unwrap().get(&program.identifier) {
        return known.clone();
    }
    let built = program.instructions().ok().map(|instructions| {
        let starts = analysis::entry_points(program, &instructions);
        let signatures = analysis::signatures(&instructions, &starts);
        let base = instructions.as_ptr() as usize;
        let size = std::mem::size_of::<Instruction>().max(1);
        let bodies = analysis::bodies(&instructions, &starts)
            .into_iter()
            .filter(|body| !body.is_empty() && crate::op::is_enter(body[0].opcode))
            .map(|body| {
                let first = (body.as_ptr() as usize - base) / size;
                (body[0].pc, (first, first + body.len()))
            })
            .collect();
        Arc::new(Prepared { instructions, starts: Arc::new(starts), signatures: Arc::new(signatures), bodies })
    });
    cache.programs.lock().unwrap().entry(program.identifier).or_insert(built).clone()
}

/// The summary of the function at `pc` of program `identifier`, one `Use` per parameter.
/// `None`: the program is not linked, `pc` is not a function entry, or the function is being
/// summarized further up this call chain (recursion).
pub(crate) fn summary(
    symbols: &Symbols,
    dependencies: &Dependencies,
    current: &Program,
    identifier: u32,
    pc: u32,
) -> Option<Arc<Vec<Use>>> {
    let cache = &symbols.modref;
    if let Some(known) = cache.summaries.lock().unwrap().get(&(identifier, pc)) {
        return Some(Arc::clone(known));
    }
    let blocked = ACTIVE.with(|active| {
        let active = active.borrow();
        active.len() >= MAX_DEPTH || active.contains(&(identifier, pc))
    });
    if blocked {
        return None;
    }
    let program: &Program = match dependencies.get(&identifier) {
        Some(program) => program,
        None if identifier == current.identifier => current,
        None => return None,
    };
    let prepared = prepared(cache, program)?;
    let &(first, end) = prepared.bodies.get(&pc)?;
    ACTIVE.with(|active| active.borrow_mut().push((identifier, pc)));
    let mut emitter = Emitter::new(program, symbols, dependencies);
    let (lines, parameters) =
        emitter.flat_function(&prepared.instructions[first..end], &prepared.starts, &prepared.signatures);
    let effects = emitter.native_output_effects();
    let empty_names = HashMap::new();
    let native_names = emitter.native_modref_names();
    let oracle = Oracle::new(
        program,
        symbols,
        dependencies,
        &empty_names,
        &native_names,
        &emitter.helpers.boxed_type_sizes,
    );
    let uses = stack_sroa::summarize(&lines, &parameters, &effects, Some(&oracle));
    ACTIVE.with(|active| active.borrow_mut().pop());
    if std::env::var("SC_MODREF_DUMP").is_ok_and(|wanted| wanted == format!("{identifier:08X}:{pc:06X}")) {
        eprintln!("modref-dump\t{identifier:08X}\t{pc:06X}\t{uses:?}\n{}", lines.join("\n"));
    }
    if std::env::var_os("SC_MODREF_STATS").is_some() {
        eprintln!("modref\t{identifier:08X}\t{pc:06X}\t{uses:?}");
    }
    let uses = Arc::new(uses);
    cache.summaries.lock().unwrap().insert((identifier, pc), Arc::clone(&uses));
    Some(uses)
}

/// `Callees` for one listing: script calls by identity, local calls by emitted name.
pub(super) struct Oracle<'a> {
    program: &'a Program,
    symbols: &'a Symbols,
    dependencies: &'a Dependencies,
    /// Emitted function name -> entry PC, for direct calls inside the listing.
    local_names: &'a HashMap<String, u32>,
    /// `Natives.Name` -> verified Mod/Ref summary, for the native wrappers the listing has emitted.
    natives: &'a HashMap<String, Arc<Vec<Use>>>,
    /// `box_from_address<Name>` -> unambiguous payload byte size from the program/imported type table.
    boxed_type_sizes: &'a HashMap<String, Option<i64>>,
    assumptions: stack_sroa::Assumptions,
}

impl<'a> Oracle<'a> {
    pub(super) fn new(
        program: &'a Program,
        symbols: &'a Symbols,
        dependencies: &'a Dependencies,
        local_names: &'a HashMap<String, u32>,
        natives: &'a HashMap<String, Arc<Vec<Use>>>,
        boxed_type_sizes: &'a HashMap<String, Option<i64>>,
    ) -> Self {
        Oracle {
            program,
            symbols,
            dependencies,
            local_names,
            natives,
            boxed_type_sizes,
            assumptions: Default::default(),
        }
    }

    /// Opt-in assumptions for rewriting the listing itself; summaries never use them.
    pub(super) fn assuming(mut self, assumptions: stack_sroa::Assumptions) -> Self {
        self.assumptions = assumptions;
        self
    }
}

impl Callees for Oracle<'_> {
    fn script(&self, program: u32, pc: u32, arguments: usize) -> Option<Arc<Vec<Use>>> {
        summary(self.symbols, self.dependencies, self.program, program, pc).filter(|uses| uses.len() == arguments)
    }

    fn local(&self, name: &str, arguments: usize) -> Option<Arc<Vec<Use>>> {
        let pc = *self.local_names.get(name)?;
        self.script(self.program.identifier, pc, arguments)
    }

    fn native(&self, name: &str, arguments: usize) -> Option<Arc<Vec<Use>>> {
        self.natives.get(name).filter(|uses| uses.len() == arguments).cloned()
    }

    fn builtin(&self, ty: u64, method: u64, arguments: usize) -> Option<Arc<Vec<Use>>> {
        self.symbols
            .builtin_modref
            .get(&(ty, method))
            .filter(|entry| entry.arguments == arguments)
            .map(|entry| Arc::clone(&entry.uses))
    }

    fn type_size(&self, name: &str) -> Option<i64> {
        self.boxed_type_sizes.get(name).copied().flatten()
    }

    fn assumptions(&self) -> stack_sroa::Assumptions {
        self.assumptions
    }
}

#[cfg(test)]
mod tests;
