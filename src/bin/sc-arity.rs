//! Prove virtual-call return counts by corpus-wide stack balance and write the reviewed asset.
//!
//! Every program is listed in raw mode with the embedded table disabled, so the result depends
//! only on the scripts. See `docs/virtual-signatures.md` for the proof standard.

use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use clap::Parser;
use rayon::prelude::*;

use scout::builtins;
use scout::driver;
use scout::error::{Error, Result};
use scout::lower::stack_depth::{self, Evidence, Proof, Rejection, Status};
use scout::lower::{Emitter, ListingOptions};
use scout::program::Program;
use scout::roles::ImplementationCensus;
use scout::symbols::{Dependencies, Symbols};
use scout::virtual_signatures::{Key, Table};

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Script payloads, or directories of them; all are linked so every signature resolves.
    #[arg(required = true)]
    scripts: Vec<PathBuf>,

    /// Game executable: enables the executable-gated builtin signatures, as when translating.
    #[arg(long, value_name = "PATH")]
    exe: Option<PathBuf>,

    /// Output TSV (the decompiler embeds `assets/virtual-signatures.tsv`).
    #[arg(short, long, default_value = "virtual-signatures.tsv")]
    output: PathBuf,

    /// Also write every identity, accepted or not, with its evidence and the reason.
    #[arg(long, value_name = "PATH")]
    report: Option<PathBuf>,

    /// Check the embedded table instead of regenerating it: list the corpus with the table
    /// applied and fail if any function then violates the height model. Writes nothing.
    #[arg(long)]
    check: bool,

    /// A balance proof without confirming script implementations must be supported by equations
    /// in at least this many distinct functions.
    #[arg(long, default_value_t = 2)]
    min_functions: usize,
}

/// Model checks on functions that contain no unknown virtual call.
#[derive(Clone, Copy, Debug, Default)]
struct Baseline {
    functions: usize,
    complete: usize,
    partial: usize,
    violations: usize,
    exits: usize,
    joins: usize,
}

struct Observed {
    baseline: Baseline,
    /// Evidence of functions that reach an unknown virtual call, with (program, function PC).
    evidence: Vec<((u32, u32), Evidence)>,
    sites: Vec<Key>,
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-arity: {error}");
            ExitCode::from(2)
        }
    }
}

fn run(cli: &Cli) -> Result<()> {
    let mut programs = Vec::new();
    for path in &cli.scripts {
        let files = if path.is_dir() { driver::find_programs(path)? } else { vec![path.clone()] };
        for file in files {
            programs.push(Arc::new(driver::load_program(&file)?));
        }
    }
    let mut symbols = Symbols::default();
    if !cli.check {
        // Regenerate from the scripts alone; never bootstrap from a previous table.
        symbols.proven_virtuals = Table::default();
    }
    let mut dependencies = Dependencies::new();
    driver::link(&mut symbols, &mut dependencies, &programs)?;
    if let Some(exe) = &cli.exe {
        driver::resolve_native_hashes(&mut symbols, exe, &programs)?;
    }

    let observed: Vec<Observed> =
        programs.par_iter().map(|program| observe(program, &symbols, &dependencies)).collect::<Result<_>>()?;
    let mut baseline = Baseline::default();
    let mut sites: BTreeMap<Key, usize> = BTreeMap::new();
    let mut evidence = Vec::new();
    for program in observed {
        baseline.functions += program.baseline.functions;
        baseline.complete += program.baseline.complete;
        baseline.partial += program.baseline.partial;
        baseline.violations += program.baseline.violations;
        baseline.exits += program.baseline.exits;
        baseline.joins += program.baseline.joins;
        for key in program.sites {
            *sites.entry(key).or_default() += 1;
        }
        evidence.extend(program.evidence);
    }
    let violations = evidence.iter().filter(|(_, e)| e.status == Status::Violation).count();
    let mut solution = stack_depth::solve(evidence.iter().map(|(_, e)| e));

    // Builtin receiver types: the executable-verified method records of the type and its
    // ancestors can decide a call by its argument count alone (`builtins::hierarchy_returns`).
    // The rule is used only if it never disagrees with a balance proof of the same identity and
    // agrees at least `MIN_BUILTIN_AGREEMENTS` times; then it enters the solve as one more
    // equation, so every balance equation still has to hold with it.
    let builtin_rule = |key: &Key| {
        (0x8000_0000..=0x8000_00FF)
            .contains(&key.type_hash)
            .then(|| builtins::hierarchy_returns(&symbols.builtins, key.type_hash & 0xFF, key.arguments.into()))
            .flatten()
    };
    let mut builtin_agrees = 0usize;
    let mut builtin_disagrees = 0usize;
    for (key, proof) in &solution.proven {
        match builtin_rule(key) {
            Some(returns) if returns == proof.returns => builtin_agrees += 1,
            Some(_) => builtin_disagrees += 1,
            None => {}
        }
    }
    let mut seeded: BTreeMap<Key, u64> = BTreeMap::new();
    if builtin_disagrees == 0 && builtin_agrees >= MIN_BUILTIN_AGREEMENTS {
        for key in sites.keys().filter(|key| !solution.proven.contains_key(key)) {
            if let Some(returns) = builtin_rule(key) {
                seeded.insert(*key, returns);
            }
        }
    }
    if !seeded.is_empty() {
        let seeds: Vec<Evidence> = seeded.iter().map(|(key, returns)| Evidence::external(*key, *returns)).collect();
        solution = stack_depth::solve(evidence.iter().map(|(_, e)| e).chain(seeds.iter()));
    }

    // The implementation rule is used on its own only if, wherever a balance proof also
    // exists, the two never disagree. Otherwise it is disabled and reported.
    let mut rule_agrees = 0usize;
    let mut rule_disagrees = Vec::new();
    let censuses: BTreeMap<Key, ImplementationCensus> =
        sites.keys().map(|key| (*key, census(&symbols, *key))).collect();
    for (key, proof) in &solution.proven {
        if let Some(returns) = unanimous_implementations(&censuses[key], *key) {
            if returns == proof.returns {
                rule_agrees += 1;
            } else {
                rule_disagrees.push(*key);
            }
        }
    }
    let rule_valid = rule_disagrees.is_empty() && rule_agrees >= 100;

    let mut rows = Vec::new();
    let mut accepted: BTreeMap<&'static str, (usize, usize)> = BTreeMap::new();
    for (key, count) in &sites {
        let census = censuses[key].clone();
        let proof = solution.proven.get(key);
        let mut verdict = verdict(proof, solution.rejected.get(key), &census, *key, cli.min_functions, rule_valid);
        if let (Some(returns), Some(proof)) = (seeded.get(key), proof) {
            // Seeded identities are accepted on the method records; a conflicting balance
            // equation would have rejected them in the solve above.
            if proof.returns == *returns {
                verdict = Ok(("builtin-methods", *returns));
            }
        }
        if let Ok((kind, _)) = &verdict {
            let entry = accepted.entry(kind).or_default();
            entry.0 += 1;
            entry.1 += count;
        }
        rows.push((*key, *count, proof.cloned(), census, verdict));
    }

    let summary = Summary {
        programs: programs.len(),
        baseline,
        reaching: evidence.len(),
        excluded: violations,
        identities: sites.len(),
        sites: sites.values().sum(),
        rule_agrees,
        rule_disagrees: rule_disagrees.len(),
        builtin_agrees,
        builtin_disagrees,
        builtin_seeded: seeded.len(),
    };
    if cli.check {
        for line in summary.lines() {
            eprintln!("{line}");
        }
        eprintln!("embedded table: {} identities", symbols.proven_virtuals.len());
        if summary.baseline.violations > 0 || summary.excluded > 0 {
            return Err(Error::new("the embedded table leaves functions that violate the height model"));
        }
        return Ok(());
    }
    write_table(&cli.output, &rows, &summary)?;
    if let Some(path) = &cli.report {
        write_report(path, &rows)?;
    }
    for line in summary.lines() {
        eprintln!("{line}");
    }
    for (kind, (identities, sites)) in &accepted {
        eprintln!("accepted {identities} identities at {sites} sites: {kind}");
    }
    eprintln!("wrote {}", cli.output.display());
    Ok(())
}

struct Summary {
    programs: usize,
    baseline: Baseline,
    reaching: usize,
    excluded: usize,
    identities: usize,
    sites: usize,
    rule_agrees: usize,
    rule_disagrees: usize,
    builtin_agrees: usize,
    builtin_disagrees: usize,
    builtin_seeded: usize,
}

/// Agreements with balance proofs required before the builtin method-record rule is used.
const MIN_BUILTIN_AGREEMENTS: usize = 5;

impl Summary {
    fn lines(&self) -> Vec<String> {
        let b = &self.baseline;
        vec![
            format!("Corpus: {} programs.", self.programs),
            format!(
                "Height model on the {} functions without an unknown virtual call: {} fully analyzed, {} partly (a path reaches another unresolved instruction), {} violations; {} exits and {} joins checked.",
                b.functions, b.complete, b.partial, b.violations, b.exits, b.joins
            ),
            format!(
                "{} functions reach an unknown virtual call ({} excluded as model violations): {} call identities at {} sites.",
                self.reaching, self.excluded, self.identities, self.sites
            ),
            format!(
                "Implementation rule against balance proofs of the same identity: {} agree, {} disagree.",
                self.rule_agrees, self.rule_disagrees
            ),
            format!(
                "Builtin method-record rule against balance proofs of the same identity: {} agree, {} disagree; {} further identities seeded from it.",
                self.builtin_agrees, self.builtin_disagrees, self.builtin_seeded
            ),
        ]
    }
}

fn observe(program: &Program, symbols: &Symbols, dependencies: &Dependencies) -> Result<Observed> {
    let instructions = program.instructions()?;
    let mut emitter = Emitter::new(program, symbols, dependencies);
    let mut out = Vec::new();
    emitter.listing(&instructions, &mut out, ListingOptions { raw: true, ..ListingOptions::default() })?;
    let unknown: HashMap<u32, Key> = emitter.unknown_virtuals().iter().copied().collect();
    let sites = emitter.unknown_virtuals().iter().map(|(_, key)| *key).collect();
    let text = String::from_utf8(out).map_err(|e| Error::new(format!("listing is not UTF-8: {e}")))?;
    let mut baseline = Baseline::default();
    let mut evidence = Vec::new();
    for (pc, lines) in stack_depth::functions(&text) {
        let result = stack_depth::analyze(&lines, &unknown);
        if result.keys.is_empty() && !lines.iter().any(|line| unknown_marker(line, &unknown)) {
            baseline.functions += 1;
            baseline.exits += result.exits;
            baseline.joins += result.joins;
            match result.status {
                Status::Complete => baseline.complete += 1,
                Status::Partial => baseline.partial += 1,
                Status::Violation => {
                    baseline.violations += 1;
                    // Name the function: a violation means a lowering or signature is wrong.
                    eprintln!("height model violation: program {:08X} function {pc:06X}", program.identifier);
                }
            }
        } else {
            evidence.push(((program.identifier, pc), result));
        }
    }
    Ok(Observed { baseline, evidence, sites })
}

fn unknown_marker(line: &str, unknown: &HashMap<u32, Key>) -> bool {
    line.trim()
        .strip_prefix("Unresolved(0x")
        .and_then(|rest| u32::from_str_radix(rest.split_once('U')?.0, 16).ok())
        .is_some_and(|pc| unknown.contains_key(&pc))
}

/// Script implementations of the slot over every linked declaration of the type.
fn census(symbols: &Symbols, key: Key) -> ImplementationCensus {
    let mut total = ImplementationCensus::default();
    for declared in symbols.roles.types_named(key.type_hash) {
        let census = symbols.roles.implementation_census(declared, key.slot, &symbols.scripts);
        for (signature, count) in census.signatures {
            *total.signatures.entry(signature).or_default() += count;
        }
        total.flagged += census.flagged;
        total.abstract_methods += census.abstract_methods;
        total.builtin += census.builtin;
        total.missing += census.missing;
        total.unsigned += census.unsigned;
    }
    total
}

/// The return count every bytecode implementation of the slot agrees on, when the census is
/// usable on its own: at least two implementations, all with the call's argument count and one
/// return count, and none whose signature is unknown or native.
fn unanimous_implementations(census: &ImplementationCensus, key: Key) -> Option<u64> {
    let mut signatures = census.signatures.iter();
    let (&(arguments, returns), &count) = signatures.next()?;
    (signatures.next().is_none()
        && arguments == u64::from(key.arguments)
        && count >= 2
        && census.unsigned == 0
        && census.builtin == 0)
        .then_some(returns)
}

/// The acceptance rule. `Ok` carries the evidence kind written to the table and the count.
fn verdict(
    proof: Option<&Proof>,
    rejection: Option<&Rejection>,
    census: &ImplementationCensus,
    key: Key,
    min_functions: usize,
    rule_valid: bool,
) -> std::result::Result<(&'static str, u64), String> {
    let implementations: usize = census.signatures.values().sum();
    let Some(proof) = proof else {
        if matches!(rejection, Some(Rejection::Conflict)) {
            return Err("balance equations conflict".into());
        }
        return match unanimous_implementations(census, key) {
            Some(returns) if rule_valid => Ok(("implementations", returns)),
            Some(_) => Err("no balance equation determines it; implementation rule not validated".into()),
            None if implementations > 0 => {
                Err("no balance equation determines it; implementations are not usable alone".into())
            }
            None => Err("no balance equation determines it; no script implementation".into()),
        };
    };
    // Script implementations, when the corpus has any, must not contradict the balance proof.
    let agreeing = census.signatures.get(&(u64::from(key.arguments), proof.returns)).copied().unwrap_or(0);
    if agreeing != implementations {
        return Err(format!("{} of {implementations} script implementations disagree", implementations - agreeing));
    }
    if implementations > 0 {
        return Ok(("balance+implementations", proof.returns));
    }
    if proof.supporting_functions >= min_functions {
        return Ok(("balance", proof.returns));
    }
    Err(format!("balance proof rests on {} function(s); needs {min_functions}", proof.supporting_functions))
}

type Row = (Key, usize, Option<Proof>, ImplementationCensus, std::result::Result<(&'static str, u64), String>);

fn write_table(path: &PathBuf, rows: &[Row], summary: &Summary) -> Result<()> {
    let file = File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    let mut out = BufWriter::new(file);
    writeln!(out, "# Virtual/interface call return counts proven over a script corpus.")?;
    writeln!(out, "# Generated by sc-arity; see docs/virtual-signatures.md. Do not edit by hand.")?;
    for line in summary.lines() {
        writeln!(out, "# {line}")?;
    }
    writeln!(
        out,
        "# type_hash\tslot\targc\treturns\tevidence\tsites\tdirect_equations\tdirect_functions\tdirect_exits\tsupporting_equations\tsupporting_functions\tverified_functions\tagreeing_implementations"
    )?;
    for (key, sites, proof, census, verdict) in rows {
        let Ok((kind, returns)) = verdict else { continue };
        let agreeing = census.signatures.get(&(u64::from(key.arguments), *returns)).copied().unwrap_or(0);
        let proof = proof.clone().unwrap_or_default();
        writeln!(
            out,
            "0x{:016X}\t{}\t{}\t{returns}\t{kind}\t{sites}\t{}\t{}\t{}\t{}\t{}\t{}\t{agreeing}",
            key.type_hash,
            key.slot,
            key.arguments,
            proof.direct_equations,
            proof.direct_functions,
            proof.direct_exits,
            proof.supporting_equations,
            proof.supporting_functions,
            proof.verified_functions
        )?;
    }
    out.flush()?;
    Ok(())
}

fn write_report(path: &PathBuf, rows: &[Row]) -> Result<()> {
    let file = File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    let mut out = BufWriter::new(file);
    writeln!(
        out,
        "# type_hash\tslot\targc\tsites\tverdict\treturns\tdirect_equations\tdirect_functions\tdirect_exits\tsupporting_equations\tsupporting_functions\tverified_functions\timplementations\tflagged\tabstract\tbuiltin\tmissing\tunsigned"
    )?;
    for (key, sites, proof, census, verdict) in rows {
        let verdict = match verdict {
            Ok((kind, _)) => format!("accepted: {kind}"),
            Err(reason) => format!("rejected: {reason}"),
        };
        let proof_columns = match proof {
            Some(p) => format!(
                "{}\t{}\t{}\t{}\t{}\t{}\t{}",
                p.returns,
                p.direct_equations,
                p.direct_functions,
                p.direct_exits,
                p.supporting_equations,
                p.supporting_functions,
                p.verified_functions
            ),
            None => "-\t0\t0\t0\t0\t0\t0".into(),
        };
        let implementations: Vec<String> =
            census.signatures.iter().map(|((args, returns), count)| format!("{count}x({args}->{returns})")).collect();
        writeln!(
            out,
            "0x{:016X}\t{}\t{}\t{sites}\t{verdict}\t{proof_columns}\t{}\t{}\t{}\t{}\t{}\t{}",
            key.type_hash,
            key.slot,
            key.arguments,
            if implementations.is_empty() { "-".into() } else { implementations.join(",") },
            census.flagged,
            census.abstract_methods,
            census.builtin,
            census.missing,
            census.unsigned
        )?;
    }
    out.flush()?;
    Ok(())
}
