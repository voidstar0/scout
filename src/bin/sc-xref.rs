//! Cross-reference hash constants: for each pushed hash-like constant, where its value goes.

use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use clap::Parser;
use rayon::prelude::*;

use scout::analysis;
use scout::driver;
use scout::error::{Error, Result};
use scout::unhash;
use scout::instruction::Instruction;
use scout::natives;
use scout::program::Program;
use scout::rpf::pe::PeImage;
use scout::symbols::{Dependencies, Symbols};
use scout::xref::{Context, QualifiedSite};

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Script payloads, or directories of them; all are linked so cross-script calls resolve.
    #[arg(required = true)]
    scripts: Vec<PathBuf>,

    /// Game executable, to turn native wrapper RVAs into native hashes.
    #[arg(long, value_name = "PATH")]
    exe: PathBuf,

    /// Also write native wrapper RVA, native hash and call count to this TSV.
    #[arg(long, value_name = "PATH")]
    natives_out: Option<PathBuf>,

    /// Output TSV: hash, total pushes, site, count, example program and PC.
    #[arg(short, long, default_value = "xrefs.tsv")]
    output: PathBuf,
}

/// One traced use: a constant, where it went, and the program and PC of its push.
struct Use {
    hash: u32,
    site: QualifiedSite,
    location: (u32, u32),
}

/// A site's count and one place it occurs.
struct SiteUse {
    count: usize,
    example: (u32, u32),
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-xref: {error}");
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
    let decoded: Vec<Vec<Instruction>> = programs.par_iter().map(|p| p.instructions()).collect::<Result<_>>()?;
    let mut symbols = Symbols::default();
    let mut dependencies = Dependencies::new();
    for (program, instructions) in programs.iter().zip(&decoded) {
        symbols.add_program(program, instructions);
        dependencies.insert(program.identifier, Arc::clone(program));
    }
    let native_hashes = resolve_natives(&cli.exe, &decoded)?;
    if let Some(path) = &cli.natives_out {
        write_natives(path, &native_hashes, &decoded)?;
    }
    let targets = unhash::script_constants(decoded.iter().map(Vec::as_slice));
    eprintln!(
        "{} programs, {} natives resolved, {} hash-like constants",
        programs.len(),
        native_hashes.len(),
        targets.len()
    );

    let per_program: Vec<Vec<Use>> = programs
        .par_iter()
        .zip(&decoded)
        .map(|(program, instructions)| {
            trace_program(program, instructions, &symbols, &dependencies, &native_hashes, &targets)
        })
        .collect();

    let mut table: HashMap<u32, BTreeMap<QualifiedSite, SiteUse>> = HashMap::new();
    let mut traced = 0usize;
    for Use { hash, site, location } in per_program.into_iter().flatten() {
        traced += 1;
        table.entry(hash).or_default().entry(site).or_insert(SiteUse { count: 0, example: location }).count += 1;
    }
    write_table(&cli.output, &table, &targets)?;
    eprintln!("{traced} uses traced for {} constants; wrote {}", table.len(), cli.output.display());
    Ok(())
}

/// Native wrapper RVA → native hash, for every wrapper the scripts call.
fn resolve_natives(exe: &std::path::Path, programs: &[Vec<Instruction>]) -> Result<HashMap<u64, u64>> {
    let data = std::fs::read(exe).map_err(|e| Error::new(format!("{}: {e}", exe.display())))?;
    let pe = PeImage::parse(data)?;
    let mut rvas: Vec<u64> =
        programs.iter().flatten().filter(|i| i.opcode == scout::op::CALL_NATIVE).map(|i| i.u(0, 4)).collect();
    rvas.sort_unstable();
    rvas.dedup();
    Ok(rvas.into_iter().filter_map(|rva| Some((rva, natives::wrapper_hash(&pe, rva as u32)?))).collect())
}

fn write_natives(path: &PathBuf, hashes: &HashMap<u64, u64>, programs: &[Vec<Instruction>]) -> Result<()> {
    let mut calls: HashMap<u64, usize> = HashMap::new();
    for ins in programs.iter().flatten().filter(|i| i.opcode == scout::op::CALL_NATIVE) {
        *calls.entry(ins.u(0, 4)).or_default() += 1;
    }
    let mut rows: Vec<_> = calls.into_iter().collect();
    rows.sort_by_key(|&(rva, count)| (std::cmp::Reverse(count), rva));
    let file = File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    let mut out = BufWriter::new(file);
    writeln!(out, "# wrapper_rva\tnative_hash\tcalls")?;
    for (rva, count) in rows {
        let hash = hashes.get(&rva).map_or_else(|| "?".to_string(), |h| format!("0x{h:016X}"));
        writeln!(out, "0x{rva:08X}\t{hash}\t{count}")?;
    }
    out.flush()?;
    Ok(())
}

fn trace_program(
    program: &Program,
    instructions: &[Instruction],
    symbols: &Symbols,
    dependencies: &Dependencies,
    native_hashes: &HashMap<u64, u64>,
    targets: &HashMap<u32, usize>,
) -> Vec<Use> {
    let starts = analysis::entry_points(program, instructions);
    let local_signatures = analysis::signatures(instructions, &starts);
    let context = Context { program, symbols, dependencies, local_signatures: &local_signatures, native_hashes };
    let mut out = Vec::new();
    for body in analysis::bodies(instructions, &starts) {
        let function = (program.identifier, body[0].pc);
        for (index, ins) in body.iter().enumerate() {
            let values: Vec<u32> = match ins.opcode {
                0x2e | 0x2f => vec![ins.u_from(0) as u32],
                0x32 => (0..4).map(|i| ins.u(4 * i, 4) as u32).collect(),
                _ => continue,
            };
            for value in values.into_iter().filter(|v| targets.contains_key(v)) {
                for site in context.trace(body, index, value) {
                    let site = site.qualified(function);
                    out.push(Use { hash: value, site, location: (program.identifier, ins.pc) });
                }
            }
        }
    }
    out
}

fn write_table(
    path: &PathBuf,
    table: &HashMap<u32, BTreeMap<QualifiedSite, SiteUse>>,
    targets: &HashMap<u32, usize>,
) -> Result<()> {
    let file = File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    let mut out = BufWriter::new(file);
    writeln!(out, "# hash\tpushes\tsite\tcount\texample_program\texample_pc")?;
    let mut hashes: Vec<_> = table.keys().copied().collect();
    hashes.sort_by_key(|h| (std::cmp::Reverse(targets[h]), *h));
    for hash in hashes {
        for (site, usage) in &table[&hash] {
            let (program, pc) = usage.example;
            writeln!(out, "0x{hash:08X}\t{}\t{site}\t{}\t0x{program:08X}\t0x{pc:06X}", targets[&hash], usage.count)?;
        }
    }
    out.flush()?;
    Ok(())
}
