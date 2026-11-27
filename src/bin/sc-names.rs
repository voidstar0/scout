//! Merge hash-name lists from different methods into one map, keeping each name's provenance.
//!
//! Sources, in priority order:
//! - `harvested`: strings found in game data whose hash matches (sc-unhash);
//! - `analysis`: names guessed while studying the code, verified by hash;
//! - `dictionary`: names generated from namespace patterns and wordlists, verified by hash
//!   (sc-hash-search);
//! - `inferred`: role labels (starting with `?`) from code analysis, *not* verified by hash.
//!
//! A hash named by several verified sources keeps the highest-priority name; disagreements
//! (two different strings with the same hash) are reported.

use std::collections::{BTreeMap, HashMap};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;

use scout::error::{Error, Result};
use scout::names::joaat;

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Harvested names (sc-unhash output); repeatable.
    #[arg(long, value_name = "PATH")]
    harvested: Vec<PathBuf>,

    /// Hash-verified names from code analysis; repeatable.
    #[arg(long, value_name = "PATH")]
    analysis: Vec<PathBuf>,

    /// Hash-verified names from dictionary guessing (sc-hash-search output); repeatable.
    #[arg(long, value_name = "PATH")]
    dictionary: Vec<PathBuf>,

    /// Unverified role labels from code analysis (names starting with `?`); repeatable.
    #[arg(long, value_name = "PATH")]
    inferred: Vec<PathBuf>,

    /// Use counts (`sc-unhash --targets-out`), to sort the map and report coverage.
    #[arg(long, value_name = "PATH")]
    targets: Option<PathBuf>,

    /// Output map: hash, name, source, confidence, detail.
    #[arg(short, long, default_value = "names-all.tsv")]
    output: PathBuf,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Source {
    Harvested,
    Analysis,
    Dictionary,
    Inferred,
}

impl Source {
    fn label(self) -> &'static str {
        match self {
            Source::Harvested => "harvested",
            Source::Analysis => "analysis",
            Source::Dictionary => "dictionary",
            Source::Inferred => "inferred",
        }
    }

    fn is_verified(self) -> bool {
        self != Source::Inferred
    }
}

#[derive(Clone, Debug)]
struct Entry {
    name: String,
    source: Source,
    confidence: String,
    detail: String,
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-names: {error}");
            ExitCode::from(2)
        }
    }
}

fn rows(path: &Path) -> Result<Vec<Vec<String>>> {
    let text = fs::read_to_string(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    Ok(text
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split('\t').map(str::to_string).collect())
        .collect())
}

fn parse_hash(text: &str) -> Option<u32> {
    u32::from_str_radix(text.trim().trim_start_matches("0x").trim_start_matches("0X"), 16).ok()
}

/// Read one list. Columns: hash, name, then source-specific ones (see each tool's header).
fn load(path: &Path, source: Source, entries: &mut Vec<(u32, Entry)>, problems: &mut Vec<String>) -> Result<()> {
    for columns in rows(path)? {
        let (Some(hash), Some(name)) = (columns.first().and_then(|h| parse_hash(h)), columns.get(1)) else {
            continue;
        };
        let column = |i: usize| columns.get(i).cloned().unwrap_or_default();
        let (confidence, detail) = match source {
            Source::Harvested => (column(4), column(5)),
            Source::Analysis => (column(5), format!("{} via {}", column(3), column(4))),
            Source::Dictionary => (column(3), format!("{} in {}", column(5), column(6))),
            Source::Inferred => (column(4), format!("{}: {}", column(3), column(5))),
        };
        if source.is_verified() && joaat(name.as_bytes()) != hash {
            problems.push(format!("{}: {name} does not hash to 0x{hash:08X}; skipped", path.display()));
            continue;
        }
        if !source.is_verified() && !name.starts_with('?') {
            problems.push(format!("{}: inferred label {name} lacks a leading '?'; prefixed", path.display()));
        }
        let name = if source.is_verified() || name.starts_with('?') { name.clone() } else { format!("?{name}") };
        entries.push((hash, Entry { name, source, confidence, detail }));
    }
    Ok(())
}

fn run(cli: &Cli) -> Result<()> {
    let mut entries = Vec::new();
    let mut problems = Vec::new();
    for (paths, source) in [
        (&cli.harvested, Source::Harvested),
        (&cli.analysis, Source::Analysis),
        (&cli.dictionary, Source::Dictionary),
        (&cli.inferred, Source::Inferred),
    ] {
        for path in paths {
            load(path, source, &mut entries, &mut problems)?;
        }
    }

    let mut merged: HashMap<u32, Entry> = HashMap::new();
    for (hash, entry) in entries {
        match merged.get(&hash) {
            None => {
                merged.insert(hash, entry);
            }
            Some(current) if current.name.eq_ignore_ascii_case(&entry.name) => {}
            Some(current) if current.source.is_verified() && entry.source.is_verified() => problems.push(format!(
                "0x{hash:08X}: {} ({}) and {} ({}) both match; kept the first",
                current.name,
                current.source.label(),
                entry.name,
                entry.source.label()
            )),
            Some(current) if entry.source < current.source => {
                merged.insert(hash, entry);
            }
            Some(_) => {}
        }
    }

    let uses: HashMap<u32, usize> = match &cli.targets {
        Some(path) => {
            rows(path)?.iter().filter_map(|c| Some((parse_hash(c.first()?)?, c.get(1)?.parse().ok()?))).collect()
        }
        None => HashMap::new(),
    };
    write_map(&cli.output, &merged, &uses)?;
    for problem in &problems {
        eprintln!("warning: {problem}");
    }
    report(&merged, &uses);
    eprintln!("wrote {}", cli.output.display());
    Ok(())
}

fn write_map(path: &Path, merged: &HashMap<u32, Entry>, uses: &HashMap<u32, usize>) -> Result<()> {
    let mut hashes: Vec<u32> = merged.keys().copied().collect();
    hashes.sort_by_key(|h| (std::cmp::Reverse(uses.get(h).copied().unwrap_or(0)), *h));
    let file = File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    let mut out = BufWriter::new(file);
    writeln!(out, "# hash\tname\tsource\tconfidence\tuses\tdetail")?;
    for hash in hashes {
        let e = &merged[&hash];
        let used = uses.get(&hash).copied().unwrap_or(0);
        writeln!(out, "0x{hash:08X}\t{}\t{}\t{}\t{used}\t{}", e.name, e.source.label(), e.confidence, e.detail)?;
    }
    out.flush()?;
    Ok(())
}

fn report(merged: &HashMap<u32, Entry>, uses: &HashMap<u32, usize>) {
    let total_pushes: usize = uses.values().sum();
    let mut by_source: BTreeMap<Source, (usize, usize)> = BTreeMap::new();
    for (hash, entry) in merged {
        let counts = by_source.entry(entry.source).or_default();
        counts.0 += 1;
        counts.1 += uses.get(hash).copied().unwrap_or(0);
    }
    eprintln!("{:<11} {:>8} {:>10}", "source", "names", "pushes");
    for (source, (names, pushes)) in &by_source {
        eprintln!("{:<11} {names:>8} {pushes:>10}", source.label());
    }
    if total_pushes > 0 {
        let verified: usize = by_source.iter().filter(|(s, _)| s.is_verified()).map(|(_, (_, p))| *p).sum();
        eprintln!(
            "verified names cover {verified} of {total_pushes} pushes ({:.1}%)",
            100.0 * verified as f64 / total_pushes as f64
        );
    }
}
