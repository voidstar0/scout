//! Guess names for unnamed hash constants from the naming patterns of their namespaces.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;
use rayon::prelude::*;

use scout::error::{Error, Result};
use scout::hash_search::{self, Guess, Vocabulary};

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Cross-references from sc-xref (hash, pushes, site, ...).
    #[arg(long, value_name = "PATH")]
    xrefs: PathBuf,

    /// Use counts from `sc-unhash --targets-out` (hash, script uses, ...).
    #[arg(long, value_name = "PATH")]
    targets: PathBuf,

    /// Known names (TSV of `0xHASH<TAB>name`); repeatable.
    #[arg(short, long = "known", value_name = "PATH", required = true)]
    known: Vec<PathBuf>,

    /// Wordlist (one entry per line); repeatable.
    #[arg(short, long = "wordlist", value_name = "PATH")]
    wordlists: Vec<PathBuf>,

    /// Only guess hashes pushed at least this many times.
    #[arg(long, default_value_t = 5)]
    min_uses: usize,

    /// Keep guesses whose estimated chance of being a coincidence is at most this.
    #[arg(long, default_value_t = 0.05, value_name = "RATE")]
    max_error: f64,

    /// Guessing rounds; accepted names feed the next round's templates.
    #[arg(long, default_value_t = 6)]
    rounds: usize,

    /// Output TSV of accepted guesses.
    #[arg(short, long, default_value = "dictionary.tsv")]
    output: PathBuf,
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-hash-search: {error}");
            ExitCode::from(2)
        }
    }
}

fn read_lines(path: &Path) -> Result<Vec<String>> {
    let text = fs::read(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    Ok(String::from_utf8_lossy(&text)
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_string)
        .collect())
}

fn parse_hash(text: &str) -> Option<u32> {
    u32::from_str_radix(text.trim().trim_start_matches("0x"), 16).ok()
}

fn run(cli: &Cli) -> Result<()> {
    let mut known: HashMap<u32, String> = HashMap::new();
    for path in &cli.known {
        for line in read_lines(path)? {
            let mut columns = line.split('\t');
            if let (Some(hash), Some(name)) = (columns.next().and_then(parse_hash), columns.next()) {
                known.insert(hash, name.to_string());
            }
        }
    }
    let uses: HashMap<u32, usize> = read_lines(&cli.targets)?
        .iter()
        .filter_map(|l| {
            let mut c = l.split('\t');
            Some((parse_hash(c.next()?)?, c.next()?.parse().ok()?))
        })
        .collect();
    let mut namespaces: HashMap<String, Vec<u32>> = HashMap::new();
    for line in read_lines(&cli.xrefs)? {
        let columns: Vec<&str> = line.split('\t').collect();
        if let (Some(hash), Some(site)) = (columns.first().and_then(|h| parse_hash(h)), columns.get(2)) {
            namespaces.entry((*site).to_string()).or_default().push(hash);
        }
    }
    let mut wordlist: BTreeSet<String> = BTreeSet::new();
    let mut lists: Vec<(String, Vec<String>)> = Vec::new();
    for path in &cli.wordlists {
        let words: Vec<String> = read_lines(path)?.into_iter().map(|w| w.to_ascii_lowercase()).collect();
        wordlist.extend(words.iter().cloned());
        let label = path.file_name().map_or_else(|| path.display().to_string(), |n| n.to_string_lossy().into_owned());
        lists.push((label, words));
    }
    let focus = |known: &HashMap<u32, String>| -> HashSet<u32> {
        uses.iter().filter(|&(h, &u)| u >= cli.min_uses && !known.contains_key(h)).map(|(&h, _)| h).collect()
    };
    eprintln!(
        "{} known names, {} namespaces, {} wordlist entries, {} unnamed hashes used {}+ times",
        known.len(),
        namespaces.len(),
        wordlist.len(),
        focus(&known).len(),
        cli.min_uses
    );

    let numbers = hash_search::numbers();
    let mut accepted: HashMap<u32, (Guess, usize)> = HashMap::new();
    for round in 1..=cli.rounds {
        let unnamed = focus(&known);
        let small: Vec<String> = known
            .values()
            .flat_map(|n| n.split('_'))
            .filter(|t| t.len() >= 2)
            .map(str::to_string)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let large: Vec<String> =
            small.iter().cloned().chain(wordlist.iter().cloned()).collect::<BTreeSet<_>>().into_iter().collect();
        let vocabulary = Vocabulary { small: &small, large: &large, numbers: &numbers };

        let mut guesses: Vec<Guess> = namespaces
            .par_iter()
            .flat_map_iter(|(site, members)| {
                let names: Vec<&str> = members.iter().filter_map(|h| known.get(h).map(String::as_str)).collect();
                let targets: HashSet<u32> = members.iter().copied().filter(|h| unnamed.contains(h)).collect();
                if names.is_empty() || targets.is_empty() {
                    Vec::new()
                } else {
                    hash_search::guess_namespace(site, &names, &targets, &vocabulary)
                }
            })
            .collect();
        if round == 1 {
            // Each wordlist is its own search, so its error estimate reflects its own quality.
            for (label, words) in &lists {
                guesses.extend(hash_search::guess_direct(label, words, &unnamed));
            }
        }
        let best = hash_search::best_per_hash(guesses);
        let new: Vec<Guess> = best.into_values().filter(|g| g.error <= cli.max_error).collect();
        eprintln!("round {round}: {} names accepted", new.len());
        if new.is_empty() {
            break;
        }
        for guess in new {
            known.insert(guess.hash, guess.name.clone());
            accepted.insert(guess.hash, (guess, round));
        }
    }
    write_output(&cli.output, &accepted, &uses)?;
    let expected: f64 = accepted.values().map(|(g, _)| g.error).sum();
    let pushes: usize = accepted.keys().map(|h| uses.get(h).copied().unwrap_or(0)).sum();
    eprintln!(
        "{} names guessed (about {expected:.0} expected coincidences), covering {pushes} pushes; wrote {}",
        accepted.len(),
        cli.output.display()
    );
    Ok(())
}

fn write_output(path: &Path, accepted: &HashMap<u32, (Guess, usize)>, uses: &HashMap<u32, usize>) -> Result<()> {
    let mut rows: Vec<_> = accepted.values().collect();
    rows.sort_by_key(|(g, _)| (std::cmp::Reverse(uses.get(&g.hash).copied().unwrap_or(0)), g.hash));
    let file = File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    let mut out = BufWriter::new(file);
    writeln!(out, "# hash\tname\tuses\test_error\tround\ttemplate\tnamespace")?;
    for (g, round) in rows {
        writeln!(
            out,
            "0x{:08X}\t{}\t{}\t{:.4}\t{round}\t{}\t{}",
            g.hash,
            g.name,
            uses.get(&g.hash).copied().unwrap_or(0),
            g.error,
            g.template,
            g.namespace
        )?;
    }
    out.flush()?;
    Ok(())
}
