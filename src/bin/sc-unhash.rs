//! Recover names for script hash constants by hashing strings harvested from game files.
//!
//! Sources are loose files and, with `--archives`, every member of the game's RPF9 archives,
//! decrypted and inflated in memory. Scripts inside the archives also supply target constants.

use std::collections::{BTreeMap, HashMap};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use clap::Parser;
use rayon::prelude::*;

use scout::driver;
use scout::error::{Error, Result};
use scout::unhash::{self, Content, Evidence, Harvest, Scanner, Sighting, LENGTH_BUCKETS};
use scout::instruction::Instruction;
use scout::program::Program;
use scout::rpf::archive::{self, Member, LOOSE_FILE_TYPE, SCRIPT_TYPE};
use scout::rpf::{self, cipher::Cipher};

/// File extensions skipped by default: compressed or media data, and compiled tooling.
const SKIPPED_EXTENSIONS: &[&str] = &["png", "jpg", "jpeg", "dds", "ttf", "otf", "zip", "gz", "xz", "pyc", "so"];
/// Loose archive files skipped by default, by leading magic: audio banks and Bink movies.
const SKIPPED_MAGICS: &[&[u8]] = &[b"ADAT", b"KB2"];
const MAX_ALTERNATIVES: usize = 4;

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Files or directories (searched recursively) to harvest strings from.
    sources: Vec<PathBuf>,

    /// Script payload, or a directory of them, whose pushed constants are the hashes to name.
    /// Scripts found in `--archives` are always included.
    #[arg(short, long = "scripts", value_name = "PATH")]
    scripts: Vec<PathBuf>,

    /// RPF9 archive, or a directory searched recursively for them, to harvest; repeatable.
    #[arg(short, long = "archives", value_name = "PATH", requires = "exe")]
    archives: Vec<PathBuf>,

    /// Game executable holding the archive cipher (required with --archives).
    #[arg(long, value_name = "PATH")]
    exe: Option<PathBuf>,

    /// Also scan the GPU-side part of resources (textures, vertex data); rarely holds names.
    #[arg(long)]
    full_resources: bool,

    /// Also scan audio banks and movies.
    #[arg(long)]
    include_media: bool,

    /// Skip source paths containing this text; repeatable.
    #[arg(short = 'x', long = "exclude", value_name = "TEXT")]
    excludes: Vec<String>,

    /// Keep names whose evidence class has at most this estimated chance-collision rate; others
    /// go to `<output>.rejected.tsv`.
    #[arg(long, default_value_t = 0.05, value_name = "RATE")]
    max_error: f64,

    /// Also write every target constant (hash, script uses, name if kept) to this TSV.
    #[arg(long, value_name = "PATH")]
    targets_out: Option<PathBuf>,

    /// Output TSV: hash, name, script uses, times seen, estimated error, first source, alternatives.
    #[arg(short, long, default_value = "names.tsv")]
    output: PathBuf,
}

/// Something to scan: a file on disk or an archive member.
enum Source<'a> {
    File(PathBuf),
    Member(&'a Member),
}

impl Source<'_> {
    fn label(&self) -> String {
        match self {
            Source::File(path) => path.display().to_string(),
            Source::Member(m) => format!("{}>{}.t{:02x}", m.container, m.entry.identifier(), m.entry.extension_id),
        }
    }

    /// Resources are binary; loose files and files on disk are scanned as text.
    fn content(&self) -> Content {
        match self {
            Source::Member(m) if m.entry.resource => Content::Binary,
            _ => Content::Text,
        }
    }

    /// Rough number of bytes to process, used to schedule the largest sources first.
    fn cost(&self, full_resources: bool) -> u64 {
        match self {
            Source::File(path) => fs::metadata(path).map_or(0, |m| m.len()),
            Source::Member(m) if m.entry.resource && !full_resources => m.entry.virtual_size,
            Source::Member(m) => m.entry.size.max(m.entry.stored),
        }
    }

    /// The bytes to scan, or `None` when the source is skipped by content.
    fn load(&self, cipher: Option<&Cipher>, cli: &Cli) -> Result<Option<Vec<u8>>> {
        match self {
            Source::File(path) => fs::read(path).map(Some).map_err(|e| Error::new(format!("{}: {e}", path.display()))),
            Source::Member(member) => {
                let cipher = cipher.expect("archive members are only collected with a cipher");
                if member.entry.resource && !cli.full_resources {
                    return member.read_payload_prefix(cipher, member.entry.virtual_size as usize).map(Some);
                }
                if !cli.include_media && is_media(member)? {
                    return Ok(None);
                }
                member.read_payload(cipher).map(Some)
            }
        }
    }
}

/// Loose audio banks and movies are stored uncompressed, so their magic is at the stored start.
fn is_media(member: &Member) -> Result<bool> {
    if member.entry.extension_id != LOOSE_FILE_TYPE || member.entry.crypto.is_some() {
        return Ok(false);
    }
    let head = member.read_head(4)?;
    Ok(SKIPPED_MAGICS.iter().any(|magic| head.starts_with(magic)))
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-unhash: {error}");
            ExitCode::from(2)
        }
    }
}

fn run(cli: &Cli) -> Result<()> {
    if cli.sources.is_empty() && cli.archives.is_empty() {
        return Err(Error::new("nothing to harvest: give source paths and/or --archives"));
    }
    let started = Instant::now();
    let cipher = cli.exe.as_deref().map(rpf::load_cipher).transpose()?;
    let members = match &cipher {
        Some(cipher) if !cli.archives.is_empty() => archive::collect(cipher, &cli.archives)?,
        _ => Vec::new(),
    };

    let targets = load_targets(&cli.scripts, &members, cipher.as_ref())?;
    if targets.is_empty() {
        return Err(Error::new("no script constants to name: give --scripts or archives containing scripts"));
    }
    eprintln!("{} distinct hash-like constants in scripts", targets.len());

    let mut sources: Vec<Source> = collect_files(&cli.sources, &cli.excludes)?.into_iter().map(Source::File).collect();
    sources.extend(members.iter().filter(|m| !m.nested).map(Source::Member));
    // Largest first, so long sources do not trail at the end of the parallel run.
    let mut order: Vec<(usize, u64)> =
        sources.iter().enumerate().map(|(i, s)| (i, s.cost(cli.full_resources))).collect();
    order.sort_by_key(|&(_, cost)| std::cmp::Reverse(cost));
    let planned: u64 = order.iter().map(|&(_, cost)| cost).sum();
    eprintln!("scanning {} sources (about {:.1} GB after inflation)", sources.len(), planned as f64 / 1e9);

    let (harvest, stats) = scan_all(&sources, &order, &targets, cipher.as_ref(), cli);
    eprintln!(
        "scanned {:.1} GB in {:.0}s; {} skipped as media, {} failed",
        stats.bytes as f64 / 1e9,
        started.elapsed().as_secs_f64(),
        stats.skipped,
        stats.failed
    );

    let labels: Vec<String> = sources.iter().map(Source::label).collect();
    let written = write_tables(&cli.output, &harvest, &targets, &labels, cli.max_error)?;
    report(&harvest, &targets, &written, &labels, cli.max_error);
    if let Some(path) = &cli.targets_out {
        write_targets(path, &targets, &cli.output)?;
    }
    eprintln!("wrote {} and {}", cli.output.display(), cli.output.with_extension("rejected.tsv").display());
    Ok(())
}

#[derive(Default)]
struct ScanStats {
    bytes: u64,
    skipped: usize,
    failed: usize,
}

/// Scan sources in `order` across all cores, folding results per thread.
fn scan_all(
    sources: &[Source],
    order: &[(usize, u64)],
    targets: &HashMap<u32, usize>,
    cipher: Option<&Cipher>,
    cli: &Cli,
) -> (Harvest, ScanStats) {
    order
        .par_iter()
        .with_max_len(1)
        .fold(
            || (Scanner::new(targets), ScanStats::default()),
            |(mut scanner, mut stats), &(index, _)| {
                match sources[index].load(cipher, cli) {
                    Ok(Some(data)) => {
                        stats.bytes += data.len() as u64;
                        scanner.scan(index, &data, sources[index].content());
                    }
                    Ok(None) => stats.skipped += 1,
                    Err(error) => {
                        stats.failed += 1;
                        eprintln!("warning: {}: {error}", sources[index].label());
                    }
                }
                (scanner, stats)
            },
        )
        .map(|(scanner, stats)| (scanner.finish(), stats))
        .reduce(
            || (Harvest::default(), ScanStats::default()),
            |(mut a, sa), (b, sb)| {
                a.merge(b);
                (
                    a,
                    ScanStats {
                        bytes: sa.bytes + sb.bytes,
                        skipped: sa.skipped + sb.skipped,
                        failed: sa.failed + sb.failed,
                    },
                )
            },
        )
}

fn load_targets(paths: &[PathBuf], members: &[Member], cipher: Option<&Cipher>) -> Result<HashMap<u32, usize>> {
    let mut programs: Vec<Vec<Instruction>> = Vec::new();
    for path in paths {
        let files = if path.is_dir() { driver::find_programs(path)? } else { vec![path.clone()] };
        for file in files {
            programs.push(driver::load_program(&file)?.instructions()?);
        }
    }
    if let Some(cipher) = cipher {
        let scripts: Vec<&Member> = members.iter().filter(|m| m.entry.extension_id == SCRIPT_TYPE).collect();
        let decoded: Vec<Result<Vec<Instruction>>> =
            scripts.par_iter().map(|m| Program::parse(m.read_payload(cipher)?)?.instructions()).collect();
        for (member, result) in scripts.iter().zip(decoded) {
            match result {
                Ok(instructions) => programs.push(instructions),
                Err(error) => eprintln!("warning: script {}>{}: {error}", member.container, member.entry.identifier()),
            }
        }
        eprintln!("{} scripts decoded from archives", scripts.len());
    }
    Ok(unhash::script_constants(programs.iter().map(Vec::as_slice)))
}

fn collect_files(paths: &[PathBuf], excludes: &[String]) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    for path in paths {
        if path.is_dir() {
            files.extend(driver::walk(path)?);
        } else {
            files.push(path.clone());
        }
    }
    files.retain(|path| is_wanted(path, excludes));
    files.sort();
    files.dedup();
    Ok(files)
}

fn is_wanted(path: &Path, excludes: &[String]) -> bool {
    let text = path.to_string_lossy();
    let skipped_extension = path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| SKIPPED_EXTENSIONS.contains(&e.to_ascii_lowercase().as_str()));
    !skipped_extension && !excludes.iter().any(|x| text.contains(x.as_str()))
}

/// Estimated chance-collision rate of a name's evidence class (decoy hits / names).
fn error_rate(counts: &HashMap<Evidence, (usize, usize)>, evidence: Evidence) -> f64 {
    let (named, decoys) = counts.get(&evidence).copied().unwrap_or((0, 0));
    if named == 0 {
        1.0
    } else {
        (decoys as f64 / named as f64).min(1.0)
    }
}

/// Rows kept and rejected by [`write_tables`].
struct Written {
    kept: usize,
    rejected: usize,
    expected_wrong: f64,
}

/// Write one row per named hash, most-used first, to `path`; names whose evidence class has an
/// estimated error above `max_error` go to `<path>.rejected.tsv` instead.
fn write_tables(
    path: &Path,
    harvest: &Harvest,
    targets: &HashMap<u32, usize>,
    labels: &[String],
    max_error: f64,
) -> Result<Written> {
    let counts = harvest.evidence_counts();
    let mut rows: Vec<(u32, Vec<(&String, &Sighting)>)> =
        harvest.matches.iter().map(|(&hash, names)| (hash, unhash::ranked(names))).collect();
    rows.sort_by(|a, b| targets[&b.0].cmp(&targets[&a.0]).then(a.0.cmp(&b.0)));

    let rejected_path = path.with_extension("rejected.tsv");
    let mut kept_out = create(path)?;
    let mut rejected_out = create(&rejected_path)?;
    let header = "# hash\tname\tscript_uses\tseen\test_error\tsource\talternatives";
    writeln!(kept_out, "{header}")?;
    writeln!(rejected_out, "{header}")?;
    let mut written = Written { kept: 0, rejected: 0, expected_wrong: 0.0 };
    for (hash, ranked) in &rows {
        let (name, best) = ranked[0];
        let error = error_rate(&counts, Evidence::of(name, best));
        let alternatives: Vec<&str> = ranked[1..].iter().take(MAX_ALTERNATIVES).map(|(n, _)| n.as_str()).collect();
        let out = if error <= max_error {
            written.kept += 1;
            written.expected_wrong += error;
            &mut kept_out
        } else {
            written.rejected += 1;
            &mut rejected_out
        };
        writeln!(
            out,
            "0x{hash:08X}\t{name}\t{}\t{}\t{error:.3}\t{}\t{}",
            targets[hash],
            best.seen,
            labels[best.source],
            alternatives.join(" | ")
        )?;
    }
    kept_out.flush()?;
    rejected_out.flush()?;
    Ok(written)
}

/// Every target with its use count and, when kept in `names`, its name.
fn write_targets(path: &Path, targets: &HashMap<u32, usize>, names: &Path) -> Result<()> {
    let mut table = scout::names::HashNames::default();
    table.load(names)?;
    let mut rows: Vec<_> = targets.iter().collect();
    rows.sort_by_key(|&(&hash, &uses)| (std::cmp::Reverse(uses), hash));
    let mut out = create(path)?;
    writeln!(out, "# hash\tscript_uses\tname")?;
    for (hash, uses) in rows {
        writeln!(out, "0x{hash:08X}\t{uses}\t{}", table.get(*hash).unwrap_or(""))?;
    }
    out.flush()?;
    Ok(())
}

fn create(path: &Path) -> Result<BufWriter<File>> {
    File::create(path).map(BufWriter::new).map_err(|e| Error::new(format!("{}: {e}", path.display())))
}

fn report(harvest: &Harvest, targets: &HashMap<u32, usize>, written: &Written, labels: &[String], max_error: f64) {
    let uses: usize = targets.values().sum();
    eprintln!("{} candidates hashed; {} hashes matched", harvest.candidates, harvest.matches.len());
    eprintln!("estimated chance collisions by evidence (decoy hits / names):");
    eprintln!("  {:<7} {:<10} {:<9} {:>7} {:>7} {:>7}", "source", "length", "seen", "names", "decoys", "error");
    let counts = harvest.evidence_counts();
    let mut classes: Vec<_> = counts.iter().map(|(&e, &c)| (e, c)).collect();
    classes.sort();
    for (evidence, (named, decoys)) in classes {
        let (min, max) = LENGTH_BUCKETS[evidence.length_bucket];
        eprintln!(
            "  {:<7} {:<10} {:<9} {named:>7} {decoys:>7} {:>6.1}%",
            if evidence.in_text { "text" } else { "binary" },
            format!("{min}-{max}"),
            if evidence.repeated { "2+ times" } else { "once" },
            100.0 * error_rate(&counts, evidence)
        );
    }
    let kept: Vec<u32> = harvest
        .matches
        .iter()
        .filter(|(_, names)| {
            let (name, best) = unhash::ranked(names)[0];
            error_rate(&counts, Evidence::of(name, best)) <= max_error
        })
        .map(|(&hash, _)| hash)
        .collect();
    let named_uses: usize = kept.iter().map(|h| targets[h]).sum();
    eprintln!(
        "kept {} names (classes with estimated error <= {:.0}%; about {:.0} expected wrong), rejected {}",
        written.kept,
        100.0 * max_error,
        written.expected_wrong,
        written.rejected
    );
    eprintln!(
        "kept names cover {} of {} constants ({:.1}%) and {named_uses} of {uses} pushes ({:.1}%)",
        written.kept,
        targets.len(),
        100.0 * written.kept as f64 / targets.len() as f64,
        100.0 * named_uses as f64 / uses as f64
    );

    let mut by_origin: BTreeMap<String, usize> = BTreeMap::new();
    for hash in &kept {
        let first = harvest.matches[hash].values().map(|s| s.source).min().unwrap_or(0);
        *by_origin.entry(origin(&labels[first])).or_default() += 1;
    }
    let mut origins: Vec<_> = by_origin.into_iter().collect();
    origins.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    eprintln!("kept names by where they were first found:");
    for (origin, count) in origins.iter().take(15) {
        eprintln!("  {count:>6}  {origin}");
    }
}

/// Group a source label: archive members by top-level archive and member type, files by directory.
fn origin(label: &str) -> String {
    match label.split_once('>') {
        Some((archive, rest)) => format!("{archive} type {}", rest.rsplit(".t").next().unwrap_or("?")),
        None => Path::new(label).parent().map(|p| p.display().to_string()).unwrap_or_default(),
    }
}
