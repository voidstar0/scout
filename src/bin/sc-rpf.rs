//! List and extract members of the game's RPF9 archives, including nested archives.

use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Args, Parser, Subcommand};
use rayon::prelude::*;

use scout::error::{Error, Result};
use scout::rpf::archive::{self, Member};
use scout::rpf::cipher::Cipher;
use scout::{rpf, symbols};

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// The game executable, which holds the archive cipher's tables and keys.
    #[arg(long, value_name = "PATH")]
    exe: PathBuf,

    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand, Debug)]
enum Command {
    /// Write one TSV row per member and print a per-type summary.
    List {
        #[command(flatten)]
        input: Input,
        /// Output TSV (default: stdout).
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Decrypt and inflate members into a directory, as `<archive path>/<name>.t<type>`.
    Extract {
        #[command(flatten)]
        input: Input,
        /// Output directory.
        #[arg(short, long)]
        output: PathBuf,
        /// Only members of this type id (e.g. 0x59 for scripts); repeatable.
        #[arg(short, long = "type", value_name = "ID", value_parser = parse_type)]
        types: Vec<u8>,
        /// At most this many members per type.
        #[arg(long, value_name = "N")]
        per_type: Option<usize>,
    },
}

#[derive(Args, Debug)]
struct Input {
    /// Archive files, or directories searched recursively for `.rpf` files.
    #[arg(required = true)]
    archives: Vec<PathBuf>,
}

fn parse_type(text: &str) -> std::result::Result<u8, String> {
    let value = symbols::parse_int(text).map_err(|e| e.to_string())?;
    u8::try_from(value).map_err(|_| format!("type id {text} does not fit in a byte"))
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-rpf: {error}");
            ExitCode::from(2)
        }
    }
}

fn run(cli: Cli) -> Result<()> {
    let cipher = rpf::load_cipher(&cli.exe)?;
    match cli.command {
        Command::List { input, output } => {
            let members = archive::collect(&cipher, &input.archives)?;
            write_listing(&members, output.as_deref())?;
            print_summary(&members);
            Ok(())
        }
        Command::Extract { input, output, types, per_type } => {
            let members = archive::collect(&cipher, &input.archives)?;
            let selected = select(&members, &types.into_iter().collect(), per_type);
            extract(&cipher, &selected, &output)
        }
    }
}

fn write_listing(members: &[Member], output: Option<&Path>) -> Result<()> {
    let sink: Box<dyn Write> = match output {
        Some(path) => Box::new(fs::File::create(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?),
        None => Box::new(std::io::stdout().lock()),
    };
    let mut out = BufWriter::new(sink);
    writeln!(out, "container\tindex\tname\ttype\tresource\tnested\toffset\tstored\tsize\tvirtual\tencrypted")?;
    for m in members {
        let e = &m.entry;
        writeln!(
            out,
            "{}\t{}\t{}\t{:#04x}\t{}\t{}\t{:#x}\t{}\t{}\t{}\t{}",
            m.container,
            e.index,
            e.identifier(),
            e.extension_id,
            u8::from(e.resource),
            u8::from(m.nested),
            m.absolute_offset(),
            e.stored,
            e.size,
            e.virtual_size,
            u8::from(e.crypto.is_some())
        )?;
    }
    out.flush()?;
    Ok(())
}

#[derive(Default)]
struct TypeTotals {
    count: usize,
    stored: u64,
    size: u64,
    virtual_size: u64,
}

fn print_summary(members: &[Member]) {
    let mut totals: BTreeMap<(u8, bool), TypeTotals> = BTreeMap::new();
    for m in members.iter().filter(|m| !m.nested) {
        let t = totals.entry((m.entry.extension_id, m.entry.resource)).or_default();
        t.count += 1;
        t.stored += m.entry.stored;
        t.size += m.entry.size;
        t.virtual_size += m.entry.virtual_size;
    }
    let gb = |v: u64| v as f64 / 1e9;
    eprintln!("{:<6} {:<4} {:>8} {:>10} {:>10} {:>10}", "type", "res", "members", "stored GB", "size GB", "virtual GB");
    let mut rows: Vec<_> = totals.into_iter().collect();
    rows.sort_by_key(|(_, t)| std::cmp::Reverse(t.stored));
    for ((kind, resource), t) in rows {
        eprintln!(
            "{kind:#04x}   {:<4} {:>8} {:>10.2} {:>10.2} {:>10.2}",
            u8::from(resource),
            t.count,
            gb(t.stored),
            gb(t.size),
            gb(t.virtual_size)
        );
    }
}

fn select<'a>(members: &'a [Member], types: &HashSet<u8>, per_type: Option<usize>) -> Vec<&'a Member> {
    let mut taken: BTreeMap<u8, usize> = BTreeMap::new();
    members
        .iter()
        .filter(|m| !m.nested && (types.is_empty() || types.contains(&m.entry.extension_id)))
        .filter(|m| {
            let count = taken.entry(m.entry.extension_id).or_default();
            *count += 1;
            per_type.is_none_or(|limit| *count <= limit)
        })
        .collect()
}

fn extract(cipher: &Cipher, members: &[&Member], output: &Path) -> Result<()> {
    let failures: Vec<String> = members
        .par_iter()
        .filter_map(|m| {
            let path = output_path(output, m);
            let result = m.read_payload(cipher).and_then(|payload| {
                fs::create_dir_all(path.parent().unwrap())?;
                fs::write(&path, payload)?;
                Ok(())
            });
            result.err().map(|e| format!("{}>{}: {e}", m.container, m.entry.identifier()))
        })
        .collect();
    for failure in &failures {
        eprintln!("warning: {failure}");
    }
    eprintln!("extracted {} members to {}", members.len() - failures.len(), output.display());
    Ok(())
}

fn output_path(root: &Path, member: &Member) -> PathBuf {
    let mut path = root.to_path_buf();
    for part in member.container.split('>') {
        path.push(part.replace(['/', '\\'], "_"));
    }
    path.push(format!("{}.t{:02x}", member.entry.identifier(), member.entry.extension_id));
    path
}
