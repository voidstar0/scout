//! Cross-program type evidence and source-renderer integration.

mod collect;
pub(crate) mod database;
mod graph;
#[cfg(test)]
mod graph_tests;
pub(crate) mod render;

pub use database::load;

use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{instruction::Instruction, program::Program, roles::RoleIndex};

use super::listing;

pub(crate) fn collect(
    text: &str,
    program: &Program,
    roles: &RoleIndex,
    scripts: &std::collections::HashMap<(u64, u64), crate::analysis::Signature>,
    instructions: &[Instruction],
    modref: &dyn Fn(u32, u32, usize, usize) -> Option<crate::lower::modref::Use>,
    out: &mut impl Write,
) -> io::Result<()> {
    let listing =
        listing::split(text).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "unreadable VM listing"))?;
    collect::program(listing, program, roles, scripts, instructions, modref, out)
}

fn find_summaries(path: &Path, summaries: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            find_summaries(&entry.path(), summaries)?;
        } else if entry.path().extension().is_some_and(|ext| ext == "types") {
            summaries.push(entry.path());
        }
    }
    Ok(())
}

pub(crate) fn temporary_path(path: &Path, kind: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    path.with_extension(format!("{kind}.{}.{id}.tmp", std::process::id()))
}

/// Solve a directory of completed per-program evidence files into a database TSV.
pub fn solve(input: &Path, output: &Path) -> io::Result<()> {
    let mut summaries = Vec::new();
    find_summaries(input, &mut summaries)?;
    if summaries.is_empty() {
        return Err(io::Error::new(io::ErrorKind::NotFound, "no .types evidence files"));
    }
    summaries.sort_unstable();
    let mut graph = graph::Graph::new();
    for path in &summaries {
        graph
            .read_summary(BufReader::new(File::open(path)?))
            .map_err(|error| io::Error::new(error.kind(), format!("{}: {error}", path.display())))?;
    }
    eprintln!("Solving evidence from {} programs", summaries.len());
    graph.solve();
    let temporary = temporary_path(output, "tsv");
    let result = (|| {
        let mut out = BufWriter::new(File::create(&temporary)?);
        graph.write_database(&mut out)?;
        out.flush()?;
        drop(out);
        fs::rename(&temporary, output)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}
