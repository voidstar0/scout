//! Solve evidence from `sc-decompiler --collect-source-types`.
use std::{path::PathBuf, process::ExitCode};

use clap::Parser;

#[derive(Parser)]
#[command(about)]
struct Args {
    /// Root of the completed .types files.
    input: PathBuf,
    /// Destination database TSV.
    output: PathBuf,
}

fn main() -> ExitCode {
    let args = Args::parse();
    match scout::source::types::solve(&args.input, &args.output) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sc-types: {error}");
            ExitCode::FAILURE
        }
    }
}
