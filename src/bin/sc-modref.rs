//! Inputs for the native Mod/Ref table (`assets/native-modref.tsv`, docs/modref.md).
//!
//! Lists every native wrapper the given scripts call, with its argument and return slot counts
//! and the number of call sites: the work list of the offline analysis of the
//! wrappers' machine code that produces that table.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;

use scout::driver;
use scout::error::Result;
use scout::op;

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Script payloads, or directories of them.
    #[arg(required = true)]
    scripts: Vec<PathBuf>,
}

fn run(cli: &Cli) -> Result<()> {
    let mut natives: BTreeMap<(u64, u64, u64), usize> = BTreeMap::new();
    for program in driver::load_dependencies(&cli.scripts)? {
        for ins in program.instructions()?.iter().filter(|ins| ins.opcode == op::CALL_NATIVE) {
            *natives.entry((ins.u(0, 4), ins.u(4, 1), ins.u(5, 1))).or_default() += 1;
        }
    }
    println!("# wrapper RVA\targuments\treturns\tcall sites");
    for ((rva, arguments, returns), sites) in natives {
        println!("{rva:08X}\t{arguments}\t{returns}\t{sites}");
    }
    Ok(())
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}
