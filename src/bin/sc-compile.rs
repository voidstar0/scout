//! Compile C# source files (via Roslyn `csc.dll`) or precompiled `.dll` assemblies into
//! RAGE v0x6F SC script bytecode (`.t59`).

use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;

use scout::compile::{self, CompileOptions};
use scout::driver;
use scout::error::{Error, Result};
use scout::names::joaat;
use scout::symbols;

#[derive(Parser, Debug)]
#[command(name = "sc-compile", version, about = "Compile C# (.cs) or .NET IL (.dll) into v0x6F SC script bytecode")]
struct Cli {
    /// Input C# source file(s) (`.cs`) or a single precompiled `.dll` assembly.
    #[arg(required = true)]
    inputs: Vec<PathBuf>,

    /// Output `.t59` / `.bin` bytecode payload path.
    #[arg(short, long)]
    output: Option<PathBuf>,

    /// Override the 32-bit script program identifier (hex `0x...`, decimal, or string hashed with JOAAT).
    #[arg(long = "program-id", value_name = "ID")]
    program_id: Option<String>,

    /// Dependency `.t59` program (or directory of them) for resolving imported types and calls; repeatable.
    #[arg(short = 'd', long = "dependency", value_name = "PATH")]
    dependencies: Vec<PathBuf>,

    /// Game executable (`game_scarlett_master.exe`) for resolving `[NativeHash]` attributes to wrapper RVAs.
    #[arg(long, value_name = "PATH")]
    exe: Option<PathBuf>,

    /// Explicit path to the `dotnet` executable (auto-detected if omitted).
    #[arg(long, value_name = "PATH")]
    dotnet: Option<PathBuf>,

    /// Disable Roslyn `-optimize+` when compiling `.cs` sources.
    #[arg(long)]
    no_optimize: bool,

    /// Do not inject the built-in `RageScript` SDK declarations when compiling `.cs` sources.
    #[arg(long)]
    no_sdk: bool,

    /// Verify the output payload through the parser, decompiler (0 unresolved) and stack-balance checker.
    #[arg(long)]
    verify: bool,

    /// Print the disassembly of the compiled payload to stdout.
    #[arg(long)]
    disassemble: bool,

    /// Print the decompiled C# listing of the compiled payload to stdout.
    #[arg(long)]
    decompile: bool,

    /// Print the `--source` view of the compiled payload to stdout.
    #[arg(long)]
    source_view: bool,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run(&cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("sc-compile: {err}");
            ExitCode::from(2)
        }
    }
}

fn run(cli: &Cli) -> Result<()> {
    let program_id = match &cli.program_id {
        None => None,
        Some(text) => Some(match symbols::parse_int(text) {
            Ok(v) => v as u32,
            Err(_) => joaat(text.as_bytes()),
        }),
    };
    let dependencies = driver::load_dependencies(&cli.dependencies)?;
    let options = CompileOptions {
        program_id,
        dependencies,
        exe: cli.exe.clone(),
        dotnet: cli.dotnet.clone(),
        optimize: !cli.no_optimize,
        include_sdk: !cli.no_sdk,
    };

    let is_dll = cli.inputs.len() == 1
        && cli.inputs[0].extension().and_then(|e| e.to_str()).is_some_and(|e| e.eq_ignore_ascii_case("dll"));
    let output = if is_dll {
        compile::compile_dll_file(&cli.inputs[0], &options)?
    } else {
        if cli
            .inputs
            .iter()
            .any(|p| p.extension().and_then(|e| e.to_str()).is_some_and(|e| e.eq_ignore_ascii_case("dll")))
        {
            return Err(Error::new("Pass either a single `.dll` file or one or more `.cs` files, not both"));
        }
        compile::compile_cs_files(&cli.inputs, &options)?
    };

    if let Some(ref out_path) = cli.output {
        if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)
                .map_err(|e| scout::error::Error::new(format!("{}: {e}", parent.display())))?;
        }
        std::fs::write(out_path, &output.bytes)
            .map_err(|e| scout::error::Error::new(format!("{}: {e}", out_path.display())))?;
    }

    eprintln!(
        "Compiled program 0x{:08X}: {} bytes, {} types, {} functions, {} exports",
        output.identifier,
        output.bytes.len(),
        output.type_count,
        output.function_count,
        output.exports.len()
    );

    if cli.verify {
        let report = compile::vm::verify_program(&output.bytes, &options.dependencies)?;
        eprintln!(
            "Verified: {} instructions, {} functions, raw_unresolved={}, readable_unresolved={}, balance checked ({} exits, {} joins)",
            report.instruction_count,
            report.function_count,
            report.raw_unresolved,
            report.readable_unresolved,
            report.balance_exits_checked,
            report.balance_joins_checked,
        );
        if report.raw_unresolved != 0 || report.readable_unresolved != 0 {
            return Err(Error::new(format!(
                "Verification failed: compiled output contains unresolved sites (raw={}, readable={})",
                report.raw_unresolved,
                report.readable_unresolved
            )));
        }
    }

    if cli.disassemble || cli.decompile || cli.source_view {
        let program = scout::program::Program::parse(output.bytes.clone())?;
        let insns = program.instructions()?;
        if cli.disassemble {
            let mut buf = Vec::new();
            scout::disasm::disassemble(
                &program,
                &insns,
                &mut buf,
                None,
                &scout::names::HashNames::default(),
            )?;
            print!("{}", String::from_utf8_lossy(&buf));
        }
        if cli.decompile || cli.source_view {
            let mut syms = symbols::Symbols::default();
            scout::builtins::install(&mut syms);
            let mut dep_map = symbols::Dependencies::new();
            syms.add_program(&program, &insns);
            for d in &options.dependencies {
                if let Ok(di) = d.instructions() {
                    syms.add_program(d, &di);
                    dep_map.insert(d.identifier, std::sync::Arc::clone(d));
                }
            }
            syms.finalize_roles();
            let mut emitter = scout::lower::Emitter::new(&program, &syms, &dep_map);
            let mut buf = Vec::new();
            emitter.listing(
                &insns,
                &mut buf,
                scout::lower::ListingOptions { source_input: cli.source_view, ..Default::default() },
            )?;
            let text = String::from_utf8_lossy(&buf);
            if cli.source_view {
                let (rendered, _stats) = scout::source::convert(&text, &program, &syms.roles);
                print!("{rendered}");
            } else {
                print!("{text}");
            }
        }
    }

    Ok(())
}
