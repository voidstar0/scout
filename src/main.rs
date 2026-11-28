//! Decompile v0x6F SC VM bytecode into a C# VM listing, or print a lossless disassembly.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use clap::Parser;

use scout::driver::{self, Mode, Settings, Target};
use scout::error::Result;
use scout::program;
use scout::symbols::{self, Dependencies, Symbols};

#[derive(Parser, Debug)]
#[command(version, about)]
struct Cli {
    /// Inflated script payload, or a directory searched recursively for payloads.
    input: PathBuf,

    /// Output file (for a file input; default stdout) or output directory (for a directory input;
    /// default: next to each input as `<name>.cs` / `<name>.disasm.txt`).
    #[arg(short, long)]
    output: Option<PathBuf>,

    /// Only emit the function starting at this PC (decimal or 0x-prefixed); repeatable.
    #[arg(short, long = "function", value_name = "PC", value_parser = parse_pc)]
    functions: Vec<u64>,

    /// Reference C# listing with symbol wrappers, or a directory of them; repeatable.
    #[arg(short, long = "symbols", value_name = "PATH")]
    symbols: Vec<PathBuf>,

    /// Imported program providing type and call metadata, or a directory of them; repeatable.
    #[arg(short, long = "dependency", value_name = "PATH")]
    dependencies: Vec<PathBuf>,

    /// Hash name table (TSV of `0xHASH<TAB>name`, as written by sc-unhash); repeatable.
    #[arg(short, long = "names", value_name = "PATH")]
    names: Vec<PathBuf>,

    /// Game executable: fills in each native call's hash from its wrapper.
    #[arg(long, value_name = "PATH")]
    exe: Option<PathBuf>,

    /// Proposed native names (TSV of `0xHASH64<TAB>NAME`); emitted as `Guessed_NAME`; needs --exe.
    #[arg(long = "native-names", value_name = "PATH", requires = "exe")]
    native_names: Vec<PathBuf>,

    /// For a directory input, do not link the directory's programs to each other as dependencies.
    #[arg(long)]
    isolated: bool,

    /// Print decoded opcodes, operands and handler RVAs instead of C#.
    #[arg(long)]
    disassemble: bool,

    /// Emit the original explicit stack transcript instead of readable expressions and named calls.
    #[arg(long, conflicts_with = "disassemble")]
    raw: bool,

    /// Emit the source view: classes, methods and fields rebuilt from the type table, as a
    /// reading aid (docs/source-view.md). The VM listing remains the exact form.
    #[arg(long, conflicts_with_all = ["disassemble", "raw"])]
    source: bool,

    /// Type database from `sc-types` (TSV) for the source view and for collection.
    #[arg(long, value_name = "TSV")]
    types: Option<PathBuf>,

    /// Emit resumable, per-program evidence for the sc-types solver.
    #[arg(long, requires = "output", conflicts_with_all = ["source", "raw", "disassemble", "functions", "assume_bounded_pointers"])]
    collect_source_types: bool,

    /// Add to or override the built-in source-view name table (TSV); repeatable.
    #[arg(long, value_name = "TSV", requires = "source")]
    source_names: Vec<PathBuf>,

    /// Assume (not prove) that a callee given the address of an evaluation-stack temporary stays
    /// inside that temporary and does not keep the address, and that no escaped frame address
    /// reaches a compiler scratch cell. Lets more functions leave the array form; the listing
    /// header states the assumption
    #[arg(long)]
    assume_bounded_pointers: bool,

    /// Include every local type record in the C# preamble.
    #[arg(long)]
    type_table: bool,

    /// Exit with status 1 if the C# contains unresolved sites.
    #[arg(long)]
    strict: bool,
}

fn parse_pc(text: &str) -> std::result::Result<u64, String> {
    symbols::parse_int(text).map_err(|e| e.to_string())
}

const EXIT_UNRESOLVED: u8 = 1;
const EXIT_FAILURE: u8 = 2;

fn main() -> ExitCode {
    let cli = Cli::parse();
    let code = match run(&cli) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("sc-decompiler: {error}");
            ExitCode::from(EXIT_FAILURE)
        }
    };
    scout::profile::report();
    code
}

fn run(cli: &Cli) -> Result<ExitCode> {
    if let Some(path) = &cli.types {
        scout::source::types::load(path)
            .map_err(|error| scout::error::Error::new(format!("{}: {error}", path.display())))?;
    }
    let mut source_names = if cli.source {
        scout::source::SourceNames::builtin()
    } else {
        scout::source::SourceNames::default()
    };
    for path in &cli.source_names {
        source_names
            .load(path)
            .map_err(|error| scout::error::Error::new(format!("{}: {error}", path.display())))?;
    }
    let settings = Settings {
        mode: if cli.disassemble { Mode::Disassemble } else { Mode::Decompile },
        functions: (!cli.functions.is_empty()).then(|| cli.functions.iter().copied().collect::<HashSet<_>>()),
        show_types: cli.type_table,
        raw: cli.raw,
        assume_bounded_pointers: cli.assume_bounded_pointers,
        source: cli.source,
        collect_source_types: cli.collect_source_types,
        source_names,
    };
    let mut symbols = Symbols::default();
    driver::load_listings(&mut symbols, &cli.symbols)?;
    for path in &cli.names {
        symbols.hash_names.load(path)?;
    }
    for path in &cli.native_names {
        symbols.load_native_names(path)?;
    }
    let explicit_dependencies = driver::load_dependencies(&cli.dependencies)?;
    let mut dependencies = Dependencies::new();

    if cli.input.is_dir() {
        return run_directory(cli, &settings, symbols, dependencies, &explicit_dependencies);
    }

    let target = Target { path: cli.input.clone(), program: Arc::new(driver::load_program(&cli.input)?) };
    if let Some(exe) = &cli.exe {
        driver::resolve_native_hashes(&mut symbols, exe, std::slice::from_ref(&target.program))?;
    }
    driver::link(&mut symbols, &mut dependencies, std::slice::from_ref(&target.program))?;
    driver::link(&mut symbols, &mut dependencies, &explicit_dependencies)?;
    let report = driver::translate_file(&target, &symbols, &dependencies, &settings, cli.output.as_deref())?;
    if !report.is_clean() {
        eprintln!("{}", report.summary());
    }
    Ok(exit_code(cli.strict && !report.is_clean(), false))
}

fn run_directory(
    cli: &Cli,
    settings: &Settings,
    mut symbols: Symbols,
    mut dependencies: Dependencies,
    explicit_dependencies: &[Arc<program::Program>],
) -> Result<ExitCode> {
    let paths = driver::find_programs(&cli.input)?;
    let mut targets = Vec::with_capacity(paths.len());
    let mut load_failures = 0usize;
    for path in paths {
        match driver::load_program(&path) {
            Ok(program) => targets.push(Target { path, program: Arc::new(program) }),
            Err(error) => {
                eprintln!("{}: error: {error}", display(&path, &cli.input));
                load_failures += 1;
            }
        }
    }
    if !cli.isolated {
        let programs: Vec<_> = targets.iter().map(|t| Arc::clone(&t.program)).collect();
        link_lenient(&mut symbols, &mut dependencies, &programs);
    }
    driver::link(&mut symbols, &mut dependencies, explicit_dependencies)?;
    if let Some(exe) = &cli.exe {
        let programs: Vec<_> = targets.iter().map(|t| Arc::clone(&t.program)).collect();
        driver::resolve_native_hashes(&mut symbols, exe, &programs)?;
    }

    let results =
        driver::translate_batch(&targets, &cli.input, cli.output.as_deref(), &symbols, &dependencies, settings);
    let mut unresolved = false;
    let mut failures = load_failures;
    for item in &results {
        let name = display(&item.input, &cli.input);
        match &item.result {
            Ok(report) if report.is_clean() => eprintln!("{name}: ok -> {}", item.output.display()),
            Ok(report) => {
                unresolved = true;
                eprintln!("{name}: {} -> {}", report.summary(), item.output.display());
            }
            Err(error) => {
                failures += 1;
                eprintln!("{name}: error: {error}");
            }
        }
    }
    let total = results.len() + load_failures;
    eprintln!("{} of {total} programs translated, {failures} failed", total - failures);
    Ok(exit_code(cli.strict && unresolved, failures > 0))
}

/// Link programs that decode; ones that do not are reported later when they are translated.
fn link_lenient(symbols: &mut Symbols, dependencies: &mut Dependencies, programs: &[Arc<program::Program>]) {
    for program in programs {
        if let Ok(instructions) = program.instructions() {
            symbols.add_program(program, &instructions);
            dependencies.insert(program.identifier, Arc::clone(program));
        }
    }
    symbols.finalize_roles();
}

fn display(path: &Path, root: &Path) -> String {
    path.strip_prefix(root).unwrap_or(path).display().to_string()
}

fn exit_code(unresolved: bool, failed: bool) -> ExitCode {
    if failed {
        ExitCode::from(EXIT_FAILURE)
    } else if unresolved {
        ExitCode::from(EXIT_UNRESOLVED)
    } else {
        ExitCode::SUCCESS
    }
}
