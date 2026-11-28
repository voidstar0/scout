//! Input discovery, symbol loading and per-program output.

use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use rayon::prelude::*;

use crate::disasm;
use crate::error::{Error, Result};
use crate::lower::{Emitter, ListingOptions};
use crate::program::{self, Program};
use crate::symbols::{Dependencies, Symbols};

const OUTPUT_BUFFER: usize = 1 << 20;
/// Bytes needed to recognise a program by its header signature.
const SIGNATURE_PROBE: usize = 0x24;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Decompile,
    Disassemble,
}

impl Mode {
    fn extension(self) -> &'static str {
        match self {
            Mode::Decompile => "cs",
            Mode::Disassemble => "disasm.txt",
        }
    }
}

pub struct Settings {
    pub mode: Mode,
    pub functions: Option<HashSet<u64>>,
    pub show_types: bool,
    pub raw: bool,
    /// See `ListingOptions::assume_bounded_pointers`.
    pub assume_bounded_pointers: bool,
    /// Emit the source view (`source::convert`) of the listing instead of the listing.
    pub source: bool,
    pub collect_source_types: bool,
    pub source_names: crate::source::SourceNames,
}

/// Unresolved-site statistics for one decompiled program.
#[derive(Clone, Copy, Debug, Default)]
pub struct Report {
    pub unresolved_sites: usize,
    pub unresolved_opcodes: usize,
}

impl Report {
    pub fn is_clean(&self) -> bool {
        self.unresolved_sites == 0
    }

    pub fn summary(&self) -> String {
        format!("{} unresolved instruction sites across {} opcodes", self.unresolved_sites, self.unresolved_opcodes)
    }
}

/// A program to translate, with the name shown in its listing preamble.
pub struct Target {
    pub path: PathBuf,
    pub program: Arc<Program>,
}

impl Target {
    fn source_name(&self) -> String {
        self.path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
    }
}

pub fn load_program(path: &Path) -> Result<Program> {
    let data = fs::read(path).map_err(|e| with_path(path, &e))?;
    Program::parse(data).map_err(|e| Error::new(format!("{}: {e}", path.display())))
}

/// Every program file under `dir` (recursively), recognised by its header signature, sorted.
pub fn find_programs(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    for path in walk(dir)? {
        if starts_with_signature(&path)? {
            found.push(path);
        }
    }
    Ok(found)
}

/// Every C# reference listing under `dir` (recursively), sorted.
fn find_listings(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    for path in walk(dir)? {
        if path.extension().is_some_and(|ext| ext == "cs") {
            let text = fs::read_to_string(&path).unwrap_or_default();
            if Symbols::is_listing(&text) {
                found.push(path);
            }
        }
    }
    Ok(found)
}

/// Every regular file under `dir`, recursively, sorted.
pub fn walk(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(current) = pending.pop() {
        for entry in fs::read_dir(&current).map_err(|e| with_path(&current, &e))? {
            let path = entry.map_err(|e| with_path(&current, &e))?.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.is_file() {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn starts_with_signature(path: &Path) -> Result<bool> {
    let mut header = Vec::with_capacity(SIGNATURE_PROBE);
    File::open(path)
        .and_then(|file| file.take(SIGNATURE_PROBE as u64).read_to_end(&mut header))
        .map_err(|e| with_path(path, &e))?;
    Ok(program::has_signature(&header))
}

/// Load reference listings (files, or directories searched for `.cs` listings).
pub fn load_listings(symbols: &mut Symbols, paths: &[PathBuf]) -> Result<()> {
    for path in paths {
        let listings = if path.is_dir() { find_listings(path)? } else { vec![path.clone()] };
        for listing in listings {
            symbols.load_listing(&listing)?;
        }
    }
    Ok(())
}

/// Load dependency programs (files, or directories of programs).
pub fn load_dependencies(paths: &[PathBuf]) -> Result<Vec<Arc<Program>>> {
    let mut programs = Vec::new();
    for path in paths {
        let files = if path.is_dir() { find_programs(path)? } else { vec![path.clone()] };
        for file in files {
            programs.push(Arc::new(load_program(&file)?));
        }
    }
    Ok(programs)
}

/// Resolve the native hash of every native wrapper the programs call, from the executable.
pub fn resolve_native_hashes(symbols: &mut Symbols, executable: &Path, programs: &[Arc<Program>]) -> Result<()> {
    let data = fs::read(executable).map_err(|e| with_path(executable, &e))?;
    let pe = crate::rpf::pe::PeImage::parse(data)?;
    if crate::natives::verified_guid_contract(&pe) {
        for method in [4, 5] {
            symbols.builtins.entry((21, method)).or_insert(crate::analysis::Signature { arguments: 4, returns: 1 });
        }
        symbols
            .builtin_types
            .insert(0x8000_0015, crate::program::TypeInfo { name: "System.Guid".into(), size: 16, flags: 0x000D_2005 });
    }
    // Builtin method slot counts and type descriptors recovered from this executable build.
    if crate::builtins::verified(&pe) {
        crate::builtins::install(symbols);
        crate::builtins::install_modref(symbols, &pe);
    }
    // Mod/Ref summaries of native pointer arguments, each row re-checked against this executable.
    crate::native_modref::install(symbols, &pe);
    for program in programs {
        for ins in program.instructions()?.iter().filter(|i| i.opcode == crate::op::CALL_NATIVE) {
            let rva = ins.u(0, 4);
            if let std::collections::hash_map::Entry::Vacant(slot) = symbols.native_hashes.entry(rva) {
                if let Some(hash) = crate::natives::wrapper_hash(&pe, rva as u32) {
                    slot.insert(hash);
                }
            }
        }
    }
    Ok(())
}

/// Register programs as dependencies: their types become resolvable and their functions callable.
pub fn link(symbols: &mut Symbols, dependencies: &mut Dependencies, programs: &[Arc<Program>]) -> Result<()> {
    for program in programs {
        let instructions = program.instructions()?;
        symbols.add_program(program, &instructions);
        dependencies.insert(program.identifier, Arc::clone(program));
    }
    symbols.finalize_roles();
    Ok(())
}

/// Translate one program into `out`.
pub fn translate(
    target: &Target,
    symbols: &Symbols,
    dependencies: &Dependencies,
    settings: &Settings,
    mut out: &mut dyn Write,
) -> Result<Report> {
    let program = &target.program;
    let instructions = program.instructions()?;
    let functions = settings.functions.as_ref();
    if settings.mode == Mode::Disassemble {
        disasm::disassemble(program, &instructions, out, functions, &symbols.hash_names)?;
        out.flush()?;
        return Ok(Report::default());
    }
    let source = target.source_name();
    let options = ListingOptions {
        functions,
        source: Some(&source),
        show_types: settings.show_types,
        raw: settings.raw,
        source_input: settings.source || settings.collect_source_types,
        // Whole-function stack recovery can keep overlapping dataflow states.
        // Keep the exact stack operations in exceptionally large source bodies.
        source_stack_limit: (settings.source || settings.collect_source_types).then_some(16_384),
        assume_bounded_pointers: settings.assume_bounded_pointers
            || (settings.source && std::env::var_os("SC_STRICT_SOURCE").is_none()),
    };
    let mut emitter = Emitter::new(program, symbols, dependencies);
    if (settings.source || settings.collect_source_types) && !settings.raw {
        let mut listing = Vec::new();
        {
            let _p = crate::profile::span("driver.emitter_listing");
            emitter.listing(&instructions, &mut listing, options)?;
        }
        let listing = String::from_utf8(listing).map_err(|e| Error::new(e.to_string()))?;
        let modref = |identifier, pc, index, arity| {
            if std::env::var_os("SC_NO_MODREF").is_some() {
                return None;
            }
            let uses = crate::lower::modref::summary(symbols, dependencies, program, identifier, pc)?;
            (uses.len() == arity).then(|| uses.get(index).copied()).flatten()
        };
        if settings.collect_source_types {
            crate::source::types::collect(
                &listing,
                program,
                &symbols.roles,
                &symbols.scripts,
                &instructions,
                &modref,
                &mut out,
            )?;
            out.flush()?;
            return Ok(Report {
                unresolved_sites: emitter.unresolved_sites(),
                unresolved_opcodes: emitter.unresolved_opcodes(),
            });
        }
        let native_modref = |rva, hash, index, arity| {
            if std::env::var_os("SC_NO_MODREF").is_some() || std::env::var_os("SC_NO_NATIVE_MODREF").is_some()
            {
                return None;
            }
            let rva = u64::from(rva);
            let modref = symbols.native_modref.get(&rva)?;
            (modref.arguments == arity && symbols.native_hashes.get(&rva) == Some(&hash))
                .then(|| modref.uses.get(index).copied())
                .flatten()
        };
        let script_name =
            symbols.hash_names.get(program.identifier).or_else(|| std::path::Path::new(&source).file_stem()?.to_str());
        let (text, stats) = {
            let _p = crate::profile::span("driver.source_convert");
            crate::source::convert_with_modref(
                &listing,
                program,
                &symbols.roles,
                &settings.source_names,
                script_name,
                &modref,
                &native_modref,
            )
        };
        if std::env::var_os("SC_SOURCE_STATS").is_some() {
            eprintln!(
                "source-view {:08X}: functions {} converted {} partial {} verbatim {} unrecognised {} names used {}",
                program.identifier,
                stats.functions,
                stats.converted,
                stats.partial,
                stats.verbatim.len(),
                u8::from(stats.unrecognised),
                stats.names_used,
            );
        }
        if std::env::var_os("SC_SOURCE_DEBUG").is_some() {
            for (pc, reason) in &stats.partial_sites {
                eprintln!("source-view-partial {:08X}:{pc:06X}: {reason}", program.identifier);
            }
            for (pc, reason) in &stats.verbatim {
                eprintln!("source-view-verbatim {:08X}:{pc:06X}: {reason}", program.identifier);
            }
        }
        out.write_all(text.as_bytes())?;
    } else {
        emitter.listing(&instructions, out, options)?;
    }
    out.flush()?;
    Ok(Report { unresolved_sites: emitter.unresolved_sites(), unresolved_opcodes: emitter.unresolved_opcodes() })
}

/// Translate one program to stdout or to `output`.
pub fn translate_file(
    target: &Target,
    symbols: &Symbols,
    dependencies: &Dependencies,
    settings: &Settings,
    output: Option<&Path>,
) -> Result<Report> {
    match output {
        None => {
            let stdout = io::stdout().lock();
            translate(target, symbols, dependencies, settings, &mut BufWriter::with_capacity(OUTPUT_BUFFER, stdout))
        }
        Some(path) if settings.collect_source_types => collect_file(target, symbols, dependencies, settings, path),
        Some(path) => {
            let mut out = create_output(path)?;
            translate(target, symbols, dependencies, settings, &mut out)
        }
    }
}

/// Outcome of translating one program in a batch.
pub struct BatchResult {
    pub input: PathBuf,
    pub output: PathBuf,
    pub result: Result<Report>,
}

/// Translate many programs in parallel. Each output goes to `output_root` (mirroring the layout
/// under `input_root`) or, without one, next to its input, named `<input file>.<extension>`.
pub fn translate_batch(
    targets: &[Target],
    input_root: &Path,
    output_root: Option<&Path>,
    symbols: &Symbols,
    dependencies: &Dependencies,
    settings: &Settings,
) -> Vec<BatchResult> {
    targets
        .par_iter()
        .map(|target| {
            let mut output = output_path(&target.path, input_root, output_root, settings.mode);
            let result = if settings.collect_source_types {
                output.set_extension("types");
                collect_file(target, symbols, dependencies, settings, &output)
            } else {
                create_output(&output).and_then(|mut out| translate(target, symbols, dependencies, settings, &mut out))
            };
            BatchResult { input: target.path.clone(), output, result }
        })
        .collect()
}

fn collect_file(
    target: &Target,
    symbols: &Symbols,
    dependencies: &Dependencies,
    settings: &Settings,
    output: &Path,
) -> Result<Report> {
    if output.is_file() {
        return Ok(Report::default());
    }
    let temporary = crate::source::types::temporary_path(output, "types");
    let result = (|| {
        let mut out = create_output(&temporary)?;
        let report = translate(target, symbols, dependencies, settings, &mut out)?;
        drop(out);
        fs::rename(&temporary, output)?;
        Ok(report)
    })();
    if result.is_err() {
        let _ = fs::remove_file(temporary);
    }
    result
}

fn output_path(input: &Path, input_root: &Path, output_root: Option<&Path>, mode: Mode) -> PathBuf {
    let mut name = input.file_name().unwrap_or_default().to_os_string();
    name.push(".");
    name.push(mode.extension());
    match output_root {
        None => input.with_file_name(name),
        Some(root) => {
            let relative = input.strip_prefix(input_root).unwrap_or(input);
            root.join(relative).with_file_name(name)
        }
    }
}

fn create_output(path: &Path) -> Result<BufWriter<File>> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| with_path(parent, &e))?;
    }
    let file = File::create(path).map_err(|e| with_path(path, &e))?;
    Ok(BufWriter::with_capacity(OUTPUT_BUFFER, file))
}

fn with_path(path: &Path, error: &io::Error) -> Error {
    Error::new(format!("{}: {error}", path.display()))
}
