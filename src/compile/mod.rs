//! C# -> Roslyn CIL (`.dll`) -> RAGE v0x6F SC script bytecode compiler.
//!
//! Pipeline:
//! 1. Optional Roslyn frontend (`sdk::RoslynToolchain`) compiles `.cs` files + embedded
//!    `RageScript` SDK into a standard ECMA-335 `.dll`.
//! 2. Pure-Rust PE/CLI metadata & CIL reader (`pe_cli::CliAssembly`) decodes all types,
//!    fields, methods, signatures, attributes, `FieldRVA` blobs, and CIL bodies.
//! 3. Type layout & symbol resolver (`layout::CompiledModel`) computes RAGE object/struct
//!    layouts, GC reference bitmaps, vtables, interface tables, globals/statics, builtins,
//!    natives, and `-d` script imports.
//! 4. CIL lowerer (`cil_lower`) translates each method body to v0x6F IR (`AsmFunction`).
//! 5. Binary serializer (`encode::build_program`) encodes opcodes/operands, patches branches,
//!    switch tables, and call targets, and writes the complete `scrProgram` payload.

pub mod cil_lower;
pub mod encode;
pub mod layout;
pub mod pe_cli;
pub mod sdk;
pub mod vm;

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::compile::encode::{build_program, FuncId, ProgramSpec};
use crate::compile::layout::{CompiledModel, LayoutContext};
use crate::compile::pe_cli::CliAssembly;
use crate::compile::sdk::RoslynToolchain;
use crate::error::{Error, Result};
use crate::program::Program;
use crate::rpf::pe::PeImage;

/// Options controlling C# / `.dll` compilation to v0x6F bytecode.
#[derive(Clone, Default)]
pub struct CompileOptions {
    /// Override the 32-bit program identifier (`hdr+0x10`).
    pub program_id: Option<u32>,
    /// Dependency `.t59` programs for resolving imported types/methods.
    pub dependencies: Vec<Arc<Program>>,
    /// Optional path to `game_scarlett_master.exe` for resolving `[NativeHash]` -> RVA.
    pub exe: Option<PathBuf>,
    /// Optional explicit path to the `dotnet` binary.
    pub dotnet: Option<PathBuf>,
    /// Pass `-optimize+` to Roslyn (default: true).
    pub optimize: bool,
    /// Inject the embedded `RageScript` SDK attributes/types when compiling `.cs` files (default: true).
    pub include_sdk: bool,
}

impl CompileOptions {
    pub fn standard() -> Self {
        Self { optimize: true, include_sdk: true, ..Self::default() }
    }
}

/// Summary and output bytes of a successful compilation.
pub struct CompileOutput {
    pub bytes: Vec<u8>,
    pub identifier: u32,
    pub type_count: usize,
    pub function_count: usize,
    pub func_pcs: HashMap<String, u32>,
    pub main_pc: Option<u32>,
    pub exports: Vec<(u32, u32)>,
}

/// Compile one or more `.cs` source files into a v0x6F program payload.
pub fn compile_cs_files(files: &[PathBuf], options: &CompileOptions) -> Result<CompileOutput> {
    let toolchain = RoslynToolchain::discover(options.dotnet.as_deref())?;
    let dll_bytes = toolchain.compile_cs_to_dll(files, options.optimize, options.include_sdk)?;
    compile_dll_bytes(dll_bytes, options)
}

/// Compile an in-memory C# source snippet into a v0x6F program payload.
pub fn compile_cs_source(source: &str, options: &CompileOptions) -> Result<CompileOutput> {
    let scratch = std::env::temp_dir().join(format!(
        "sc-src-{}-{}",
        std::process::id(),
        NEXT_SRC_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&scratch).map_err(|e| Error::new(format!("{}: {e}", scratch.display())))?;
    let path = scratch.join("Script.cs");
    let res = (|| -> Result<CompileOutput> {
        std::fs::write(&path, source).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
        compile_cs_files(&[path.clone()], options)
    })();
    let _ = std::fs::remove_dir_all(&scratch);
    res
}

static NEXT_SRC_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Compile an ECMA-335 `.dll` file into a v0x6F program payload.
pub fn compile_dll_file(path: &Path, options: &CompileOptions) -> Result<CompileOutput> {
    let bytes = std::fs::read(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
    compile_dll_bytes(bytes, options)
}

/// Compile raw ECMA-335 `.dll` bytes into a v0x6F program payload.
pub fn compile_dll_bytes(dll_bytes: Vec<u8>, options: &CompileOptions) -> Result<CompileOutput> {
    let asm = CliAssembly::parse(dll_bytes)?;
    let native_hash_to_rva = build_native_hash_map(options.exe.as_deref(), &options.dependencies)?;
    let ctx = LayoutContext {
        program_id_override: options.program_id,
        dependencies: options.dependencies.clone(),
        native_hash_to_rva,
    };
    let mut model = CompiledModel::build(&asm, &ctx)?;
    let functions = cil_lower::lower_all(&asm, &mut model)?;

    let spec = ProgramSpec {
        identifier: model.identifier,
        main_func: model.main_func,
        functions,
        types: model.types.clone(),
        exports: model.exports.clone(),
        imports: model.imports.clone(),
        globals_size: model.globals_size,
        globals_align: model.globals_align,
        global_ref_slots: model.global_ref_slots.clone(),
        statics_size: model.statics_size,
        statics_align: model.statics_align,
    };

    let built = build_program(&spec)?;
    let mut func_pcs = HashMap::new();
    for (&fid, &pc) in &built.func_pcs {
        if let Some(name) = model.func_names.get(&fid) {
            func_pcs.insert(name.clone(), pc);
        } else if Some(fid) == model.main_func {
            func_pcs.insert("__Startup".into(), pc);
        }
    }
    let main_pc = model.main_func.and_then(|f: FuncId| built.func_pcs.get(&f).copied());
    let exports = model.exports.iter().filter_map(|e| built.func_pcs.get(&e.func).map(|&pc| (e.name_hash, pc))).collect();

    Ok(CompileOutput {
        bytes: built.bytes,
        identifier: model.identifier,
        type_count: model.types.len(),
        function_count: spec.functions.len(),
        func_pcs,
        main_pc,
        exports,
    })
}

/// Build a native `hash64 -> wrapper RVA` map from `--exe` by scanning dependency native calls
/// (plus the known wrappers in `crate::symbols::Symbols::default()`).
fn build_native_hash_map(exe: Option<&Path>, dependencies: &[Arc<Program>]) -> Result<HashMap<u64, u32>> {
    let mut map: HashMap<u64, u32> =
        crate::symbols::KNOWN_NATIVE_WRAPPERS.iter().map(|&(rva, hash, _)| (hash, rva)).collect();
    let Some(exe_path) = exe else {
        return Ok(map);
    };
    let data = std::fs::read(exe_path).map_err(|e| Error::new(format!("{}: {e}", exe_path.display())))?;
    let pe = PeImage::parse(data)?;
    for dep in dependencies {
        if let Ok(insns) = dep.instructions() {
            for ins in &insns {
                if ins.opcode == crate::op::CALL_NATIVE {
                    let rva = ins.u(0, 4) as u32;
                    if let Some(hash) = crate::natives::wrapper_hash(&pe, rva) {
                        map.entry(hash).or_insert(rva);
                    }
                }
            }
        }
    }
    Ok(map)
}
