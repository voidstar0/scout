//! The source view (`--source`): a class-structured, source-like rendering of a finished VM
//! listing. It is a reading aid; the VM listing remains the exact form. See
//! `docs/source-view.md`.
//!
//! Input is the complete listing text plus the program's type metadata. Function bodies are
//! parsed into a small syntax tree, rewritten and printed. Whatever is not understood is kept
//! verbatim: an unreadable statement as its own text, an unreadable function as its original
//! lines with a `// not converted` marker.

mod aggregate;
mod cleanup;
mod closures;
mod derived;
mod events;
mod fixed;
mod fold;
mod globals;
mod listing;
mod model;
mod names;
mod native_types;
mod recover;
mod rewrite;
mod signatures;
mod storage;
mod subscription;
mod syntax;
#[cfg(test)]
mod tests;
pub mod types;
mod typing;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::LazyLock;

use regex::Regex;

use crate::program::Program;
use crate::roles::{RoleIndex, TypeRef};

use listing::{Function, Listing, Tables, Width};
use model::{ClassKind, Field, Method, Model, Role};
use names::Key;
pub use names::SourceNames;
use syntax::{Expr, Stmt};

/// Conversion counts for one program.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub functions: usize,
    /// Functions whose every statement was read.
    pub converted: usize,
    /// Functions with readable blocks and an unreadable statement or expression.
    pub partial: usize,
    /// First unreadable fragment of each partial function, when debug is enabled.
    pub partial_sites: Vec<(u32, String)>,
    /// Functions kept verbatim, with the reason.
    pub verbatim: Vec<(u32, String)>,
    /// The listing itself was not recognised; the output is the input.
    pub unrecognised: bool,
    /// Distinct source-name rows applied in this program.
    pub names_used: usize,
}

static MECHANICAL: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^(func_[0-9A-F]{6}|Virtual\d+_Type\d+_[0-9A-F]{6})$").expect("regex"));
static PC_SUFFIX: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"_[0-9A-F]{6}$").expect("regex"));
static GENERATED_NAME: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^(Callback|Create_|CreateArray_)").expect("regex"));

/// Generated helper classes whose content the source view expresses otherwise (or whose
/// members are self-describing forwarders); they are not repeated.
fn dropped_helper(name: &str, text: &str) -> bool {
    text.contains("private readonly VmValue handle;")
        || name.starts_with("Virtual_type_")
        || name.starts_with("Program_")
        || name.starts_with("Builtin_")
        || matches!(
            name,
            "Natives"
                | "ThisProgram"
                | "Hashes"
                | "NewArray"
                | "NewObject"
                | "Box"
                | "Unbox"
                | "Intrinsics"
                | "VirtualFunctionHandle"
                | "Arrays"
                | "Callbacks"
                | "Dispatchers"
                | "ScriptCalls"
        )
}

fn this_param(function: &Function) -> Option<&str> {
    function.params.first().map(|param| param.name.as_str())
}

/// Facts about one function body needed to place functions in classes.
#[derive(Default)]
struct Sites {
    /// Local calls: (callee, first argument is the caller's first parameter).
    calls: Vec<(usize, bool)>,
    /// Delegate bindings: (bound function pc, target is the caller's first parameter).
    bindings: Vec<(u32, bool)>,
}

fn sites(function: &Function, body: &[Stmt], model: &Model, tables: &Tables) -> Sites {
    let mut found = Sites::default();
    let this = this_param(function);
    let is_this = |expr: &Expr| this.is_some_and(|this| expr.is_name(this));
    // Variables holding a function handle of this program.
    let mut handles: HashMap<String, u32> = HashMap::new();
    let handle_of = |expr: &Expr| -> Option<u32> {
        let (callee, args) = expr.as_call()?;
        if callee != "Vm.Function" || args.len() != 2 {
            return None;
        }
        let (Expr::Num(program), Expr::Num(pc)) = (&args[0], &args[1]) else { return None };
        (rewrite::parse_number(program)? == u64::from(model.program)).then_some(rewrite::parse_number(pc)? as u32)
    };
    fn locals(stmts: &[Stmt], visit: &mut dyn FnMut(&str, &Expr)) {
        for stmt in stmts {
            match stmt {
                Stmt::Local { name, init: Some(init), .. } => visit(name, init),
                Stmt::If { then, otherwise, .. } => {
                    locals(then, visit);
                    if let Some(otherwise) = otherwise {
                        locals(otherwise, visit);
                    }
                }
                Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } | Stmt::Block(body) => {
                    locals(body, visit)
                }
                Stmt::Switch { sections, .. } => sections.iter().for_each(|s| locals(&s.body, visit)),
                _ => {}
            }
        }
    }
    locals(body, &mut |name, init| {
        if let Some(pc) = handle_of(init) {
            handles.insert(name.to_string(), pc);
        }
    });
    syntax::walk_exprs(body, &mut |expr| {
        let Some((callee, args)) = expr.as_call() else { return };
        if let Some(&index) = model.by_name.get(&callee) {
            found.calls.push((index, args.first().is_some_and(&is_this)));
        } else if callee == "Builtin_System_Delegate.Ctor" && args.len() == 3 {
            let pc = match &args[2] {
                Expr::Name(variable) => handles.get(variable).copied(),
                other => handle_of(other),
            };
            if let Some(pc) = pc {
                found.bindings.push((pc, is_this(&args[1])));
            }
        } else if let Some(&(program, pc)) = tables.bindings.get(&callee) {
            if program == model.program && args.len() == 1 {
                found.bindings.push((pc, is_this(&args[0])));
            }
        }
    });
    found
}

/// Make instance methods of the functions that are only ever called on, or bound to, the
/// `this` of methods of one class chain.
fn place_instances(model: &mut Model, functions: &[Function], all: &[Option<Sites>]) {
    let mut callers = vec![Vec::new(); functions.len()];
    for (caller, sites) in all.iter().enumerate() {
        let Some(sites) = sites else { continue };
        for &(callee, on_this) in &sites.calls {
            callers[callee].push((caller, on_this));
        }
        for &(pc, on_this) in &sites.bindings {
            if let Some(&callee) = model.by_pc.get(&pc) {
                callers[callee].push((caller, on_this));
            }
        }
    }
    loop {
        let mut changed = false;
        for (index, function) in functions.iter().enumerate() {
            if model.methods[index].role != Role::Static || function.params.is_empty() || callers[index].is_empty() {
                continue;
            }
            let classes = callers[index]
                .iter()
                .map(|&(caller, on_this)| if on_this && caller != index { model.methods[caller].class } else { None })
                .collect::<Option<Vec<_>>>();
            let Some(classes) = classes else { continue };
            // The most basic class among the callers; all others must derive from it.
            let base = classes.iter().copied().find(|candidate| {
                classes.iter().all(|other| model.derives(model.classes[*other].id, model.classes[*candidate].id))
            });
            if let Some(base) = base {
                model.methods[index].class = Some(base);
                model.methods[index].role = Role::Instance;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn name_methods(model: &mut Model, functions: &[Function]) {
    let mut cleaned: HashMap<String, usize> = HashMap::new();
    for function in functions {
        if !MECHANICAL.is_match(&function.name) {
            let name = rewrite::clean_name(&function.name);
            *cleaned.entry(PC_SUFFIX.replace(name, "").into_owned()).or_default() += 1;
        }
    }
    for (index, function) in functions.iter().enumerate() {
        let method = &model.methods[index];
        let supplied = match method.role {
            Role::Virtual { slot } | Role::Override { slot } | Role::Interface { slot, .. } => {
                method.class.and_then(|class| model.slot_name(model.classes[class].id, slot))
            }
            _ => None,
        }
        .or_else(|| model.names.get(Key::Function(model.program, function.pc)));
        model.methods[index].name = if let Some(name) = supplied {
            name.to_string()
        } else if MECHANICAL.is_match(&function.name) {
            match method.role {
                Role::Static => format!("func_{:06X}", function.pc),
                Role::Instance => format!("Method_{:06X}", function.pc),
                Role::Virtual { slot } | Role::Override { slot } => format!("Slot{slot}"),
                Role::Interface { method, .. } => format!("Slot{method}"),
            }
        } else {
            let name = rewrite::clean_name(&function.name);
            let short = PC_SUFFIX.replace(name, "").into_owned();
            if cleaned.get(&short) == Some(&1) && !GENERATED_NAME.is_match(&short) && !short.is_empty() {
                short
            } else {
                name.to_string()
            }
        };
    }
}

fn field_type(field: &Field) -> String {
    if let Some(ty) = field.inferred {
        return ty.to_string();
    }
    let widths: Vec<Width> = field.widths.iter().copied().collect();
    match widths.as_slice() {
        [Width::W32] => "int".to_string(),
        [Width::W8] => "byte".to_string(),
        [Width::W16] => "short".to_string(),
        [Width::F32] => "float".to_string(),
        [Width::F64] => "double".to_string(),
        [] | [Width::W64] | [Width::Ref] | [Width::W64, Width::Ref] => {
            if field.types.len() == 1 {
                field.types.iter().next().cloned().unwrap_or_default()
            } else {
                "Value".to_string()
            }
        }
        _ => "Value".to_string(),
    }
}

struct Emitted {
    /// Lines of the member, indented for a class body.
    lines: Vec<String>,
    order: (u32, u32),
}

fn signature_line(text: &str, pc: u32, note: &str) -> String {
    format!("    {text:<47} // 0x{pc:06X}{note}")
}

fn param_type(
    model: &Model,
    tables: &Tables,
    hints: &signatures::Hints,
    index: usize,
    param: &listing::Param,
) -> String {
    let key = (index, param.name.clone());
    if hints.by_ref.contains(&key) {
        return format!("ref {}", rewrite::type_text(model, tables, &param.ty));
    }
    hints
        .parameters
        .get(&key)
        .map(|hint| hint.to_string())
        .unwrap_or_else(|| rewrite::type_text(model, tables, &param.ty))
}

fn result_type(model: &Model, tables: &Tables, hints: &signatures::Hints, index: usize, function: &Function) -> String {
    if hints.returns.contains(&index) {
        "bool".to_string()
    } else {
        hints.result_types.get(&index).cloned().unwrap_or_else(|| rewrite::type_text(model, tables, &function.ret))
    }
}

fn emit_method(
    function: &Function,
    method: &Method,
    model: &Model,
    tables: &Tables,
    body: Option<&[Stmt]>,
    reason: Option<&'static str>,
    event: Option<&events::EventParam>,
    hints: &signatures::Hints,
    index: usize,
) -> Vec<String> {
    let mut lines = Vec::new();
    let mut research_comment = false;
    for comment in &function.comments {
        // The relation to the class is now part of the declaration.
        if comment.starts_with("// Virtual override:") || comment.starts_with("// Virtual implementation:") {
            continue;
        }
        if comment.starts_with("// Inferred") {
            research_comment = !comment.starts_with("// Inferred factory:")
                && !comment.starts_with("// Inferred callback: delegate target only");
        } else if comment.starts_with("// Typed parameters:") || comment.starts_with("// Program ") {
            research_comment = false;
        }
        if !research_comment {
            lines.push(format!("    {comment}"));
        }
    }
    for (other, slot) in &method.also {
        lines.push(format!("    // Also the entry of slot {slot} of {}.", model.label(*other)));
    }
    let Some(body) = body else {
        lines.push(format!("    // not converted: {}", reason.unwrap_or("unreadable")));
        let mut signature = false;
        for line in &function.lines {
            if !signature && line.trim_start().starts_with("public static ") {
                lines.push(format!("{line} // 0x{:06X}", function.pc));
                signature = true;
            } else {
                lines.push(line.clone());
            }
        }
        return lines;
    };
    let instance = method.role != Role::Static;
    let params: Vec<String> = function
        .params
        .iter()
        .skip(usize::from(instance))
        .map(|param| {
            format!(
                "{} {}",
                param_type(model, tables, hints, index, param),
                hints.parameter_names.get(&(index, param.name.clone())).unwrap_or(&param.name)
            )
        })
        .collect();
    let ret = result_type(model, tables, hints, index, function);
    let params = event.map_or_else(|| params.join(", "), |event| format!("{} {}", model.label(event.ty), event.name));
    let mechanical = MECHANICAL.is_match(&function.name);
    let (head, note) = match &method.role {
        Role::Static => (format!("public static {ret} {}({params})", method.name), String::new()),
        Role::Instance => (format!("{ret} {}({params})", method.name), String::new()),
        Role::Virtual { slot } => (
            format!("public virtual {ret} {}({params})", method.name),
            if mechanical { String::new() } else { format!(", slot {slot}") },
        ),
        Role::Override { slot } => (
            format!("public override {ret} {}({params})", method.name),
            if mechanical { String::new() } else { format!(", slot {slot}") },
        ),
        Role::Interface { slot, interface, method: number } => {
            if mechanical {
                (
                    format!("{ret} {}.{}({params})", model.label(*interface), method.name),
                    format!(", vtable slot {slot}"),
                )
            } else {
                (
                    format!("public {ret} {}({params})", method.name),
                    format!(
                        ", vtable slot {slot}, implements {}.{}",
                        model.label(*interface),
                        model
                            .slot_name(*interface, *number)
                            .map(str::to_string)
                            .unwrap_or_else(|| format!("Slot{number}"))
                    ),
                )
            }
        }
    };
    if body.is_empty() {
        lines.push(signature_line(&format!("{head} {{ }}"), function.pc, &note));
        return lines;
    }
    lines.push(signature_line(&head, function.pc, &note));
    lines.push("    {".to_string());
    syntax::print_stmts(body, 2, &mut lines);
    lines.push("    }".to_string());
    lines
}

fn has_raw(body: &[Stmt]) -> bool {
    raw_fragment(body).is_some()
}

fn raw_fragment(body: &[Stmt]) -> Option<&str> {
    fn stmts(body: &[Stmt]) -> Option<&str> {
        body.iter().find_map(|stmt| match stmt {
            Stmt::Raw(text) => Some(text.as_str()),
            Stmt::If { then, otherwise, .. } => stmts(then).or_else(|| stmts(otherwise.as_deref()?)),
            Stmt::For { init, body, .. } => {
                init.as_deref().and_then(|init| stmts(std::slice::from_ref(init))).or_else(|| stmts(body))
            }
            Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::Block(body)
            | Stmt::LambdaLocal { body, .. } => stmts(body),
            Stmt::Switch { sections, .. } => sections.iter().find_map(|section| stmts(&section.body)),
            _ => None,
        })
    }
    if let Some(raw) = stmts(body) {
        return Some(raw);
    }
    let mut raw = None;
    syntax::walk_exprs(body, &mut |expr| {
        if let Expr::Raw(text, false) = expr {
            raw.get_or_insert(text.as_str());
        }
    });
    raw
}

/// Render the source view of a finished VM listing.
pub fn convert(text: &str, program: &Program, roles: &RoleIndex) -> (String, Stats) {
    convert_with_names(text, program, roles, &SourceNames::default())
}

/// Render the source view with a supplied names table.
pub fn convert_with_names(text: &str, program: &Program, roles: &RoleIndex, names: &SourceNames) -> (String, Stats) {
    convert_with_modref(text, program, roles, names, None, &|_, _, _, _| None, &|_, _, _, _| None)
}

pub(crate) fn convert_with_modref(
    text: &str,
    program: &Program,
    roles: &RoleIndex,
    names: &SourceNames,
    script_name: Option<&str>,
    modref: &dyn Fn(u32, u32, usize, usize) -> Option<crate::lower::modref::Use>,
    native_modref: &dyn Fn(u32, u64, usize, usize) -> Option<crate::lower::modref::Use>,
) -> (String, Stats) {
    let Some(parsed) = listing::split(text) else {
        return (text.to_string(), Stats { unrecognised: true, ..Stats::default() });
    };
    let mut model = Model::new(program, roles, &parsed.functions, names);
    model.name_script_class(script_name);
    convert_listing_with_modref(parsed, model, Some(program), modref, native_modref)
}

#[cfg(test)]
fn convert_listing(parsed: Listing, model: Model) -> (String, Stats) {
    convert_listing_with_modref(parsed, model, None, &|_, _, _, _| None, &|_, _, _, _| None)
}

fn convert_listing_with_modref(
    parsed: Listing,
    mut model: Model,
    program: Option<&Program>,
    modref: &dyn Fn(u32, u32, usize, usize) -> Option<crate::lower::modref::Use>,
    native_modref: &dyn Fn(u32, u64, usize, usize) -> Option<crate::lower::modref::Use>,
) -> (String, Stats) {
    let mut stats = Stats::default();
    if std::env::var_os("SC_SOURCE_ROUNDTRIP").is_some() {
        for function in &parsed.functions {
            if let Err(problem) = syntax::roundtrip(&function.body) {
                eprintln!("source-view-roundtrip {:08X}:{:06X}: {problem}", model.program, function.pc);
            }
        }
    }
    let tables = { let _p = crate::profile::span("src.tables"); listing::tables(&parsed) };
    let storage = { let _p = crate::profile::span("src.storage_helpers"); storage::Helpers::new(&parsed) };
    let mut bodies: Vec<Option<Vec<Stmt>>> = {
        let _p = crate::profile::span("src.parse_bodies");
        parsed.functions.iter().map(|function| syntax::parse_body(&function.body)).collect()
    };
    let all_sites: Vec<Option<Sites>> = {
        let _p = crate::profile::span("src.sites");
        parsed
            .functions
            .iter()
            .zip(&bodies)
            .map(|(function, body)| body.as_ref().map(|body| sites(function, body, &model, &tables)))
            .collect()
    };
    {
        let _p = crate::profile::span("src.place_and_name");
        place_instances(&mut model, &parsed.functions, &all_sites);
        name_methods(&mut model, &parsed.functions);
    }

    let mut hints = { let _p = crate::profile::span("src.signatures"); signatures::infer(&parsed.functions, &model, &tables, &mut bodies) };
    if program.is_some() {
        let _p = crate::profile::span("src.db_signatures");
        types::database::signatures(&model, &parsed.functions, &mut hints);
    }
    let global_widths = {
        let _p = crate::profile::span("src.global_widths");
        if bodies.iter().any(|body| body.as_deref().is_none_or(has_raw)) {
            Default::default()
        } else {
            globals::widths(&bodies, &tables)
        }
    };
    let mut helpers = { let _p = crate::profile::span("src.recover_setters"); recover::setters(&model, &tables, &parsed.functions, &mut bodies) };
    let subscriptions = { let _p = crate::profile::span("src.subscription"); subscription::recover(&model, &tables, &parsed.functions, &mut bodies, &mut helpers) };
    let event_params = { let _p = crate::profile::span("src.events"); events::group(&subscriptions, &parsed.functions, &model, &tables, &mut bodies) };
    let mut used_partial_globals = std::collections::BTreeSet::new();
    let mut uses = Vec::new();
    let mut globals = std::collections::BTreeSet::new();
    let inference = { let _p = crate::profile::span("src.types_index"); program.map(|_| types::render::Index::new(&model, &tables, &parsed.functions)) };
    let mut local_types: Vec<Option<_>> = (0..bodies.len()).map(|_| None).collect();
    {
        let _p_loop = crate::profile::span("src.main_fn_loop");
        for (index, body) in bodies.iter_mut().enumerate() {
            let Some(body) = body else { continue };
            let method = &model.methods[index];
            let instance = method.role != Role::Static;
            if has_raw(body) {
                continue;
            }
            {
                let _p = crate::profile::span("src.fn.folds");
                cleanup::drop_empty_original(body);
                if let Some(class) = method.class {
                    if model.classes[class].kind == ClassKind::Struct {
                        if let Some(receiver) = this_param(&parsed.functions[index]) {
                            fold::generic_receivers(body, receiver, &tables);
                        }
                    }
                }
                if let Some(receiver) = this_param(&parsed.functions[index]).filter(|_| instance) {
                    fold::reference_fallbacks(body, receiver);
                }
                fold::forwarded_results(body, &tables);
                if let Some(receiver) = this_param(&parsed.functions[index]).filter(|_| instance) {
                    fold::boxed_structs(body, &model, &tables, receiver);
                }
                fold::packed_values(body);
                fold::boxed_arrays(body, &tables);
            }
            let call_modref = |callee: &str, index, arity| {
                if let Some(native) = callee.strip_prefix("Natives.").and_then(|name| tables.natives.get(name)) {
                    let rva = u32::try_from(names::hex(&native.rva, None)?).ok()?;
                    let hash = names::hex(&native.hash, Some(16))?;
                    return native_modref(rva, hash, index, arity);
                }
                let identity = rewrite::imported_id(callee).or_else(|| {
                    let function = model.by_name.get(callee)?;
                    Some((model.program, parsed.functions[*function].pc))
                });
                let (program, pc) = identity?;
                modref(program, pc, index, arity)
            };
            {
                let _p = crate::profile::span("src.fn.modref_folds");
                fold::result_addresses(body, &|callee, index, arity| {
                    matches!(call_modref(callee, index, arity),
                        Some(crate::lower::modref::Use::Bounded { lo, hi, writes: false, .. }) if lo >= 0 && hi <= 8)
                });
                fold::bounded_frame_arguments(body, &call_modref);
            }
            let mut inferred = {
                let _p = crate::profile::span("src.fn.types_infer");
                inference.as_ref().map(|evidence| evidence.infer(index, body))
            };
            for (part, body) in std::iter::once(body)
                .chain(helpers.iter_mut().filter(|helper| helper.context == index).map(|helper| &mut helper.body))
                .enumerate()
            {
                let mut ctx = rewrite::Context {
                    model: &model,
                    tables: &tables,
                    functions: &parsed.functions,
                    index,
                    this: instance.then(|| this_param(&parsed.functions[index]).map(str::to_string)).flatten(),
                    typed: if part == 0 {
                        inferred.as_mut().map(|types| std::mem::take(&mut types.layouts)).unwrap_or_default()
                    } else {
                        HashMap::new()
                    },
                    uses: Default::default(),
                    globals: Default::default(),
                    global_widths: &global_widths,
                    partial_globals: Default::default(),
                    receivers: Default::default(),
                    argument_names: Default::default(),
                    named_fields: Default::default(),
                    views: Default::default(),
                    rendered_types: Default::default(),
                };
                {
                    let _p = crate::profile::span("src.fn.rewrite");
                    storage.pair_returns(body, &tables);
                    ctx.rewrite(body, &call_modref);
                    storage.buffer_copies(&mut ctx, body);
                    if let Some(program) = program {
                        storage::constant_arrays(program, &ctx, body);
                    }
                }
                let renamed = { let _p = crate::profile::span("src.fn.cleanup"); cleanup::run(&mut ctx, body) };
                if part == 0 {
                    if let Some(types) = &mut inferred {
                        types.labels = std::mem::take(&mut types.labels)
                            .into_iter()
                            .map(|(old, ty)| (renamed.get(&old).cloned().unwrap_or(old), ty))
                            .collect();
                    }
                }
                { let _p = crate::profile::span("src.fn.finish"); ctx.finish(body); }
                uses.extend(ctx.uses.into_inner());
                globals.extend(ctx.globals.into_inner());
                used_partial_globals.extend(ctx.partial_globals.into_inner());
            }
            local_types[index] = inferred;
        }
    }
    drop(inference);
    for found in uses {
        if let Some(class) = model.class_of(found.owner) {
            let field = model.classes[class].fields.entry(found.offset).or_default();
            field.widths.extend(found.width);
            field.types.extend(found.ty);
        }
    }

    let field_labels = rewrite::field_labels(&model);
    for (index, (function, body)) in parsed.functions.iter().zip(&mut bodies).enumerate() {
        if let Some(body) = body {
            if !has_raw(body) {
                if function.ret == "void" {
                    cleanup::tail_switch(body);
                }
                if let Some(class) = model.methods[index].class {
                    rewrite::nested_field_names(&model, body, class, function, &field_labels);
                }
            }
        }
    }

    for (index, (function, body)) in parsed.functions.iter().zip(&mut bodies).enumerate() {
        if let Some(body) = body.as_mut().filter(|body| !has_raw(body)) {
            if event_params[index].is_none() {
                storage.borrowed_event(body, function, index, &mut hints);
            }
        }
    }
    {
        let _p = crate::profile::span("src.post_typing_closures_derived");
        typing::infer(&mut model, &parsed.functions, &mut bodies, &mut helpers, &mut hints);
        typing::direct_results(&model, &tables, &parsed.functions, &mut bodies, &mut hints);
    }
    let closures = { let _p = crate::profile::span("src.closures_fold"); closures::fold(&parsed, &tables, &model, &mut bodies, &helpers, program) };
    globals.retain(|slot| !closures.globals.contains(slot));
    {
        let _p = crate::profile::span("src.post_storage_aliases");
        for (index, body) in bodies.iter_mut().enumerate() {
            let Some(body) = body.as_mut().filter(|body| !has_raw(body)) else { continue };
            storage.rewrite(body);
            cleanup::stable_aliases(body, &parsed.functions[index], model.methods[index].role != Role::Static);
            typing::direct_locals(body);
        }
        for helper in &mut helpers {
            storage.rewrite(&mut helper.body);
        }
    }
    let derived = { let _p = crate::profile::span("src.derived_fields"); derived::fields(&model, &parsed.functions, &tables, &mut bodies, &mut helpers) };
    {
        let _p = crate::profile::span("src.params_and_hashes");
        for (index, (function, body)) in parsed.functions.iter().zip(&mut bodies).enumerate() {
            if let Some(body) = body {
                typing::name_private_parameters(&model, function, index, body, &mut hints);
            }
        }
        derived::virtual_parameters(&model, &parsed.functions, &mut bodies, &event_params, &derived, &mut hints);
        typing::hash_contexts(&model, &tables, &mut bodies, &parsed.functions, &hints);
        typing::apply_table_parameters(&model, &parsed.functions, &mut bodies, &event_params, &mut hints);
    }
    if program.is_some() {
        let _p = crate::profile::span("src.types_apply");
        let inference = types::render::Index::new(&model, &tables, &parsed.functions);
        for (index, (body, local)) in bodies.iter_mut().zip(local_types).enumerate() {
            if let (Some(body), Some(local)) = (body, local) {
                inference.apply(index, body, local, &mut hints, event_params[index].is_some(), &derived);
            }
        }
    }
    stats.functions = parsed.functions.len();
    let mut members: BTreeMap<Option<usize>, Vec<Emitted>> = BTreeMap::new();
    for (index, function) in parsed.functions.iter().enumerate() {
        let method = &model.methods[index];
        let body = bodies[index].as_deref();
        match body {
            None => stats.verbatim.push((function.pc, syntax::failure(&function.body))),
            Some(body) => {
                if let Some(raw) = raw_fragment(body) {
                    stats.partial += 1;
                    if std::env::var_os("SC_SOURCE_DEBUG").is_some() {
                        let fragment = raw.lines().next().unwrap_or("").chars().take(140).collect();
                        stats.partial_sites.push((function.pc, fragment));
                    }
                } else {
                    stats.converted += 1;
                }
            }
        }
        if closures.functions.contains(&index) {
            continue;
        }
        let opaque = body.is_some_and(has_raw);
        let lines = emit_method(
            function,
            method,
            &model,
            &tables,
            body.filter(|_| !opaque),
            Some(if opaque { "unreadable statement retains the VM locals" } else { "statement structure not read" }),
            event_params[index].as_ref(),
            &hints,
            index,
        );
        let order = match method.role {
            Role::Override { slot } | Role::Virtual { slot } | Role::Interface { slot, .. } => (0, slot),
            Role::Instance => (1, function.pc),
            Role::Static => (2, function.pc),
        };
        members.entry(method.class).or_default().push(Emitted { lines, order });
    }

    for helper in helpers {
        let addresses: Vec<_> = helper.sites.iter().map(|pc| format!("0x{pc:06X}")).collect();
        let mut lines = vec![
            format!("    // Inlined sites (first visible instruction) {}", addresses.join(", ")),
            format!("    protected {} {}({})", helper.ret, helper.name, helper.params),
            "    {".to_string(),
        ];
        syntax::print_stmts(&helper.body, 2, &mut lines);
        lines.push("    }".to_string());
        let class = model.methods[helper.context].class;
        members.entry(class).or_default().push(Emitted { lines, order: (3, helper.sites[0]) });
    }
    let used_widths: globals::Widths =
        used_partial_globals.into_iter().map(|slot| (slot, global_widths[&slot])).collect();
    let out = { let _p = crate::profile::span("src.emit"); emit(&parsed, &tables, &model, members, &stats, &globals, &used_widths, &hints, &closures, &derived) };
    stats.names_used = model.names.used();
    let shortened = { let _p = crate::profile::span("src.shorten_labels"); model::shorten_labels(out) };
    (shortened, stats)
}

fn emit(
    parsed: &Listing,
    tables: &Tables,
    model: &Model,
    mut members: BTreeMap<Option<usize>, Vec<Emitted>>,
    stats: &Stats,
    globals: &std::collections::BTreeSet<u32>,
    used_widths: &globals::Widths,
    hints: &signatures::Hints,
    closures: &closures::Recovered,
    derived: &derived::Names,
) -> String {
    let mut out: Vec<String> = Vec::new();
    out.extend(parsed.preamble.iter().cloned());
    out.push(format!(
        "// Source view: {} functions, {} converted, {} with opaque statements, {} with unreadable structure.",
        stats.functions,
        stats.converted,
        stats.partial,
        stats.verbatim.len()
    ));
    out.push("// A reading aid, not compilable code; the VM listing of the same script is the exact form.".to_string());
    out.push(
        "// Type_/Interface_XXXXXXXX: a type known by its name hash. field_NN: the field at byte offset 0xNN."
            .to_string(),
    );
    out.push(
        "// SlotN: virtual method N of the declaring type. Method_PC / func_PC: a function at bytecode address PC."
            .to_string(),
    );
    out.push("// The trailing `// 0x...` on a method is its bytecode address.".to_string());
    out.push("// Table names take precedence. Descriptive local names can be derived from usage.".to_string());
    if model.script_class.is_some() {
        out.push("// A type marked `Name derived from script name` uses the hash-verified script name.".to_string());
    }
    if !derived.is_empty() {
        out.push("// Fields marked `derived` are named from observed producers or types.".to_string());
    }
    out.push(String::new());
    let namespace = crate::names::program_name(model.program).map_or_else(
        || format!("Script_{:08X}", model.program),
        |name| name.split('.').map(crate::lower::source::identifier).collect::<Vec<_>>().join("."),
    );
    out.push(format!("namespace {namespace};"));

    for (&(program, slot), &width) in used_widths {
        if width < 8 {
            let name = model.global_name(program, slot);
            let scope = if program == model.program { "Program".to_string() } else { model::program_scope(program) };
            out.push(format!("// {scope}.{name} accesses the low {width} bytes of global slot {slot}."));
        }
    }

    // Each class is followed by the classes derived from it.
    let mut order: Vec<usize> = Vec::new();
    fn place(model: &Model, parent: Option<usize>, order: &mut Vec<usize>) {
        for index in 0..model.classes.len() {
            let base = match model.classes[index].parent {
                TypeRef::Script(id) => model.class_of(id),
                _ => None,
            };
            if base == parent && !order.contains(&index) {
                order.push(index);
                place(model, Some(index), order);
            }
        }
    }
    place(model, None, &mut order);
    let mut data_only: Vec<String> = Vec::new();
    let mut silent: Vec<String> = Vec::new();
    let mut optional_types = Vec::new();
    for index in order {
        let class = &model.classes[index];
        let methods = members.remove(&Some(index));
        if class.kind == ClassKind::Interface {
            // Declared from the signatures of the local implementations.
            let implemented = model.implementers(class.id);
            if implemented.is_empty() && methods.is_none() {
                silent.push(model::unqualified_label(&class.label).to_string());
                continue;
            }
            out.push(String::new());
            out.push(format!(
                "// Type {}, an interface; signatures are those of its implementations here.",
                class.id.index
            ));
            if let Some(full) = model.verified_type_name(class.id) {
                out.push(format!("// Verified type: {full}"));
            }
            out.push(format!("interface {}", class.label));
            out.push("{".to_string());
            for (slot, index) in implemented {
                if methods.as_ref().is_some_and(|bodies| bodies.iter().any(|body| body.order == (0, slot))) {
                    continue;
                }
                let function = &parsed.functions[index];
                let params: Vec<String> = function
                    .params
                    .iter()
                    .skip(1)
                    .map(|param| {
                        format!(
                            "{} {}",
                            param_type(model, tables, hints, index, param),
                            hints.parameter_names.get(&(index, param.name.clone())).unwrap_or(&param.name)
                        )
                    })
                    .collect();
                let ret = result_type(model, tables, hints, index, function);
                let name = model.slot_name(class.id, slot).map(str::to_string).unwrap_or_else(|| format!("Slot{slot}"));
                out.push(format!("    {ret} {name}({});", params.join(", ")));
            }
            if let Some(mut methods) = methods {
                methods.sort_by_key(|member| member.order);
                for method in methods {
                    out.push(String::new());
                    out.extend(method.lines);
                }
            }
            out.push("}".to_string());
            continue;
        }
        let generated = model.verified_type_name(class.id).is_some_and(model::compiler_generated_type);
        if methods.is_none() && class.fields.is_empty() && !generated && !closures.classes.contains(&index) {
            silent.push(model::unqualified_label(&class.label).to_string());
            continue;
        }
        let keyword = match class.kind {
            ClassKind::Class => "class",
            ClassKind::Struct => "struct",
            ClassKind::Interface => "interface",
        };
        let mut bases: Vec<String> = Vec::new();
        if class.kind == ClassKind::Class {
            bases.extend(model.label_ref(class.parent));
        }
        bases.extend(class.interfaces.iter().map(|(interface, _)| model.label(*interface)));
        let heritage = if bases.is_empty() { String::new() } else { format!(" : {}", bases.join(", ")) };
        let fields: Vec<String> = class
            .fields
            .iter()
            .map(|(offset, field)| {
                let ty = types::database::field(model, class.id, *offset, Some(&field.widths))
                    .unwrap_or_else(|| field_type(field));
                if let Some(label) = model.field_name(class.id, *offset) {
                    format!("public {ty} {label};")
                } else if let Some(label) = derived.get(&(class.id, *offset)) {
                    format!("public {ty} {label}; /* derived */")
                } else {
                    format!("public {ty} field_{offset:02X};")
                }
            })
            .collect();
        if class.kind == ClassKind::Interface && methods.is_none() {
            continue;
        }
        let Some(mut methods) = methods else {
            let mut declaration = Vec::new();
            if let Some(full) = model.verified_type_name(class.id) {
                declaration.push(format!("// Verified type: {full}"));
            }
            declaration.push(format!("{keyword} {}{heritage} {{ {} }}", class.label, fields.join(" ")));
            if closures.classes.contains(&index) || (generated && class.fields.is_empty()) {
                optional_types.push((&class.label, declaration));
            } else {
                data_only.extend(declaration);
            }
            continue;
        };
        out.push(String::new());
        let derived_label = if model.script_class == Some(index) { " Name derived from script name." } else { "" };
        out.push(format!("// Type {}, {} bytes.{derived_label}", class.id.index, class.size));
        if let Some(full) = model.verified_type_name(class.id) {
            out.push(format!("// Verified type: {full}"));
        }
        out.push(format!("{keyword} {}{heritage}", class.label));
        out.push("{".to_string());
        for field in &fields {
            out.push(format!("    {field}"));
        }
        methods.sort_by_key(|member| member.order);
        let mut previous_short = false;
        for (i, member) in methods.iter().enumerate() {
            let short = member.lines.len() == 1;
            if i > 0 || !fields.is_empty() {
                if !(short && previous_short) {
                    out.push(String::new());
                }
            }
            out.extend(member.lines.iter().cloned());
            previous_short = short;
        }
        out.push("}".to_string());
    }
    let data_section = out.len();
    if !silent.is_empty() {
        out.push(String::new());
        out.push(format!("// Local types with no code or field access in this script: {}.", silent.join(", ")));
    }

    out.push(String::new());
    out.push("// Functions that belong to no class.".to_string());
    out.push("static class Program".to_string());
    out.push("{".to_string());
    for slot in globals {
        let ty = used_widths
            .get(&(model.program, *slot))
            .map(|width| globals::field_type(*width).to_string())
            .or_else(|| types::database::global(model, *slot))
            .unwrap_or_else(|| "Value".to_string());
        out.push(format!("    public static {ty} {};", model.global_name(model.program, *slot)));
    }
    let mut statics = members.remove(&None).unwrap_or_default();
    statics.sort_by_key(|member| member.order);
    for (i, member) in statics.iter().enumerate() {
        if i > 0 || !globals.is_empty() {
            out.push(String::new());
        }
        out.extend(member.lines.iter().cloned());
    }
    out.push("}".to_string());

    // An inferred signature or another rendered declaration can still carry the type
    // even after the closure's allocation and every delegate binding disappeared.
    fn words(line: &str) -> impl Iterator<Item = &str> {
        line.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
    }
    if !optional_types.is_empty() {
        let candidates: HashSet<_> =
            optional_types.iter().map(|(label, _)| label.split('<').next().unwrap_or(label)).collect();
        let mut referenced: HashSet<_> = out
            .iter()
            .chain(&data_only)
            .filter(|line| !line.trim_start().starts_with("//"))
            .flat_map(|line| words(line))
            .filter_map(|word| candidates.get(word).copied())
            .collect();
        loop {
            let prior = optional_types.len();
            optional_types.retain(|(label, declaration)| {
                let base = label.split('<').next().unwrap_or(label);
                if !referenced.contains(base) {
                    return true;
                }
                referenced.extend(
                    declaration
                        .last()
                        .into_iter()
                        .flat_map(|line| words(line))
                        .filter_map(|word| candidates.get(word).copied()),
                );
                data_only.extend(declaration.iter().cloned());
                false
            });
            if optional_types.len() == prior {
                break;
            }
        }
    }
    if !data_only.is_empty() {
        data_only.splice(0..0, [String::new(), "// Types with data only (closures, records).".to_string()]);
        out.splice(data_section..data_section, data_only);
    }

    // Helper code the view does not express some other way, when still referred to.
    let body_text = out.join("\n");
    let words: HashSet<&str> =
        body_text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| !w.is_empty()).collect();
    let kept: Vec<&listing::Helper> = parsed
        .helpers
        .iter()
        .filter(|helper| {
            !dropped_helper(&helper.name, &helper.lines.join("\n")) && words.contains(helper.name.as_str())
        })
        .collect();
    if !kept.is_empty() {
        out.push(String::new());
        out.push("// VM support code referred to above, as in the VM listing.".to_string());
        out.push("static class Support".to_string());
        out.push("{".to_string());
        for helper in kept {
            out.extend(helper.lines.iter().map(|line| {
                if helper.name != "PairValues" {
                    return line.clone();
                }
                let mut updated = String::new();
                for token in line.split_inclusive(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                    let end = token.trim_end_matches(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).len();
                    let (word, separator) = token.split_at(end);
                    updated.push_str(if tables.pair_methods.iter().any(|method| method == word) {
                        rewrite::native_name(model, tables, word)
                    } else {
                        word
                    });
                    updated.push_str(separator);
                }
                updated
            }));
        }
        out.push("}".to_string());
    }

    if !tables.natives.is_empty() {
        out.push(String::new());
        out.push("// Natives used by this script: name, wrapper address, 64-bit hash.".to_string());
        for (name, native) in &tables.natives {
            out.push(format!("//   {:<40} {}  {}", rewrite::native_name(model, tables, name), native.rva, native.hash));
        }
    }
    let mut text = out.join("\n");
    text.push('\n');
    text
}
