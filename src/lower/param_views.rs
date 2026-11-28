//! Whole-script typed parameter views and evidence-based structural names.
//!
//! A parameter becomes a view only when its object type is established by script-wide
//! evidence: the receiver of a virtual method, the bound target of every delegate binding, or
//! the argument of every direct call. A view is presentation only: each member is the identical
//! `load_*`, `store_*` or `byte_offset` helper call on the same handle, in the same position.
//! Names added here state structure the bytecode shows (callback body, factory); they never
//! claim an authored identifier.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;

use super::callbacks;
use super::object_views::{self, call, identifier, immutable_view, known_kind, member, number, tokens};

/// Facts about one emitted function that are established outside its text.
#[derive(Clone, Debug, Default)]
pub(crate) struct FunctionFacts {
    /// Exact `new VmType(...)` metadata of the declaring type of a virtual method.
    pub(crate) self_type: Option<String>,
    pub(crate) virtual_method: bool,
    /// Not the program entry, not exported, and not referenced by any linked foreign program.
    pub(crate) closed: bool,
    /// Function-handle instructions in this program that name the function.
    pub(crate) handle_sites: usize,
    /// Entry PCs of local functions containing a direct call instruction to the function.
    pub(crate) direct_callers: BTreeSet<u32>,
}

#[derive(Default)]
pub(crate) struct Facts {
    pub(crate) program: u32,
    pub(crate) functions: HashMap<u32, FunctionFacts>,
}

/// Counts for reports; they describe presentation changes only.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Summary {
    pub(crate) typed_parameters: usize,
    pub(crate) member_accesses: usize,
    pub(crate) renamed_functions: usize,
    pub(crate) renamed_parameters: usize,
}

struct Function {
    pc: u32,
    attribute: usize,
    signature: usize,
    name: String,
    returns: String,
    params: Vec<String>,
    /// No lambdas, local functions or addressed parameter array: identifiers are plain locals.
    usable: bool,
    eligible: Vec<bool>,
    local_views: HashMap<String, String>,
}

struct CallSite {
    caller: usize,
    callee: usize,
    args: Option<Vec<String>>,
}

struct BindSite {
    binder: usize,
    callee: usize,
    arg: Option<String>,
}

#[derive(Default)]
struct Sites {
    calls: Vec<CallSite>,
    binds: Vec<BindSite>,
    /// Functions named other than as a direct call (for example a method group).
    escaped: HashSet<usize>,
    /// Local PCs still referenced by an unrecovered `Vm.Function`/`Vm.Script` expression.
    raw: HashSet<u32>,
}

fn parse(lines: &[String]) -> Option<Function> {
    let attribute = lines.iter().position(|line| line.trim().starts_with("[VmFunction(0x"))?;
    let pc = lines[attribute].trim().strip_prefix("[VmFunction(0x")?.strip_suffix(")]")?;
    let pc = u32::from_str_radix(pc, 16).ok()?;
    let signature = attribute + 1;
    let header = lines.get(signature)?.trim().strip_prefix("public static ")?.strip_suffix(')')?;
    let (returns, rest) = header.split_once(' ')?;
    let (name, parameters) = rest.split_once('(')?;
    if !identifier(name) || !identifier(returns) || lines.get(signature + 1)?.trim() != "{" {
        return None;
    }
    let mut params = Vec::new();
    for parameter in parameters.split(", ").filter(|text| !text.is_empty()) {
        let parameter = parameter.strip_prefix("VmValue ")?;
        if !identifier(parameter) {
            return None;
        }
        params.push(parameter.to_owned());
    }
    Some(Function {
        pc,
        attribute,
        signature,
        name: name.into(),
        returns: returns.into(),
        params,
        usable: false,
        eligible: Vec::new(),
        local_views: HashMap::new(),
    })
}

fn body(function: &Function, lines: &[String]) -> Range<usize> {
    function.signature + 2..lines.len()
}

fn usable(function: &Function, lines: &[String]) -> bool {
    lines[body(function, lines)].iter().all(|line| {
        let spans = tokens(line);
        !spans.iter().any(|r| {
            matches!(&line[r.clone()], "delegate" | "unsafe" | "fixed" | "stackalloc" | "__makeref" | "parameters")
        }) && !spans
            .windows(2)
            .any(|w| &line[w[0].clone()] == "=" && &line[w[1].clone()] == ">" && w[0].end == w[1].start)
    })
}

/// Every non-member occurrence of the name reads the parameter's value.
fn read_only(name: &str, lines: &[String]) -> bool {
    for line in lines {
        if !line.contains(name) {
            continue;
        }
        let spans = tokens(line);
        for (index, span) in spans.iter().enumerate() {
            if &line[span.clone()] != name {
                if line[span.clone()].strip_prefix('@') == Some(name) {
                    return false;
                }
                continue;
            }
            if member(line, span) {
                continue;
            }
            let before = line[..span.start].trim_end();
            let after = line[span.end..].trim_start();
            let mut preceding = index;
            while preceding > 0 && &line[spans[preceding - 1].clone()] == "(" {
                preceding -= 1;
            }
            let previous = preceding.checked_sub(1).map(|i| &line[spans[i].clone()]).unwrap_or("");
            if matches!(previous, "ref" | "out" | "in" | "nameof" | "VmValue" | "var")
                || before.ends_with('&')
                || before.ends_with("++")
                || before.ends_with("--")
                || after.starts_with("++")
                || after.starts_with("--")
                || after.starts_with('[')
                || after.starts_with('.')
                || after.starts_with('=') && !after.starts_with("==")
                || super::stack_lift::COMPOUND_ASSIGNMENTS.iter().any(|operator| after.starts_with(operator))
                || line.trim_start().starts_with('(') && line.contains(" = ")
            {
                return false;
            }
        }
    }
    true
}

fn local_views(lines: &[String], views: &object_views::Definitions) -> HashMap<String, String> {
    let mut result = HashMap::new();
    let mut seen = HashSet::new();
    for (at, line) in lines.iter().enumerate() {
        let Some((name, factory)) = line.trim().strip_prefix("var ").and_then(|s| s.split_once(" = ")) else {
            continue;
        };
        if !seen.insert(name.to_owned()) {
            result.remove(name);
            continue;
        }
        let Some(class) = factory.strip_suffix(".Create();") else { continue };
        if identifier(name) && views.is_view_class(class) && immutable_view(name, at, lines) {
            result.insert(name.to_owned(), class.to_owned());
        }
    }
    result
}

fn scan(functions: &[Vec<String>], parsed: &[Option<Function>], program: u32) -> (Sites, HashSet<String>) {
    let names: HashMap<&str, usize> =
        parsed.iter().enumerate().filter_map(|(i, f)| f.as_ref().map(|f| (f.name.as_str(), i))).collect();
    let mut sites = Sites::default();
    let mut identifiers: HashSet<String> = HashSet::new();
    for (caller, lines) in functions.iter().enumerate() {
        let skip = parsed[caller].as_ref().map(|f| f.signature);
        for (at, line) in lines.iter().enumerate() {
            let spans = tokens(line);
            for span in &spans {
                let ident = line[span.clone()].trim_start_matches('@');
                if !identifiers.contains(ident) {
                    identifiers.insert(ident.to_owned());
                }
            }
            if Some(at) == skip {
                continue;
            }
            for (index, span) in spans.iter().enumerate() {
                let token = &line[span.clone()];
                let arguments = || {
                    call(line, &spans, index)
                        .map(|(_, args)| args.into_iter().map(|r| line[r].trim().to_owned()).collect::<Vec<_>>())
                };
                let qualifier = |owner: &str| {
                    index >= 2
                        && &line[spans[index - 1].clone()] == "."
                        && line[spans[index - 2].clone()].starts_with(owner)
                };
                if !member(line, span) {
                    if let Some(&callee) = names.get(token) {
                        if spans.get(index + 1).is_some_and(|r| &line[r.clone()] == "(") {
                            sites.calls.push(CallSite { caller, callee, args: arguments() });
                        } else {
                            sites.escaped.insert(callee);
                        }
                    }
                } else if let Some(method) = token.strip_prefix("Bind_").filter(|_| qualifier("Callbacks")) {
                    if let Some(&callee) = names.get(method) {
                        let arg = arguments().filter(|args| args.len() == 1).map(|mut args| args.remove(0));
                        sites.binds.push(BindSite { binder: caller, callee, arg });
                    }
                } else if matches!(token, "Function" | "Script") && qualifier("Vm") {
                    if let Some(args) = arguments().filter(|args| args.len() >= 2) {
                        match (number(&args[0]), number(&args[1])) {
                            (Some(target), Some(pc)) if target == u64::from(program) => {
                                sites.raw.insert(pc as u32);
                            }
                            (Some(_), Some(_)) => {}
                            // An unreadable local reference could name any function.
                            _ => sites.raw.extend(parsed.iter().flatten().map(|f| f.pc)),
                        }
                    }
                }
            }
        }
    }
    (sites, identifiers)
}

/// `x`, or the exact cast `((VmValue)x)` object views write for a whole view value.
fn uncast(text: &str) -> &str {
    let text = text.trim();
    text.strip_prefix("((VmValue)").and_then(|s| s.strip_suffix(')')).filter(|s| identifier(s)).unwrap_or(text)
}

/// The whole text is one call whose declared result is exactly `VmValue`: a memory helper
/// (`load_kind`, `byte_offset`) or a function of this listing that returns `VmValue`.
fn value_call(text: &str, value_functions: &HashSet<&str>) -> bool {
    let spans = tokens(text);
    let Some(first) = spans.first() else { return false };
    let name = &text[first.clone()];
    let known =
        name == "byte_offset" || name.strip_prefix("load_").is_some_and(known_kind) || value_functions.contains(name);
    known && first.start == 0 && call(text, &spans, 0).is_some_and(|(end, _)| end == text.len())
}

type Proofs = HashMap<(usize, usize), String>;

fn resolve(function: &Function, index: usize, text: &str, proofs: &Proofs) -> Option<String> {
    if !function.usable {
        return None;
    }
    if let Some(class) = function.local_views.get(uncast(text)) {
        return Some(class.clone());
    }
    let parameter = function.params.iter().position(|name| name == text.trim())?;
    proofs.get(&(index, parameter)).cloned()
}

struct Access {
    receiver: String,
    member: String,
    kind: Option<String>,
    offset: u64,
    /// Value range of a whole-statement store.
    value: Option<Range<usize>>,
    end: usize,
}

struct Scope<'a> {
    params: &'a HashMap<String, String>,
    locals: &'a HashMap<String, String>,
    /// Names declared in this function with the static type `VmValue`.
    values: &'a HashSet<String>,
    returns_value: bool,
    local_functions: &'a HashSet<String>,
}

fn field_label(kind: &str, offset: u64) -> String {
    format!("{}_{offset:02X}", kind.to_ascii_uppercase())
}

fn access_at(line: &str, spans: &[Range<usize>], index: usize, scope: &Scope<'_>) -> Option<Access> {
    let span = &spans[index];
    let helper = &line[span.clone()];
    if member(line, span) {
        return None;
    }
    let (store, kind) = if helper == "byte_offset" {
        (false, None)
    } else if let Some(kind) = helper.strip_prefix("load_") {
        (false, Some(kind))
    } else if let Some(kind) = helper.strip_prefix("store_") {
        (true, Some(kind))
    } else {
        return None;
    };
    if kind.is_some_and(|kind| !known_kind(kind)) {
        return None;
    }
    let (end, args) = call(line, spans, index)?;
    if args.len() != if store { 3 } else { 2 } {
        return None;
    }
    let receiver = line[args[0].clone()].trim();
    let receiver = if scope.params.contains_key(receiver) {
        receiver
    } else if kind.is_none() && receiver != uncast(receiver) && scope.locals.contains_key(uncast(receiver)) {
        uncast(receiver)
    } else {
        return None;
    };
    let offset = number(&line[args[1].clone()])?;
    let mut end = end;
    if store {
        // Property assignments replace only whole statements, never nested expressions.
        let rest: Vec<_> = tokens(&line[end..]).into_iter().collect();
        if !line[..span.start].trim().is_empty() || rest.len() != 1 || &line[end..][rest[0].clone()] != ";" {
            return None;
        }
        end += rest[0].end;
    }
    let member = match kind {
        Some(kind) => field_label(kind, offset),
        None => format!("Address_{offset:02X}"),
    };
    Some(Access {
        receiver: receiver.into(),
        member,
        kind: kind.map(str::to_owned),
        offset,
        value: store.then(|| args[2].clone()),
        end,
    })
}

/// A view converts implicitly where the destination is certainly a `VmValue`.
fn value_context(line: &str, spans: &[Range<usize>], index: usize, scope: &Scope<'_>) -> bool {
    let name = &line[spans[index].clone()];
    let statement = line.trim();
    if scope.returns_value && statement == format!("return {name};") {
        return true;
    }
    if let Some((left, right)) = statement.split_once(" = ") {
        if right == format!("{name};") {
            if left.strip_prefix("VmValue ").is_some_and(identifier)
                || scope.values.contains(left)
                || left.starts_with("stack[") && left.ends_with(']') && scope.values.contains("stack[]")
            {
                return true;
            }
            if let Some((receiver, property)) = left.split_once('.') {
                let labelled = property.split_once('_').is_some_and(|(kind, offset)| {
                    (kind == "REF" || known_kind(&kind.to_ascii_lowercase()))
                        && !offset.is_empty()
                        && offset.bytes().all(|b| b.is_ascii_hexdigit())
                });
                if labelled && (scope.params.contains_key(receiver) || scope.locals.contains_key(receiver)) {
                    return true;
                }
            }
        }
    }
    let previous = index.checked_sub(1).map(|i| &line[spans[i].clone()]).unwrap_or("");
    let next = spans.get(index + 1).map(|r| &line[r.clone()]).unwrap_or("");
    if !matches!(previous, "(" | ",") || !matches!(next, ")" | ",") {
        return false;
    }
    let mut depth = 0usize;
    let mut position = 0usize;
    for open in (0..index).rev() {
        match &line[spans[open].clone()] {
            ")" | "]" | "}" => depth += 1,
            "," if depth == 0 => position += 1,
            "(" if depth == 0 => {
                let Some(callee) = open.checked_sub(1) else { return false };
                let token = &line[spans[callee].clone()];
                if member(line, &spans[callee]) {
                    // Generated wrappers and the runtime's `params VmValue[]` tails.
                    let owner = if callee >= 2 { &line[spans[callee - 2].clone()] } else { "" };
                    let qualified = callee < 3 || &line[spans[callee - 3].clone()] != ".";
                    let fixed = match token {
                        "Script" | "Virtual" | "Builtin" | "Native" => 3,
                        "Intrinsic" => 2,
                        _ => usize::MAX,
                    };
                    return qualified
                        && (token.starts_with("Bind_") && owner.starts_with("Callbacks")
                            || owner == "Natives"
                            || owner == "Vm" && position >= fixed);
                }
                return scope.local_functions.contains(token);
            }
            "[" | "{" if depth == 0 => return false,
            "(" | "[" | "{" => depth -= 1,
            _ => {}
        }
    }
    false
}

struct Rewriter<'a> {
    scope: Scope<'a>,
    protected: HashMap<usize, (usize, String)>,
    views: &'a mut object_views::Definitions,
    accesses: usize,
}

impl Rewriter<'_> {
    fn class(&self, receiver: &str) -> String {
        self.scope.params.get(receiver).or_else(|| self.scope.locals.get(receiver)).cloned().unwrap_or_default()
    }

    fn render(&mut self, line: &str, range: Range<usize>, spans: &[Range<usize>]) -> String {
        let mut result = String::new();
        let mut copied = range.start;
        for (index, span) in spans.iter().enumerate() {
            if span.start < copied || span.start < range.start || span.end > range.end {
                continue;
            }
            if let Some((end, text)) = self.protected.get(&span.start).cloned() {
                result.push_str(&line[copied..span.start]);
                result.push_str(&text);
                copied = end;
                continue;
            }
            if member(line, span) {
                continue;
            }
            if let Some(access) = access_at(line, spans, index, &self.scope).filter(|a| a.end <= range.end) {
                let class = self.class(&access.receiver);
                match &access.kind {
                    Some(kind) => self.views.note_access(&class, kind, access.offset, access.value.is_some()),
                    None => self.views.note_address(&class, access.offset),
                }
                self.accesses += 1;
                result.push_str(&line[copied..span.start]);
                result.push_str(&format!("{}.{}", access.receiver, access.member));
                if let Some(value) = access.value.clone() {
                    let value = self.render(line, value, spans);
                    result.push_str(&format!(" = {};", value.trim()));
                }
                copied = access.end;
            } else if self.scope.params.contains_key(&line[span.clone()]) {
                result.push_str(&line[copied..span.start]);
                if value_context(line, spans, index, &self.scope) {
                    result.push_str(&line[span.clone()]);
                } else {
                    result.push_str(&format!("((VmValue){})", &line[span.clone()]));
                }
                copied = span.end;
            }
        }
        result.push_str(&line[copied..range.end]);
        result
    }
}

fn has_access(function: &Function, lines: &[String], parameter: &str) -> bool {
    let params = HashMap::from([(parameter.to_owned(), String::new())]);
    let (locals, names) = (HashMap::new(), HashSet::new());
    let scope =
        Scope { params: &params, locals: &locals, values: &names, returns_value: false, local_functions: &names };
    lines[body(function, lines)].iter().any(|line| {
        if !line.contains(parameter)
            || (!line.contains("load_") && !line.contains("store_") && !line.contains("byte_offset"))
        {
            return false;
        }
        let spans = tokens(line);
        (0..spans.len()).any(|index| access_at(line, &spans, index, &scope).is_some())
    })
}

fn declares(lines: &[String], name: &str) -> bool {
    lines.iter().any(|line| {
        if !line.contains(name) {
            return false;
        }
        let spans = tokens(line);
        spans.windows(2).any(|w| {
            line[w[1].clone()].trim_start_matches('@') == name
                && matches!(&line[w[0].clone()], "VmValue" | "var" | "ref")
        })
    })
}

fn rename_tokens(lines: &mut [String], replacements: &HashMap<String, String>, members: bool) {
    for line in lines {
        let original = line.clone();
        for span in tokens(&original).into_iter().rev() {
            if member(&original, &span) != members {
                continue;
            }
            if let Some(replacement) = replacements.get(&original[span.clone()]) {
                line.replace_range(span, replacement);
            }
        }
    }
}

/// The single local every `return` yields, when it is declared once as a fresh allocation.
fn factory(function: &Function, lines: &[String]) -> Option<(bool, String)> {
    if function.returns != "VmValue" || !function.usable {
        return None;
    }
    let range = body(function, lines);
    let mut returned: Option<&str> = None;
    for line in &lines[range.clone()] {
        let statement = line.trim();
        if tokens(statement).first().is_none_or(|r| &statement[r.clone()] != "return") {
            continue;
        }
        let value = uncast(statement.strip_prefix("return ")?.strip_suffix(';')?);
        if !identifier(value) || returned.is_some_and(|old| old != value) {
            return None;
        }
        returned = Some(value);
    }
    let returned = returned?;
    if let Some(class) = function.local_views.get(returned) {
        return Some((false, class.clone()));
    }
    let declaration = format!("VmValue {returned} = ");
    let mut allocation = None;
    for line in &lines[range.clone()] {
        if let Some(expression) = line.trim().strip_prefix(&declaration) {
            if allocation.is_some() {
                return None;
            }
            let (array, rest) = if let Some(rest) = expression.strip_prefix("Vm.NewArray(new VmType(\"") {
                (true, rest)
            } else {
                (false, expression.strip_prefix("Vm.NewObject(new VmType(\"")?)
            };
            let (type_name, _) = rest.split_once('"')?;
            let safe: String =
                type_name.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
            let class = match safe.strip_prefix("type_") {
                Some(hash) => format!("Object_{hash}"),
                None => safe,
            };
            if class.is_empty() {
                return None;
            }
            allocation = Some((array, class));
        }
    }
    // The declaration is the only write: every other occurrence must read the value.
    let others: Vec<String> =
        lines[range].iter().filter(|line| !line.trim().starts_with(&declaration)).cloned().collect();
    read_only(returned, &others).then_some(allocation).flatten()
}

fn unused_name(base: &str, lines: &[String]) -> String {
    let used: HashSet<String> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|r| line[r].trim_start_matches('@').to_owned()))
        .collect();
    let mut name = base.to_owned();
    let mut suffix = 2;
    while used.contains(&name) {
        name = format!("{base}{suffix}");
        suffix += 1;
    }
    name
}

pub(crate) fn recover(
    functions: &mut [Vec<String>],
    facts: &Facts,
    views: &mut object_views::Definitions,
    callbacks: &mut callbacks::Definitions,
) -> Summary {
    let mut summary = Summary::default();
    let mut parsed: Vec<Option<Function>> = functions.iter().map(|lines| parse(lines)).collect();
    // Two bodies with one name or PC would make textual references ambiguous.
    let mut names = HashSet::new();
    let mut pcs = HashSet::new();
    if !parsed.iter().flatten().all(|f| names.insert(f.name.clone()) && pcs.insert(f.pc)) {
        return summary;
    }
    for (function, lines) in parsed.iter_mut().zip(functions.iter()) {
        let Some(function) = function else { continue };
        function.usable = usable(function, lines) && facts.functions.contains_key(&function.pc);
        function.local_views = local_views(lines, views);
        let range = body(function, lines);
        function.eligible =
            function.params.iter().map(|name| function.usable && read_only(name, &lines[range.clone()])).collect();
    }
    let (sites, identifiers) = scan(functions, &parsed, facts.program);
    let mut calls_by_callee: Vec<Vec<usize>> = vec![Vec::new(); parsed.len()];
    for (idx, site) in sites.calls.iter().enumerate() {
        calls_by_callee[site.callee].push(idx);
    }
    let mut binds_by_callee: Vec<Vec<usize>> = vec![Vec::new(); parsed.len()];
    for (idx, site) in sites.binds.iter().enumerate() {
        binds_by_callee[site.callee].push(idx);
    }
    let pc_of = |index: usize| parsed[index].as_ref().map(|f| f.pc);
    let fact = |index: usize| pc_of(index).and_then(|pc| facts.functions.get(&pc));

    // Structural classification shared by typing and naming.
    let mut closures = HashSet::new();
    let mut helpers = HashSet::new();
    for (index, function) in parsed.iter().enumerate() {
        let (Some(function), Some(fact)) = (function, fact(index)) else { continue };
        if !fact.closed || fact.virtual_method || sites.raw.contains(&function.pc) || sites.escaped.contains(&index) {
            continue;
        }
        let call_indices = &calls_by_callee[index];
        let binds = binds_by_callee[index].len();
        let callers: BTreeSet<u32> = call_indices.iter().filter_map(|&i| pc_of(sites.calls[i].caller)).collect();
        if fact.handle_sites > 0 && fact.direct_callers.is_empty() && call_indices.is_empty() && binds == fact.handle_sites {
            closures.insert(index);
        } else if fact.handle_sites == 0 && binds == 0 && !call_indices.is_empty() && callers == fact.direct_callers {
            helpers.insert(index);
        }
    }

    // Proven object types, grown to a fixpoint from virtual receivers and allocation views.
    let mut proofs = Proofs::new();
    let mut origins: HashMap<(usize, usize), &'static str> = HashMap::new();
    for (index, function) in parsed.iter().enumerate() {
        let (Some(function), Some(fact)) = (function, fact(index)) else { continue };
        if !fact.virtual_method || function.eligible.first() != Some(&true) {
            continue;
        }
        let Some(class) = fact.self_type.as_deref().and_then(|metadata| views.view_class(metadata, &identifiers))
        else {
            continue;
        };
        proofs.insert((index, 0), class);
    }
    loop {
        let mut added = Vec::new();
        for (index, function) in parsed.iter().enumerate() {
            let Some(function) = function else { continue };
            let arguments: Vec<(usize, Option<&[String]>)> = if closures.contains(&index) {
                binds_by_callee[index]
                    .iter()
                    .map(|&i| {
                        let site = &sites.binds[i];
                        (site.binder, site.arg.as_ref().map(std::slice::from_ref))
                    })
                    .collect()
            } else if helpers.contains(&index) {
                calls_by_callee[index]
                    .iter()
                    .map(|&i| {
                        let site = &sites.calls[i];
                        (site.caller, site.args.as_deref())
                    })
                    .collect()
            } else {
                continue;
            };
            let limit = if closures.contains(&index) { 1 } else { function.params.len() };
            for parameter in 0..limit.min(function.params.len()) {
                if !function.eligible[parameter] || proofs.contains_key(&(index, parameter)) {
                    continue;
                }
                let mut class: Option<String> = None;
                let mut complete = true;
                for (caller, args) in &arguments {
                    let Some(text) = args.and_then(|args| args.get(parameter)) else {
                        complete = false;
                        break;
                    };
                    // A recursive call forwarding the same parameter adds no new source.
                    if *caller == index && text.trim() == function.params[parameter] {
                        continue;
                    }
                    let resolved = parsed[*caller].as_ref().and_then(|f| resolve(f, *caller, text, &proofs));
                    match (resolved, &class) {
                        (Some(found), None) => class = Some(found),
                        (Some(found), Some(old)) if &found == old => {}
                        _ => {
                            complete = false;
                            break;
                        }
                    }
                }
                if let (true, Some(class)) = (complete, class) {
                    added.push(((index, parameter), class));
                }
            }
        }
        if added.is_empty() {
            break;
        }
        for (key, class) in added {
            origins.insert(key, if closures.contains(&key.0) { "closure" } else { "helper" });
            proofs.insert(key, class);
        }
    }
    // A class name must still denote the type inside the function that uses it.
    proofs.retain(|(index, _), class| !declares(&functions[*index], class));

    // Present a proven parameter only where it removes address arithmetic from the reader.
    let mut presented: HashSet<(usize, usize)> = proofs
        .keys()
        .copied()
        .filter(|&(index, parameter)| {
            let function = parsed[index].as_ref().unwrap();
            has_access(function, &functions[index], &function.params[parameter])
        })
        .collect();
    loop {
        let mut added = Vec::new();
        for site in &sites.calls {
            let (Some(caller), Some(args)) = (parsed[site.caller].as_ref(), site.args.as_ref()) else { continue };
            for (position, text) in args.iter().enumerate() {
                if !presented.contains(&(site.callee, position)) {
                    continue;
                }
                let Some(parameter) = caller.params.iter().position(|name| name == text) else { continue };
                let key = (site.caller, parameter);
                if proofs.get(&key) == proofs.get(&(site.callee, position)) && !presented.contains(&key) {
                    added.push(key);
                }
            }
        }
        if added.is_empty() {
            break;
        }
        presented.extend(added);
    }
    // A typed parameter accepts a view of its class or a `VmValue`. Any other argument of a
    // direct call (`default`, a number, an `int` local, a view of another class) would bind
    // differently or not at all, so every textual call site must pass one of those two.
    let value_functions: HashSet<&str> =
        parsed.iter().flatten().filter(|f| f.returns == "VmValue").map(|f| f.name.as_str()).collect();
    let declared_values: Vec<HashSet<String>> = functions
        .iter()
        .zip(&parsed)
        .map(|(lines, function)| {
            let Some(function) = function else { return HashSet::new() };
            let mut values: HashSet<String> = function.params.iter().cloned().collect();
            for line in &lines[body(function, lines)] {
                let statement = line.trim();
                let declaration = statement.strip_prefix("ref ").unwrap_or(statement);
                if let Some(name) = declaration.strip_prefix("VmValue ").and_then(|rest| rest.split([' ', ';']).next())
                {
                    values.insert(name.to_owned());
                }
            }
            values
        })
        .collect();
    loop {
        let mut refused = Vec::new();
        for site in &sites.calls {
            let Some(callee) = parsed[site.callee].as_ref() else { continue };
            for position in 0..callee.params.len() {
                let key = (site.callee, position);
                if !presented.contains(&key) || refused.contains(&key) {
                    continue;
                }
                let class = &proofs[&key];
                let accepted = site.args.as_ref().and_then(|args| args.get(position)).is_some_and(|text| {
                    let Some(caller) = parsed[site.caller].as_ref().filter(|f| f.usable) else { return false };
                    let text = text.trim();
                    let bare = uncast(text);
                    if let Some(found) = caller.local_views.get(bare) {
                        // Another class is acceptable only through its explicit VmValue cast.
                        found == class || text != bare
                    } else if let Some(parameter) = caller.params.iter().position(|name| name == text) {
                        !presented.contains(&(site.caller, parameter)) || &proofs[&(site.caller, parameter)] == class
                    } else {
                        declared_values[site.caller].contains(text) || value_call(text, &value_functions)
                    }
                });
                if !accepted {
                    refused.push(key);
                }
            }
        }
        if refused.is_empty() {
            break;
        }
        for key in refused {
            presented.remove(&key);
        }
    }

    let local_functions: HashSet<String> = parsed.iter().flatten().map(|f| f.name.clone()).collect();
    let by_name: HashMap<String, usize> =
        parsed.iter().enumerate().filter_map(|(i, f)| f.as_ref().map(|f| (f.name.clone(), i))).collect();
    let mut comments: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (index, lines) in functions.iter_mut().enumerate() {
        let Some(function) = parsed[index].as_ref().filter(|f| f.usable) else { continue };
        let params: HashMap<String, String> = function
            .params
            .iter()
            .enumerate()
            .filter(|(parameter, _)| presented.contains(&(index, *parameter)))
            .map(|(parameter, name)| (name.clone(), proofs[&(index, parameter)].clone()))
            .collect();
        let range = body(function, lines);
        let mut values: HashSet<String> =
            function.params.iter().filter(|name| !params.contains_key(*name)).cloned().collect();
        for line in &lines[range.clone()] {
            let statement = line.trim();
            let declaration = statement.strip_prefix("ref ").unwrap_or(statement);
            if let Some(name) = declaration.strip_prefix("VmValue ").and_then(|rest| rest.split([' ', ';']).next()) {
                values.insert(name.to_owned());
            }
            if statement.starts_with("VmValue[] stack = ") {
                values.insert("stack[]".to_owned());
            }
        }
        let mut rewriter = Rewriter {
            scope: Scope {
                params: &params,
                locals: &function.local_views,
                values: &values,
                returns_value: function.returns == "VmValue",
                local_functions: &local_functions,
            },
            protected: HashMap::new(),
            views,
            accesses: 0,
        };
        for line in &mut lines[range] {
            let spans = tokens(line);
            rewriter.protected.clear();
            // An argument already typed as the callee's view class is passed as that view.
            for (token, span) in spans.iter().enumerate() {
                let Some(&callee) = by_name.get(&line[span.clone()]).filter(|_| !member(line, span)) else { continue };
                let Some((_, args)) = call(line, &spans, token) else { continue };
                for (position, arg) in args.iter().enumerate() {
                    let Some(class) =
                        proofs.get(&(callee, position)).filter(|_| presented.contains(&(callee, position)))
                    else {
                        continue;
                    };
                    let text = line[arg.clone()].trim();
                    let view = uncast(text);
                    let typed = rewriter
                        .scope
                        .params
                        .get(view)
                        .filter(|_| view == text)
                        .or_else(|| rewriter.scope.locals.get(view));
                    if typed == Some(class) {
                        let start = arg.start + (line[arg.clone()].len() - line[arg.clone()].trim_start().len());
                        rewriter.protected.insert(start, (start + text.len(), view.to_owned()));
                    }
                }
            }
            let rendered = rewriter.render(line, 0..line.len(), &spans);
            *line = rendered;
        }
        summary.member_accesses += rewriter.accesses;
        if params.is_empty() {
            continue;
        }
        let signature = function
            .params
            .iter()
            .map(|name| format!("{} {name}", params.get(name).map(String::as_str).unwrap_or("VmValue")))
            .collect::<Vec<_>>()
            .join(", ");
        lines[function.signature] = format!("    public static {} {}({signature})", function.returns, function.name);
        for (parameter, name) in function.params.iter().enumerate() {
            let Some(class) = params.get(name) else { continue };
            summary.typed_parameters += 1;
            views.note_parameter(class);
            let evidence = match origins.get(&(index, parameter)) {
                Some(&"closure") => format!("is the bound {class}"),
                Some(_) => format!("is {class} at every direct call"),
                None => continue,
            };
            comments.entry(index).or_default().push(format!("    // Parameter {name} {evidence}"));
        }
    }

    // Structural names for anonymous functions and their bound delegate target.
    let mut renames = HashMap::new();
    for (index, lines) in functions.iter_mut().enumerate() {
        let Some(function) = parsed[index].as_ref().filter(|f| f.usable) else { continue };
        let closure = closures.contains(&index);
        if closure && function.params.first().is_some_and(|name| name == "arg0") {
            // A context object allocated by every binder is a closure; any other bound
            // object (for example the binder's own receiver) is only known to be the target.
            let allocated = sites.binds.iter().filter(|site| site.callee == index).all(|site| {
                let binder = parsed[site.binder].as_ref();
                site.arg.as_ref().is_some_and(|arg| binder.is_some_and(|f| f.local_views.contains_key(uncast(arg))))
            });
            let name = unused_name(if allocated { "closure" } else { "target" }, lines);
            let range = function.signature..lines.len();
            for comment in comments.entry(index).or_default() {
                *comment = comment.replace("// Parameter arg0 ", &format!("// Parameter {name} "));
            }
            rename_tokens(&mut lines[range], &HashMap::from([("arg0".to_owned(), name)]), false);
            summary.renamed_parameters += 1;
        }
        if function.name != format!("func_{:06X}", function.pc) {
            continue;
        }
        let (name, evidence) = match factory(function, lines) {
            Some((array, class)) => (
                format!(
                    "Inferred_Create{}_{}_{:06X}",
                    if array { "Array" } else { "" },
                    class.strip_prefix("Inferred_").unwrap_or(&class),
                    function.pc
                ),
                format!(
                    "Inferred factory: returns the {} it allocates{}",
                    if array { format!("{class} array") } else { class },
                    if closure { "; delegate target only" } else { "" }
                ),
            ),
            None if closure => (
                format!("Inferred_Callback_{:06X}", function.pc),
                "Inferred callback: delegate target only, never called directly".to_owned(),
            ),
            None => continue,
        };
        if identifiers.contains(&name) {
            continue;
        }
        comments.entry(index).or_default().insert(0, format!("    // {evidence}"));
        renames.insert(function.name.clone(), name);
    }
    if !renames.is_empty() {
        let bindings: HashMap<String, String> =
            renames.iter().map(|(old, new)| (format!("Bind_{old}"), format!("Bind_{new}"))).collect();
        for lines in functions.iter_mut() {
            rename_tokens(lines, &renames, false);
            rename_tokens(lines, &bindings, true);
        }
        for (old, new) in &bindings {
            callbacks.rename(old, new);
        }
        summary.renamed_functions = renames.len();
    }
    // One added line per function: the structural evidence, then the typed parameters.
    for (index, lines) in comments {
        let at = parsed[index].as_ref().unwrap().attribute;
        let (parameters, structural): (Vec<_>, Vec<_>) = lines
            .iter()
            .map(|line| line.trim_start_matches("    // "))
            .partition(|line| line.starts_with("Parameter "));
        let parameters: Vec<_> = parameters.iter().map(|line| line.trim_start_matches("Parameter ")).collect();
        let line = match (structural.first(), parameters.is_empty()) {
            (Some(evidence), true) => format!("    // {evidence}."),
            // "Delegate target only" already says what a closure parameter is bound to.
            (Some(evidence), false) => {
                let parameters = parameters.join("; ");
                let parameters = if evidence.contains("delegate target only") {
                    parameters.replace(" is the bound ", " is ")
                } else {
                    parameters
                };
                format!("    // {evidence}; {parameters}.")
            }
            (None, false) => format!("    // Typed parameters: {}.", parameters.join("; ")),
            (None, true) => continue,
        };
        functions[index].insert(at, line);
    }
    summary
}

#[cfg(test)]
mod tests {
    use super::*;

    const PROGRAM: u32 = 0x1234_5678;
    const SELF_TYPE: &str = "new VmType(\"type_AA\", 64, 0U, 0x00000002U)";

    fn function(pc: u32, returns: &str, name: &str, params: &[&str], body: &str) -> String {
        let params = params.iter().map(|p| format!("VmValue {p}")).collect::<Vec<_>>().join(", ");
        let body = body.lines().map(|line| format!("        {line}\n")).collect::<String>();
        format!("    [VmFunction(0x{pc:06X})]\n    public static {returns} {name}({params})\n    {{\n{body}    }}")
    }

    fn fact(self_type: bool, virtual_method: bool, handle_sites: usize, callers: &[u32]) -> FunctionFacts {
        FunctionFacts {
            self_type: self_type.then(|| SELF_TYPE.to_owned()),
            virtual_method,
            closed: true,
            handle_sites,
            direct_callers: callers.iter().copied().collect(),
        }
    }

    struct Output {
        before: String,
        before_helpers: String,
        after: String,
        helpers: String,
        summary: Summary,
    }

    /// Runs the same view and callback passes the pipeline applies before the script pass.
    fn run(sources: &[String], facts: &[(u32, FunctionFacts)]) -> Output {
        let mut views = object_views::Definitions::default();
        let mut bindings = callbacks::Definitions::default();
        let names: HashMap<u32, String> = sources
            .iter()
            .filter_map(|text| parse(&text.lines().map(str::to_owned).collect::<Vec<_>>()))
            .map(|f| (f.pc, f.name))
            .collect();
        let mut functions: Vec<Vec<String>> = sources
            .iter()
            .map(|text| {
                let lines = object_views::recover(text.lines().map(str::to_owned).collect(), &mut views);
                let handles = views.immutable_handles(&lines);
                callbacks::name_roles(callbacks::recover(lines, &mut bindings, PROGRAM, &names, &handles))
            })
            .collect();
        let join = |functions: &[Vec<String>]| functions.iter().map(|f| f.join("\n")).collect::<Vec<_>>().join("\n");
        let helpers = |views: &object_views::Definitions, bindings: &callbacks::Definitions| {
            let mut out = Vec::new();
            views.write(&mut out).unwrap();
            bindings.write(&mut out).unwrap();
            String::from_utf8(out).unwrap()
        };
        let before = join(&functions);
        let before_helpers = helpers(&views, &bindings);
        let facts = Facts { program: PROGRAM, functions: facts.iter().cloned().collect() };
        let summary = recover(&mut functions, &facts, &mut views, &mut bindings);
        Output { before, before_helpers, after: join(&functions), helpers: helpers(&views, &bindings), summary }
    }

    fn bind(target: &str, pc: u32, result: &str) -> String {
        format!(
            "VmValue v_fn{pc:X} = Vm.Function(0x{PROGRAM:08X}U, 0x{pc:06X});\nVmValue v_cb{pc:X} = Vm.NewObject(new VmType(\"System.Delegate\", 48, 2147483650U, 0x000C2000U));\nVm.Builtin(2, 0, 0, v_cb{pc:X}, {target}, v_fn{pc:X});\n{result}v_cb{pc:X});"
        )
    }

    /// A virtual method, a helper it calls, a bound closure and two factories.
    fn script() -> (Vec<String>, Vec<(u32, FunctionFacts)>) {
        let method = format!(
            "VmValue v_1 = load_u64(self, 0x8);\nstore_i32(self, 0x10, arg1);\nif (as_u32(load_i32(self, 0x10)) == 7U)\n{{\n    store_ref(self, 0x18, v_1);\n}}\nVmValue v_a = byte_offset(self, 0x20);\nfunc_000020(self, load_u64(v_a, 0x0));\nVmValue v_ctx = Vm.NewObject(new VmType(\"type_BB\", 24, 1U, 0x00000002U));\nstore_ref(v_ctx, 0x8, self);\nstore_i32(v_ctx, 0x10, load_i32(self, 0x10));\n{}\nVm.Script(0x0BADF00DU, 0x000040, 0, self, byte_offset(v_ctx, 0x10)); // func_000030\nreturn self;",
            bind("v_ctx", 0x30, "Natives.Keep(")
        );
        let helper = "if (as_u32(load_i32(owner, 0x10)) != 0)\n{\n    store_u64(owner, 0x28, arg1);\n    func_000028(owner);\n}\nNatives.Keep(owner);\nreturn;";
        let leaf = "Natives.Keep(load_u64(byte_offset(owner, 0x30), 0x8));\nreturn;";
        let closure = "VmValue v_owner = load_u64(arg0, 0x8);\nVmValue v_new = Vm.NewObject(new VmType(\"type_CC\", 32, 2U, 0x00000002U));\nstore_ref(v_new, 0x8, v_owner);\nstore_i32(v_new, 0x10, load_i32(arg0, 0x10));\nstore_u64(v_new, 0x18, arg1);\nreturn v_new;";
        let array = "VmValue v_items = Vm.NewArray(new VmType(\"type_DD\", 8, 3U, 0x000C0003U), arg0);\nNatives.Keep(v_items);\nreturn v_items;";
        let plain = "VmValue v_raw = Vm.NewObject(new VmType(\"Vector3\", 16, 4U, 0x00000002U));\nif (as_u32(arg0) == 0)\n{\n    return v_raw;\n}\nNatives.Keep(arg0);\nreturn v_raw;";
        (
            vec![
                function(0x10, "VmValue", "Virtual3_Type0_000010", &["self", "arg1"], &method),
                function(0x20, "void", "func_000020", &["owner", "arg1"], helper),
                function(0x28, "void", "func_000028", &["owner"], leaf),
                function(0x30, "VmValue", "func_000030", &["arg0", "arg1"], closure),
                function(0x38, "VmValue", "func_000038", &["arg0"], array),
                function(0x3C, "VmValue", "func_00003C", &["arg0"], plain),
            ],
            vec![
                (0x10, fact(true, true, 0, &[])),
                (0x20, fact(false, false, 0, &[0x10])),
                (0x28, fact(false, false, 0, &[0x20])),
                (0x30, fact(false, false, 1, &[])),
                (0x38, fact(false, false, 0, &[])),
                (0x3C, fact(false, false, 0, &[])),
            ],
        )
    }

    #[test]
    fn receiver_helper_and_closure_views_keep_every_helper_call() {
        let (sources, facts) = script();
        let out = run(&sources, &facts);
        let text = &out.after;
        assert!(text.contains("Virtual3_Type0_000010(Object_AA self, VmValue arg1)"), "{text}");
        assert!(text.contains("VmValue v_1 = self.U64_08;"), "{text}");
        assert!(text.contains("self.I32_10 = arg1;"), "{text}");
        assert!(text.contains("if (as_u32(self.I32_10) == 7U)"), "{text}");
        assert!(text.contains("self.REF_18 = v_1;"), "{text}");
        assert!(text.contains("VmValue v_a = self.Address_20;"), "{text}");
        // The helper's parameter has the same class, so the view itself is the argument.
        assert!(text.contains("func_000020(self, load_u64(v_a, 0x0));"), "{text}");
        assert!(text.contains("func_000020(Object_AA owner, VmValue arg1)"), "{text}");
        assert!(text.contains("owner.U64_28 = arg1;") && text.contains("func_000028(owner);"), "{text}");
        assert!(text.contains("func_000028(Object_AA owner)"), "{text}");
        assert!(text.contains("Natives.Keep(load_u64(owner.Address_30, 0x8));"), "{text}");
        // Whole uses convert implicitly only where the destination is certainly a VmValue.
        assert!(text.contains("callbackContext.REF_08 = self;"), "{text}");
        assert!(text.contains("Vm.Script(0x0BADF00DU, 0x000040, 0, self, callbackContext.Address_10);"), "{text}");
        assert!(text.contains("return self;") && text.contains("Natives.Keep(owner);"), "{text}");
        // The closure target is the allocation every binding passes.
        assert!(text.contains("Inferred_Create_Object_CC_000030(Object_BB closure, VmValue arg1)"), "{text}");
        assert!(text.contains("VmValue v_owner = closure.U64_08;"), "{text}");
        assert!(text.contains("Callbacks.Bind_Inferred_Create_Object_CC_000030(((VmValue)callbackContext))"), "{text}");
        assert!(text.contains("closure is Object_BB.") || text.contains("closure is the bound Object_BB."), "{text}");
        assert!(text.contains("owner is Object_AA at every direct call."), "{text}");
        let helpers = &out.helpers;
        assert!(helpers.contains("public sealed class Object_AA"), "{helpers}");
        assert!(helpers.contains("public static implicit operator Object_AA(VmValue handle) => new Object_AA(handle);"));
        assert!(
            helpers.contains("get => load_u64(handle, 0x8);")
                && helpers.contains("set => store_ref(handle, 0x18, value);")
        );
        assert!(helpers.contains("public VmValue Address_20 => byte_offset(handle, 0x20);"), "{helpers}");
        assert!(helpers.contains("public static VmValue Bind_Inferred_Create_Object_CC_000030(VmValue target)"));
        assert!(
            helpers.contains(&format!("Vm.Function(0x{PROGRAM:08X}U, 0x000030)"))
                && !helpers.contains("Bind_func_000030")
        );
        assert_eq!(out.summary.typed_parameters, 4);
        assert_eq!(out.summary.renamed_functions, 3);
        // Every load, store and address helper call is still written exactly once.
        let helper_calls = |text: &str| {
            ["load_", "store_", "byte_offset("].iter().map(|helper| text.matches(helper).count()).sum::<usize>()
        };
        assert_eq!(helper_calls(&out.before), helper_calls(text) + out.summary.member_accesses);
        assert_eq!(out.summary.member_accesses, 12);
    }

    #[test]
    fn structural_names_cover_factories_callbacks_and_references_only() {
        let (sources, facts) = script();
        let text = run(&sources, &facts).after;
        assert!(text.contains("Inferred_CreateArray_Object_DD_000038(VmValue arg0)"), "{text}");
        assert!(text.contains("Inferred_Create_Vector3_00003C(VmValue arg0)"), "{text}");
        assert!(text.contains("// Inferred factory: returns the Object_DD array it allocates."), "{text}");
        assert!(
            text.contains("// Inferred factory: returns the Object_CC it allocates; delegate target only"),
            "{text}"
        );
        assert!(!text.contains("site(s)") && text.lines().all(|line| line.len() <= 120), "{text}");
        // A foreign function at the same PC is named only in a comment and is not rewritten.
        assert!(text.contains("// func_000030"), "{text}");
        // A function that neither allocates its result nor is bound keeps its address name.
        assert!(text.contains("func_000020(") && text.contains("func_000028("));

        // A callback that is not a factory is named as a callback; `closure` avoids collisions.
        let body = "VmValue closure = load_u64(arg0, 0x8);\nNatives.Keep(closure);\nreturn;";
        let binder = format!("VmValue v_ctx = Vm.NewObject(new VmType(\"type_BB\", 24, 1U, 0x00000002U));\nstore_ref(v_ctx, 0x8, arg0);\n{}\nreturn;", bind("v_ctx", 0x30, "Natives.Keep("));
        let sources = vec![
            function(0x10, "void", "func_000010", &["arg0"], &binder),
            function(0x30, "void", "func_000030", &["arg0"], body),
        ];
        let out = run(&sources, &[(0x10, fact(false, false, 0, &[])), (0x30, fact(false, false, 1, &[]))]);
        assert!(out.after.contains("Inferred_Callback_000030(Object_BB closure2)"), "{}", out.after);
        assert!(out.after.contains("VmValue closure = closure2.U64_08;"), "{}", out.after);
        assert!(out.after.contains("func_000010(VmValue arg0)"), "{}", out.after);
        // A bound object that the binder did not allocate is only known to be the target.
        let binder =
            format!("VmValue v_other = load_u64(arg0, 0x8);\n{}\nreturn;", bind("v_other", 0x30, "Natives.Keep("));
        let sources = vec![
            function(0x10, "void", "func_000010", &["arg0"], &binder),
            function(0x30, "void", "func_000030", &["arg0"], body),
        ];
        let out = run(&sources, &[(0x10, fact(false, false, 0, &[])), (0x30, fact(false, false, 1, &[]))]);
        assert!(out.after.contains("Inferred_Callback_000030(VmValue target)"), "{}", out.after);
    }

    #[test]
    fn incomplete_or_ambiguous_evidence_keeps_vmvalue_parameters() {
        let (sources, facts) = script();
        let replace = |index: usize, from: &str, to: &str| {
            let mut changed = sources.clone();
            assert!(changed[index].contains(from), "{from}");
            changed[index] = changed[index].replace(from, to);
            changed
        };
        let facts_with = |pc: u32, edit: &dyn Fn(&mut FunctionFacts)| {
            let mut changed = facts.clone();
            edit(&mut changed.iter_mut().find(|(at, _)| *at == pc).unwrap().1);
            changed
        };
        let helper = "func_000020(VmValue owner, VmValue arg1)";
        let closure = "(VmValue arg0, VmValue arg1)";
        let cases: Vec<(Vec<String>, Vec<(u32, FunctionFacts)>, &str)> = vec![
            // Receiver: reassigned, exposed by reference, captured by a lambda, or addressed.
            (replace(0, "return self;", "self = arg1;\nreturn self;"), facts.clone(), "(VmValue self,"),
            (replace(0, "return self;", "Natives.Touch(ref self);\nreturn self;"), facts.clone(), "(VmValue self,"),
            (
                replace(0, "return self;", "Action keep = () => Natives.Keep(self);\nreturn self;"),
                facts.clone(),
                "(VmValue self,",
            ),
            (
                replace(0, "return self;", "VmValue[] parameters = new VmValue[] { self, arg1 };\nreturn self;"),
                facts.clone(),
                "(VmValue self,",
            ),
            (sources.clone(), facts_with(0x10, &|f| f.self_type = None), "(VmValue self,"),
            // Helper: an unproven argument, an unseen caller, a foreign reference, a handle.
            (replace(0, "func_000020(self,", "func_000020(v_1,"), facts.clone(), helper),
            (sources.clone(), facts_with(0x20, &|f| { let _ = f.direct_callers.insert(0x99); }), helper),
            (sources.clone(), facts_with(0x20, &|f| f.closed = false), helper),
            (sources.clone(), facts_with(0x20, &|f| f.handle_sites = 1), helper),
            (sources.clone(), facts_with(0x20, &|f| f.virtual_method = true), helper),
            (replace(0, "return self;", "Natives.Keep(func_000020);\nreturn self;"), facts.clone(), helper),
            (
                replace(
                    0,
                    "return self;",
                    &format!("Vm.Script(0x{PROGRAM:08X}U, 0x000020, 0, v_1, v_1);\nreturn self;"),
                ),
                facts.clone(),
                helper,
            ),
            (replace(1, "Natives.Keep(owner);", "owner = arg1;"), facts.clone(), helper),
            // Closure: an unrecovered or extra binding, a direct call, or a second target type.
            (sources.clone(), facts_with(0x30, &|f| f.handle_sites = 2), closure),
            (sources.clone(), facts_with(0x30, &|f| f.closed = false), closure),
            (
                replace(0, "return self;", "func_000030(v_1, v_1);\nreturn self;"),
                facts_with(0x30, &|f| { let _ = f.direct_callers.insert(0x10); }),
                closure,
            ),
            (
                replace(
                    0,
                    "return self;",
                    &format!("Natives.Keep(Vm.Function(0x{PROGRAM:08X}U, 0x000030));\nreturn self;"),
                ),
                facts.clone(),
                closure,
            ),
            (
                replace(
                    0,
                    "return self;",
                    &format!(
                        "{}\nreturn self;",
                        bind("v_1", 0x30, "Natives.Keep(").replace("v_fn30", "v_fn30b").replace("v_cb30", "v_cb30b")
                    ),
                ),
                facts_with(0x30, &|f| f.handle_sites = 2),
                // Still only a bound callback, so the target is named, but it has no one type.
                "(VmValue target, VmValue arg1)",
            ),
        ];
        for (index, (sources, facts, expected)) in cases.iter().enumerate() {
            let out = run(sources, facts);
            assert!(out.after.contains(expected), "case {index}: expected {expected}\n{}", out.after);
        }
        // A receiver with no member access gains nothing from a view and is left alone.
        let idle =
            vec![function(0x10, "VmValue", "Virtual3_Type0_000010", &["self"], "Natives.Keep(self);\nreturn self;")];
        let out = run(&idle, &[(0x10, fact(true, true, 0, &[]))]);
        assert_eq!(out.after, out.before);
        assert_eq!(out.summary, Summary::default());
        // Without script facts nothing is claimed.
        let (sources, _) = script();
        let out = run(&sources, &[]);
        assert_eq!(out.after, out.before);
    }

    // Audit round 23: a typed receiver is also the parameter of every direct C# call.
    #[test]
    fn a_typed_parameter_requires_a_view_or_a_vmvalue_at_every_direct_call() {
        let method = "store_i32(self, 0x10, arg1);\nNatives.Keep(load_u64(self, 0x8));\nreturn load_i32(self, 0x10);";
        let other = "new VmType(\"type_BB\", 24, 1U, 0x00000002U)";
        let virtual_fact = (0x10, fact(true, true, 0, &[]));
        let run_caller = |caller: String, facts: Vec<(u32, FunctionFacts)>| {
            run(&[function(0x10, "VmValue", "Virtual3_Type0_000010", &["self", "arg1"], method), caller], &facts)
        };
        let plain = |body: &str| {
            run_caller(
                function(0x40, "VmValue", "func_000040", &["arg0"], body),
                vec![virtual_fact.clone(), (0x40, fact(false, false, 0, &[]))],
            )
        };
        // `default` would become a null view, and a number or `int` local has no conversion.
        for body in [
            "return Virtual3_Type0_000010(default, arg0);",
            "return Virtual3_Type0_000010(0, arg0);",
            "return Virtual3_Type0_000010(unchecked(as_u64(arg0) & 0xFFFFFFFFFFFFFFF8UL), arg0);",
            "int index = 3;\nreturn Virtual3_Type0_000010(index, arg0);",
            "return Virtual3_Type0_000010(load_u64(arg0, 0x20) + 8, arg0);",
            "return Virtual3_Type0_000010(Natives.Get(arg0), arg0);",
        ] {
            let output = plain(body);
            assert!(output.after.contains("Virtual3_Type0_000010(VmValue self, VmValue arg1)"), "{}", output.after);
            assert_eq!(output.after, output.before, "{body}");
            assert_eq!(output.summary.typed_parameters, 0);
        }
        // A VmValue local or parameter converts exactly as the callee's own entry does.
        for body in [
            "VmValue v_1 = load_u64(arg0, 0x20);\nreturn Virtual3_Type0_000010(v_1, arg0);",
            "return Virtual3_Type0_000010(arg0, arg0);",
            "return Virtual3_Type0_000010(load_u64(arg0, 0x20), arg0);",
            "return Virtual3_Type0_000010(byte_offset(load_u64(arg0, 0x20), 0x8), arg0);",
            "return Virtual3_Type0_000010(func_000040(arg0), arg0);",
        ] {
            let output = plain(body);
            assert!(output.after.contains("Virtual3_Type0_000010(Object_AA self, VmValue arg1)"), "{}", output.after);
        }
        // A view of the same class is passed as that view; another class keeps its cast.
        let same = plain(&format!(
            "VmValue v_obj = Vm.NewObject({SELF_TYPE});\nstore_i32(v_obj, 0x10, arg0);\nreturn Virtual3_Type0_000010(v_obj, arg0);"
        ));
        assert!(same.after.contains("return Virtual3_Type0_000010(v_obj, arg0);"), "{}", same.after);
        assert!(same.after.contains("(Object_AA self, VmValue arg1)"));
        let different = plain(&format!(
            "VmValue v_obj = Vm.NewObject({other});\nstore_i32(v_obj, 0x10, arg0);\nreturn Virtual3_Type0_000010(v_obj, arg0);"
        ));
        assert!(
            different.after.contains("return Virtual3_Type0_000010(((VmValue)v_obj), arg0);"),
            "{}",
            different.after
        );
        assert!(different.after.contains("(Object_AA self, VmValue arg1)"));
        // A receiver of another class forwarded by a second virtual method: the callee stays
        // untyped, the caller keeps its own view.
        let mut second = fact(true, true, 0, &[]);
        second.self_type = Some(other.to_owned());
        let forwarded = run_caller(
            function(
                0x50,
                "VmValue",
                "Virtual4_Type1_000050",
                &["self", "arg1"],
                "store_i32(self, 0x14, arg1);\nreturn Virtual3_Type0_000010(self, arg1);",
            ),
            vec![virtual_fact.clone(), (0x50, second)],
        );
        assert!(forwarded.after.contains("Virtual3_Type0_000010(VmValue self, VmValue arg1)"), "{}", forwarded.after);
        assert!(forwarded.after.contains("Virtual4_Type1_000050(Object_BB self, VmValue arg1)"), "{}", forwarded.after);
        assert!(forwarded.after.contains("return Virtual3_Type0_000010(self, arg1);"));
    }

    #[test]
    fn factory_names_require_one_fresh_allocation_on_every_return() {
        let named = |body: &str| {
            let sources = vec![function(0x3C, "VmValue", "func_00003C", &["arg0"], body)];
            run(&sources, &[(0x3C, fact(false, false, 0, &[]))]).after
        };
        let fresh = "VmValue v_raw = Vm.NewObject(new VmType(\"type_EE\", 16, 4U, 0x00000002U));\nreturn v_raw;";
        assert!(named(fresh).contains("Inferred_Create_Object_EE_00003C"));
        for body in [
            fresh.replace("return v_raw;", "if (as_u32(arg0) == 0)\n{\n    return arg0;\n}\nreturn v_raw;"),
            fresh.replace("return v_raw;", "v_raw = arg0;\nreturn v_raw;"),
            fresh.replace("return v_raw;", "Natives.Touch(ref v_raw);\nreturn v_raw;"),
            fresh.replace("Vm.NewObject(new VmType(\"type_EE\", 16, 4U, 0x00000002U))", "Natives.Keep(arg0)"),
            fresh.replace("return v_raw;", "return load_u64(v_raw, 0x8);"),
        ] {
            assert!(named(&body).contains("func_00003C("), "{body}");
        }
    }

    #[test]
    fn export_compiled_differential_cases() {
        let Ok(directory) = std::env::var("SC_PARAM_VIEWS_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>9113;0168;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let (sources, facts) = script();
        let replace = |index: usize, from: &str, to: &str| {
            let mut changed = sources.clone();
            assert!(changed[index].contains(from), "{from}");
            changed[index] = changed[index].replace(from, to);
            changed
        };
        let cases = [
            sources.clone(),
            // Refused and partially refused variants must also remain identical.
            replace(0, "return self;", "self = arg1;\nreturn self;"),
            replace(0, "func_000020(self,", "func_000020(v_1,"),
            replace(1, "Natives.Keep(owner);", "Natives.Keep(byte_offset(owner, 0x8));\nstore_ref(owner, 0x8, owner);"),
            replace(3, "return v_new;", "store_ref(arg0, 0x8, v_new);\nNatives.Keep(arg0);\nreturn v_new;"),
        ];
        let mut code = RUNTIME.to_owned();
        for (index, sources) in cases.iter().enumerate() {
            let out = run(sources, &facts);
            assert!(index != 0 || out.summary.typed_parameters == 4);
            code.push_str(&format!(
                "public static class Raw{index} {{\n{}\n{}\n}}\npublic static class Clean{index} {{\n{}\n{}\n}}\n",
                out.before, out.before_helpers, out.after, out.helpers
            ));
        }
        code.push_str("public static class Cases { public static readonly (Type, Type)[] All = {");
        for index in 0..cases.len() {
            code.push_str(&format!("(typeof(Raw{index}), typeof(Clean{index})),"));
        }
        code.push_str("}; }\n");
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }

    const RUNTIME: &str = r#"using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using static Rt;
[AttributeUsage(AttributeTargets.Method)] public class VmFunctionAttribute(int pc) : Attribute { public int Pc = pc; }
public struct VmValue {
    public long Bits;
    public static implicit operator VmValue(int value) => new VmValue { Bits = value };
    public static implicit operator VmValue(uint value) => new VmValue { Bits = value };
    public static implicit operator VmValue(long value) => new VmValue { Bits = value };
}
public record VmType(string Name, int Size, uint Id, uint Flags);
public class VmValues(params VmValue[] values) { public VmValue this[int index] => values[index]; }
public static class Rt {
    public static List<string> Trace = new();
    public static Dictionary<(long, long), long> Memory = new();
    public static int FailAt, Steps;
    public static long Next;
    public static void Step(string detail) { Trace.Add(detail); if (++Steps == FailAt) throw new Exception("fault@" + Steps); }
    static VmValue Load(string kind, VmValue address, long offset) {
        Step($"{kind}:{address.Bits}:{offset}");
        return Memory.TryGetValue((address.Bits, offset), out var value) ? value : (address.Bits * 3 + offset) % 11;
    }
    static void Store(string kind, VmValue address, long offset, VmValue value) {
        Step($"{kind}:{address.Bits}:{offset}:{value.Bits}");
        Memory[(address.Bits, offset)] = value.Bits;
    }
    public static VmValue load_u64(VmValue a, long o) => Load("load_u64", a, o);
    public static VmValue load_i32(VmValue a, long o) => Load("load_i32", a, o);
    public static void store_u64(VmValue a, long o, VmValue v) => Store("store_u64", a, o, v);
    public static void store_i32(VmValue a, long o, VmValue v) => Store("store_i32", a, o, v);
    public static void store_ref(VmValue a, long o, VmValue v) => Store("store_ref", a, o, v);
    public static VmValue byte_offset(VmValue a, long o) { Step($"offset:{a.Bits}:{o}"); return a.Bits * 100 + o; }
    public static uint as_u32(VmValue v) => unchecked((uint)v.Bits);
}
public static class Vm {
    public static VmValue NewObject(VmType type) { Step("new:" + type); return 1000 + ++Next; }
    public static VmValue NewArray(VmType type, VmValue length) { Step($"array:{type}:{length.Bits}"); return 2000 + ++Next; }
    public static VmValue Function(uint program, int pc) { Step($"function:{program:X}:{pc:X}"); return 3000 + pc; }
    public static void Builtin(int type, int method, int returns, params VmValue[] args) => Step("builtin:" + string.Join(",", args.Select(a => a.Bits)));
    public static VmValues Script(uint program, int pc, int returns, params VmValue[] args) { Step($"script:{program:X}:{pc:X}:" + string.Join(",", args.Select(a => a.Bits))); return new VmValues(); }
}
public static class Natives {
    public static void Keep(VmValue value) => Step("keep:" + value.Bits);
    public static void Touch(ref VmValue value) { Step("touch:" + value.Bits); value.Bits++; }
}
public static class Program {
    static string Execute(Type type, int pc, long[] inputs, int failAt) {
        Trace.Clear(); Memory.Clear(); Steps = 0; Next = 0; FailAt = failAt;
        var method = type.GetMethods().Single(m => m.GetCustomAttribute<VmFunctionAttribute>()?.Pc == pc);
        var parameters = method.GetParameters();
        var args = new object[parameters.Length];
        for (int i = 0; i < args.Length; i++) {
            VmValue value = inputs[i % inputs.Length] + i;
            // A typed parameter is entered through its declared VmValue boundary conversion.
            args[i] = parameters[i].ParameterType == typeof(VmValue) ? value
                : parameters[i].ParameterType.GetMethods().Single(m => m.Name == "op_Implicit" && m.ReturnType == parameters[i].ParameterType).Invoke(null, new object[] { value });
        }
        string result;
        try {
            var returned = method.Invoke(null, args);
            result = returned is VmValue v ? "value:" + v.Bits : "void";
        } catch (TargetInvocationException e) { result = e.InnerException.Message; }
        return result + "|" + string.Join(";", Trace) + "|" + string.Join(";", Memory.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value}"));
    }
    public static void Main() {
        int comparisons = 0, typed = 0;
        for (int index = 0; index < Cases.All.Length; index++) {
            var (raw, clean) = Cases.All[index];
            typed += clean.GetMethods().Count(m => m.GetParameters().Any(p => p.ParameterType != typeof(VmValue) && m.GetCustomAttribute<VmFunctionAttribute>() != null));
            foreach (var pc in raw.GetMethods().Select(m => m.GetCustomAttribute<VmFunctionAttribute>()).Where(a => a != null).Select(a => a.Pc))
            foreach (var inputs in new[] { new long[] { 0 }, new long[] { 7 }, new long[] { 1, 7 }, new long[] { 5, 0 }, new long[] { -3, 2 } })
            for (int failAt = 0; failAt <= 24; failAt++) {
                var expected = Execute(raw, pc, inputs, failAt);
                var actual = Execute(clean, pc, inputs, failAt);
                if (expected != actual) throw new Exception($"case {index} pc {pc:X} inputs {string.Join(",", inputs)} fail {failAt}\n{expected}\n{actual}");
                comparisons++;
            }
        }
        if (typed == 0) throw new Exception("no typed parameter was exercised");
        Console.WriteLine($"{comparisons} raw/view value, memory, effect-order and fault comparisons passed; {typed} typed-parameter functions exercised.");
    }
}
"#;
}
