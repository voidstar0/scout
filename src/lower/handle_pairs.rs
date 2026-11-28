//! Immutable snapshots of two adjacent VM cells. Native adapters retain the exact wrapper ABI.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone)]
struct NativeContract {
    qualified: String,
    method: String,
    arguments: usize,
    returns: usize,
    role: Option<String>,
}
#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    copy_buffer: bool,
    live_frame: bool,
    natives: BTreeMap<String, NativeContract>,
    used_natives: BTreeSet<String>,
    /// Wrappers also called directly on a live frame pair (`live.Method(...)`).
    used_live: BTreeSet<String>,
}
impl Definitions {
    /// The caller must obtain this exact qualified wrapper/signature from emitter metadata.
    /// `role` is optional names-only evidence; it does not establish pair internals or an ABI.
    pub(crate) fn register_native(
        &mut self,
        qualified: &str,
        arguments: usize,
        returns: usize,
        role: Option<&str>,
    ) -> bool {
        qualified.starts_with("Natives.") && self.register_call_wrapper(qualified, arguments, returns, role)
    }
    /// A caller may supply an already-established fixed-argument script wrapper. This pass
    /// forwards that exact call; it never wraps raw Vm.Script or creates another params array.
    pub(crate) fn register_call_wrapper(
        &mut self,
        qualified: &str,
        arguments: usize,
        returns: usize,
        role: Option<&str>,
    ) -> bool {
        let Some(method) = qualified.strip_prefix("Natives.").or_else(|| qualified.strip_prefix("ScriptCalls.")) else {
            return false;
        };
        if !identifier(method)
            || keyword(method)
            || matches!(method, "Pair16" | "Word0" | "Word1" | "Equals" | "GetType" | "GetHashCode" | "ToString")
            || !(2..=64).contains(&arguments)
            || returns > 64
            || role.is_some_and(|name| !identifier(name) || keyword(name))
        {
            return false;
        }
        if let Some(old) = self.natives.get(qualified) {
            return old.arguments == arguments && old.returns == returns && old.role.as_deref() == role;
        }
        if self.natives.values().any(|old| old.method == method) {
            return false;
        }
        self.natives.insert(
            qualified.to_owned(),
            NativeContract {
                qualified: qualified.to_owned(),
                method: method.to_owned(),
                arguments,
                returns,
                role: role.map(str::to_owned),
            },
        );
        true
    }
    /// Names of the pair methods that forward to a registered wrapper; all take `VmValue`s.
    pub(crate) fn forwarding_methods(&self) -> impl Iterator<Item = &str> {
        self.natives.values().map(|native| native.method.as_str())
    }
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else { return Ok(()) };
        writeln!(out, "    // Immutable two-cell snapshots; words retain their complete opaque bits.")?;
        writeln!(out, "    private static class {name}\n    {{")?;
        writeln!(out, "        public readonly struct Pair16\n        {{")?;
        writeln!(out, "            public readonly VmValue Word0, Word1;")?;
        writeln!(out, "            public Pair16(VmValue word0, VmValue word1) {{ Word0 = word0; Word1 = word1; }}")?;
        for qualified in &self.used_natives {
            let native = &self.natives[qualified];
            let result = match native.returns {
                0 => "void",
                1 => "VmValue",
                _ => "VmValues",
            };
            let parameters = (2..native.arguments).map(|i| format!("VmValue arg{i}")).collect::<Vec<_>>().join(", ");
            let arguments = (2..native.arguments).map(|i| format!(", arg{i}")).collect::<String>();
            writeln!(out, "            public {result} {}({parameters}) =>", native.method)?;
            writeln!(out, "                {}(Word0, Word1{arguments});", native.qualified)?;
        }
        writeln!(out, "        }}")?;
        writeln!(out, "        public static Pair16 Capture(VmValues values)\n        {{")?;
        writeln!(out, "            VmValue word0 = values[0];\n            VmValue word1 = values[1];\n            return new Pair16(word0, word1);\n        }}")?;
        if self.copy_buffer {
            writeln!(out, "        public static CopyBuffer16 Allocate16()\n        {{")?;
            writeln!(out, "            VmValues values = zero_slots(2);\n            VmValue address = Vm.Address(values, 0);\n            return new CopyBuffer16(values, address);\n        }}")?;
            writeln!(out, "        public readonly struct CopyBuffer16\n        {{")?;
            writeln!(
                out,
                "            private readonly VmValues values;\n            private readonly VmValue address;"
            )?;
            writeln!(out, "            public CopyBuffer16(VmValues values, VmValue address) {{ this.values = values; this.address = address; }}")?;
            writeln!(out, "            public Pair16 CopyFrom(VmValue source)\n            {{")?;
            writeln!(out, "                Vm.Intrinsic(\"copy_bytes\", 0, address, source, 16);\n                return Capture(values);\n            }}\n        }}")?;
        }
        if self.live_frame {
            writeln!(out, "        public static FramePair16 Bind16(VmValue[] storage, int start)\n        {{")?;
            writeln!(out, "            ref VmValue word0 = ref storage[start];\n            ref VmValue word1 = ref storage[start + 1];")?;
            writeln!(out, "            return new FramePair16(storage, start);\n        }}")?;
            writeln!(out, "        public readonly struct FramePair16\n        {{")?;
            writeln!(out, "            private readonly VmValue[] storage;\n            private readonly int start;")?;
            writeln!(out, "            public FramePair16(VmValue[] storage, int start) {{ this.storage = storage; this.start = start; }}")?;
            writeln!(out, "            public ref VmValue Word0 => ref storage[start];\n            public ref VmValue Word1 => ref storage[start + 1];")?;
            writeln!(out, "            public Pair16 Read()\n            {{\n                VmValue word0 = Word0;\n                VmValue word1 = Word1;\n                return new Pair16(word0, word1);\n            }}")?;
            writeln!(out, "            public void Store(Pair16 value)\n            {{\n                Word0 = value.Word0;\n                Word1 = value.Word1;\n            }}")?;
            if !self.used_live.is_empty() {
                writeln!(out, "            // Each call below reads both live cells afresh, then forwards exactly as Read() does.")?;
            }
            for qualified in &self.used_live {
                let native = &self.natives[qualified];
                let result = match native.returns {
                    0 => "void",
                    1 => "VmValue",
                    _ => "VmValues",
                };
                let parameters =
                    (2..native.arguments).map(|i| format!("VmValue arg{i}")).collect::<Vec<_>>().join(", ");
                let arguments = (2..native.arguments).map(|i| format!("arg{i}")).collect::<Vec<_>>().join(", ");
                writeln!(out, "            public {result} {}({parameters}) =>", native.method)?;
                writeln!(out, "                Read().{}({arguments});", native.method)?;
            }
            writeln!(out, "        }}")?;
        }
        writeln!(out, "    }}\n")
    }
}

struct Fold {
    start: usize,
    end: usize,
    words: [String; 2],
    expression: String,
    copy: bool,
}

/// Run after ordinary expression/record cleanup. Only contiguous, fully accounted captures
/// are folded. Reads of captured locals may repeat; writes, ref escapes and ambiguous syntax
/// refuse the complete candidate. This pass never changes function or native signatures.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions) -> Vec<String> {
    if !lines.iter().any(|line| line.contains("VmValues ")) {
        return lines;
    }
    if lines.iter().any(|line| {
        !line.is_ascii()
            || line.contains("$\"")
            || line.contains("$@\"")
            || line.contains("@$\"")
            || line.contains("\"\"\"")
            || line.find("/*").is_some_and(|at| !line[at + 2..].contains("*/"))
    }) {
        return lines;
    }
    let mut folds = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        if let Some(fold) = match_pair(&lines, at) {
            at = fold.end;
            folds.push(fold);
        } else {
            at += 1;
        }
    }
    if folds.is_empty() {
        return lines;
    }
    let mut names: HashSet<String> = lines
        .iter()
        .flat_map(|line| {
            tokens(line).into_iter().filter_map(|span| {
                identifier(line[span.clone()].trim_start_matches('@'))
                    .then(|| line[span].trim_start_matches('@').to_owned())
            })
        })
        .collect();
    if definitions.name.as_ref().is_some_and(|name| names.contains(name)) {
        return lines;
    }
    let helper = definitions.name.get_or_insert_with(|| available("PairValues", &names)).clone();
    names.insert(helper.clone());
    let mut substitutions = HashMap::new();
    let mut pair_names = HashSet::new();
    let mut replacements = HashMap::new();
    for fold in &folds {
        let name = available("pair", &names);
        names.insert(name.clone());
        pair_names.insert(name.clone());
        for (word, old) in fold.words.iter().enumerate() {
            substitutions.insert(old.clone(), format!("{name}.Word{word}"));
        }
        let expression = if fold.copy {
            definitions.copy_buffer = true;
            format!("{helper}.Allocate16().CopyFrom({})", fold.expression)
        } else {
            format!("{helper}.Capture({})", fold.expression)
        };
        let indent = &lines[fold.start][..lines[fold.start].len() - lines[fold.start].trim_start().len()];
        replacements.insert(fold.start, format!("{indent}var {name} = {expression};"));
    }
    let mut output = Vec::new();
    let mut used: HashMap<String, Vec<Option<String>>> = HashMap::new();
    for (at, line) in lines.iter().enumerate() {
        let line = if let Some(replacement) = replacements.get(&at) {
            replacement.clone()
        } else if folds.iter().any(|fold| (fold.start..fold.end).contains(&at)) {
            continue;
        } else {
            line.clone()
        };
        let line = substitute(&line, &substitutions);
        output.push(rewrite_calls(&line, definitions, &pair_names, &mut used, 0));
    }
    // A semantic name is permitted only when every remaining use is a registered call with
    // exactly that same externally-proven role. Mixed/unregistered uses keep the neutral name.
    let mut renames = HashMap::new();
    // Creation order ("pair", "pair2", ...) keeps role-name suffixes deterministic.
    let mut ordered: Vec<&String> = pair_names.iter().collect();
    ordered.sort_by_key(|name| (name.len(), name.as_str()));
    for pair in ordered {
        let Some(roles) = used.get(pair) else { continue };
        let Some(Some(role)) = roles.first() else { continue };
        let uses = output
            .iter()
            .map(|line| variable_tokens(line).iter().filter(|span| &line[(*span).clone()] == pair).count())
            .sum::<usize>();
        if roles.iter().all(|r| r.as_ref() == Some(role)) && uses == roles.len() + 1 {
            let renamed = available(role, &names);
            names.insert(renamed.clone());
            renames.insert(pair.clone(), renamed);
        }
    }
    let known_pairs = pair_names.into_iter().map(|name| renames.get(&name).cloned().unwrap_or(name)).collect();
    let output = output.into_iter().map(|line| substitute(&line, &renames)).collect();
    recover_live_frames(output, definitions, &known_pairs)
}

struct FrameFold {
    at: usize,
    array: String,
    start: usize,
    aliases: [String; 2],
    stores: Vec<(usize, String)>,
}

/// The array itself may escape or be changed through any address. We replace only two ref
/// locals with a binding to the identical array/cells, never with cached scalar contents.
fn recover_live_frames(
    lines: Vec<String>,
    definitions: &mut Definitions,
    known_pairs: &HashSet<String>,
) -> Vec<String> {
    let mut folds = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        if let Some(fold) = live_frame_at(&lines, at, known_pairs) {
            at += 2;
            folds.push(fold);
        } else {
            at += 1;
        }
    }
    if folds.is_empty() {
        return lines;
    }
    let helper = definitions.name.as_ref().unwrap().clone();
    let mut names: HashSet<String> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|r| line[r].trim_start_matches('@').to_owned()))
        .collect();
    let mut substitutions = HashMap::new();
    let mut replacements = HashMap::new();
    let mut removed = HashSet::new();
    let mut live_names = HashSet::new();
    let mut snapshots = HashSet::new();
    let mut bindings = Vec::new();
    let mut snapshot_sources = BTreeMap::new();
    for fold in &folds {
        let live = available("livePair", &names);
        names.insert(live.clone());
        live_names.insert(live.clone());
        bindings.push((live.clone(), fold.array.clone(), fold.start));
        let indent = indentation(&lines[fold.at]);
        replacements.insert(fold.at, format!("{indent}var {live} = {helper}.Bind16({}, {});", fold.array, fold.start));
        removed.insert(fold.at + 1);
        for (word, alias) in fold.aliases.iter().enumerate() {
            substitutions.insert(alias.clone(), format!("{live}.Word{word}"));
        }
        for (at, pair) in &fold.stores {
            let indent = indentation(&lines[*at]);
            let mut argument = pair.clone();
            if *at > 0 && variable_count(&lines, pair) == 3 {
                if let Some((name, expression)) = declaration(&lines[*at - 1], "var") {
                    if name == pair {
                        argument = expression.to_owned();
                        removed.insert(*at - 1);
                    }
                }
            }
            replacements.insert(*at, format!("{indent}{live}.Store({argument});"));
            removed.insert(*at + 1);
        }
        let mut at = fold.at + 2;
        while at + 1 < lines.len() {
            if let Some(words) = live_captures_at(&lines, at, &fold.aliases) {
                let snapshot = available("pairSnapshot", &names);
                names.insert(snapshot.clone());
                snapshots.insert(snapshot.clone());
                snapshot_sources.insert(snapshot.clone(), live.clone());
                replacements.insert(at, format!("{}var {snapshot} = {live}.Read();", indentation(&lines[at])));
                removed.insert(at + 1);
                for (word, name) in words.iter().enumerate() {
                    substitutions.insert(name.clone(), format!("{snapshot}.Word{word}"));
                }
                at += 2;
            } else {
                at += 1;
            }
        }
    }
    let mut output = Vec::new();
    let mut roles = HashMap::new();
    for (at, line) in lines.iter().enumerate() {
        if removed.contains(&at) {
            continue;
        }
        let line = replacements.get(&at).unwrap_or(line);
        let line = substitute(line, &substitutions);
        let line = rewrite_live_calls(&line, definitions, &live_names, 0);
        output.push(rewrite_calls(&line, definitions, &snapshots, &mut roles, 0));
    }
    definitions.live_frame = true;
    let output = sink_snapshots(output, &bindings, &snapshot_sources);
    output.iter().map(|line| forward_live_calls(line, definitions, &live_names)).collect()
}

/// `var snapshot = live.Read();` used exactly once, as the receiver that starts a later
/// statement of the same straight-line run, may be read at that statement instead when every
/// statement between is an assignment that cannot write either live cell: a fresh plain local,
/// or a literal-index alias to another cell of the same frame array, assigned an expression
/// made only of constants, local reads, memory loads and pure conversions. `Read()` itself is
/// two array reads and cannot fault, so moving it past such statements is unobservable.
fn sink_snapshots(
    mut lines: Vec<String>,
    bindings: &[(String, String, usize)],
    snapshots: &BTreeMap<String, String>,
) -> Vec<String> {
    for (snapshot, live) in snapshots {
        let Some((_, array, start)) = bindings.iter().find(|binding| &binding.0 == live) else { continue };
        let declaration = format!("var {snapshot} = {live}.Read();");
        let Some(declared) = lines.iter().position(|line| line.trim() == declaration) else { continue };
        if variable_count(&lines, snapshot) != 2 {
            continue;
        }
        let Some((used, span)) = (declared + 1..lines.len()).find_map(|at| {
            let span = variable_tokens(&lines[at]).into_iter().find(|r| &lines[at][r.clone()] == snapshot)?;
            Some((at, span))
        }) else {
            continue;
        };
        let line = &lines[used];
        let before = line[..span.start].trim_start();
        let prefix = before.is_empty()
            || before == "_ = "
            || before == "return "
            || before.strip_suffix(" = ").is_some_and(|left| {
                let name = left.strip_prefix("VmValue ").unwrap_or(left);
                identifier(name) && !keyword(name)
            });
        let after = tokens(&line[span.end..]);
        let rest = &line[span.end..];
        let method = after.len() >= 3
            && &rest[after[0].clone()] == "."
            && identifier(&rest[after[1].clone()])
            && &rest[after[2].clone()] == "("
            && after[0].start == 0;
        if !prefix || !method || !(declared + 1..used).all(|at| frame_neutral(&lines, at, array, *start)) {
            continue;
        }
        lines[used] = format!("{}{live}.Read(){}", &line[..span.start], rest);
        lines.remove(declared);
    }
    lines
}

/// One assignment statement that provably leaves `array[start]` and `array[start + 1]` alone.
fn frame_neutral(lines: &[String], at: usize, array: &str, start: usize) -> bool {
    let Some((left, right)) = lines[at].trim().strip_suffix(';').and_then(|text| text.split_once(" = ")) else {
        return false;
    };
    let name = left.strip_prefix("VmValue ").unwrap_or(left);
    if !identifier(name) || keyword(name) || name == array || !neutral_expression(right) {
        return false;
    }
    if left.len() != name.len() {
        return true;
    }
    // Assignment to an existing variable: it must have exactly one binding, either a plain
    // value local or a literal-index alias to a different cell of this same array variable.
    let (mut plain, mut alias, mut other) = (0, 0, false);
    for line in lines {
        if let Some((bound, bound_array, index)) = frame_alias(line) {
            if bound == name {
                alias += 1;
                other |= bound_array != array || index == start || index == start + 1;
            }
        } else if declaration(line, "VmValue").is_some_and(|(declared, _)| declared == name) {
            plain += 1;
        } else if variable_tokens(line).iter().any(|r| line[r.clone()].trim_start_matches('@') == name)
            && tokens(line).iter().any(|r| &line[r.clone()] == "ref")
        {
            other = true;
        }
    }
    !other && plain + alias == 1
}

/// Constants, local reads, loads and pure conversions: nothing here can write memory or call
/// out. Member access is limited to `Hashes.X`; the only calls are the listed pure helpers.
fn neutral_expression(text: &str) -> bool {
    if text.contains("//") || text.contains("++") || text.contains("--") || text.trim().is_empty() {
        return false;
    }
    let parts = tokens(text);
    for (i, range) in parts.iter().enumerate() {
        let token = &text[range.clone()];
        let previous = i.checked_sub(1).map(|j| &text[parts[j].clone()]);
        let next = parts.get(i + 1).map(|r| &text[r.clone()]);
        let first = token.as_bytes()[0];
        if first.is_ascii_digit() {
            if !token.bytes().all(|c| c.is_ascii_alphanumeric()) {
                return false;
            }
        } else if first.is_ascii_alphabetic() || first == b'_' {
            // Two adjacent words (`await x`, `new T`) are never one of the admitted forms.
            if next.is_some_and(|next| next.as_bytes()[0].is_ascii_alphanumeric() || next.starts_with(['_', '@'])) {
                return false;
            }
            if previous == Some(".") {
                let owner = i.checked_sub(2).map(|j| &text[parts[j].clone()]);
                let constant = owner == Some("Hashes") && next != Some("(") && next != Some(".");
                let address = owner == Some("Vm") && token == "Address" && next == Some("(");
                if !constant && !address {
                    return false;
                }
            } else if next == Some(".") {
                if !matches!(token, "Hashes" | "Vm") {
                    return false;
                }
            } else if next == Some("(") {
                if !matches!(token, "as_u32" | "as_i32" | "as_u64" | "as_i64" | "byte_offset" | "unchecked")
                    && !(token.starts_with("load_") && token.len() > 5)
                {
                    return false;
                }
            } else if !matches!(token, "ulong" | "uint" | "long" | "int") && keyword(token) {
                return false;
            }
        } else if token == "." {
            // Only between the two names checked above (`Hashes.X`, `Vm.Address`).
            if !matches!(previous, Some("Hashes" | "Vm")) {
                return false;
            }
        } else if !matches!(token, "(" | ")" | "," | "+" | "-" | "*" | "&" | "|" | "^" | "~" | "<" | ">") {
            return false;
        }
    }
    true
}

/// `live.Read().Method(args)` reads the two cells and then evaluates `args`; the frame method
/// evaluates `args` first. The two agree when no argument can write memory or call out.
fn forward_live_calls(line: &str, definitions: &mut Definitions, live: &HashSet<String>) -> String {
    let parts = tokens(line);
    let mut edits = Vec::new();
    for i in 0..parts.len().saturating_sub(7) {
        let text = |j: usize| &line[parts[j].clone()];
        if !live.contains(text(i))
            || i > 0 && text(i - 1) == "."
            || [text(i + 1), text(i + 2), text(i + 3), text(i + 4), text(i + 5), text(i + 7)]
                != [".", "Read", "(", ")", ".", "("]
        {
            continue;
        }
        let Some(contract) = definitions.natives.values().find(|native| native.method == text(i + 6)).cloned() else {
            continue;
        };
        let Some((_, args)) = call_arguments(line, parts[i + 7].start) else { continue };
        if args.len() + 2 != contract.arguments || !args.iter().all(|arg| neutral_expression(arg)) {
            continue;
        }
        edits.push(parts[i + 1].start..parts[i + 5].start);
        definitions.used_natives.insert(contract.qualified.clone());
        definitions.used_live.insert(contract.qualified);
    }
    let mut output = line.to_owned();
    for range in edits.into_iter().rev() {
        output.replace_range(range, "");
    }
    output
}
fn live_frame_at(lines: &[String], at: usize, known_pairs: &HashSet<String>) -> Option<FrameFold> {
    let (first, array, start) = frame_alias(lines.get(at)?)?;
    let (second, other, next) = frame_alias(lines.get(at + 1)?)?;
    if first == second || array != other || next != start.checked_add(1)? || next > i32::MAX as usize {
        return None;
    }
    // This ordinary local binding cannot change between the contiguous, literal-index alias
    // declarations. Its contents may change arbitrarily; later array rebinding remains allowed
    // because both the original aliases and FramePair16 retain the earlier array object.
    let array_declarations: Vec<_> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, line)| declaration(line, "VmValue[]").filter(|(name, _)| *name == array).map(|_| i))
        .collect();
    if array_declarations.len() != 1 || array_declarations[0] >= at {
        return None;
    }
    let aliases = [first.to_owned(), second.to_owned()];
    for (i, line) in lines.iter().enumerate() {
        let all = tokens(line);
        if line.contains("=>")
            || all.iter().any(|r| &line[r.clone()] == "delegate")
            || i > array_declarations[0] && local_function_header(line, &all)
        {
            return None;
        }
        for span in variable_tokens(line) {
            let name = line[span.clone()].trim_start_matches('@');
            if name == array {
                if line.contains("=>") {
                    return None;
                }
                let token = all.iter().position(|r| r == &span)?;
                let previous = token.checked_sub(1).map(|i| &line[all[i].clone()]);
                // Direct ref/out/in array elements cannot rebind the local array reference.
                // Any other reference/address escape, including grouped forms, is refused.
                let element = all.get(token + 1).is_some_and(|r| &line[r.clone()] == "[");
                if !element && i != array_declarations[0] && !read_only_use(line, &span) {
                    let assignment =
                        simple_assignment(line).is_some_and(|(left, rhs)| left == array && value_expression(rhs));
                    if !assignment {
                        return None;
                    }
                }
                if previous == Some("&") {
                    return None;
                }
            }
            if let Some(word) = aliases.iter().position(|alias| alias == name) {
                if i == at + word {
                    continue;
                }
                if i < at + 2 {
                    return None;
                }
                let assignment = simple_assignment(line).is_some_and(|(left, rhs)| {
                    left == name && line[..span.start].trim().is_empty() && value_expression(rhs)
                });
                if !assignment && !read_only_use(line, &span) {
                    return None;
                }
            }
        }
    }
    let mut stores = Vec::new();
    for i in at + 2..lines.len().saturating_sub(1) {
        let Some((left, rhs)) = simple_assignment(&lines[i]) else { continue };
        if left != first {
            continue;
        }
        let Some(pair) = rhs.strip_suffix(".Word0").filter(|name| known_pairs.contains(*name)) else { continue };
        if simple_assignment(&lines[i + 1]) == Some((second, &format!("{pair}.Word1"))) {
            stores.push((i, pair.to_owned()));
        }
    }
    if stores.is_empty() {
        return None;
    }
    Some(FrameFold { at, array: array.to_owned(), start, aliases, stores })
}
fn live_captures_at(lines: &[String], at: usize, aliases: &[String; 2]) -> Option<[String; 2]> {
    let mut words = Vec::new();
    for word in 0..2 {
        let (name, rhs) = declaration(lines.get(at + word)?, "VmValue")?;
        if rhs != aliases[word] || aliases.iter().any(|alias| alias == name) || words.iter().any(|old| old == name) {
            return None;
        }
        words.push(name.to_owned());
    }
    for (i, line) in lines.iter().enumerate() {
        for span in variable_tokens(line) {
            if let Some(word) = words.iter().position(|name| name == line[span.clone()].trim_start_matches('@')) {
                if i == at + word {
                    continue;
                }
                if i < at + 2 || !read_only_use(line, &span) {
                    return None;
                }
            }
        }
    }
    Some([words.remove(0), words.remove(0)])
}
fn rewrite_live_calls(line: &str, definitions: &mut Definitions, live: &HashSet<String>, depth: usize) -> String {
    if depth > 32 {
        return line.to_owned();
    }
    let parts = tokens(line);
    let mut edits = Vec::new();
    let mut covered_to = 0;
    for i in 0..parts.len().saturating_sub(3) {
        let begin = parts[i].start;
        if begin < covered_to
            || !matches!(&line[parts[i].clone()], "Natives" | "ScriptCalls")
            || &line[parts[i + 1].clone()] != "."
            || &line[parts[i + 3].clone()] != "("
            || i > 0 && matches!(&line[parts[i - 1].clone()], "." | ":")
        {
            continue;
        }
        let qualified = format!("{}.{}", &line[parts[i].clone()], &line[parts[i + 2].clone()]);
        let Some(contract) = definitions.natives.get(&qualified).cloned() else { continue };
        let Some((end, args)) = call_arguments(line, parts[i + 3].start) else { continue };
        if args.len() != contract.arguments {
            continue;
        }
        let Some(receiver) = args[0].strip_suffix(".Word0").filter(|name| live.contains(*name)) else { continue };
        if args[1] != format!("{receiver}.Word1") {
            continue;
        }
        let remaining = args[2..]
            .iter()
            .map(|arg| rewrite_live_calls(arg, definitions, live, depth + 1))
            .collect::<Vec<_>>()
            .join(", ");
        edits.push((begin..end, format!("{receiver}.Read().{}({remaining})", contract.method)));
        covered_to = end;
        definitions.used_natives.insert(qualified);
    }
    let mut output = line.to_owned();
    for (range, replacement) in edits.into_iter().rev() {
        output.replace_range(range, &replacement);
    }
    output
}
fn frame_alias(line: &str) -> Option<(&str, &str, usize)> {
    let (name, rhs) = line.trim().strip_prefix("ref VmValue ")?.strip_suffix(';')?.split_once(" = ref ")?;
    let (array, index) = rhs.strip_suffix(']')?.split_once('[')?;
    if !identifier(name) || !identifier(array) || keyword(name) || keyword(array) {
        return None;
    }
    let index = if let Some(hex) = index.strip_prefix("0x") {
        usize::from_str_radix(hex, 16).ok()?
    } else {
        index.parse().ok()?
    };
    Some((name, array, index))
}
fn local_function_header(line: &str, parts: &[Range<usize>]) -> bool {
    let Some(open) = parts.iter().position(|r| &line[r.clone()] == "(") else { return false };
    if open < 2 {
        return false;
    }
    // A keyword before the parenthesis is an expression such as `case unchecked((uint)Key):`,
    // never a local function name. An escaped keyword (`@unchecked`) is an ordinary name.
    let name = &line[parts[open - 1].clone()];
    let escaped = name.strip_prefix('@');
    if !identifier(escaped.unwrap_or(name)) || escaped.is_none() && keyword(name) {
        return false;
    }
    let first = &line[parts[0].clone()];
    !matches!(
        first,
        "if" | "for" | "foreach" | "while" | "switch" | "catch" | "using" | "lock" | "return" | "throw" | "yield"
    ) && !parts[..open].iter().any(|r| matches!(&line[r.clone()], "=" | "." | "new"))
}
fn simple_assignment(line: &str) -> Option<(&str, &str)> {
    let (left, rhs) = line.trim().strip_suffix(';')?.split_once(" = ")?;
    identifier(left).then_some((left, rhs))
}
fn variable_count(lines: &[String], name: &str) -> usize {
    lines
        .iter()
        .map(|line| variable_tokens(line).iter().filter(|r| line[(*r).clone()].trim_start_matches('@') == name).count())
        .sum()
}
fn indentation(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

fn match_pair(lines: &[String], start: usize) -> Option<Fold> {
    let (buffer, producer) = declaration(lines.get(start)?, "VmValues")?;
    let mut capture_at = start + 1;
    let mut copy = false;
    let mut expression = producer.to_owned();
    if producer == "zero_slots(2)" {
        let arguments = entire_call(lines.get(capture_at)?.trim().strip_suffix(';')?, "Vm.Intrinsic")?;
        if arguments.len() != 5
            || arguments[0] != "\"copy_bytes\""
            || arguments[1] != "0"
            || arguments[4] != "16"
            || arguments[2] != format!("Vm.Address({buffer}, 0)")
        {
            return None;
        }
        expression = arguments[3].to_owned();
        if !value_expression(&expression) {
            return None;
        }
        copy = true;
        capture_at += 1;
    } else if !value_expression(producer) {
        return None;
    }
    let mut words = Vec::new();
    for i in 0..2 {
        let (word, rhs) = declaration(lines.get(capture_at + i)?, "VmValue")?;
        if rhs != format!("{buffer}[{i}]") || word == buffer || words.contains(&word.to_owned()) {
            return None;
        }
        words.push(word.to_owned());
    }
    let end = capture_at + 2;
    for (at, line) in lines.iter().enumerate() {
        if !line.contains(buffer) && !line.contains(&words[0]) && !line.contains(&words[1]) {
            continue;
        }
        for span in variable_tokens(line) {
            let name = line[span.clone()].trim_start_matches('@');
            if name == buffer && !(start..end).contains(&at) {
                return None;
            }
            if let Some(index) = words.iter().position(|word| word == name) {
                if at == capture_at + index {
                    continue;
                }
                if at < end || !read_only_use(line, &span) {
                    return None;
                }
            }
        }
    }
    let buffer_uses = lines[start..end]
        .iter()
        .map(|line| {
            variable_tokens(line).iter().filter(|span| line[(*span).clone()].trim_start_matches('@') == buffer).count()
        })
        .sum::<usize>();
    if buffer_uses != if copy { 4 } else { 3 } {
        return None;
    }
    Some(Fold { start, end, words: [words.remove(0), words.remove(0)], expression, copy })
}
fn read_only_use(line: &str, span: &Range<usize>) -> bool {
    let all = tokens(line);
    let Some(at) = all.iter().position(|item| item == span) else { return false };
    let (mut first, mut last) = (at, at);
    // Grouping retains a variable's identity: ref (x), (x).Mutate(), and ++((x)) are writes
    // or escapes just as their unparenthesized forms are. Ordinary invocation parentheses
    // (as_u64(x), Use(x)) do not preserve the argument as the invocation's receiver/result.
    while first > 0
        && last + 1 < all.len()
        && &line[all[first - 1].clone()] == "("
        && &line[all[last + 1].clone()] == ")"
    {
        let previous = first.checked_sub(2).map(|i| &line[all[i].clone()]);
        if previous.is_some_and(|name| identifier(name.trim_start_matches('@')) && !keyword(name)) {
            break;
        }
        first -= 1;
        last += 1;
    }
    // Use lexical operators rather than adjacent source bytes: comments between a captured
    // identifier and an assignment/increment must not hide a write or create an invalid field LHS.
    let before = all[..first].iter().rev().take(2).rev().map(|r| &line[r.clone()]).collect::<String>();
    let after = all[last + 1..].iter().take(4).map(|r| &line[r.clone()]).collect::<String>();
    let prior = first.checked_sub(1).map(|i| &line[all[i].clone()]);
    if prior.is_some_and(|name| identifier(name.trim_start_matches('@')) && name != "return")
        || prior == Some(":")
        || all.get(last + 1).is_some_and(|r| identifier(line[r.clone()].trim_start_matches('@')))
        || before.ends_with('&')
        || before.ends_with("++")
        || before.ends_with("--")
        || after.starts_with("++")
        || after.starts_with("--")
        || after.starts_with('=') && !after.starts_with("==")
        || after.starts_with('!') && !after.starts_with("!=")
        || after.starts_with(':')
        || super::stack_lift::COMPOUND_ASSIGNMENTS.iter().any(|op| after.starts_with(op))
        || all.iter().any(|r| matches!(&line[r.clone()], "nameof" | "__makeref" | "typeof" | "sizeof" | "=>"))
        || line.contains("=>")
    {
        return false;
    }
    // Member access could mutate the captured struct. Indexing, deconstruction and other
    // unsupported storage syntax are likewise outside this read-only generated subset.
    if after.starts_with('.') || after.starts_with('[') {
        return false;
    }
    if all.windows(2).enumerate().any(|(i, pair)| {
        &line[pair[0].clone()] == ")"
            && &line[pair[1].clone()] == "="
            && all.get(i + 2).is_none_or(|r| &line[r.clone()] != "=")
    }) {
        return false;
    }
    true
}
fn declaration<'a>(line: &'a str, kind: &str) -> Option<(&'a str, &'a str)> {
    let rest = line.trim().strip_prefix(kind)?.strip_prefix(' ')?;
    let (name, rhs) = rest.strip_suffix(';')?.split_once(" = ")?;
    (identifier(name) && !keyword(name)).then_some((name, rhs))
}
fn value_expression(text: &str) -> bool {
    let parts = tokens(text);
    !parts.is_empty() && !parts.iter().any(|r| matches!(&text[r.clone()], ";" | "{" | "}" | "ref" | "out" | "in"))
}
fn rewrite_calls(
    line: &str,
    definitions: &mut Definitions,
    pairs: &HashSet<String>,
    roles: &mut HashMap<String, Vec<Option<String>>>,
    depth: usize,
) -> String {
    if depth > 32 {
        return line.to_owned();
    }
    let parts = tokens(line);
    let mut edits = Vec::new();
    let mut covered_to = 0;
    for i in 0..parts.len().saturating_sub(3) {
        let begin = parts[i].start;
        if begin < covered_to
            || !matches!(&line[parts[i].clone()], "Natives" | "ScriptCalls")
            || &line[parts[i + 1].clone()] != "."
            || &line[parts[i + 3].clone()] != "("
            || i > 0 && matches!(&line[parts[i - 1].clone()], "." | ":")
        {
            continue;
        }
        let qualified = format!("{}.{}", &line[parts[i].clone()], &line[parts[i + 2].clone()]);
        let Some(contract) = definitions.natives.get(&qualified).cloned() else { continue };
        let Some((end, arguments)) = call_arguments(line, parts[i + 3].start) else { continue };
        if arguments.len() != contract.arguments {
            continue;
        }
        let Some(pair) = arguments[0].strip_suffix(".Word0").filter(|name| pairs.contains(*name)) else { continue };
        if arguments[1] != format!("{pair}.Word1") {
            continue;
        }
        let rest = arguments[2..]
            .iter()
            .map(|argument| rewrite_calls(argument, definitions, pairs, roles, depth + 1))
            .collect::<Vec<_>>()
            .join(", ");
        edits.push((begin..end, format!("{pair}.{}({rest})", contract.method)));
        covered_to = end;
        definitions.used_natives.insert(qualified);
        roles.entry(pair.to_owned()).or_default().push(contract.role.clone());
    }
    let mut output = line.to_owned();
    for (span, replacement) in edits.into_iter().rev() {
        output.replace_range(span, &replacement);
    }
    output
}
fn entire_call<'a>(text: &'a str, name: &str) -> Option<Vec<&'a str>> {
    let tail = text.strip_prefix(name)?;
    if !tail.starts_with('(') {
        return None;
    }
    let (end, arguments) = call_arguments(text, name.len())?;
    (end == text.len()).then_some(arguments)
}
fn call_arguments(text: &str, open: usize) -> Option<(usize, Vec<&str>)> {
    if text.as_bytes().get(open) != Some(&b'(') {
        return None;
    }
    let mut stack = Vec::new();
    let mut start = open + 1;
    let mut arguments = Vec::new();
    for range in tokens(&text[open..]) {
        let range = range.start + open..range.end + open;
        match &text[range.clone()] {
            "(" => stack.push(")"),
            "[" => stack.push("]"),
            "{" => stack.push("}"),
            ")" | "]" | "}" => {
                if stack.pop()? != &text[range.clone()] {
                    return None;
                }
                if stack.is_empty() {
                    let final_arg = text[start..range.start].trim();
                    if !final_arg.is_empty() {
                        arguments.push(final_arg);
                    } else if !arguments.is_empty() {
                        return None;
                    }
                    return Some((range.end, arguments));
                }
            }
            "," if stack.len() == 1 => {
                let argument = text[start..range.start].trim();
                if argument.is_empty() {
                    return None;
                }
                arguments.push(argument);
                start = range.end;
            }
            _ => {}
        }
    }
    None
}
fn substitute(line: &str, replacements: &HashMap<String, String>) -> String {
    let mut output = line.to_owned();
    for span in variable_tokens(line).into_iter().rev() {
        if let Some(replacement) = replacements.get(line[span.clone()].trim_start_matches('@')) {
            output.replace_range(span, replacement);
        }
    }
    output
}
fn variable_tokens(text: &str) -> Vec<Range<usize>> {
    let all = tokens(text);
    all.iter()
        .enumerate()
        .filter(|(i, range)| {
            identifier(text[(*range).clone()].trim_start_matches('@')) && (*i == 0 || &text[all[*i - 1].clone()] != ".")
        })
        .map(|(_, range)| range.clone())
        .collect()
}
fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn keyword(text: &str) -> bool {
    matches!(
        text,
        "abstract"
            | "as"
            | "base"
            | "bool"
            | "break"
            | "byte"
            | "case"
            | "catch"
            | "char"
            | "checked"
            | "class"
            | "const"
            | "continue"
            | "decimal"
            | "default"
            | "delegate"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "event"
            | "explicit"
            | "extern"
            | "false"
            | "finally"
            | "fixed"
            | "float"
            | "for"
            | "foreach"
            | "goto"
            | "if"
            | "implicit"
            | "in"
            | "int"
            | "interface"
            | "internal"
            | "is"
            | "lock"
            | "long"
            | "namespace"
            | "new"
            | "null"
            | "object"
            | "operator"
            | "out"
            | "override"
            | "params"
            | "private"
            | "protected"
            | "public"
            | "readonly"
            | "ref"
            | "return"
            | "sbyte"
            | "sealed"
            | "short"
            | "sizeof"
            | "stackalloc"
            | "static"
            | "string"
            | "struct"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "uint"
            | "ulong"
            | "unchecked"
            | "unsafe"
            | "ushort"
            | "using"
            | "var"
            | "virtual"
            | "void"
            | "volatile"
            | "while"
    )
}

fn available(base: &str, names: &HashSet<String>) -> String {
    let mut name = base.to_owned();
    let mut serial = 2;
    while names.contains(&name) {
        name = format!("{base}{serial}");
        serial += 1;
    }
    name
}

fn tokens(text: &str) -> Vec<Range<usize>> {
    let bytes = text.as_bytes();
    let mut result = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"//") {
            break;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        let start = i;
        let verbatim = bytes[i..].starts_with(b"@\"");
        if verbatim {
            i += 1;
        }
        if matches!(bytes[i], b'"' | b'\'') {
            let quote = bytes[i];
            i += 1;
            while i < bytes.len() {
                if !verbatim && bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == quote {
                    i += 1;
                    if verbatim && bytes.get(i) == Some(&quote) {
                        i += 1;
                    } else {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'@') {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
        } else {
            i += text[i..].chars().next().unwrap().len_utf8();
        }
        result.push(start..i);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    const LIVE: &str = "VmValue[] frame = Frame();\nref VmValue first = ref frame[0];\nref VmValue second = ref frame[1];\nVmValues values = Produce();\nVmValue word0 = values[0];\nVmValue word1 = values[1];\nfirst = word0;\nsecond = word1;\nNatives.Live(first, second, BeforeCall(Vm.Address(frame, 2)));\nVmValue captured0 = first;\nVmValue captured1 = second;\nObserveLoad(frame);\nVm.Script(17, 23, 0, captured0, captured1, Vm.Address(frame, 2));\nNatives.Live(first, second, BeforeCall(Vm.Address(frame, 2)));\nreturn Natives.Get(first, second, Key(9));";
    fn live_definitions() -> Definitions {
        let mut definitions = definitions();
        definitions.register_native("Natives.Live", 3, 0, None);
        definitions.register_call_wrapper("ScriptCalls.Apply", 4, 0, None);
        definitions
    }
    #[test]
    fn explicit_script_wrapper_keeps_snapshot_position_and_rejects_namespace_collisions() {
        let source =
            LIVE.replace("Vm.Script(17, 23, 0, captured0, captured1,", "ScriptCalls.Apply(captured0, captured1, 4,");
        let mut definitions = live_definitions();
        let output = transform(&source, &mut definitions);
        assert!(output.contains("var pairSnapshot = livePair.Read();\nObserveLoad(frame);\npairSnapshot.Apply(4, Vm.Address(frame, 2));"), "{output}");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        assert!(String::from_utf8(helpers).unwrap().contains("ScriptCalls.Apply(Word0, Word1, arg2, arg3)"));
        assert!(!definitions.register_native("ScriptCalls.Other", 4, 0, None));
        assert!(!definitions.register_call_wrapper("OtherCalls.Apply", 4, 0, None));
        assert!(!definitions.register_call_wrapper("ScriptCalls.Get", 3, 1, None));
        assert!(!definitions.register_call_wrapper("Natives.Apply", 5, 0, None));
    }
    #[test]
    fn live_frame_recovery_retains_array_and_places_fresh_reads_at_each_original_site() {
        let mut definitions = live_definitions();
        let output = transform(LIVE, &mut definitions);
        assert!(output.contains("var livePair = PairValues.Bind16(frame, 0);"), "{output}");
        assert!(output.contains("livePair.Store(PairValues.Capture(Produce()));"), "{output}");
        assert_eq!(output.matches("livePair.Read().Live(").count(), 2, "{output}");
        assert!(output.contains("return livePair.Read().Get(Key(9));"));
        assert!(output.contains("var pairSnapshot = livePair.Read();\nObserveLoad(frame);\nVm.Script(17, 23, 0, pairSnapshot.Word0, pairSnapshot.Word1, Vm.Address(frame, 2));"), "{output}");
        assert!(!output.contains("ref VmValue first") && !output.contains("captured0"));
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(helpers.contains(
            "ref VmValue word0 = ref storage[start];\n            ref VmValue word1 = ref storage[start + 1];"
        ));
        assert!(helpers.contains("public ref VmValue Word0 => ref storage[start];"));
        assert!(helpers.contains("VmValue word0 = Word0;\n                VmValue word1 = Word1;"));
        let rebound = LIVE.replace("Natives.Live(first, second,", "frame = NewFrame();\nNatives.Live(first, second,");
        assert!(transform(&rebound, &mut live_definitions()).contains("Bind16(frame, 0)"));
    }
    #[test]
    fn live_frame_proof_refuses_ref_rebinding_alias_escapes_and_array_variable_capture() {
        for source in [
            LIVE.replace("first = word0;", "first = ref OtherCell();\nfirst = word0;"),
            LIVE.replace("ObserveLoad(frame);", "Mutate(ref first);"),
            LIVE.replace("ObserveLoad(frame);", "Mutate(ref (first));"),
            LIVE.replace("ObserveLoad(frame);", "first!.Increment();"),
            LIVE.replace("ObserveLoad(frame);", "Keep(ref frame);"),
            LIVE.replace("ObserveLoad(frame);", "Keep(ref (frame));"),
            LIVE.replace("ObserveLoad(frame);", "void Rebind()\n{\nframe = NewFrame();\n}\nObserveLoad(frame);"),
            LIVE.replace("ObserveLoad(frame);", "Action mutate = () =>\n{\nframe = NewFrame();\n};"),
            LIVE.replace("ref frame[1]", "ref frame[2]"),
            LIVE.replace("ref VmValue second", "ObserveLoad(frame);\nref VmValue second"),
            LIVE.replace("VmValue[] frame = Frame();", "ref VmValue[] frame = ref FrameAlias();"),
            LIVE.replace("ref frame[0]", "ref frame[NextIndex()]"),
            LIVE.replace("second = word1;", "second = Other();"),
        ] {
            let output = transform(&source, &mut live_definitions());
            assert!(!output.contains("Bind16("), "{source}\n=>\n{output}");
        }
        let escaped =
            LIVE.replace("ObserveLoad(frame);", "void @unchecked()\n{\nframe = NewFrame();\n}\nObserveLoad(frame);");
        assert!(!transform(&escaped, &mut live_definitions()).contains("Bind16("));
        // Named hash case labels are expressions, not local function headers.
        let switched = LIVE.replace(
            "ObserveLoad(frame);",
            "switch (Selector())\n{\ncase unchecked((uint)Hashes.Key):\nObserveLoad(frame);\nbreak;\n}",
        );
        assert!(transform(&switched, &mut live_definitions()).contains("Bind16(frame, 0)"));
        let source = LIVE.replace("ObserveLoad(frame);", "captured0 = 42;\nObserveLoad(frame);");
        let output = transform(&source, &mut live_definitions());
        assert!(output.contains("Bind16(frame, 0)"));
        assert!(output.contains("VmValue captured0 = livePair.Word0;"), "{output}");
        assert!(!output.contains("var pairSnapshot ="));
    }
    /// A single-use snapshot followed by a load, a store to another frame cell and the call.
    const SUNK: &str = "VmValue captured0 = first;\nVmValue captured1 = second;\nVmValue loaded = load_u64(Vm.Address(frame, 3), 0);\nthird = (ulong)as_u32(loaded);\nScriptCalls.Apply(captured0, captured1, 4, Vm.Address(frame, 2));";
    fn sunk_source() -> String {
        LIVE.replace("ref VmValue second = ref frame[1];", "ref VmValue second = ref frame[1];\nref VmValue third = ref frame[3];")
            .replace("VmValue captured0 = first;\nVmValue captured1 = second;\nObserveLoad(frame);\nVm.Script(17, 23, 0, captured0, captured1, Vm.Address(frame, 2));", SUNK)
    }
    #[test]
    fn single_use_snapshots_sink_past_frame_neutral_statements_and_calls_forward_on_the_live_pair() {
        let mut definitions = live_definitions();
        let output = transform(&sunk_source(), &mut definitions);
        assert!(
            output.contains("VmValue loaded = load_u64(Vm.Address(frame, 3), 0);\nthird = (ulong)as_u32(loaded);\nlivePair.Apply(4, Vm.Address(frame, 2));"),
            "{output}"
        );
        assert!(!output.contains("pairSnapshot"), "{output}");
        // Arguments that call out keep the explicit read-then-evaluate order.
        assert_eq!(output.matches("livePair.Read().Live(BeforeCall(").count(), 2, "{output}");
        assert!(output.contains("return livePair.Read().Get(Key(9));"), "{output}");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        let helpers = String::from_utf8(helpers).unwrap();
        assert!(
            helpers.contains(
                "public void Apply(VmValue arg2, VmValue arg3) =>\n                Read().Apply(arg2, arg3);"
            ),
            "{helpers}"
        );
        assert!(!helpers.contains("Read().Live(") && !helpers.contains("Read().Get("), "{helpers}");
        // Result, discard and return forms; memory-free arguments forward directly.
        let plain =
            LIVE.replace("BeforeCall(Vm.Address(frame, 2))", "Vm.Address(frame, 2)").replace("Key(9)", "Hashes.Key");
        let output = transform(&plain, &mut live_definitions());
        assert_eq!(output.matches("livePair.Live(Vm.Address(frame, 2));").count(), 2, "{output}");
        assert!(output.contains("return livePair.Get(Hashes.Key);"), "{output}");
        for (call, expected) in [
            ("VmValue got = Natives.Get(captured0, captured1, 5);", "VmValue got = livePair.Get(5);"),
            ("_ = Natives.Get(captured0, captured1, loaded);", "_ = livePair.Get(loaded);"),
            ("third = Natives.Get(captured0, captured1, 0x10U /* note */);", "third = livePair.Get(0x10U /* note */);"),
        ] {
            let source =
                sunk_source().replace("ScriptCalls.Apply(captured0, captured1, 4, Vm.Address(frame, 2));", call);
            let output = transform(&source, &mut live_definitions());
            assert!(output.contains(expected) && !output.contains("pairSnapshot"), "{output}");
        }
    }
    #[test]
    fn snapshots_stay_when_a_statement_between_could_write_the_pair_or_the_use_is_not_a_leading_receiver() {
        let source = sunk_source();
        for (variant, kept) in [
            // A store through an alias of a live cell, another array, or an unknown binding.
            (source.replace("ref VmValue third = ref frame[3];", "ref VmValue third = ref frame[1];"), true),
            (source.replace("ref VmValue third = ref frame[3];", "ref VmValue third = ref other[3];"), true),
            (source.replace("ref VmValue third = ref frame[3];", "ref VmValue third = ref OtherCell();"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "third = ref OtherCell();\nthird = 1;"), true),
            // Calls, member reads and compound forms between are not provably frame-neutral.
            (source.replace("third = (ulong)as_u32(loaded);", "third = StoreEffect();"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "third = view.Member;"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "third += 1;"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "ObserveLoad(frame);"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "if (Mode == 1)\n{\nthird = 1;\n}"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "frame = NewFrame();"), true),
            (source.replace("third = (ulong)as_u32(loaded);", "third = loaded[0];"), true),
            // The snapshot is used twice, or not as the leading receiver of its statement.
            (source.replace("Vm.Address(frame, 2));\nNatives.Live", "Vm.Address(frame, 2));\nScriptCalls.Apply(captured0, captured1, 5, Vm.Address(frame, 2));\nNatives.Live"), true),
            (source.replace("ScriptCalls.Apply(captured0, captured1, 4, Vm.Address(frame, 2));", "if (as_u32(Natives.Get(captured0, captured1, 5)) != 0) return 1;"), true),
            (source.replace("ScriptCalls.Apply(captured0, captured1, 4, Vm.Address(frame, 2));", "third = Combine(loaded, Natives.Get(captured0, captured1, 5));"), true),
            (source.clone(), false),
        ] {
            let output = transform(&variant, &mut live_definitions());
            assert_eq!(output.contains("var pairSnapshot = livePair.Read();"), kept, "{variant}\n=>\n{output}");
        }
    }
    #[test]
    fn neutral_expressions_admit_only_constants_locals_loads_and_pure_conversions() {
        for text in [
            "4",
            "0x3F800000U /* 1.0f bits */",
            "name",
            "Hashes.law",
            "(ulong)as_u32(Hashes.law)",
            "Vm.Address(locals, 2)",
            "load_i32(compound, 0x18)",
            "unchecked((ulong)as_u32(value) << 48)",
            "byte_offset(base0, 0x10)",
        ] {
            assert!(neutral_expression(text), "{text}");
        }
        for text in [
            "",
            "Call()",
            "view.Member",
            "Vm.Script(1, 2, 0)",
            "Hashes.Get()",
            "a = b",
            "x++",
            "ref x",
            "new VmValues(a)",
            "items[0]",
            "\"text\"",
            "@name",
            "a ? b : c",
            "load_(x)",
            "Vm.Address",
            "a / b",
            "Hashes.A.B",
            "x // y",
            "await x",
        ] {
            assert!(!neutral_expression(text), "{text}");
        }
    }
    #[test]
    fn live_frame_names_and_nonzero_indices_preserve_distinct_bindings() {
        let source = format!(
            "VmValue @livePair = 0;\nVmValue @pairSnapshot = 0;\n{}",
            LIVE.replace("ref frame[1]", "ref frame[2]").replace("ref frame[0]", "ref frame[1]")
        );
        let output = transform(&source, &mut live_definitions());
        assert!(output.contains("var livePair2 = PairValues.Bind16(frame, 1);"), "{output}");
        assert!(output.contains("var pairSnapshot2 = livePair2.Read();"), "{output}");
        let source = LIVE.replace("ref VmValue second = ref frame[1];", "ref VmValue second = ref frame[1];\nref VmValue third = ref frame[2];\nref VmValue fourth = ref frame[3];").replace("second = word1;", "second = word1;\nthird = word0;\nfourth = word1;\nNatives.Live(third, fourth, BeforeCall(Vm.Address(frame, 4)));");
        let output = transform(&source, &mut live_definitions());
        assert!(output.contains("Bind16(frame, 0)") && output.contains("Bind16(frame, 2)"), "{output}");
        assert_eq!(output.matches(".Store(pair);").count(), 2, "{output}");
    }
    const COPY: &str = "VmValues values = zero_slots(2);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(values, 0), Source(), 16);\nVmValue first = values[0];\nVmValue second = values[1];\nVmValue current = Natives.Get(first, second, Key(7));\nMutateSource();\nreturn Natives.Set(first, second, Key(9), Effect(current));";
    const PRODUCE: &str = "VmValues values = Produce();\nVmValue first = values[0];\nVmValue second = values[1];\nVmValue current = Natives.Get(first, second, Key(7));\nMutateSource();\nreturn Natives.Set(first, second, Key(9), Effect(current));";
    fn definitions() -> Definitions {
        let mut defs = Definitions::default();
        assert!(defs.register_native("Natives.Get", 3, 1, Some("propertyTarget")));
        assert!(defs.register_native("Natives.Set", 4, 1, Some("propertyTarget")));
        assert!(defs.register_native("Natives.Touch", 2, 0, None));
        assert!(defs.register_native("Natives.Multi", 3, 2, None));
        defs
    }
    fn transform(source: &str, defs: &mut Definitions) -> String {
        recover(source.lines().map(str::to_owned).collect(), defs).join("\n")
    }
    #[test]
    fn folds_exact_copy_and_producer_snapshots_and_verified_pair_calls() {
        for (source, expression) in
            [(COPY, "PairValues.Allocate16().CopyFrom(Source())"), (PRODUCE, "PairValues.Capture(Produce())")]
        {
            let mut defs = definitions();
            let output = transform(source, &mut defs);
            assert!(output.contains(&format!("var propertyTarget = {expression};")), "{output}");
            assert!(output.contains("propertyTarget.Get(Key(7))"));
            assert!(output.contains("propertyTarget.Set(Key(9), Effect(current))"));
            assert!(!output.contains("VmValues values") && !output.contains("VmValue first"));
            let mut helpers = Vec::new();
            defs.write(&mut helpers).unwrap();
            let helpers = String::from_utf8(helpers).unwrap();
            assert!(helpers.contains("Natives.Get(Word0, Word1, arg2)"));
            assert!(helpers.contains("Natives.Set(Word0, Word1, arg2, arg3)"));
            assert!(helpers.find("values[0]").unwrap() < helpers.find("values[1]").unwrap());
        }
    }
    #[test]
    fn neutral_pair_preserves_unregistered_calls_mixed_roles_and_separate_uses() {
        let output = transform(COPY, &mut Definitions::default());
        assert!(output.contains("var pair = PairValues.Allocate16()"));
        assert!(output.contains("Natives.Get(pair.Word0, pair.Word1, Key(7))"));
        let mut defs = definitions();
        let source = COPY.replace("MutateSource();", "Observe(first);\nMutateSource();");
        let output = transform(&source, &mut defs);
        assert!(output.contains("var pair ="));
        assert!(output.contains("Observe(pair.Word0)"));
        let mut defs = Definitions::default();
        defs.register_native("Natives.Get", 3, 1, Some("propertyTarget"));
        defs.register_native("Natives.Set", 4, 1, Some("otherTarget"));
        assert!(transform(COPY, &mut defs).contains("var pair ="));
        assert!(!defs.register_native("Natives.Get", 4, 1, None));
        assert!(!defs.register_native("External.Get", 3, 1, None));
        assert!(!defs.register_native("Natives.Word0", 3, 1, None));
        assert!(!defs.register_native("Natives.Get", 1, 1, None));
    }
    #[test]
    fn refuses_references_reassignments_extra_buffer_uses_partial_copies_and_capture_reordering() {
        for source in [
            COPY.replace(", 16);", ", 15);"),
            COPY.replace("zero_slots(2)", "zero_slots(3)"),
            COPY.replace("Source()", "Source(values)"),
            COPY.replace("VmValue first = values[0];", "Observe(values);\nVmValue first = values[0];"),
            COPY.replace("values[0]", "values[1]").replace("second = values[1]", "second = values[0]"),
            COPY.replace("MutateSource();", "Mutate(ref first);"),
            COPY.replace("MutateSource();", "Mutate(ref (first));"),
            COPY.replace("MutateSource();", "Mutate(in ((first)));"),
            COPY.replace("MutateSource();", "(first) . Increment();"),
            COPY.replace("MutateSource();", "first! . Increment();"),
            COPY.replace("MutateSource();", "Observe(first: first);"),
            COPY.replace("MutateSource();", "goto first;\nfirst: Observe(first);"),
            COPY.replace("MutateSource();", "int first;"),
            COPY.replace("MutateSource();", "((first)) /* comment */ += 1;"),
            COPY.replace("MutateSource();", "++((first));"),
            COPY.replace("MutateSource();", "((first))[0] = 1;"),
            COPY.replace("MutateSource();", "first = 17;"),
            COPY.replace("MutateSource();", "first /* comment */ = 17;"),
            COPY.replace("MutateSource();", "first /* comment */ ++;"),
            COPY.replace("MutateSource();", "(first, second) /* comment */ = Values();"),
            COPY.replace("MutateSource();", "first += 17;"),
            COPY.replace("MutateSource();", "++first;"),
            COPY.replace("MutateSource();", "Observe(nameof(first));"),
            COPY.replace("MutateSource();", "Observe(first.Member);"),
            COPY.replace("MutateSource();", "Observe(values);"),
            COPY.replace("VmValue second", "L_inside:\nVmValue second"),
            COPY.replace("MutateSource();", "Observe($\"{first}\");"),
            COPY.replace("MutateSource();", "Mutate(ref @first);"),
        ] {
            assert_eq!(transform(&source, &mut definitions()), source, "{source}");
        }
    }
    #[test]
    fn reserves_names_ignores_quoted_and_member_names_and_handles_nested_calls() {
        let source = format!("VmValue @pair = 1;\nVmValue @propertyTarget = 2;\n{COPY}");
        let output = transform(&source, &mut definitions());
        assert!(output.contains("var propertyTarget2 ="), "{output}");
        let source =
            COPY.replace("MutateSource();", "Observe(\"first second values\");\nObserve(Hashes.first); // first");
        let output = transform(&source, &mut definitions());
        assert!(output.contains("\"first second values\""));
        assert!(output.contains("Hashes.first"));
        let source = COPY.replace("Key(7)", "Natives.Get(first, second, Key(7))");
        let output = transform(&source, &mut definitions());
        assert!(output.contains("propertyTarget.Get(propertyTarget.Get(Key(7)))"), "{output}");
        let qualified = COPY.replace("Natives.Get", "global::Natives.Get");
        let output = transform(&qualified, &mut definitions());
        assert!(output.contains("global::Natives.Get(pair.Word0, pair.Word1, Key(7))"), "{output}");
        let source = format!("VmValue PairValues = 0;\n{COPY}");
        assert!(transform(&source, &mut definitions()).contains("PairValues2.Allocate16()"));
    }
    #[test]
    fn export_compiled_pair_comparisons() {
        let Ok(directory) = std::env::var("SC_HANDLE_PAIRS_TEST_DIR") else { return };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let variants = [
            COPY.to_owned(),
            PRODUCE.to_owned(),
            COPY.replace("Key(7)", "Natives.Get(first, second, Key(7))"),
            COPY.replace("MutateSource();", "Observe(first);\nObserve(second);\nMutateSource();"),
            PRODUCE.replace("MutateSource();", "Mutate(ref first);"),
            PRODUCE.replace("MutateSource();", "Mutate(ref (first));"),
            PRODUCE.replace("MutateSource();", "(first) . Increment();"),
            PRODUCE.replace("MutateSource();", "first! . Increment();"),
            COPY.replace("MutateSource();", "Observe(values[0]);\nMutateSource();"),
            COPY.replace("Natives.Get(first, second", "Natives.Get(second, first"),
            format!("VmValue @pair = 7;\nVmValue @propertyTarget = 8;\n{COPY}"),
            COPY.replace("return Natives.Set", "if (Mode % 2 == 0) return Natives.Set") + "\nreturn first;",
            COPY.replace(", Source(), 16", ", SourceOffset(), 16"),
            COPY.replace("Key(7)", "MutateArgument(ref first)"),
            PRODUCE.replace("VmValue current = Natives.Get(first, second, Key(7));", "Natives.Touch(first, second);\nVmValues extra = Natives.Multi(first, second, Key(7));\nVmValue current = extra[0];"),
        ];
        let runtime = r#"using System;using System.Collections.Generic;using static Check;
public struct VmValue { public ulong Bits;public void Increment(){Bits++;} public static implicit operator VmValue(ulong n)=>new(){Bits=n};public static implicit operator VmValue(int n)=>new(){Bits=unchecked((ulong)(long)n)}; }
public sealed class VmValues { public VmValue[] Cells;public VmValues(params VmValue[] cells){Cells=cells;Trace.Add("tuple:"+cells.Length);}public VmValue this[int i]{get{Trace.Add("get:"+i);if(Mode==8&&i==0)throw new Exception("get0");if(Mode==9&&i==1)throw new Exception("get1");VmValue value=Cells[i];if(Mode==10&&i==0)Cells[1]=0xFEDCBA9876543210UL;return value;}} }
public static class Vm {
 public static VmValue Address(VmValues v,int i){Trace.Add("address:"+Id(v.Cells)+":"+i);Destination=v.Cells;if(Mode==2)throw new Exception("address");return ((ulong)Id(v.Cells)<<32)+(ulong)i*8;}
 public static void Intrinsic(string name,int returns,VmValue dst,VmValue src,int count){Trace.Add("copy:"+dst.Bits+":"+src.Bits+":"+count);if(Mode==4)throw new Exception("copy-before");byte[] snapshot=new byte[count];for(int i=0;i<count;i++)snapshot[i]=Read(src.Bits+(ulong)i);for(int i=0;i<count;i++){Write(dst.Bits+(ulong)i,snapshot[i]);if(Mode==5&&i==6)throw new Exception("copy-partial");}if(Mode==6)throw new Exception("copy-after");}
}
public static class Natives { public static void Touch(VmValue a,VmValue b){Trace.Add("touch:"+a.Bits+":"+b.Bits);}public static VmValues Multi(VmValue a,VmValue b,VmValue key){Trace.Add("multi:"+a.Bits+":"+b.Bits+":"+key.Bits);return new VmValues(a,b,key);} public static VmValue Get(VmValue a,VmValue b,VmValue key){Trace.Add("get-native:"+a.Bits+":"+b.Bits+":"+key.Bits);if(Mode==13)throw new Exception("native-get");if(Destination!=null)Destination[0]=0xABCDUL;return unchecked(a.Bits+b.Bits+key.Bits);}public static VmValue Set(VmValue a,VmValue b,VmValue key,VmValue value){Trace.Add("set-native:"+a.Bits+":"+b.Bits+":"+key.Bits+":"+value.Bits);if(Mode==14)throw new Exception("native-set");return unchecked(a.Bits^b.Bits^key.Bits^value.Bits);} }
public class Check {
 public static List<string> Trace=new();public static int Mode;public static VmValue[] Destination;static VmValue[] SourceCells;static Dictionary<VmValue[],int> Addresses=new();static ulong Seed;
 public static int Id(VmValue[] cells){if(!Addresses.TryGetValue(cells,out int id)){id=Addresses.Count+1;Addresses.Add(cells,id);}return id;}
 static (VmValue[],int) Locate(ulong p){foreach(var entry in Addresses)if((ulong)entry.Value==p>>32)return(entry.Key,(int)(p&0xFFFFFFFFUL));throw new Exception("bad address");}
 public static byte Read(ulong p){var (cells,n)=Locate(p);return(byte)(cells[n/8].Bits>>(n%8*8));}
 public static void Write(ulong p,byte value){var(cells,n)=Locate(p);int shift=n%8*8;cells[n/8].Bits=(cells[n/8].Bits&~(255UL<<shift))|((ulong)value<<shift);}
 public static VmValues zero_slots(int n){Trace.Add("zero:"+n);if(Mode==1)throw new Exception("zero");return new VmValues(new VmValue[n]);}
 public static VmValue Source(){Trace.Add("source");if(Mode==3)throw new Exception("source");if(Mode==11){Destination[0]=Seed;Destination[1]=~Seed;return (ulong)Id(Destination)<<32;}return(ulong)Id(SourceCells)<<32;}
 public static VmValue SourceOffset(){VmValue source=Source();return source.Bits+((Mode==11)?0UL:3UL);}
 public static VmValues Produce(){Trace.Add("produce");if(Mode==7)throw new Exception("produce");var values=new VmValues(Seed,~Seed);Destination=values.Cells;return values;}
 public static VmValue Key(int n){Trace.Add("key:"+n);if(Mode==12)throw new Exception("key");return n;}
 public static VmValue Effect(VmValue n){Trace.Add("effect:"+n.Bits);return n.Bits+3;}
 public static void MutateSource(){Trace.Add("mutate-source");SourceCells[0]=91;if(Destination!=null)Destination[1]=92;}
 public static void Observe(object value){Trace.Add("observe:"+(value is VmValue v?v.Bits.ToString():value.ToString()));}
 public static void Mutate(ref VmValue v){Trace.Add("mutate-ref:"+v.Bits);v=17;}
 public static VmValue MutateArgument(ref VmValue v){Mutate(ref v);return 7;}
 static string Run(Func<VmValue> fn,ulong seed,int mode){Trace.Clear();Addresses.Clear();Seed=seed;Mode=mode;Destination=null;SourceCells=new VmValue[]{seed,~seed,0x13579BDF2468ACE0UL};string result;try{result="return:"+fn().Bits;}catch(Exception e){result="throw:"+e.GetType().Name+":"+e.Message;}foreach(var item in Addresses)result+=";memory:"+item.Value+":"+string.Join(",",Array.ConvertAll(item.Key,v=>v.Bits.ToString()));if(Destination!=null)result+=";destination:"+string.Join(",",Array.ConvertAll(Destination,v=>v.Bits.ToString()));return result+";trace:"+string.Join("|",Trace);}
"#;
        let mut code = runtime.to_owned();
        for (i, source) in variants.iter().enumerate() {
            let mut defs = definitions();
            let output = transform(source, &mut defs);
            let mut helpers = Vec::new();
            defs.write(&mut helpers).unwrap();
            code.push_str(&format!("public static VmValue Raw{i}(){{{source}}}\npublic static class Recovered{i}{{public static VmValue Run(){{{output}}}\n{}\n}}\n", String::from_utf8(helpers).unwrap()));
        }
        code.push_str("public static void Main(){var seeds=new List<ulong>{0,1,0xFFFFFFFFUL,0x100000000UL,0x8000000000000000UL,ulong.MaxValue};var random=new Random(1616);for(int i=0;i<32;i++){byte[] b=new byte[8];random.NextBytes(b);seeds.Add(BitConverter.ToUInt64(b));}int count=0;foreach(ulong seed in seeds)for(int mode=0;mode<15;mode++){\n");
        for i in 0..variants.len() {
            code.push_str(&format!("string a{i}=Run(Raw{i},seed,mode),b{i}=Run(Recovered{i}.Run,seed,mode);if(a{i}!=b{i})throw new Exception(\"pair{i}: \"+seed+\" mode\"+mode+\"\\n\"+a{i}+\"\\n\"+b{i});count++;\n"));
        }
        code.push_str("}Console.WriteLine(count+\" pair snapshot/native argument result, exception, capture, allocation, address, copy and memory comparisons matched.\");}}\n");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }
    #[test]
    fn export_live_frame_pair_comparisons() {
        let Ok(directory) = std::env::var("SC_LIVE_PAIRS_TEST_DIR") else { return };
        let root = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            root.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let captured = "VmValue captured0 = first;\nVmValue captured1 = second;\nObserveLoad(frame);\nVm.Script(17, 23, 0, captured0, captured1, Vm.Address(frame, 2));";
        let variants = [
            LIVE.to_owned(),
            LIVE.replace(captured, &format!("if (Mode % 2 == 0)\n{{\n{captured}\n}}")),
            LIVE.replace(captured, &format!("for (int iteration = 0; iteration < 3; iteration++)\n{{\n{captured}\n}}")),
            LIVE.replace("second = word1;", "second = word1;\nframe = NewFrame();"),
            LIVE.replace("ObserveLoad(frame);", "Mutate(ref first);\nObserveLoad(frame);"),
            LIVE.replace("ObserveLoad(frame);", "first = ref OtherCell();\nObserveLoad(frame);"),
            LIVE.replace("ObserveLoad(frame);", "Keep(ref frame);\nObserveLoad(frame);"),
            LIVE.replace("ObserveLoad(frame);", "captured0 = 42;\nObserveLoad(frame);"),
            LIVE.replace("VmValue captured0 = first;\nVmValue captured1 = second;", "VmValue captured1 = second;\nVmValue captured0 = first;"),
            LIVE.replace("ObserveLoad(frame);", "first = StoreEffect();\nObserveLoad(frame);"),
            LIVE.replace("ref frame[1]", "ref frame[2]").replace("ref frame[0]", "ref frame[1]").replace("Address(frame, 2)", "Address(frame, 3)"),
            LIVE.replace("ref VmValue second = ref frame[1];", "ref VmValue second = ref frame[1];\nref VmValue third = ref frame[2];\nref VmValue fourth = ref frame[3];").replace("second = word1;", "second = word1;\nthird = word0;\nfourth = word1;\nNatives.Live(third, fourth, BeforeCall(Vm.Address(frame, 4)));"),
            format!("VmValue @livePair = 7;\nVmValue @pairSnapshot = 8;\n{LIVE}"),
            LIVE.replacen("Natives.Live(first, second, BeforeCall(Vm.Address(frame, 2)));", "try\n{\nNatives.Live(first, second, BeforeCall(Vm.Address(frame, 2)));\n}\ncatch (Exception)\n{\nTrace.Add(\"caught-native\");\n}", 1),
            LIVE.replace("Vm.Script(17, 23, 0, captured0, captured1, Vm.Address(frame, 2));", "try\n{\nVm.Script(17, 23, 0, captured0, captured1, Vm.Address(frame, 2));\n}\ncatch (Exception)\n{\nTrace.Add(\"caught-script\");\n}"),
            LIVE.replace("Vm.Script(17, 23, 0, captured0, captured1,", "ScriptCalls.Apply(captured0, captured1, 4,"),
            LIVE.replace("Natives.Live(first, second,", "ScriptCalls.Apply(first, second, 4,"),
            // Direct live-pair calls with memory-free arguments, and single-use snapshots sunk
            // past loads and stores to other frame cells (including refused neighbours).
            LIVE.replace("BeforeCall(Vm.Address(frame, 2))", "Vm.Address(frame, 2)"),
            sunk_source(),
            sunk_source().replace("ScriptCalls.Apply(captured0, captured1, 4, Vm.Address(frame, 2));", "third = Natives.Get(captured0, captured1, loaded);"),
            sunk_source().replace("ref VmValue third = ref frame[3];", "ref VmValue third = ref frame[1];"),
            sunk_source().replace("ref VmValue third = ref frame[3];", "ref VmValue third = ref frame[0];"),
            sunk_source().replace("third = (ulong)as_u32(loaded);", "third = StoreEffect();"),
            sunk_source().replace("load_u64(Vm.Address(frame, 3), 0)", "load_u64(Vm.Address(frame, 9), 0)"),
            sunk_source().replace("Vm.Address(frame, 2));\nNatives.Live", "Vm.Address(frame, 2));\nScriptCalls.Apply(captured0, captured1, 5, Vm.Address(frame, 2));\nNatives.Live"),
        ];
        let runtime = r#"using System;using System.Collections.Generic;using static Check;
public struct VmValue {public ulong Bits;public static implicit operator VmValue(ulong n)=>new(){Bits=n};public static implicit operator VmValue(int n)=>new(){Bits=unchecked((ulong)(long)n)};public void Increment(){Bits++;}}
public sealed class VmValues {public VmValue[] Cells;public VmValues(params VmValue[] cells){Cells=cells;Register(cells);Trace.Add("tuple:"+Id(cells));}public VmValue this[int index]{get{Trace.Add("get:"+index);if(Mode==5&&index==0)throw new Exception("get0");if(Mode==6&&index==1)throw new Exception("get1");VmValue result=Cells[index];if(Mode==7&&index==0)Cells[1]=0xFEDCBA9876543210UL;return result;}}}
public static class Vm {
 public static VmValue Address(VmValue[] cells,int index){Trace.Add("address:"+(cells==null?0:Id(cells))+":"+index);if(Mode==12)throw new Exception("address");if(cells==null)throw new NullReferenceException();if(index<0||index>=cells.Length)throw new IndexOutOfRangeException();return ((ulong)Id(cells)<<32)+(ulong)index*8;}
 public static void Script(uint program,uint pc,int returns,VmValue first,VmValue second,VmValue pointer){Trace.Add("script:"+program+":"+pc+":"+returns+":"+first.Bits+":"+second.Bits+":"+pointer.Bits);Retained=pointer;WritePair(pointer,0x9876543210ABCDEFUL,0x1020304050607080UL,Mode==10);}
}
public static class Natives {
 public static void Live(VmValue first,VmValue second,VmValue pointer){Trace.Add("native-live:"+first.Bits+":"+second.Bits+":"+pointer.Bits);Retained=pointer;WritePair(pointer,unchecked(first.Bits+19),unchecked(second.Bits+23),Mode==9);}
 public static VmValue Get(VmValue first,VmValue second,VmValue key){Trace.Add("native-get:"+first.Bits+":"+second.Bits+":"+key.Bits);if(Mode==13&&Retained.Bits!=0)WritePair(Retained,17,18,false);return unchecked(first.Bits^second.Bits^key.Bits);}
 public static VmValue Set(VmValue first,VmValue second,VmValue key,VmValue value)=>unchecked(first.Bits^second.Bits^key.Bits^value.Bits);
}
public static class ScriptCalls {public static void Apply(VmValue first,VmValue second,VmValue mode,VmValue pointer){Trace.Add("script-wrapper-mode:"+mode.Bits);Vm.Script(17,23,0,first,second,pointer);}}
public class Check {
 public static int Mode;public static List<string> Trace=new();public static VmValue Retained;static ulong Seed;static VmValue[] Initial,Other;static List<VmValue[]> Arrays=new();
 public static void Register(VmValue[] array){if(!Arrays.Contains(array))Arrays.Add(array);}public static int Id(VmValue[] array){Register(array);return Arrays.IndexOf(array)+1;}
 public static VmValue[] Frame(){Trace.Add("frame");return Initial;}public static VmValue[] NewFrame(){Trace.Add("new-frame");var result=new VmValue[6];result[0]=0xDEADBEEF00112233UL;result[1]=0xFEDCBA9800000001UL;Register(result);return result;}
 public static VmValues Produce(){Trace.Add("produce");if(Mode==4){Initial[0]=0xABCDUL;throw new Exception("produce");}return new VmValues(Seed,~Seed);}
 public static void WritePair(VmValue pointer,ulong first,ulong second,bool partial){int array=(int)(pointer.Bits>>32)-1,cell=(int)(pointer.Bits&0xFFFFFFFFUL)/8-2;var cells=Arrays[array];Trace.Add("write-pair:"+(array+1)+":"+cell+":"+first+":"+second);if(partial){cells[cell]=(cells[cell].Bits&0xFFFFFFFF00000000UL)|(first&0xFFFFFFFFUL);throw new Exception("partial-write");}cells[cell]=first;cells[cell+1]=second;}
 public static VmValue BeforeCall(VmValue pointer){Trace.Add("before-call:"+pointer.Bits);WritePair(pointer,0x1111111122222222UL,0x3333333344444444UL,Mode==8);return pointer;}
 public static void ObserveLoad(VmValue[] cells){Trace.Add("load-effect:"+Id(cells));if(Mode==11){cells[0]=0xEEEEEEEEUL;cells[1]=0xFFFFFFFF00000001UL;}}
 public static VmValue Key(int n){Trace.Add("key:"+n);if(Mode==14)throw new Exception("key");return n;}
 public static void Mutate(ref VmValue value){Trace.Add("mutate-ref:"+value.Bits);value=91;}
 public static ref VmValue OtherCell(){Trace.Add("other-cell");return ref Other[0];}
 public static void Keep(ref VmValue[] cells){Trace.Add("keep-ref");cells=NewFrame();}
 public static VmValue StoreEffect(){Trace.Add("store-effect");if(Mode==15)throw new Exception("store-effect");return 0xABCDEF1234567890UL;}
 public static uint as_u32(VmValue value)=>unchecked((uint)value.Bits);
 public static VmValue load_u64(VmValue pointer,int offset){Trace.Add("load:"+pointer.Bits);if(Mode==16)throw new Exception("load");return Arrays[(int)(pointer.Bits>>32)-1][(int)(pointer.Bits&0xFFFFFFFFUL)/8];}
 static string Run(Func<VmValue> body,ulong seed,int mode){Seed=seed;Mode=mode;Trace.Clear();Arrays.Clear();Retained=0;Other=new VmValue[]{0x13579BDFUL};Register(Other);Initial=mode==1?null:new VmValue[mode==2?0:mode==3?1:6];if(Initial!=null)Register(Initial);string result;try{result="return:"+body().Bits;}catch(Exception e){result="throw:"+e.GetType().Name+":"+e.Message;}for(int i=0;i<Arrays.Count;i++)result+=";memory:"+(i+1)+":"+string.Join(",",Array.ConvertAll(Arrays[i],v=>v.Bits.ToString()));return result+";trace:"+string.Join("|",Trace);}
"#;
        let mut code = runtime.to_owned();
        for (i, source) in variants.iter().enumerate() {
            let mut definitions = live_definitions();
            let output = transform(source, &mut definitions);
            if ![4, 5, 6].contains(&i) {
                assert!(output.contains("Bind16("), "{i}: {output}");
            }
            let mut helpers = Vec::new();
            definitions.write(&mut helpers).unwrap();
            code.push_str(&format!("public static VmValue Raw{i}(){{{source}}}\npublic static class Recovered{i}{{public static VmValue Run(){{{output}}}\n{}\n}}\n",String::from_utf8(helpers).unwrap()));
        }
        code.push_str("public static void Main(){var seeds=new List<ulong>{0,1,0xFFFFFFFFUL,0x100000000UL,0x8000000000000000UL,ulong.MaxValue};var random=new Random(1617);for(int i=0;i<32;i++){byte[] bytes=new byte[8];random.NextBytes(bytes);seeds.Add(BitConverter.ToUInt64(bytes));}int count=0;foreach(ulong seed in seeds)for(int mode=0;mode<17;mode++){\n");
        for i in 0..variants.len() {
            code.push_str(&format!("string a{i}=Run(Raw{i},seed,mode),b{i}=Run(Recovered{i}.Run,seed,mode);if(a{i}!=b{i})throw new Exception(\"livepair{i} seed\"+seed+\" mode\"+mode+\"\\n\"+a{i}+\"\\n\"+b{i});count++;\n"));
        }
        code.push_str("}Console.WriteLine(count+\" live-frame pair result, memory, identity, binding-fault, capture and callee-mutation comparisons matched.\");}}\n");
        std::fs::write(root.join("Check.cs"), code).unwrap();
    }
}
