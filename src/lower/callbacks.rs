//! Exact callback construction adapters. No host delegate semantics are assumed.
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{self, Write};
use std::sync::LazyLock;

use regex::Regex;

use super::stack_lift::tokens;

const ALLOCATION: &str = "Vm.NewObject(new VmType(\"System.Delegate\", 48, 2147483650U, 0x000C2000U))";

#[derive(Default)]
pub(crate) struct Definitions {
    bindings: BTreeMap<(String, String), (u32, u32)>,
}

impl Definitions {
    /// Rename a binding helper after its local target function is renamed. The retained
    /// program/PC pair, and therefore the bound function handle, is unchanged.
    pub(crate) fn rename(&mut self, old: &str, new: &str) {
        let keys: Vec<_> = self.bindings.keys().filter(|(_, name)| name == old).cloned().collect();
        for key in keys {
            if let Some(target) = self.bindings.remove(&key) {
                self.bindings.insert((key.0, new.to_owned()), target);
            }
        }
    }
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let mut class = "";
        for ((owner, name), &(program, pc)) in &self.bindings {
            if owner != class {
                if !class.is_empty() {
                    writeln!(out, "    }}")?;
                }
                writeln!(
                    out,
                    "    // Callback bindings retain the VM function handle, allocation and constructor order."
                )?;
                writeln!(out, "    private static class {owner}\n    {{")?;
                class = owner;
            }
            writeln!(out, "        public static VmValue {name}(VmValue target)\n        {{")?;
            writeln!(out, "            VmValue function = Vm.Function(0x{program:08X}U, 0x{pc:06X});")?;
            writeln!(out, "            VmValue callback = {ALLOCATION};")?;
            writeln!(out, "            Vm.Builtin(2, 0, 0, callback, target, function);")?;
            writeln!(out, "            return callback;\n        }}")?;
        }
        if !class.is_empty() {
            writeln!(out, "    }}")?;
        }
        Ok(())
    }
}

fn identifier(text: &str) -> bool {
    text.starts_with("v_") && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn uses<'a>(text: &'a str, name: &'a str) -> impl Iterator<Item = std::ops::Range<usize>> + 'a {
    tokens(text).into_iter().filter(move |r| {
        &text[r.clone()] == name && !text[..r.start].trim_end().trim_end_matches('@').trim_end().ends_with('.')
    })
}

/// Reading an immutable VmValue earlier than Function/NewObject is unobservable. Do not move
/// mutable ref aliases, field reads, casts, expressions or any address-exposed variable.
fn immutable_capture(lines: &[String], name: &str, before: usize) -> bool {
    if !identifier(name) {
        return false;
    }
    let declaration = format!("VmValue {name} = ");
    let mut declarations = 0;
    for (index, line) in lines.iter().enumerate() {
        if tokens(line).iter().any(|r| matches!(&line[r.clone()], "__makeref" | "unsafe" | "fixed" | "stackalloc")) {
            return false;
        }
        for r in uses(line, name) {
            let prefix = line[..r.start].trim();
            let suffix = line[r.end..].trim_start();
            // The emitter never writes tuple/parenthesized assignment targets or address-of
            // expressions. Refuse those spellings instead of treating them as scalar reads.
            if line.trim_start().starts_with('(') && line.contains('=')
                || prefix.trim_end_matches(['(', ' ', '@']).ends_with('&')
            {
                return false;
            }
            if line.trim_start().starts_with(&declaration) && prefix == "VmValue" {
                if index >= before {
                    return false;
                }
                declarations += 1;
                continue;
            }
            let previous = tokens(prefix).last().map(|r| &prefix[r.clone()]);
            if matches!(previous, Some("ref" | "out" | "in"))
                || suffix.starts_with('=') && !suffix.starts_with("==")
                || super::stack_lift::begins_with_update(suffix)
                || ["++", "--", "&"].iter().any(|op| prefix.ends_with(op))
                || suffix.starts_with('.')
                || prefix.contains("__makeref(")
            {
                return false;
            }
        }
    }
    declarations == 1
}

pub(crate) fn recover(
    lines: Vec<String>,
    definitions: &mut Definitions,
    program: u32,
    names: &HashMap<u32, String>,
    view_handles: &HashMap<String, usize>,
) -> Vec<String> {
    static FUNCTION: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"^VmValue (v_[A-Za-z0-9_]+) = Vm\.Function\(0x([0-9A-Fa-f]+)U, 0x([0-9A-Fa-f]+)\);$").unwrap()
    });
    if !lines.iter().any(|l| l.contains("Vm.Function(")) {
        return lines;
    }
    let mut reserved: HashSet<_> = lines.iter().flat_map(|l| tokens(l).into_iter().map(|r| l[r].to_owned())).collect();
    let mut owner = "Callbacks".to_owned();
    let mut suffix = 2;
    while reserved.contains(&owner) {
        owner = format!("Callbacks{suffix}");
        suffix += 1;
    }
    reserved.insert(owner.clone());
    let mut output = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        let candidate = (|| {
            if !lines[at].contains("Vm.Function(") {
                return None;
            }
            let captures = FUNCTION.captures(lines[at].trim())?;
            let function_var = &captures[1];
            let target_program = u32::from_str_radix(&captures[2], 16).ok()?;
            let pc = u32::from_str_radix(&captures[3], 16).ok()?;
            if lines.iter().map(|l| uses(l, function_var).count()).sum::<usize>() != 2 {
                return None;
            }
            let (variable, allocation) = lines.get(at + 1)?.trim().strip_prefix("VmValue ")?.split_once(" = ")?;
            if !identifier(variable) || allocation != format!("{ALLOCATION};") {
                return None;
            }
            let call = lines.get(at + 2)?.trim();
            let target = call
                .strip_prefix(&format!("Vm.Builtin(2, 0, 0, {variable}, "))?
                .strip_suffix(&format!(", {function_var});"))?;
            if !immutable_capture(&lines, target, at)
                && !view_handles.get(target).is_some_and(|&declaration| declaration < at)
            {
                return None;
            }
            let method = if target_program == program {
                names.get(&pc).cloned().unwrap_or_else(|| format!("func_{pc:06X}"))
            } else {
                format!("Program_{target_program:08X}_func_{pc:06X}")
            };
            let name = format!("Bind_{}", super::source::identifier(&method).trim_start_matches('@'));
            if definitions.bindings.get(&(owner.clone(), name.clone())).is_some_and(|&key| key != (target_program, pc))
            {
                return None;
            }
            let indent = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
            Some((name.clone(), target_program, pc, format!("{indent}VmValue {variable} = {owner}.{name}({target});")))
        })();
        if let Some((name, target_program, pc, line)) = candidate {
            definitions.bindings.insert((owner.clone(), name), (target_program, pc));
            output.push(line);
            at += 3;
        } else {
            output.push(lines[at].clone());
            at += 1;
        }
    }
    output
}

/// `name_roles` calls every bound delegate `factory`. Once the whole script is known, keep
/// that name only where it is proven — the target is a structural factory (`Inferred_Create*`)
/// or the value is registered through `Inferred_RegisterFactory` — and call the rest `callback`.
/// A pure renaming of one local per declaration.
pub(crate) fn name_bound_delegates(mut lines: Vec<String>) -> Vec<String> {
    static BINDING: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"^VmValue (factory[0-9]*) = Callbacks[0-9]*\.Bind_([A-Za-z0-9_]+)\(").unwrap());
    let mut candidates = Vec::new();
    for line in &lines {
        if !line.contains("Callbacks") {
            continue;
        }
        let Some(captures) = BINDING.captures(line.trim()) else { continue };
        let (name, target) = (captures[1].to_owned(), &captures[2]);
        let registered = lines.iter().any(|other| {
            let other = other.trim();
            other.starts_with("Dispatchers.Inferred_RegisterFactory(") && other.ends_with(&format!(", {name});"))
        });
        if !target.starts_with("Inferred_Create") && !registered {
            candidates.push(name);
        }
    }
    if candidates.is_empty() {
        return lines;
    }
    let mut reserved: HashSet<_> = lines.iter().flat_map(|l| tokens(l).into_iter().map(|r| l[r].to_owned())).collect();
    let mut replacements = HashMap::new();
    for name in candidates {
        // One declaration per local: a name declared twice is left alone.
        let declarations = lines.iter().filter(|line| line.trim().starts_with(&format!("VmValue {name} = "))).count();
        if declarations != 1 || replacements.contains_key(&name) {
            continue;
        }
        let mut replacement = "callback".to_owned();
        let mut suffix = 2;
        while !reserved.insert(replacement.clone()) {
            replacement = format!("callback{suffix}");
            suffix += 1;
        }
        replacements.insert(name, replacement);
    }
    for line in &mut lines {
        let original = line.clone();
        for r in tokens(&original).into_iter().rev() {
            if original[..r.start].trim_end().trim_end_matches('@').trim_end().ends_with('.') {
                continue;
            }
            if let Some(replacement) = replacements.get(&original[r.clone()]) {
                line.replace_range(r, replacement);
            }
        }
    }
    lines
}

/// Name local values by their directly observed registration role. These are neutral data-flow
/// labels, not recovered authored identifiers. Ambiguous roles retain the original local name.
pub(crate) fn name_roles(mut lines: Vec<String>) -> Vec<String> {
    static BINDING: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"^VmValue (v_[A-Za-z0-9_]+) = Callbacks[0-9]*\.Bind_[A-Za-z0-9_]+\((.*)\);$").unwrap()
    });
    static PARTICIPANT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r", (?:\(\(VmValue\)(v_[A-Za-z0-9_]+)\)|(v_[A-Za-z0-9_]+))\);$").unwrap());
    let mut roles: HashMap<String, HashSet<&str>> = HashMap::new();
    let mut add = |name: &str, role: &'static str| {
        if identifier(name) {
            roles.entry(name.to_owned()).or_default().insert(role);
        }
    };
    for line in &lines {
        if line.contains("Callbacks") {
            if let Some(c) = BINDING.captures(line.trim()) {
                add(&c[1], "factory");
                let target = c[2].strip_prefix("((VmValue)").and_then(|s| s.strip_suffix(')')).unwrap_or(&c[2]);
                add(target, "callbackContext");
            }
        }
        if line.trim().starts_with("Dispatchers.Inferred_RegisterParticipant(") {
            if let Some(c) = PARTICIPANT.captures(line.trim()) {
                if let Some(name) = c.get(1).or_else(|| c.get(2)) {
                    add(name.as_str(), "participant");
                }
            }
        }
    }
    if roles.is_empty() {
        return lines;
    }
    let mut reserved: HashSet<_> = lines.iter().flat_map(|l| tokens(l).into_iter().map(|r| l[r].to_owned())).collect();
    let mut replacements = HashMap::new();
    for line in &lines {
        let Some(rest) = line.trim().strip_prefix("VmValue ").or_else(|| line.trim().strip_prefix("var ")) else {
            continue;
        };
        let Some((name, _)) = rest.split_once(" = ") else {
            continue;
        };
        let Some(role) = roles.get(name).filter(|roles| roles.len() == 1).and_then(|r| r.iter().next()) else {
            continue;
        };
        if replacements.contains_key(name) {
            continue;
        }
        let mut replacement = (*role).to_owned();
        let mut suffix = 2;
        while !reserved.insert(replacement.clone()) {
            replacement = format!("{role}{suffix}");
            suffix += 1;
        }
        replacements.insert(name.to_owned(), replacement);
    }
    if replacements.is_empty() {
        return lines;
    }
    for line in &mut lines {
        let original = line.clone();
        for r in tokens(&original).into_iter().rev() {
            if original[..r.start].trim_end().trim_end_matches('@').trim_end().ends_with('.') {
                continue;
            }
            if let Some(replacement) = replacements.get(&original[r.clone()]) {
                line.replace_range(r, replacement);
            }
        }
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;
    const INPUT: &str = "VmValue v_target = Capture();\nVmValue v_function = Vm.Function(0x12345678U, 0x001A52);\nVmValue v_callback = Vm.NewObject(new VmType(\"System.Delegate\", 48, 2147483650U, 0x000C2000U));\nVm.Builtin(2, 0, 0, v_callback, v_target, v_function);\nreturn v_callback;";
    fn run(text: &str) -> (String, String) {
        let mut definitions = Definitions::default();
        let mut views = super::super::object_views::Definitions::default();
        let lines = super::super::object_views::recover(text.lines().map(str::to_owned).collect(), &mut views);
        let handles = views.immutable_handles(&lines);
        let output = recover(lines, &mut definitions, 0x12345678, &HashMap::new(), &handles).join("\n");
        let mut helpers = Vec::new();
        views.write(&mut helpers).unwrap();
        definitions.write(&mut helpers).unwrap();
        (output, String::from_utf8(helpers).unwrap())
    }
    #[test]
    fn binds_exact_callback_and_preserves_original_constructor() {
        let (output, helper) = run(INPUT);
        assert!(output.contains("Callbacks.Bind_func_001A52(v_target)"));
        assert!(!output.contains("Vm.Function"));
        assert!(helper.contains(ALLOCATION));
        assert!(helper.contains("Vm.Builtin(2, 0, 0, callback, target, function)"));
        let indented = INPUT.lines().map(|line| format!("        {line}")).collect::<Vec<_>>().join("\n");
        assert!(run(&indented).0.contains("Callbacks.Bind_func_001A52(v_target)"));
    }
    #[test]
    fn rejects_mutable_exposed_reused_and_effectful_captures() {
        for text in [
            INPUT.replace("VmValue v_target = Capture();", "ref VmValue v_target = ref locals[0];"),
            INPUT.replace("return v_callback;", "v_target = 7;\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "Observe(ref v_target);\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "Observe(ref @v_target);\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "@v_target = default;\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "(v_target) = default;\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "(v_target, other) = (default, default);\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "Observe(__makeref (v_target));\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "Observe(&(v_target));\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "v_target.Bits = 7;\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "Observe(v_function);\nreturn v_callback;"),
            INPUT.replace("return v_callback;", "Observe(@v_function);\nreturn v_callback;"),
            INPUT.replace(", v_target, v_function", ", Capture(), v_function"),
            INPUT.replace("Vm.Builtin(2,", "Vm.Builtin(3,"),
            INPUT.replace("2147483650U", "2147483651U"),
        ] {
            assert_eq!(run(&text).0, text);
        }
    }
    #[test]
    fn disambiguates_shadowed_helper_and_external_methods() {
        let input = format!("VmValue Callbacks = default;\n{}", INPUT.replace("0x12345678U", "0x87654321U"));
        assert!(run(&input).0.contains("Callbacks2.Bind_Program_87654321_func_001A52"));
    }

    fn view_input() -> String {
        INPUT.replace(
            "VmValue v_target = Capture();",
            "VmValue v_target = Vm.NewObject(new VmType(\"Test\", 24, 1U, 2U));\nstore_i32(v_target, 0x8, 1);",
        )
    }

    #[test]
    fn binds_only_registered_immutable_nonnull_view_handles() {
        let (output, _) = run(&view_input());
        assert!(output.contains("Callbacks.Bind_func_001A52(((VmValue)v_target))"), "{output}");
        let mut definitions = super::super::object_views::Definitions::default();
        let lines =
            super::super::object_views::recover(view_input().lines().map(str::to_owned).collect(), &mut definitions);
        assert_eq!(definitions.immutable_handles(&lines).len(), 1);
        for extra in
            ["v_target = null;", "@v_target = null;", "Observe(ref v_target);", "Observe(__makeref (v_target));"]
        {
            let mut changed = lines.clone();
            changed.push(extra.into());
            assert!(definitions.immutable_handles(&changed).is_empty(), "{extra}");
        }
    }

    #[test]
    fn role_names_follow_values_without_rewriting_members_or_literals() {
        let input = "VmValue @factory = default;\nvar v_context = Object_Test.Create();\nVmValue v_factory = Callbacks.Bind_func_001A52(((VmValue)v_context));\nVmValue v_component = CreateParticipant();\nDispatchers.Inferred_RegisterParticipant(receiver, 1, v_component);\nDispatchers.Inferred_RegisterFactory(receiver, 1, v_factory);\nObserve(Hashes.v_context, \"v_factory\");";
        let output = name_roles(input.lines().map(str::to_owned).collect()).join("\n");
        assert!(output.contains("var callbackContext ="));
        assert!(output.contains("VmValue factory2 = Callbacks.Bind_func_001A52(((VmValue)callbackContext))"));
        assert!(output.contains("VmValue participant ="));
        assert!(output.contains("receiver, 1, participant"));
        assert!(output.contains("Hashes.v_context, \"v_factory\""));
    }

    #[test]
    fn export_compiled_regressions() {
        let Ok(directory) = std::env::var("SC_CALLBACKS_TEST_DIR") else {
            return;
        };
        let directory = std::path::PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><NoWarn>9113</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
        let cases = [
            INPUT.to_owned(),
            INPUT.replace("return v_callback;", "Observe(ref v_target);\nreturn v_callback;"),
            INPUT.replace("0x12345678U", "0x87654321U"),
            INPUT.replace(", v_target, v_function", ", Capture(), v_function"),
            view_input(),
        ];
        let mut code = r#"using System;
using System.Collections.Generic;
class Check {
public class Box { public int Value; }
public struct VmValue { public int Bits; public Box Box; public static implicit operator VmValue(int x) => new VmValue { Bits = x }; }
public record VmType(string Name, int Size, uint Id, uint Flags);
static List<string> trace = new();
static int failure, input, next;
static Box captured;
static void Step(int stage, string detail) { trace.Add(detail); if(failure == stage) throw new Exception("stage" + stage); }
static VmValue Capture() { Step(1, "capture"); captured = new Box { Value = input }; return new VmValue { Bits = input, Box = captured }; }
static void Observe(ref VmValue value) { value.Bits++; trace.Add("observe"); }
static void store_i32(VmValue value, int offset, VmValue data) { Step(5, $"store:{offset}:{data.Bits}"); value.Box.Value = data.Bits; }
public static class Vm {
public static VmValue Function(uint program, int pc) { Step(2, $"function:{program:X}:{pc:X}"); return new VmValue { Bits = 33 }; }
public static VmValue NewObject(VmType type) { if(type.Name == "Test") return Capture(); Step(3, $"new:{type}"); captured.Value += 7; return new VmValue { Bits = ++next }; }
public static void Builtin(int kind, int a, int b, VmValue callback, VmValue target, VmValue function) { Step(4, $"bind:{kind}:{a}:{b}:{callback.Bits}:{target.Bits}:{target.Box.Value}:{function.Bits}"); }
}
"#.to_owned();
        for (i, body) in cases.iter().enumerate() {
            let (clean, helpers) = run(body);
            code.push_str(&format!("static VmValue Raw{i}() {{\n{body}\n}}\nclass Clean{i} {{ public static VmValue Run() {{\n{clean}\n}}\n{helpers}\n}}\n"));
        }
        code.push_str(
            r#"static string Execute(Func<VmValue> run) {
trace.Clear(); next = 100; captured = null;
string result;
try { result = "value:" + run().Bits; } catch(Exception e) { result = e.Message; }
return result + ":" + string.Join(";", trace);
}
static void Main() {
for(failure=0;failure<=5;failure++) for(input=-1;input<=1;input++) {
"#,
        );
        for i in 0..cases.len() {
            code.push_str(&format!(
                "if(Execute(Raw{i}) != Execute(Clean{i}.Run)) throw new Exception(\"callback {i}\");\n"
            ));
        }
        code.push_str("}\nConsole.WriteLine(\"90 callback value, identity, mutation, effect-order and exception comparisons passed.\");\n}\n}\n");
        std::fs::write(directory.join("Check.cs"), code).unwrap();
    }
    #[test]
    fn bound_delegates_are_called_factories_only_where_that_is_proven() {
        let input = "\
        VmValue callback = Existing();
        VmValue factory = Callbacks.Bind_Inferred_Create_Object_AA_001560(context);
        VmValue factory2 = Callbacks.Bind_Inferred_Callback_001637(context);
        VmValue factory3 = Callbacks.Bind_func_001A52(context);
        VmValue factory4 = Callbacks.Bind_Program_BAB1B2FB_func_027101(context2);
        Dispatchers.Inferred_RegisterFactory(receiver, 1, factory3);
        closure.REF_08 = factory2;
        Use(factory, factory2, factory4, other.factory2, \"factory2\"); // factory2";
        let output = name_bound_delegates(input.lines().map(str::to_owned).collect()).join("\n");
        // A structural factory and a value registered as a factory keep the name.
        assert!(output.contains("VmValue factory = Callbacks.Bind_Inferred_Create_Object_AA_001560(context);"));
        assert!(output.contains("VmValue factory3 = Callbacks.Bind_func_001A52(context);"));
        // The others are only known to be bound delegates; `callback` is already taken.
        assert!(output.contains("VmValue callback2 = Callbacks.Bind_Inferred_Callback_001637(context);"), "{output}");
        assert!(output.contains("VmValue callback3 = Callbacks.Bind_Program_BAB1B2FB_func_027101(context2);"));
        assert!(output.contains("closure.REF_08 = callback2;"));
        assert!(output.contains("Use(factory, callback2, callback3, other.factory2, \"factory2\"); // factory2"));
        // A name declared twice is not a single local: nothing is renamed.
        let twice =
            "VmValue factory = Callbacks.Bind_func_000010(a);\nVmValue factory = Callbacks.Bind_func_000020(b);";
        let lines: Vec<String> = twice.lines().map(str::to_owned).collect();
        assert_eq!(name_bound_delegates(lines.clone()), lines);
    }
}
