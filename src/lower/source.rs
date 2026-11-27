//! Source-facing names recovered from metadata or explicitly marked semantic inference.
use super::Emitter;
use crate::analysis::Frame;
use crate::instruction::Instruction;
use crate::roles::{FunctionRole, Metadata, RoleIndex};
use std::collections::{BTreeMap, HashSet};

pub(crate) fn identifier(text: &str) -> String {
    let mut out: String = text.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert_str(0, "N_");
    }
    // Escape actual reserved keywords; ordinary domain names should read like authored symbols.
    if matches!(
        out.as_str(),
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
            | "virtual"
            | "void"
            | "volatile"
            | "while"
    ) {
        format!("@{out}")
    } else {
        out
    }
}

impl Emitter<'_> {
    /// Change identifiers only, using roles tied to an inspected byte-for-byte function body.
    /// Quoted text and member names are not local variables; unfamiliar lexical forms are left alone.
    pub(super) fn name_researched_locals(&self, pc: u32, mut lines: Vec<String>) -> Vec<String> {
        use super::stack_lift::tokens;
        let Some(hint) = self.body_hints.get(&pc) else { return lines };
        if hint.local_names().is_empty()
            || lines.iter().any(|line| {
                !line.is_ascii()
                    || line.contains("@\"")
                    || line.contains("\"\"\"")
                    || line.replace("/* 1.0f bits */", "").contains("/*")
                    || line.contains("$\"")
            })
        {
            return lines;
        }
        let mut reserved: HashSet<String> =
            lines.iter().flat_map(|line| tokens(line).into_iter().map(|r| line[r].to_owned())).collect();
        let mut replacements = BTreeMap::new();
        for &(old, role) in hint.local_names() {
            if !reserved.contains(old) {
                continue;
            }
            let mut name = role.to_owned();
            let mut suffix = 2;
            while !reserved.insert(name.clone()) {
                name = format!("{role}{suffix}");
                suffix += 1;
            }
            replacements.insert(old, name);
        }
        for line in &mut lines {
            let original = line.clone();
            for range in tokens(&original).into_iter().rev() {
                if original[..range.start].trim_end().trim_end_matches('@').trim_end().ends_with('.') {
                    continue;
                }
                if let Some(name) = replacements.get(&original[range.clone()]) {
                    line.replace_range(range, name);
                }
            }
        }
        lines
    }

    pub(super) fn prepare_source_names(&mut self, instructions: &[Instruction], selected: Option<&HashSet<u64>>) {
        let program = self.context.program;
        self.function_roles = if self.context.symbols.roles.metadata.contains_key(&program.identifier) {
            self.context.symbols.roles.function_roles(program, instructions)
        } else {
            RoleIndex::new(Metadata::parse(program).ok()).function_roles(program, instructions)
        };
        if let Some(pc) = program.main_pc().filter(|pc| instructions.iter().any(|ins| ins.pc == *pc)) {
            self.function_roles.entry(pc).or_default().is_main = true;
        }
        self.function_names.clear();
        self.body_hints.clear();
        for body in crate::analysis::bodies(instructions, &self.context.function_starts) {
            let (Some(first), Some(last)) = (body.first(), body.last()) else { continue };
            let bytes = &program.code()[first.pc as usize..last.pc as usize + 2 + last.operands().len()];
            if let Some(hint) = crate::roles::researched_body_hint(
                program.identifier,
                first.pc,
                bytes,
                &self.context.symbols.native_hashes,
            ) {
                self.body_hints.insert(first.pc, hint);
            }
        }
        self.emitted_functions = self
            .context
            .function_starts
            .iter()
            .copied()
            .filter(|pc| selected.is_none_or(|set| set.contains(&u64::from(*pc))))
            .collect();
        for &pc in self.context.function_starts.iter() {
            let role = self.function_roles.get(&pc);
            let name = if role.is_some_and(|r| r.is_main) {
                "ScriptMain".to_string()
            } else if let Some((_, hint)) = role.and_then(|r| self.role_hint(r)) {
                format!("Inferred_{}_{pc:06X}", hint.name)
            } else if let Some(hint) = self.body_hints.get(&pc) {
                format!("Inferred_{}_{pc:06X}", hint.name)
            } else if let Some(owner) = role.and_then(|r| r.owners.first()) {
                format!("Virtual{}_Type{}_{pc:06X}", owner.slot, owner.owner.index)
            } else if let Some(name) = role.and_then(|r| {
                r.export_hashes
                    .iter()
                    .find_map(|hash| self.context.symbols.hash_names.get(*hash).filter(|name| !name.starts_with('?')))
            }) {
                format!("Export_{}_{pc:06X}", identifier(name).trim_start_matches('@'))
            } else {
                format!("func_{pc:06X}")
            };
            self.function_names.insert(pc, name);
        }
        self.local_names = self.function_names.iter().map(|(pc, name)| (name.clone(), *pc)).collect();
    }

    fn role_hint(&self, role: &FunctionRole) -> Option<(u32, crate::roles::SemanticHint)> {
        role.owners.iter().find_map(|owner| {
            self.context.symbols.roles.method_hint(owner.owner, owner.slot).map(|hint| (owner.slot, hint))
        })
    }

    pub(super) fn source_parameters(&self, entry: &Instruction, frame: Frame) -> Vec<String> {
        let mut names: Vec<_> = (0..frame.parameters).map(|i| format!("arg{i}")).collect();
        if !self.readable {
            return names;
        }
        if let Some(role) = self.function_roles.get(&entry.pc) {
            if !role.owners.is_empty() && !names.is_empty() {
                names[0] = "self".into();
            }
            if let Some((_, hint)) = self.role_hint(role) {
                if let Some((index, name)) = hint.parameter {
                    if let Some(value) = names.get_mut(index as usize) {
                        *value = name.into();
                    }
                }
            }
        }
        if let Some((index, name)) = self.body_hints.get(&entry.pc).and_then(|hint| hint.parameter) {
            if let Some(value) = names.get_mut(index as usize) {
                *value = name.into();
            }
        }
        if let Some(hint) = self.body_hints.get(&entry.pc) {
            for &(index, name) in hint.additional_parameters() {
                if let Some(value) = names.get_mut(index as usize) {
                    *value = name.into();
                }
            }
        }
        names
    }

    pub(super) fn write_role_comments(&mut self, pc: u32) {
        if !self.readable {
            return;
        }
        let Some(role) = self.function_roles.get(&pc) else {
            return;
        };
        if role.is_main {
            self.func.lines.push("    // Program startup entry from the serialized main-PC field.".into());
        }
        let owners: Vec<_> = role
            .owners
            .iter()
            .map(|owner| {
                let relation = if owner.is_override() { "override" } else { "implementation" };
                format!("    // Virtual {relation}: type {}, slot {}.", owner.owner.index, owner.slot)
            })
            .collect();
        let hint = self
            .role_hint(role)
            .map(|(_, hint)| hint.evidence)
            .or_else(|| self.body_hints.get(&pc).map(|hint| hint.evidence));
        self.func.lines.extend(owners);
        if let Some(evidence) = hint {
            self.func.lines.push(format!("    // {evidence}"));
        }
    }

    /// Rewrite indexed frame reads only when this frame never exposes an address.
    pub(super) fn source_frame_line(&self, text: &str) -> String {
        if !self.readable {
            return text.to_owned();
        }
        let mut out = text.to_owned();
        for range in super::stack_lift::tokens(text).into_iter().rev() {
            let frame = &text[range.clone()];
            let direct = match frame {
                "parameters" => !self.func.parameters_addressed,
                "locals" => !self.func.locals_addressed,
                _ => false,
            };
            if !direct {
                continue;
            }
            let Some(tail) = text[range.end..].strip_prefix('[') else {
                continue;
            };
            let Some((index, _)) = tail.split_once(']') else {
                continue;
            };
            let Ok(slot) = index.parse::<usize>() else {
                continue;
            };
            let name = if frame == "parameters" {
                let Some(name) = self.func.parameter_names.get(slot) else {
                    continue;
                };
                name.clone()
            } else {
                format!("local_{slot}")
            };
            out.replace_range(range.start..range.end + index.len() + 2, &name);
        }
        out
    }
}

pub(super) type FunctionRoles = BTreeMap<u32, FunctionRole>;
