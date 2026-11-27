//! Give hash identities source-facing symbols while preserving their exact VM representation.
use super::Emitter;
use crate::error::Result;
use crate::names::{catalog_constant, joaat, HashVariant};
use std::io::Write;

pub(super) struct HashConstant {
    name: String,
    bits: u64,
    wide: bool,
    verified: bool,
    /// Exact hashed plaintext, or the recorded evidence summary of an inferred role.
    note: Option<String>,
    /// The names table records that this pushed constant is not a string hash.
    not_hash: bool,
}

impl HashConstant {
    /// Member name exactly as written after `Hashes.`, with its pushed bits and sign extension.
    pub(super) fn member(&self) -> (String, (u64, bool)) {
        (super::source::identifier(&self.name), (self.bits, self.wide))
    }
    /// Bare member name of a constant the names table marks as not being a hash.
    pub(super) fn non_hash_member(&self) -> Option<String> {
        self.not_hash.then(|| super::source::identifier(&self.name))
    }
    pub(super) fn symbol_bits(&self) -> (String, u64) {
        (format!("Hashes.{}", super::source::identifier(&self.name)), self.bits)
    }
}

impl Emitter<'_> {
    /// Replace an over-specific historical guess only when dataflow proves this exact lookup use.
    pub(super) fn prepare_hash_hints(&mut self, instructions: &[crate::instruction::Instruction]) {
        self.hash_hints.clear();
        if !self.readable || !self.context.symbols.native_hashes.values().any(|hash| *hash == 0xB8F4_1C8F_CC44_5A9F) {
            return;
        }
        let context = crate::xref::Context {
            program: self.context.program,
            symbols: self.context.symbols,
            dependencies: self.context.dependencies,
            local_signatures: &self.context.local_signatures,
            native_hashes: &self.context.symbols.native_hashes,
        };
        for body in crate::analysis::bodies(instructions, &self.context.function_starts) {
            for (index, ins) in body.iter().enumerate().filter(|(_, ins)| matches!(ins.opcode, 0x2e | 0x2f)) {
                let hash = ins.u_from(0) as u32;
                let name = self.context.symbols.hash_names.for_program(self.context.program.identifier, hash);
                if name.is_some_and(|name| name != "?model_name") {
                    continue;
                }
                let traced = context
                    .trace(body, index, hash)
                    .iter()
                    .any(|site| matches!(site, crate::xref::Site::Native { hash: 0xB8F4_1C8F_CC44_5A9F, arg: 0, .. }));
                if traced {
                    self.hash_hints.insert(hash, format!("?OpaqueHandleLookupKey_{hash:08X}"));
                }
            }
        }
    }

    pub(super) fn hash_literal(&mut self, bits: u64, hash: u32, wide: bool) -> String {
        let literal = if wide { format!("0x{bits:016X}UL") } else { format!("0x{bits:08X}U") };
        if !self.readable {
            return format!("{literal}{}", self.context.symbols.hash_names.comment(hash));
        }
        let fallback = self
            .hash_hints
            .get(&hash)
            .map(String::as_str)
            .or_else(|| self.context.symbols.hash_names.for_program(self.context.program.identifier, hash));
        let catalog = catalog_constant(hash)
            .filter(|_| fallback.is_none_or(|label| label.starts_with('?') || joaat(label.as_bytes()) != hash));
        let Some(label) = catalog.map(|(name, _)| name).or(fallback) else { return literal };
        let key = (bits, wide);
        if !self.helpers.hash_constants.contains_key(&key) {
            let verified = catalog.is_some() || (!label.starts_with('?') && joaat(label.as_bytes()) == hash);
            let prefix = if verified { "" } else { "Inferred_" };
            let names = &self.context.symbols.hash_names;
            let mut family_note = None;
            // A label says what one key is. Table labels that do not are corrected here:
            // `?not_a_hash:x` is a plain constant, `?hash_arg:x` describes an argument position,
            // and a label shared by several hashes is a usage family that needs the hash.
            let (role, not_hash) = match label.strip_prefix('?') {
                Some(role) => match role.strip_prefix("not_a_hash:") {
                    Some(detail) => {
                        family_note = Some(format!("the names table records \"{role}\"; not a string hash"));
                        (detail.to_owned(), true)
                    }
                    None if role.starts_with("hash_arg:") => {
                        family_note = Some(format!("usage family \"{role}\"; the key's plaintext is unknown"));
                        (format!("UnidentifiedKey_{hash:08X}"), false)
                    }
                    None if names.is_family(label) => {
                        family_note =
                            Some(format!("usage family \"{role}\" shared by several keys; plaintext unknown"));
                        (format!("{role}_{hash:08X}"), false)
                    }
                    None => (role.to_owned(), false),
                },
                None => (label.to_owned(), false),
            };
            let safe = super::source::identifier(&role);
            let mut name = format!("{prefix}{}", safe.trim_start_matches('@'));
            if name == "Hashes" {
                name.push('_');
            }
            if self.helpers.hash_constants.values().any(|entry| entry.name == name) {
                name.push_str(&format!("_{bits:016X}"));
                if wide {
                    name.push_str("_wide");
                }
            }
            while self.helpers.hash_constants.values().any(|entry| entry.name == name) {
                name.push('_');
            }
            let note = catalog
                .map(|(_, variant)| {
                    let quoted = crate::text::ascii_string_literal(label);
                    if variant == HashVariant::Exact && joaat(label.as_bytes()) != hash {
                        format!("{quoted} (case-sensitive JOAAT)")
                    } else {
                        quoted
                    }
                })
                .or_else(|| self.context.symbols.hash_names.constant_note(self.context.program.identifier, hash, label))
                .or(family_note);
            // Escape keywords at use and declaration sites, without changing the meaningful name.
            self.helpers.hash_constants.insert(key, HashConstant { name, bits, wide, verified, note, not_hash });
        }
        format!("Hashes.{}", super::source::identifier(&self.helpers.hash_constants[&key].name))
    }

    pub(super) fn write_hash_constants(&self, out: &mut dyn Write) -> Result<()> {
        if self.helpers.hash_constants.is_empty() {
            return Ok(());
        }
        // With the unified scheme (see `presentation::unify_hashes`) a key that is read as 32
        // bits anywhere is declared `uint`, and its sign-extended pushes go through an adapter.
        let plan = self.helpers.presentation.hash_plan();
        let line = |constant: &HashConstant| {
            let member = super::source::identifier(&constant.name);
            let narrowed = plan.is_some_and(|plan| plan.narrowed.contains(&member));
            let (kind, literal) = if constant.wide && !narrowed {
                ("ulong", format!("0x{:016X}UL", constant.bits))
            } else {
                ("uint", format!("0x{:08X}U", constant.bits as u32))
            };
            let confidence = match (constant.not_hash, constant.verified) {
                (true, _) => "inferred constant",
                (false, true) => "hash-matched name",
                (false, false) => "inferred role",
            };
            let note = match (&constant.note, constant.verified) {
                (Some(note), true) => format!(" {note}"),
                (Some(note), false) => format!(": {note}"),
                (None, _) => String::new(),
            };
            let pushed = if constant.wide && !narrowed { "; held as pushed, sign-extended" } else { "" };
            format!("        public const {kind} {member} = {literal}; // {confidence}{note}{pushed}")
        };
        let separate = plan.and_then(|plan| plan.constants_class.as_deref());
        let (plain, hashes): (Vec<_>, Vec<_>) =
            self.helpers.hash_constants.values().partition(|constant| separate.is_some() && constant.not_hash);
        if !hashes.is_empty() {
            writeln!(
                out,
                "    // Hash identities. Inferred_ labels describe usage; they are not recovered plaintext."
            )?;
            let exact = hashes
                .iter()
                .any(|constant| constant.note.as_deref().is_some_and(|note| note.ends_with("(case-sensitive JOAAT)")));
            let qualifier = if exact {
                ", with case-sensitive matches marked explicitly"
            } else {
                " (ASCII case and slash direction ignored)"
            };
            writeln!(out, "    // A quoted string is the exact text whose hash matches{qualifier}.")?;
            writeln!(out, "    private static class Hashes\n    {{")?;
            for constant in hashes {
                writeln!(out, "{}", line(constant))?;
            }
            writeln!(out, "    }}")?;
        }
        if let (Some(class), false) = (separate, plain.is_empty()) {
            writeln!(out, "    // Pushed constants the names table identifies as numbers, not string hashes.")?;
            writeln!(out, "    private static class {class}\n    {{")?;
            for constant in plain {
                writeln!(out, "{}", line(constant))?;
            }
            writeln!(out, "    }}")?;
        }
        Ok(())
    }
}
