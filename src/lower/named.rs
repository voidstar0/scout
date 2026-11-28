//! Readable native entry points with their exact dispatch metadata retained in wrappers.
use super::{join, Emitter};
use crate::error::Result;
use std::io::Write;

pub(super) struct NativeWrapper {
    name: String,
    hash: u64,
    inferred: bool,
}

/// Researched interface contract only; these slot numbers have no global meaning.
pub(super) fn dispatcher_operation(type_name: &str, method: u64, arguments: u64, returns: u64) -> Option<&'static str> {
    if type_name != "type_3E0AE66C72C1603A" || arguments != 3 || returns != 0 {
        return None;
    }
    match method {
        0 => Some("Inferred_RegisterFactory"),
        3 => Some("Inferred_RegisterParticipant"),
        _ => None,
    }
}

/// Always produce an ASCII C# identifier. The prefix also handles keywords and leading digits.
fn identifier(text: &str) -> String {
    let text = text.strip_prefix("Native.").unwrap_or(text);
    let mut result: String =
        text.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if result.is_empty() || result.as_bytes()[0].is_ascii_digit() {
        result.insert_str(0, "N_");
    }
    // Escaping also permits keywords without maintaining a C# language-version keyword list.
    if result == "Natives" {
        result.push('_');
    }
    if result.bytes().all(|c| c.is_ascii_lowercase()) {
        format!("@{result}")
    } else {
        result
    }
}

impl Emitter<'_> {
    /// Label generated live output views by the proven native parameter roles. This changes
    /// local identifiers only; the views keep their original storage and access operations.
    pub(super) fn name_placement_outputs(&self, mut lines: Vec<String>) -> Vec<String> {
        use super::stack_lift::tokens;
        use std::collections::{HashMap, HashSet};
        let Some(wrapper) = self.helpers.native_wrappers.get(&PLACEMENT_NATIVE_KEY) else { return lines };
        if placement_output_effect(
            PLACEMENT_NATIVE_KEY.0,
            wrapper.hash,
            PLACEMENT_NATIVE_KEY.1,
            PLACEMENT_NATIVE_KEY.2,
            self.context.symbols.native_hashes.get(&PLACEMENT_NATIVE_KEY.0).copied(),
            &wrapper.name,
        )
        .is_none()
            || lines.iter().any(|l| l.contains("@\"") || l.contains("\"\"\""))
        {
            return lines;
        }
        let pattern = regex::Regex::new(&format!(
            r"Natives\.{}\([^,\n]+, [^,\n]+, ([A-Za-z_][A-Za-z_0-9]*)\.Address, ([A-Za-z_][A-Za-z_0-9]*)\.Address\)",
            regex::escape(&wrapper.name)
        ))
        .unwrap();
        let mut roles = HashMap::<String, HashSet<&str>>::new();
        for line in &lines {
            if line.contains('"') || line.contains("//") || line.contains("/*") {
                continue;
            }
            for captures in pattern.captures_iter(line) {
                roles.entry(captures[1].into()).or_default().insert("position");
                roles.entry(captures[2].into()).or_default().insert("rotation");
            }
        }
        let mut reserved: HashSet<_> =
            lines.iter().flat_map(|l| tokens(l).into_iter().map(|r| l[r].to_owned())).collect();
        let mut replacements = HashMap::new();
        for line in &lines {
            let Some((name, initializer)) = line.trim().strip_prefix("var ").and_then(|s| s.split_once(" = new "))
            else {
                continue;
            };
            if !initializer.contains(".Block16(") {
                continue;
            }
            let Some(roles) = roles.get(name).filter(|roles| roles.len() == 1) else { continue };
            let role = *roles.iter().next().unwrap();
            let mut replacement = role.to_owned();
            let mut suffix = 2;
            while !reserved.insert(replacement.clone()) {
                replacement = format!("{role}{suffix}");
                suffix += 1;
            }
            replacements.insert(name.to_owned(), replacement);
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

    /// Effects are authorized by executable-resolved identity and the complete call contract,
    /// never by a proposed name. Reference-listing metadata alone does not enable this proof.
    /// Synchronize the cached `Natives.Name -> Use` map when new native wrappers appear.
    pub(super) fn sync_native_modref(&mut self) {
        if std::env::var_os("SC_NO_NATIVE_MODREF").is_some() {
            if !self.helpers.native_modref_cache.is_empty() {
                self.helpers.native_modref_cache.clear();
            }
            self.helpers.native_modref_count = self.helpers.native_wrappers.len();
            return;
        }
        let len = self.helpers.native_wrappers.len();
        if self.helpers.native_modref_count == len {
            return;
        }
        self.helpers.native_modref_cache.clear();
        for (&(rva, arguments, _), wrapper) in &self.helpers.native_wrappers {
            let Some(modref) = self.context.symbols.native_modref.get(&rva) else { continue };
            if modref.arguments as u64 == arguments
                && self.context.symbols.native_hashes.get(&rva) == Some(&wrapper.hash)
            {
                self.helpers
                    .native_modref_cache
                    .insert(format!("Natives.{}", wrapper.name), std::sync::Arc::clone(&modref.uses));
            }
        }
        self.helpers.native_modref_count = len;
    }

    /// Synchronize the cached `Hashes.X -> u64` map when new hash constants appear.
    pub(super) fn sync_hash_bits(&mut self) {
        let len = self.helpers.hash_constants.len();
        if self.helpers.hash_bits_count == len {
            return;
        }
        self.helpers.hash_bits_cache.clear();
        for constant in self.helpers.hash_constants.values() {
            let (sym, bits) = constant.symbol_bits();
            self.helpers.hash_bits_cache.insert(sym, bits);
        }
        self.helpers.hash_bits_count = len;
    }

    /// `Natives.Name` of every emitted wrapper whose native has a verified Mod/Ref summary.
    pub(super) fn native_modref_names(
        &self,
    ) -> std::collections::HashMap<String, std::sync::Arc<Vec<super::modref::Use>>> {
        if std::env::var_os("SC_NO_NATIVE_MODREF").is_some() {
            return std::collections::HashMap::new();
        }
        self.helpers
            .native_wrappers
            .iter()
            .filter_map(|(&(rva, arguments, _), wrapper)| {
                let modref = self.context.symbols.native_modref.get(&rva)?;
                (modref.arguments as u64 == arguments
                    && self.context.symbols.native_hashes.get(&rva) == Some(&wrapper.hash))
                .then(|| (format!("Natives.{}", wrapper.name), std::sync::Arc::clone(&modref.uses)))
            })
            .collect()
    }

    pub(super) fn native_output_effects(&self) -> Vec<super::stack_escape::NativeOutputEffect> {
        let mut effects = Vec::new();
        for key in [PLACEMENT_NATIVE_KEY, REGISTRY_NATIVE_KEY] {
            let Some(wrapper) = self.helpers.native_wrappers.get(&key) else { continue };
            let proof = if key == PLACEMENT_NATIVE_KEY { placement_output_effect } else { record_output_effect };
            effects.extend(proof(
                key.0,
                wrapper.hash,
                key.1,
                key.2,
                self.context.symbols.native_hashes.get(&key.0).copied(),
                &wrapper.name,
            ));
        }
        effects
    }

    pub(super) fn registry_outputs(&self) -> Vec<super::registry_records::NativeOutput> {
        let key = REGISTRY_NATIVE_KEY;
        let Some(wrapper) = self.helpers.native_wrappers.get(&key) else { return Vec::new() };
        if record_output_effect(
            key.0,
            wrapper.hash,
            key.1,
            key.2,
            self.context.symbols.native_hashes.get(&key.0).copied(),
            &wrapper.name,
        )
        .is_none()
        {
            return Vec::new();
        }
        super::registry_records::NativeOutput::new(
            format!("Natives.{}", wrapper.name),
            key.1 as usize,
            key.2 as usize,
            REGISTRY_RECORD_BYTES,
        )
        .into_iter()
        .collect()
    }

    pub(super) fn register_pair_natives(&mut self) {
        if self.helpers.vehicle_preset_used && !self.helpers.registered_vehicle_preset {
            self.helpers.handle_pairs.register_call_wrapper("ScriptCalls.Inferred_ApplyVehiclePreset", 4, 0, None);
            self.helpers.registered_vehicle_preset = true;
        }
        if self.helpers.registered_pair_keys.len() == self.helpers.native_wrappers.len() {
            return;
        }
        for (&key @ (rva, arguments, returns), wrapper) in &self.helpers.native_wrappers {
            if !self.helpers.registered_pair_keys.insert(key) {
                continue;
            }
            let property = matches!(
                (rva, wrapper.hash, arguments, returns),
                (0x03CD_A430, 0x889D_0264_BB24_9D8D, 3, 1) | (0x03CD_A220, 0xAD59_F6F0_1770_B280, 4, 1)
            ) && self.context.symbols.native_hashes.get(&rva) == Some(&wrapper.hash);
            self.helpers.handle_pairs.register_native(
                &format!("Natives.{}", wrapper.name),
                arguments as usize,
                returns as usize,
                property.then_some("propertyTarget"),
            );
        }
    }

    pub(super) fn format_native_float_literals(&mut self, lines: Vec<String>) -> Vec<String> {
        const FLOAT_NATIVE_KEYS: [(u64, u64, u64); 2] = [(0x03CD_6E50, 4, 0), (0x04A9_2090, 3, 0)];
        let mut matched: Vec<((u64, u64, u64), usize)> = Vec::new();
        for key @ (rva, arguments, returns) in FLOAT_NATIVE_KEYS {
            if let Some(wrapper) = self.helpers.native_wrappers.get(&key) {
                if let Some(index) = super::float_literals::position(
                    rva,
                    wrapper.hash,
                    arguments,
                    returns,
                    self.context.symbols.native_hashes.get(&rva).copied(),
                ) {
                    matched.push((key, index));
                }
            }
        }
        if matched.is_empty() {
            return lines;
        }
        let pair_methods: std::collections::HashSet<&str> = self.helpers.handle_pairs.forwarding_methods().collect();
        let targets: Vec<_> = matched
            .into_iter()
            .map(|(key @ (_, arguments, _), index)| {
                let wrapper = &self.helpers.native_wrappers[&key];
                super::float_literals::Target {
                    name: wrapper.name.clone(),
                    arguments: arguments as usize,
                    index,
                    pair_method: pair_methods.contains(wrapper.name.as_str()),
                }
            })
            .collect();
        let (lines, used) = super::float_literals::recover(lines, &targets);
        self.helpers.float_literals_used |= used;
        lines
    }

    pub(super) fn write_dispatcher_wrappers(&self, out: &mut dyn Write) -> Result<()> {
        // Slots of the same interface without a researched role, wrapped by the presentation pass.
        let slots = self.helpers.presentation.external_members(super::presentation::DISPATCHER_CLASS);
        if self.helpers.dispatcher_methods.is_empty() && slots.is_empty() {
            return Ok(());
        }
        writeln!(
            out,
            "    // Dispatcher interface \"{DISPATCHER_INTERFACE_TYPE}\": inferred roles where researched, SlotN otherwise."
        )?;
        writeln!(out, "    // Every member forwards the identical Vm.Virtual call.")?;
        writeln!(out, "    private static class Dispatchers\n    {{")?;
        for member in slots {
            writeln!(out, "{member}")?;
        }
        for &method in &self.helpers.dispatcher_methods {
            let name = dispatcher_operation(DISPATCHER_INTERFACE_TYPE, method, 3, 0).unwrap();
            let value = if method == 0 { "factory" } else { "participant" };
            writeln!(out, "        public static void {name}(VmValue dispatcher, VmValue mask, VmValue {value}) =>")?;
            writeln!(
                out,
                "            Vm.Virtual(\"{DISPATCHER_INTERFACE_TYPE}\", {method}, 0, dispatcher, mask, {value});"
            )?;
        }
        writeln!(out, "    }}")?;
        Ok(())
    }

    pub(super) fn named_native(&mut self, rva: u64, hash: u64, display: &str, arguments: u64, returns: u64) {
        let key = (rva, arguments, returns);
        if !self.helpers.native_wrappers.contains_key(&key) {
            let inferred = display.starts_with('?');
            let base = if inferred { format!("Guessed_{}", &display[1..]) } else { display.to_owned() };
            let mut name = identifier(&base);
            if self.helpers.native_wrappers.values().any(|wrapper| wrapper.name == name) {
                name.push_str(&format!("_{rva:08X}_a{arguments}_r{returns}"));
            }
            // A supplied name could itself equal the suffixed name.
            while self.helpers.native_wrappers.values().any(|wrapper| wrapper.name == name) {
                name.push('_');
            }
            self.helpers.native_wrappers.insert(key, NativeWrapper { name, hash, inferred });
        }
        let name = self.helpers.native_wrappers[&key].name.clone();
        let args = self.pop(arguments).join(", ");
        let call = format!("Natives.{name}({args})");
        match returns {
            0 => self.write(format!("{call};")),
            1 => self.push(call),
            _ => {
                let value = self.temporary("result");
                self.write(format!("VmValues {value} = {call};"));
                for slot in 0..returns {
                    self.push(format!("{value}[{slot}]"));
                }
            }
        }
    }

    pub(super) fn write_native_wrappers(&self, out: &mut dyn Write) -> Result<()> {
        if self.helpers.native_wrappers.is_empty() {
            return Ok(());
        }
        writeln!(out, "    // Native dispatch metadata. Guessed_ names are unverified hypotheses.")?;
        writeln!(out, "    private static class Natives\n    {{")?;
        for (&(rva, arguments, returns), wrapper) in &self.helpers.native_wrappers {
            if wrapper.inferred {
                writeln!(out, "        // Inferred name; hash and wrapper RVA are preserved below.")?;
            }
            let parameter_names: Vec<String> = RESEARCHED_NATIVE_PARAMS
                .iter()
                .find(|&&(h, a, r, _)| h == wrapper.hash && a == arguments && r == returns)
                .map(|&(_, _, _, names)| names.iter().map(|&n| n.to_owned()).collect())
                .unwrap_or_else(|| (0..arguments).map(|i| format!("arg{i}")).collect());
            let params = join(parameter_names.iter().map(|name| format!("VmValue {name}")));
            let args: String = parameter_names.iter().map(|name| format!(", {name}")).collect();
            let (kind, suffix) = match returns {
                0 => ("void", ""),
                1 => ("VmValue", "[0]"),
                _ => ("VmValues", ""),
            };
            writeln!(out, "        public static {kind} {}({params}) =>", wrapper.name)?;
            writeln!(out, "            Vm.Native(0x{:016X}UL, 0x{rva:08X}U, {returns}{args}){suffix};", wrapper.hash)?;
        }
        writeln!(out, "    }}")?;
        Ok(())
    }
}

const PLACEMENT_NATIVE_KEY: (u64, u64, u64) = (0x0446_7AC0, 4, 1);
const PLACEMENT_NATIVE_HASH: u64 = 0x530F_84B8_F333_4ACC;
const REGISTRY_NATIVE_KEY: (u64, u64, u64) = (0x03C0_BA30, 2, 1);
const REGISTRY_NATIVE_HASH: u64 = 0x05F2_3D92_E3E4_FE8D;
const REGISTRY_RECORD_BYTES: usize = 160;
const DISPATCHER_INTERFACE_TYPE: &str = "type_3E0AE66C72C1603A";

/// Parameter labels for researched native wrappers: `(hash, arguments, returns, param_names)`.
const RESEARCHED_NATIVE_PARAMS: &[(u64, u64, u64, &[&str])] = &[
    (PLACEMENT_NATIVE_HASH, 4, 1, &["entryKey", "groupKey", "positionOutput", "rotationOutput"]),
    (0x17FA_81CF_6B91_7402, 1, 1, &["recordId"]),
    (REGISTRY_NATIVE_HASH, 2, 1, &["compoundId", "dataBuffer"]),
    (0x3952_69F1_9E3F_424E, 5, 0, &["target", "layerSelection", "overrideMask", "valueMask", "releaseMask"]),
    (0xD861_1357_9EC7_9365, 4, 0, &["target", "targetRatio", "controlOption", "mode"]),
    (0x71D0_0491_649F_6893, 4, 0, &["pedWord0", "pedWord1", "behaviorKey", "taskOption"]),
    (0x40BE_3B9C_E6EC_01B3, 4, 0, &["pedWord0", "pedWord1", "flagIndex", "enabled"]),
    (0xF86A_1FE6_6088_6B8C, 4, 0, &["pedWord0", "pedWord1", "flagIndex", "enabled"]),
    (0xCB59_7BC1_19FC_3BCE, 3, 0, &["entityWord0", "entityWord1", "tagKey"]),
    (0xA1F1_DEE0_AEDB_D5CF, 3, 0, &["vehicleWord0", "vehicleWord1", "brakeValue"]),
];

fn placement_output_effect(
    rva: u64,
    hash: u64,
    arguments: u64,
    returns: u64,
    executable_hash: Option<u64>,
    name: &str,
) -> Option<super::stack_escape::NativeOutputEffect> {
    if (rva, hash, arguments, returns) != (PLACEMENT_NATIVE_KEY.0, PLACEMENT_NATIVE_HASH, PLACEMENT_NATIVE_KEY.1, PLACEMENT_NATIVE_KEY.2)
        || executable_hash != Some(hash)
    {
        return None;
    }
    super::stack_escape::NativeOutputEffect::two_optional_16_byte_outputs(format!("Natives.{name}"), 4)
}

fn record_output_effect(
    rva: u64,
    hash: u64,
    arguments: u64,
    returns: u64,
    executable_hash: Option<u64>,
    name: &str,
) -> Option<super::stack_escape::NativeOutputEffect> {
    if (rva, hash, arguments, returns) != (REGISTRY_NATIVE_KEY.0, REGISTRY_NATIVE_HASH, REGISTRY_NATIVE_KEY.1, REGISTRY_NATIVE_KEY.2)
        || executable_hash != Some(hash)
    {
        return None;
    }
    super::stack_escape::NativeOutputEffect::one_optional_160_byte_output(format!("Natives.{name}"), 2)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn identifiers_are_safe_even_for_keywords_and_punctuation() {
        assert_eq!(identifier("Native.return"), "@return");
        assert_eq!(identifier("42 bad-name */"), "N_42_bad_name___");
        assert_eq!(identifier(""), "N_");
    }

    #[test]
    fn dispatcher_roles_require_the_exact_interface_and_call_contract() {
        assert_eq!(dispatcher_operation("type_3E0AE66C72C1603A", 0, 3, 0), Some("Inferred_RegisterFactory"));
        assert_eq!(dispatcher_operation("type_3E0AE66C72C1603A", 3, 3, 0), Some("Inferred_RegisterParticipant"));
        for (name, method, arguments, returns) in [
            ("type_3E0AE66C72C1603B", 0, 3, 0),
            ("type_3E0AE66C72C1603A", 1, 3, 0),
            ("type_3E0AE66C72C1603A", 0, 2, 0),
            ("type_3E0AE66C72C1603A", 0, 3, 1),
        ] {
            assert_eq!(dispatcher_operation(name, method, arguments, returns), None);
        }
    }

    #[test]
    fn native_output_proof_requires_executable_identity_and_exact_signature() {
        let hash = 0x530F_84B8_F333_4ACC;
        assert!(placement_output_effect(0x4467ac0, hash, 4, 1, Some(hash), "CustomLabel").is_some());
        for (rva, candidate, argc, returns, resolved) in [
            (0x4467ac0, hash, 4, 1, None),
            (0x4467ac0, hash, 4, 1, Some(0)),
            (0x4467ac1, hash, 4, 1, Some(hash)),
            (0x4467ac0, hash + 1, 4, 1, Some(hash + 1)),
            (0x4467ac0, hash, 3, 1, Some(hash)),
            (0x4467ac0, hash, 4, 0, Some(hash)),
        ] {
            assert!(placement_output_effect(
                rva,
                candidate,
                argc,
                returns,
                resolved,
                "Guessed_TRY_GET_CONTEXT_PLACEMENT_BY_KEYS"
            )
            .is_none());
        }
    }

    #[test]
    fn large_record_output_proof_requires_executable_identity_and_exact_signature() {
        let hash = 0x05F2_3D92_E3E4_FE8D;
        assert!(record_output_effect(0x03C0_BA30, hash, 2, 1, Some(hash), "RecordName").is_some());
        for (rva, candidate, argc, returns, resolved) in [
            (0x03C0_BA30, hash, 2, 1, None),
            (0x03C0_BA30, hash, 2, 1, Some(0)),
            (0x03C0_BA31, hash, 2, 1, Some(hash)),
            (0x03C0_BA30, hash + 1, 2, 1, Some(hash + 1)),
            (0x03C0_BA30, hash, 3, 1, Some(hash)),
            (0x03C0_BA30, hash, 2, 0, Some(hash)),
        ] {
            assert!(record_output_effect(rva, candidate, argc, returns, resolved, "RecordName").is_none());
        }
    }
}
