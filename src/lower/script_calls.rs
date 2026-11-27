//! Researched cross-script names retain the exact Vm.Script dispatch and argument list.
use super::Emitter;
use std::io::{self, Write};

impl Emitter<'_> {
    pub(super) fn named_import_call(&mut self, provider: u32, target: u64, arguments: u64, returns: u64) -> bool {
        if (provider, target, arguments, returns) != (0x36E7_F7BD, 0x00726F, 4, 0) {
            return false;
        }
        let program = if provider == self.context.program.identifier {
            Some(self.context.program)
        } else {
            self.context.dependencies.get(&provider).map(|program| program.as_ref())
        };
        let Some(body) = program.and_then(|program| program.code().get(0x726F..0x7907)) else { return false };
        if crate::roles::researched_body_hint(provider, target as u32, body, &self.context.symbols.native_hashes)
            .is_none_or(|hint| hint.name != "ApplyVehiclePreset")
        {
            return false;
        }
        self.helpers.vehicle_preset_used = true;
        let args = self.pop(arguments).join(", ");
        self.write(format!("ScriptCalls.Inferred_ApplyVehiclePreset({args});"));
        true
    }

    pub(super) fn write_script_wrappers(&self, out: &mut dyn Write) -> io::Result<()> {
        if self.helpers.vehicle_preset_used {
            writeln!(
                out,
                "    // Inferred operation name; original script, PC, return count and VM arguments are retained."
            )?;
            writeln!(out, "    private static class ScriptCalls\n    {{")?;
            writeln!(out, "        public static void Inferred_ApplyVehiclePreset(VmValue guidWord0, VmValue guidWord1, VmValue presetMode, VmValue factionKeyAddress) =>")?;
            writeln!(out, "            Vm.Script(0x36E7F7BDU, 0x00726F, 0, guidWord0, guidWord1, presetMode, factionKeyAddress);\n    }}")?;
        }
        Ok(())
    }
}

const PRESET_WRAPPER: &str = "Inferred_ApplyVehiclePreset(";

/// Top-level arguments of the call whose opening parenthesis ends `text[..open]`.
fn top_level_arguments(text: &str) -> Option<Vec<&str>> {
    let (mut depth, mut start, mut args) = (0usize, 0usize, Vec::new());
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            b'"' | b'\'' => return None,
            b'(' | b'[' => depth += 1,
            b')' | b']' if depth == 0 => {
                args.push(text[start..at].trim());
                return (byte == b')').then_some(args);
            }
            b')' | b']' => depth -= 1,
            b',' if depth == 0 => {
                args.push(text[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    None
}

/// The wrapper name exists only behind the exact-body gate in `named_import_call`, and that
/// researched body never reads its fourth argument's pointee in mode 5. A key stored for such a
/// call must not read as a faction choice, so the fact is stated at the site. Statements are
/// neither moved nor removed; only comment lines are added.
pub(super) fn annotate_vehicle_preset_mode5(lines: Vec<String>) -> Vec<String> {
    let mode5 = |line: &str| {
        let Some(at) = line.find(PRESET_WRAPPER) else { return false };
        if line[..at].trim_start().starts_with("//") || line[at + PRESET_WRAPPER.len()..].contains(PRESET_WRAPPER) {
            return false;
        }
        let Some(args) = top_level_arguments(&line[at + PRESET_WRAPPER.len()..]) else { return false };
        // The full wrapper takes (word0, word1, mode, address); the pair method (mode, address).
        let mode = if line[..at].ends_with("ScriptCalls.") { args.get(2) } else { args.first() };
        args.len() >= 2 && mode == Some(&"5")
    };
    if !lines.iter().any(|line| mode5(line)) {
        return lines;
    }
    let store = |line: &str| {
        let text = line.trim();
        text.split_once(" = ").is_some_and(|(left, right)| {
            !left.is_empty()
                && left.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && right.ends_with(';')
                && !right.contains(PRESET_WRAPPER)
        })
    };
    let mut output: Vec<String> = Vec::with_capacity(lines.len() + 1);
    for line in lines {
        if mode5(&line) {
            let indent = line[..line.len() - line.trim_start().len()].to_owned();
            if output.last().is_some_and(|previous| store(previous)) {
                let previous = output.pop().unwrap();
                output.push(format!("{indent}// Preset mode 5 never reads the value at factionKeyAddress (docs/vehicle-configuration.md): the key stored here does not select a faction. The store and the call are retained."));
                output.push(previous);
            } else {
                output.push(format!("{indent}// Preset mode 5 never reads the value at factionKeyAddress (docs/vehicle-configuration.md)."));
            }
        }
        output.push(line);
    }
    output
}

#[cfg(test)]
mod tests {
    use super::annotate_vehicle_preset_mode5 as annotate;
    fn run(text: &str) -> String {
        annotate(text.lines().map(str::to_owned).collect()).join("\n")
    }
    #[test]
    fn mode5_calls_get_a_factual_comment_and_keep_every_statement() {
        let pair = "    cell = Hashes.law;\n    vehicle.Inferred_ApplyVehiclePreset(5, Vm.Address(locals, 2));";
        let output = run(pair);
        assert!(output.starts_with("    // Preset mode 5 never reads the value at factionKeyAddress"), "{output}");
        assert!(output.contains("does not select a faction"));
        assert!(output.ends_with(pair), "{output}");
        let full = "Effect();\nScriptCalls.Inferred_ApplyVehiclePreset(a, b, 5, Vm.Address(locals, F(2, 5)));";
        let output = run(full);
        assert_eq!(output.lines().count(), 3);
        assert!(output.lines().nth(1).unwrap().ends_with("(docs/vehicle-configuration.md)."), "{output}");
        assert!(output.starts_with("Effect();") && output.ends_with(full.lines().last().unwrap()));
    }
    #[test]
    fn other_modes_dynamic_modes_comments_and_unparsed_calls_are_untouched() {
        for text in [
            "cell = Hashes.law;\nvehicle.Inferred_ApplyVehiclePreset(4, Vm.Address(locals, 2));",
            "vehicle.Inferred_ApplyVehiclePreset(mode, Vm.Address(locals, 5));",
            "ScriptCalls.Inferred_ApplyVehiclePreset(5, b, 4, Vm.Address(locals, 2));",
            "// vehicle.Inferred_ApplyVehiclePreset(5, Vm.Address(locals, 2));",
            "vehicle.Inferred_ApplyVehiclePreset(5, Name(\"x\"));",
            "vehicle.Inferred_ApplyVehiclePreset(5",
            "a.Inferred_ApplyVehiclePreset(5, b.Inferred_ApplyVehiclePreset(5, c));",
        ] {
            assert_eq!(run(text), text);
        }
    }
}
