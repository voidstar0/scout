//! Present finite float arguments only for independently researched native ABI positions.
//! Encoding through SingleToUInt32Bits preserves the original zero-extended VM cell exactly.

pub(super) const HELPER: &str =
    "    private static VmValue Float32Bits(float value) => BitConverter.SingleToUInt32Bits(value);\n";

/// The VM argument index that an executable-verified native reads as IEEE float bits.
/// `03CD6E50` arg 1: control-target ratio (docs/hash-semantics.md). `04A92090` arg 2: the brake
/// property value, read with `vmovss` from the low 32 bits (docs/vehicle-configuration.md).
pub(super) fn position(
    rva: u64,
    hash: u64,
    arguments: u64,
    returns: u64,
    executable_hash: Option<u64>,
) -> Option<usize> {
    if executable_hash != Some(hash) {
        return None;
    }
    match (rva, hash, arguments, returns) {
        (0x03CD_6E50, 0xD861_1357_9EC7_9365, 4, 0) => Some(1),
        (0x04A9_2090, 0xA1F1_DEE0_AEDB_D5CF, 3, 0) => Some(2),
        _ => None,
    }
}

#[cfg(test)]
pub(super) fn argument(
    rva: u64,
    hash: u64,
    arguments: u64,
    returns: u64,
    executable_hash: Option<u64>,
    index: usize,
    text: &str,
) -> Option<String> {
    (position(rva, hash, arguments, returns, executable_hash)? == index).then(|| literal(text)).flatten()
}

/// A wrapper whose full ABI/identity passed `position`.
pub(super) struct Target {
    pub(super) name: String,
    pub(super) arguments: usize,
    pub(super) index: usize,
    /// The same wrapper is also reachable as a two-cell pair method that supplies arguments
    /// 0 and 1 itself (`pair.Name(rest...)`), established by the pair pass's registration.
    pub(super) pair_method: bool,
}

/// Late formatting: temporary initializers have already been exposed by value cleanup.
pub(super) fn recover(mut lines: Vec<String>, targets: &[Target]) -> (Vec<String>, bool) {
    use super::stack_lift::tokens;
    if targets.is_empty()
        || lines.iter().any(|line| {
            !line.is_ascii()
                || line.contains("@\"")
                || line.contains("$\"")
                || line.contains("\"\"\"")
                || (line.contains("/*") && !line.contains("*/"))
        })
    {
        return (lines, false);
    }
    let mut used = false;
    for line in &mut lines {
        let original = line.clone();
        let spans = tokens(&original);
        let mut edits = Vec::new();
        for (at, span) in spans.iter().enumerate() {
            let Some(target) = targets.iter().find(|target| target.name == original[span.clone()]) else { continue };
            let Some(receiver) = original[..span.start].trim_end().strip_suffix('.') else { continue };
            let receiver = receiver.trim_end();
            let native = at > 0
                && &original[spans[at - 1].clone()] == "Natives"
                && receiver.len() == spans[at - 1].end
                && !original[..spans[at - 1].start].trim_end().ends_with(['.', '@']);
            // Any other receiver is the pair method: the name is unique to this wrapper.
            let (count, index) = if native {
                (target.arguments, target.index)
            } else if target.pair_method && target.index >= 2 && !receiver.is_empty() && !receiver.ends_with("Natives")
            {
                (target.arguments - 2, target.index - 2)
            } else {
                continue;
            };
            let tail = &original[span.end..];
            let opening = span.end + tail.len() - tail.trim_start().len();
            let Some(args) = arguments(&original, opening).filter(|args| args.len() == count) else { continue };
            if let Some(value) = literal(&original[args[index].clone()]) {
                edits.push((args[index].clone(), value));
            }
        }
        edits.sort_by_key(|(range, _)| range.start);
        if edits.windows(2).any(|pair| pair[0].0.end > pair[1].0.start) {
            continue;
        }
        for (range, value) in edits.into_iter().rev() {
            let space = if original[range.clone()].starts_with(' ') { " " } else { "" };
            line.replace_range(range, &format!("{space}{value}"));
            used = true;
        }
    }
    (lines, used)
}

fn arguments(text: &str, opening: usize) -> Option<Vec<std::ops::Range<usize>>> {
    let bytes = text.as_bytes();
    if bytes.get(opening) != Some(&b'(') {
        return None;
    }
    let mut closings = vec![b')'];
    let mut result = Vec::new();
    let mut start = opening + 1;
    let mut i = start;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            return None;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                i += 1;
            }
            if i == bytes.len() {
                return None;
            }
            i += 2;
            continue;
        }
        match bytes[i] {
            quote @ (b'"' | b'\'') => {
                i += 1;
                loop {
                    if i >= bytes.len() {
                        return None;
                    }
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == quote {
                        break;
                    } else {
                        i += 1;
                    }
                }
            }
            b'(' => closings.push(b')'),
            b'[' => closings.push(b']'),
            b'{' => closings.push(b'}'),
            close @ (b')' | b']' | b'}') => {
                if closings.pop()? != close {
                    return None;
                }
                if closings.is_empty() {
                    result.push(start..i);
                    return Some(result);
                }
            }
            b',' if closings.len() == 1 => {
                result.push(start..i);
                start = i + 1;
            }
            b'<' | b'>' => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

fn literal(text: &str) -> Option<String> {
    let text = text.trim().strip_suffix(" /* 1.0f bits */").unwrap_or(text.trim());
    let text = text.trim_end_matches(['U', 'L']);
    let bits = if let Some(hex) = text.strip_prefix("0x") {
        if hex.is_empty() || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
            return None;
        }
        u32::from_str_radix(hex, 16).ok()?
    } else {
        if text.is_empty() || !text.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        text.parse::<u32>().ok()?
    };
    let value = f32::from_bits(bits);
    if !value.is_finite() {
        return None;
    }
    let spelling = format!("{value:?}");
    // The emitted decimal must round back to the exact bits, including negative zero.
    if spelling.parse::<f32>().ok()?.to_bits() != bits {
        return None;
    }
    Some(format!("Float32Bits({spelling}f)"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_native_position_requires_resolved_identity() {
        let known = (0x03CD_6E50, 0xD861_1357_9EC7_9365);
        assert_eq!(argument(known.0, known.1, 4, 0, Some(known.1), 1, "0x3F000000U"), Some("Float32Bits(0.5f)".into()));
        assert!(argument(known.0, known.1, 4, 0, None, 1, "0").is_none());
        for (rva, hash, args, ret, index) in [
            (known.0 + 1, known.1, 4, 0, 1),
            (known.0, known.1 ^ 1, 4, 0, 1),
            (known.0, known.1, 3, 0, 1),
            (known.0, known.1, 4, 1, 1),
            (known.0, known.1, 4, 0, 0),
        ] {
            assert!(argument(rva, hash, args, ret, Some(known.1), index, "0").is_none());
        }
    }

    #[test]
    fn literals_preserve_zero_sign_and_refuse_nonfinite_or_wide_cells() {
        assert_eq!(literal("0"), Some("Float32Bits(0.0f)".into()));
        assert_eq!(literal("0x80000000U"), Some("Float32Bits(-0.0f)".into()));
        assert_eq!(literal("0x3F800000U /* 1.0f bits */"), Some("Float32Bits(1.0f)".into()));
        assert_eq!(literal("0xBF800000U"), Some("Float32Bits(-1.0f)".into()));
        for value in [
            "0xFFFFFFFFBF800000UL",
            "0x7F800000U",
            "0xFF800000U",
            "0x7FC00001U",
            "-1",
            "value",
            "Hashes.Float",
            "f()",
            "0x3F000000U + 1",
            "0 /* 1.0f bits */ + Effect()",
        ] {
            assert!(literal(value).is_none(), "{value}");
        }
    }

    #[test]
    fn late_calls_expose_literals_without_changing_other_argument_expressions() {
        let input = vec![
            "Natives.Ratio(Get(1, 2), 0x3F000000U, Other(new VmValues(1, 2)), Effect());".into(),
            "Natives.Ratio(target, dynamicValue, 0, 0);".into(),
            "Say(\"Natives.Ratio(target, 0x3F000000U, 0, 0)\"); // Natives.Ratio(target, 0, 0, 0);".into(),
            "Other.Natives.Ratio(target, 0, 0, 0);".into(),
        ];
        let ratio = || vec![Target { name: "Ratio".into(), arguments: 4, index: 1, pair_method: false }];
        let (result, used) = recover(input.clone(), &ratio());
        assert!(used);
        assert_eq!(result[0], "Natives.Ratio(Get(1, 2), Float32Bits(0.5f), Other(new VmValues(1, 2)), Effect());");
        assert_eq!(&result[1..], &input[1..]);
        assert!(!recover(result, &ratio()).1);
    }

    #[test]
    fn pair_methods_shift_the_proven_position_and_other_receivers_or_arities_refuse() {
        let brake = |pair_method| vec![Target { name: "Brake".into(), arguments: 3, index: 2, pair_method }];
        let input: Vec<String> = vec![
            "vehicle.Brake(0x3F800000U /* 1.0f bits */);".into(),
            "vehicle.Read().Brake(0x40A00000U);".into(),
            "Natives.Brake(a, b, 0x3F000000U);".into(),
            "vehicle.Brake(a, b, 0x3F000000U);".into(),
            "Natives.Brake(0x3F000000U);".into(),
            "Other.Natives.Brake(0x3F000000U);".into(),
            "Brake(0x3F000000U);".into(),
            "vehicle.Brake(value);".into(),
        ];
        let (result, used) = recover(input.clone(), &brake(true));
        assert!(used);
        assert_eq!(result[0], "vehicle.Brake(Float32Bits(1.0f));");
        assert_eq!(result[1], "vehicle.Read().Brake(Float32Bits(5.0f));");
        assert_eq!(result[2], "Natives.Brake(a, b, Float32Bits(0.5f));");
        assert_eq!(&result[3..], &input[3..]);
        // Without the pair pass's registration only the full native wrapper form is formatted.
        let (result, _) = recover(input.clone(), &brake(false));
        assert_eq!(&result[..2], &input[..2]);
        assert_eq!(result[2], "Natives.Brake(a, b, Float32Bits(0.5f));");
        let known = (0x04A9_2090, 0xA1F1_DEE0_AEDB_D5CF);
        assert_eq!(position(known.0, known.1, 3, 0, Some(known.1)), Some(2));
        assert_eq!(position(known.0, known.1, 3, 0, None), None);
        assert_eq!(position(known.0, known.1, 4, 0, Some(known.1)), None);
        assert_eq!(position(known.0, known.1 ^ 1, 3, 0, Some(known.1 ^ 1)), None);
    }

    #[test]
    fn export_compiled_float_bit_roundtrips() {
        let Ok(directory) = std::env::var("SC_FLOAT_LITERALS_TEST_DIR") else { return };
        let directory = std::path::Path::new(&directory);
        std::fs::create_dir_all(directory).unwrap();
        let mut bits = vec![
            0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000, 0xBF800000,
            0x3F000000,
        ];
        let mut state = 0x5EED1234u32;
        for _ in 0..2048 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            bits.push(state);
        }
        let mut code = String::from("using System;\nclass Check { static uint Float32Bits(float value) => BitConverter.SingleToUInt32Bits(value); static void Main() { int count = 0;\n");
        for bits in bits {
            if let Some(value) = literal(&format!("0x{bits:08X}U")) {
                code.push_str(&format!(
                    "if ({value} != 0x{bits:08X}U) throw new Exception(\"{bits:08X}\"); count++;\n"
                ));
            }
        }
        code.push_str("Console.WriteLine(count + \" C# float literal encodings retain exact VM bits.\"); } }\n");
        std::fs::write(directory.join("Program.cs"), code).unwrap();
        std::fs::write(directory.join("Check.csproj"), "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net8.0</TargetFramework><OutputType>Exe</OutputType></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
}
