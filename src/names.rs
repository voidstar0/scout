//! Names for 32-bit string hashes, as used for script identifiers.

use std::collections::HashMap;
use std::path::Path;
use std::sync::LazyLock;

use crate::error::{bail, Error, Result};

/// The engine's string hash: Jenkins one-at-a-time over the string with ASCII letters lowercased
/// and `\` normalised to `/`.
pub fn joaat(text: &[u8]) -> u32 {
    joaat_seeded(text, 0)
}

/// Jenkins one-at-a-time over the exact bytes, without the engine's case and slash folding.
/// Builtin method records store this hash of the .NET method name.
pub fn joaat_exact(text: &[u8]) -> u32 {
    let mut hash = 0u32;
    for &byte in text {
        hash = hash.wrapping_add(u32::from(byte));
        hash = hash.wrapping_add(hash << 10);
        hash ^= hash >> 6;
    }
    hash = hash.wrapping_add(hash << 3);
    hash ^= hash >> 11;
    hash.wrapping_add(hash << 15)
}

/// [`joaat`] starting from `seed` instead of zero. A non-zero seed gives an unrelated hash
/// function, which the harvester uses to estimate how many matches are chance collisions.
pub fn joaat_seeded(text: &[u8], seed: u32) -> u32 {
    let mut hash = seed;
    for &byte in text {
        let byte = match byte {
            b'A'..=b'Z' => byte + 32,
            b'\\' => b'/',
            _ => byte,
        };
        hash = hash.wrapping_add(u32::from(byte));
        hash = hash.wrapping_add(hash << 10);
        hash ^= hash >> 6;
    }
    hash = hash.wrapping_add(hash << 3);
    hash ^= hash >> 11;
    hash.wrapping_add(hash << 15)
}

const PROGRAM_NAMES: &str = include_str!("../assets/hashes/programs.tsv");
const PARAMETER_NAMES: &str = include_str!("../assets/hashes/parameters.tsv");
const UI_PROPERTY_NAMES: &str = include_str!("../assets/hashes/ui-properties.tsv");
const METHOD_NAMES: &str = include_str!("../assets/hashes/methods.tsv");
const FIELD_NAMES: &str = include_str!("../assets/hashes/fields.tsv");

static PROGRAMS: LazyLock<HashMap<u32, &str>> =
    LazyLock::new(|| PROGRAM_NAMES.lines().filter_map(|line| checked_row(line, joaat)).collect());

static METHODS: LazyLock<HashMap<u32, &str>> =
    LazyLock::new(|| METHOD_NAMES.lines().filter_map(|line| checked_row(line, joaat_exact)).collect());

fn checked_row(line: &str, hash_of: fn(&[u8]) -> u32) -> Option<(u32, &str)> {
    if line.is_empty() || line.starts_with('#') {
        return None;
    }
    let (digits, spelling) = line.split_once('\t')?;
    let hash = u32::from_str_radix(digits.trim_start_matches("0x").trim_start_matches("0X"), 16).ok()?;
    (!spelling.is_empty() && hash_of(spelling.as_bytes()) == hash).then_some((hash, spelling))
}

pub fn program_name(hash: u32) -> Option<&'static str> {
    PROGRAMS.get(&hash).copied()
}

pub(crate) fn program_names() -> impl Iterator<Item = (u32, &'static str)> {
    PROGRAMS.iter().map(|(&hash, &name)| (hash, name))
}

/// Verified .NET / builtin method name matching an exact-JOAAT `hash`.
pub fn method_name(hash: u32) -> Option<&'static str> {
    METHODS.get(&hash).copied()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HashVariant {
    Exact,
    #[allow(dead_code)]
    Normalized,
}

fn exact_rows(text: &str) -> impl Iterator<Item = (u32, (&str, HashVariant))> {
    text.lines()
        .filter_map(|line| checked_row(line, joaat_exact))
        .map(|(hash, spelling)| (hash, (spelling, HashVariant::Exact)))
}

static CONSTANTS: LazyLock<HashMap<u32, Option<(&str, HashVariant)>>> = LazyLock::new(|| {
    let mut names = HashMap::new();
    for (hash, entry) in [PARAMETER_NAMES, UI_PROPERTY_NAMES, METHOD_NAMES].into_iter().flat_map(exact_rows) {
        names
            .entry(hash)
            .and_modify(|known| {
                if *known != Some(entry) {
                    *known = None;
                }
            })
            .or_insert(Some(entry));
    }
    names
});

/// Spelling of a decoded constant, with the JOAAT variant that verifies its supplied row.
pub(crate) fn catalog_constant(hash: u32) -> Option<(&'static str, HashVariant)> {
    CONSTANTS.get(&hash).copied().flatten()
}

static FIELDS: LazyLock<HashMap<u64, &'static str>> = LazyLock::new(|| {
    FIELD_NAMES
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .filter_map(|line| {
            let (digits, spelling) = line.split_once('\t')?;
            let hash = u64::from_str_radix(digits.trim_start_matches("0x").trim_start_matches("0X"), 16).ok()?;
            (crate::type_names::murmur64(spelling.as_bytes()) == hash).then_some((hash, spelling))
        })
        .collect()
});

pub(crate) fn field_constant(hash: u64) -> Option<&'static str> {
    FIELDS.get(&hash).copied()
}

/// Hash → name table, loaded from TSV files whose first two columns are `0xHASH` and the name.
#[derive(Default)]
pub struct HashNames {
    names: HashMap<u32, String>,
    /// Inferred (`?`) labels carried by more than one hash: usage families, not identities.
    families: std::collections::HashSet<String>,
}

impl HashNames {
    pub fn get(&self, hash: u32) -> Option<&str> {
        self.names.get(&hash).map(String::as_str)
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Load a table; later files override earlier ones, and lines starting with `#` are skipped.
    pub fn load(&mut self, path: &Path) -> Result<()> {
        let text = std::fs::read_to_string(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
        for (number, line) in text.lines().enumerate() {
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut columns = line.split('\t');
            let (Some(hash), Some(name)) = (columns.next(), columns.next()) else {
                bail!("{}:{}: expected `hash<TAB>name`", path.display(), number + 1);
            };
            let digits = hash.trim().trim_start_matches("0x").trim_start_matches("0X");
            let Ok(hash) = u32::from_str_radix(digits, 16) else {
                bail!("{}:{}: invalid hash {hash:?}", path.display(), number + 1);
            };
            self.names.insert(hash, name.to_string());
        }
        let mut counts: HashMap<&str, u32> = HashMap::new();
        for name in self.names.values().filter(|name| name.starts_with('?')) {
            *counts.entry(name).or_default() += 1;
        }
        self.families = counts.into_iter().filter(|(_, count)| *count > 1).map(|(name, _)| name.to_owned()).collect();
        Ok(())
    }

    /// The supplied table gives this inferred label to several hashes: it names a usage
    /// family (`?model_name`), so a constant needs its hash to be an identity.
    pub fn is_family(&self, label: &str) -> bool {
        self.families.contains(label)
    }

    /// A C# block comment naming `hash`, or nothing when it is unknown.
    pub fn comment(&self, hash: u32) -> String {
        self.get(hash).map_or_else(String::new, |name| format!(" /* {} */", name.replace("*/", "* /")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catalog_rows_recheck_every_supplied_hash() {
        let rows = |text: &str| text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')).count();
        assert_eq!(PROGRAMS.len(), rows(PROGRAM_NAMES));
        assert_eq!(PROGRAMS.len(), 745);
        assert_eq!(exact_rows(PARAMETER_NAMES).count(), rows(PARAMETER_NAMES));
        assert_eq!(rows(PARAMETER_NAMES), 24);
        assert_eq!(exact_rows(UI_PROPERTY_NAMES).count(), rows(UI_PROPERTY_NAMES));
        assert_eq!(rows(UI_PROPERTY_NAMES), 1_709);
        assert_eq!(METHODS.len(), rows(METHOD_NAMES));
        assert_eq!(METHODS.len(), 1_823);
        assert_eq!(FIELDS.len(), rows(FIELD_NAMES));
        assert_eq!(FIELDS.len(), 248);
        assert!(CONSTANTS.values().all(Option::is_some), "unexpected 32-bit hash collision across constant catalogs");
        assert_eq!(field_constant(0xEC71_135E_530E_622F), Some("AmbientObjectiveId"));
        assert_eq!(field_constant(0x530E_622F), None);
        assert_eq!(program_name(0x9571_600D), Some("CompoundFinalChapterCarWash"));
        assert_eq!(program_name(0), None);
        assert_eq!(method_name(joaat_exact(b".ctor")), Some(".ctor"));
        let name = b"AddIconVisible";
        assert_eq!(catalog_constant(joaat_exact(name)), Some(("AddIconVisible", HashVariant::Exact)));
        assert!(checked_row("724AAA9F\tAddIconVisible", joaat).is_none());
        assert_eq!(checked_row("724AAA9F\tAddIconVisible", joaat_exact), Some((0x724A_AA9F, "AddIconVisible")));
    }

    #[test]
    fn matches_known_script_hash() {
        assert_eq!(joaat(b"unlock_flow_story000_story_complete"), 0xCA39_875F);
        assert_eq!(joaat(b"UNLOCK_FLOW_story000_story_complete"), 0xCA39_875F);
        assert_eq!(joaat(b"a\\b"), joaat(b"a/b"));
    }
}

/// Small evidence-backed seed set. Unlike a flat name table, inferred roles are scoped to the
/// program in which their behavior was traced. Additional user tables remain supported.
fn researched_name(program: u32, hash: u32) -> Option<&'static str> {
    include_str!("../assets/hash-roles.tsv").lines().filter(|line| !line.starts_with('#')).find_map(|line| {
        let mut fields = line.split('\t');
        let key = u32::from_str_radix(fields.next()?.trim_start_matches("0x"), 16).ok()?;
        let name = fields.next()?;
        fields.next()?;
        fields.next()?;
        let scope = fields.next()?;
        let in_scope = scope == "global"
            || scope.split_once(':').and_then(|(_, id)| u32::from_str_radix(id, 16).ok()) == Some(program);
        (hash == key && in_scope).then_some(name)
    })
}

/// The evidence and optional emitted-comment columns of a researched row in scope.
fn researched_row(program: u32, hash: u32) -> Option<(&'static str, &'static str, Option<&'static str>)> {
    include_str!("../assets/hash-roles.tsv").lines().filter(|line| !line.starts_with('#')).find_map(|line| {
        let fields: Vec<&'static str> = line.split('\t').collect();
        let key = u32::from_str_radix(fields.first()?.trim_start_matches("0x"), 16).ok()?;
        let scope = fields.get(4)?;
        let in_scope = *scope == "global"
            || scope.split_once(':').and_then(|(_, id)| u32::from_str_radix(id, 16).ok()) == Some(program);
        (hash == key && in_scope).then(|| {
            (fields[1], fields.get(5).copied().unwrap_or(""), fields.get(6).copied().filter(|text| !text.is_empty()))
        })
    })
}

/// The first occurrence in `evidence` that equals `name` under JOAAT normalization
/// (ASCII case and slash direction), with its original spelling.
fn original_spelling<'a>(name: &str, evidence: &'a str) -> Option<&'a str> {
    let normal = |byte: u8| if byte == b'\\' { b'/' } else { byte.to_ascii_lowercase() };
    let (name, text) = (name.as_bytes(), evidence.as_bytes());
    if name.is_empty() || !evidence.is_ascii() {
        return None;
    }
    let word = |byte: u8| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'/' | b'\\');
    (0..text.len().checked_sub(name.len())? + 1).find_map(|start| {
        let end = start + name.len();
        let whole = (start == 0 || !word(text[start - 1])) && (end == text.len() || !word(text[end]));
        (whole && text[start..end].iter().zip(name).all(|(a, b)| normal(*a) == normal(*b)))
            .then(|| &evidence[start..end])
    })
}

impl HashNames {
    /// Text for the emitted constant's comment. For a hash-verified label this is the exact
    /// string that hashes (in its recorded original spelling when the evidence quotes it), so an
    /// identifier that had to flatten `/` or case never stands in for the plaintext. For an
    /// inferred role it is the row's stated evidence summary, when one is recorded.
    pub fn constant_note(&self, program: u32, hash: u32, label: &str) -> Option<String> {
        let row = researched_row(program, hash).filter(|row| row.0 == label);
        if label.starts_with('?') || joaat(label.as_bytes()) != hash {
            return row.and_then(|row| row.2).map(|note| note.replace(['\r', '\n'], " "));
        }
        let original = row.and_then(|row| original_spelling(label, row.1)).unwrap_or(label);
        let clean =
            original.bytes().all(|byte| byte.is_ascii_graphic() && !matches!(byte, b'"' | b'\\') || byte == b' ');
        clean.then(|| format!("\"{original}\""))
    }

    /// Prefer a hash-verified plaintext match, then a researched role in this program, then the
    /// supplied fallback label. An inferred role is never promoted to verified plaintext.
    pub fn for_program(&self, program: u32, hash: u32) -> Option<&str> {
        let supplied = self.get(hash);
        if supplied.is_some_and(|name| !name.starts_with('?') && joaat(name.as_bytes()) == hash) {
            return supplied;
        }
        researched_name(program, hash).or(supplied)
    }
}

#[cfg(test)]
mod role_tests {
    use super::*;
    #[test]
    fn a_label_shared_by_several_hashes_is_a_family_and_exact_hashing_keeps_case() {
        let path = std::env::temp_dir().join(format!("sc-names-family-{}.tsv", std::process::id()));
        std::fs::write(&path, "0x00000001\t?model_name\n0x00000002\t?model_name\n0x00000003\t?only_one\n0x00000004\tshared\n0x00000005\tshared\n").unwrap();
        let mut names = HashNames::default();
        names.load(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert!(names.is_family("?model_name"));
        // A single carrier is an identity; a plaintext name is never a family.
        assert!(!names.is_family("?only_one") && !names.is_family("shared") && !names.is_family("?absent"));
        assert_eq!(joaat_exact(b".ctor"), joaat(b".ctor"));
        assert_eq!(joaat_exact(b"op_Equality"), 0x8278_2F9A);
        assert_ne!(joaat_exact(b"op_Equality"), joaat(b"op_Equality"));
    }
    #[test]
    fn inferred_roles_do_not_leak_into_unrelated_scripts() {
        let names = HashNames::default();
        assert_eq!(names.for_program(0x9571600d, 0x0bbe73d6), Some("?CarwashCurrentAreaMask"));
        assert_eq!(names.for_program(0x12345678, 0x0bbe73d6), None);
        assert_eq!(names.for_program(0x12345678, 0x57779727), Some("combat"));
    }
    #[test]
    fn constant_notes_quote_exact_plaintext_and_state_association_evidence() {
        let names = HashNames::default();
        let verified = "compounds/dynamic/law_aftermath_writenotebook";
        assert_eq!(
            names.constant_note(0x9571600d, 0xC09D985F, verified).as_deref(),
            Some("\"Compounds/Dynamic/Law_Aftermath_WriteNotebook\"")
        );
        // No recorded spelling: the exact hashed table string is shown, never the identifier.
        assert_eq!(names.constant_note(0x12345678, joaat(b"a/b_c"), "a/b_c").as_deref(), Some("\"a/b_c\""));
        assert_eq!(original_spelling("a/b", "xa/b A\\B a/bc"), Some("A\\B"));
        assert_eq!(original_spelling("law", "lawaftermath outlaw"), None);
        let note = names.constant_note(0x9571600d, 0x794F2FA1, "?CarwashPedKeyForBehavior_PerimeterGuard1").unwrap();
        assert!(note.contains("maps to behavior asset \"Compounds/FinalChapterCarWash/PerimeterGuard1\""));
        assert!(note.contains("own plaintext is unknown"));
        // An inferred role without a recorded summary, a mismatched label and an out-of-scope
        // program get no note; a quote or backslash is never emitted inside the quoted string.
        assert_eq!(names.constant_note(0x9571600d, 0x0bbe73d6, "?CarwashCurrentAreaMask"), None);
        assert_eq!(names.constant_note(0x9571600d, 0x794F2FA1, "?Other"), None);
        assert_eq!(names.constant_note(0x12345678, 0x794F2FA1, "?CarwashPedKeyForBehavior_PerimeterGuard1"), None);
        assert_eq!(names.constant_note(0, joaat(b"a\"b"), "a\"b"), None);
    }
    #[test]
    fn no_inferred_ped_key_label_reads_as_a_recovered_ped_name() {
        for line in include_str!("../assets/hash-roles.tsv").lines().filter(|line| !line.starts_with('#')) {
            let fields: Vec<_> = line.split('\t').collect();
            assert!(!fields[1].contains("PedName_"), "{line}");
            if fields[1].starts_with("?CarwashPedKeyForBehavior_") {
                assert!(fields.get(6).is_some_and(|note| note.contains("own plaintext is unknown")), "{line}");
            }
        }
    }
    #[test]
    fn seed_plaintext_names_are_really_hash_matched() {
        for line in include_str!("../assets/hash-roles.tsv").lines().filter(|line| !line.starts_with('#')) {
            let fields: Vec<_> = line.split('\t').collect();
            if fields.len() >= 2 && !fields[1].starts_with('?') {
                assert_eq!(
                    joaat(fields[1].as_bytes()),
                    u32::from_str_radix(fields[0].trim_start_matches("0x"), 16).unwrap()
                );
            }
        }
    }
}
