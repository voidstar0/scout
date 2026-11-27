//! Recover names for the 32-bit hash constants scripts push, by hashing strings found elsewhere.
//!
//! Scripts store identifiers as precomputed [`joaat`] hashes. Their source strings often survive
//! in data files, the executable or older games' files. The harvester extracts every printable
//! string from such files, derives plausible identifier candidates from each, hashes them, and
//! keeps the ones that hit a constant some script uses.
//!
//! With tens of thousands of targets, chance collisions are unavoidable for a 32-bit hash. Every
//! candidate is therefore also hashed with an unrelated seeded hash; the number of targets that
//! decoy hits estimates how many real matches are noise.

use std::collections::HashMap;

use crate::instruction::Instruction;
use crate::names::{joaat, joaat_seeded};

/// Pushes of one 32-bit immediate.
const PUSH_U32: [u16; 2] = [0x2e, 0x2f];
/// Push of four 32-bit immediates.
const PUSH_U32X4: u16 = 0x32;

/// Constants below this are counts, offsets and small enums, not hashes.
const MIN_HASH: u32 = 0x0010_0000;
/// Constants above this are small negative numbers.
const MAX_HASH: u32 = 0xfff0_0000;

const MIN_CANDIDATE: usize = 3;
const MAX_CANDIDATE: usize = 128;
const DECOY_SEED: u32 = 0x9e37_79b9;
/// Significant digits up to which a float immediate is treated as a literal number.
const MAX_ROUND_FLOAT_DIGITS: usize = 6;
/// Shortest candidate accepted from binary data.
const MIN_BINARY_CANDIDATE: usize = 5;

/// How often each hash-like constant is pushed across the given programs.
pub fn script_constants<'a>(programs: impl IntoIterator<Item = &'a [Instruction]>) -> HashMap<u32, usize> {
    let mut counts = HashMap::new();
    for instructions in programs {
        for ins in instructions {
            let values: Vec<u32> = if PUSH_U32.contains(&ins.opcode) {
                vec![ins.u_from(0) as u32]
            } else if ins.opcode == PUSH_U32X4 {
                (0..4).map(|i| ins.u(4 * i, 4) as u32).collect()
            } else {
                continue;
            };
            for value in values.into_iter().filter(|&v| is_hash_like(v)) {
                *counts.entry(value).or_insert(0) += 1;
            }
        }
    }
    counts
}

fn is_hash_like(value: u32) -> bool {
    (MIN_HASH..MAX_HASH).contains(&value) && !is_round_float(value)
}

/// Floats with few significant digits (1.5, 0.25, 100.0, ...) are common immediates, not hashes.
fn is_round_float(bits: u32) -> bool {
    let value = f32::from_bits(bits);
    if !value.is_finite() || value == 0.0 {
        return false;
    }
    // `Display` prints the shortest decimal that round-trips.
    let text = value.abs().to_string();
    let digits = text.trim_start_matches(['0', '.']).replace('.', "");
    digits.trim_end_matches('0').len() <= MAX_ROUND_FLOAT_DIGITS && !text.contains('e')
}

/// Name-length ranges used to group names when estimating chance collisions.
pub const LENGTH_BUCKETS: [(usize, usize); 5] = [(3, 4), (5, 6), (7, 9), (10, 14), (15, MAX_CANDIDATE)];

pub fn length_bucket(len: usize) -> usize {
    LENGTH_BUCKETS.iter().position(|&(_, max)| len <= max).unwrap_or(LENGTH_BUCKETS.len() - 1)
}

/// Identifier-shaped: letters, digits, `_ - . / : \` and single inner spaces, with a letter.
fn is_plausible_name(candidate: &str) -> bool {
    let bytes = candidate.as_bytes();
    bytes.iter().any(u8::is_ascii_alphabetic)
        && bytes.iter().all(|&b| b.is_ascii_alphanumeric() || b"_-./:\\ ".contains(&b))
        && !candidate.starts_with(' ')
        && !candidate.ends_with(' ')
        && !candidate.contains("  ")
}

/// A strict identifier: single-case, starting with a letter, made of `_`/`/`-separated segments
/// that are letters with optional trailing digits (or only digits), with an optional short
/// extension: `farlod_structures_01`, `PROG_CHEATS`, `props/can_01.ydr`.
fn is_strict_identifier(candidate: &str) -> bool {
    let (stem, extension) = match candidate.rsplit_once('.') {
        Some((stem, ext)) => (stem, Some(ext)),
        None => (candidate, None),
    };
    let extension_ok =
        extension.is_none_or(|e| (1..=4).contains(&e.len()) && e.bytes().all(|b| b.is_ascii_alphanumeric()));
    let has_lower = candidate.bytes().any(|b| b.is_ascii_lowercase());
    let has_upper = candidate.bytes().any(|b| b.is_ascii_uppercase());
    let segment_ok = |segment: &str| {
        let letters = segment.trim_end_matches(|c: char| c.is_ascii_digit());
        !segment.is_empty() && letters.bytes().all(|b| b.is_ascii_alphabetic())
    };
    extension_ok
        && !(has_lower && has_upper)
        && stem.starts_with(|c: char| c.is_ascii_alphabetic())
        && stem.bytes().filter(u8::is_ascii_alphabetic).count() >= 3
        && stem.split(['_', '/']).all(segment_ok)
}

/// How strictly candidates are filtered, by the kind of data they come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Content {
    /// Text, data files and string tables: any identifier-shaped candidate.
    Text,
    /// Binary data (e.g. game resources), where random byte runs often look like short strings:
    /// only strict identifiers of at least five characters.
    Binary,
}

impl Content {
    fn accepts(self, candidate: &str) -> bool {
        match self {
            Content::Text => is_plausible_name(candidate),
            Content::Binary => candidate.len() >= MIN_BINARY_CANDIDATE && is_strict_identifier(candidate),
        }
    }
}

/// One candidate name that hit a target.
#[derive(Clone, Debug, Default)]
pub struct Sighting {
    /// Times the candidate was seen across all sources.
    pub seen: usize,
    /// Index of the first source it was seen in.
    pub source: usize,
    /// Whether any sighting came from [`Content::Text`] data.
    pub in_text: bool,
}

/// Target hash → candidate (lowercased) → sighting.
pub type Matches = HashMap<u32, HashMap<String, Sighting>>;

fn record(matches: &mut Matches, hash: u32, candidate: &str, source: usize, content: Content) {
    let names = matches.entry(hash).or_default();
    let sighting = names.entry(candidate.to_ascii_lowercase()).or_insert(Sighting { seen: 0, source, in_text: false });
    sighting.seen += 1;
    sighting.in_text |= content == Content::Text;
}

fn merge_matches(into: &mut Matches, from: Matches) {
    for (hash, names) in from {
        let entry = into.entry(hash).or_default();
        for (name, sighting) in names {
            let existing = entry.entry(name).or_insert(Sighting { seen: 0, source: sighting.source, in_text: false });
            existing.seen += sighting.seen;
            existing.source = existing.source.min(sighting.source);
            existing.in_text |= sighting.in_text;
        }
    }
}

/// Candidates for one hash, best first: most seen, then shortest, then alphabetical.
pub fn ranked(names: &HashMap<String, Sighting>) -> Vec<(&String, &Sighting)> {
    let mut ranked: Vec<_> = names.iter().collect();
    ranked.sort_by(|a, b| b.1.seen.cmp(&a.1.seen).then(a.0.len().cmp(&b.0.len())).then(a.0.cmp(b.0)));
    ranked
}

/// Evidence class of a name, used to estimate how likely names like it are chance collisions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Evidence {
    pub in_text: bool,
    pub length_bucket: usize,
    pub repeated: bool,
}

impl Evidence {
    pub fn of(name: &str, sighting: &Sighting) -> Self {
        Evidence { in_text: sighting.in_text, length_bucket: length_bucket(name.len()), repeated: sighting.seen > 1 }
    }
}

/// Matches gathered from some sources, together with matches of an unrelated decoy hash.
#[derive(Default)]
pub struct Harvest {
    pub matches: Matches,
    /// Matches of the decoy hash: every one is a chance collision.
    pub decoys: Matches,
    /// Candidates hashed (with repeats).
    pub candidates: u64,
}

impl Harvest {
    pub fn merge(&mut self, other: Harvest) {
        merge_matches(&mut self.matches, other.matches);
        merge_matches(&mut self.decoys, other.decoys);
        self.candidates += other.candidates;
    }

    /// Per evidence class: (names whose best candidate is in the class, decoy hits in the class).
    /// Their ratio estimates the share of the class's names that are chance collisions.
    pub fn evidence_counts(&self) -> HashMap<Evidence, (usize, usize)> {
        let mut counts: HashMap<Evidence, (usize, usize)> = HashMap::new();
        let best = |names: &HashMap<String, Sighting>| {
            let (name, sighting) = ranked(names)[0];
            Evidence::of(name, sighting)
        };
        for names in self.matches.values() {
            counts.entry(best(names)).or_default().0 += 1;
        }
        for names in self.decoys.values() {
            counts.entry(best(names)).or_default().1 += 1;
        }
        counts
    }
}

/// Scans byte buffers for strings and records candidates that hash to a target.
pub struct Scanner<'a> {
    targets: &'a HashMap<u32, usize>,
    harvest: Harvest,
    source: usize,
    content: Content,
}

impl<'a> Scanner<'a> {
    pub fn new(targets: &'a HashMap<u32, usize>) -> Self {
        Scanner { targets, harvest: Harvest::default(), source: 0, content: Content::Text }
    }

    pub fn finish(self) -> Harvest {
        self.harvest
    }

    /// Scan one source file's bytes for ASCII and UTF-16LE strings.
    pub fn scan(&mut self, source: usize, data: &[u8], content: Content) {
        self.source = source;
        self.content = content;
        for run in ascii_runs(data) {
            self.run(&run);
        }
        for run in utf16_runs(data) {
            self.run(&run);
        }
    }

    fn run(&mut self, run: &str) {
        for_each_candidate(run, |candidate| self.test(candidate));
    }

    fn test(&mut self, candidate: &str) {
        if !(MIN_CANDIDATE..=MAX_CANDIDATE).contains(&candidate.len()) || !self.content.accepts(candidate) {
            return;
        }
        self.harvest.candidates += 1;
        let bytes = candidate.as_bytes();
        let hash = joaat(bytes);
        if self.targets.contains_key(&hash) {
            record(&mut self.harvest.matches, hash, candidate, self.source, self.content);
        }
        let decoy = joaat_seeded(bytes, DECOY_SEED);
        if self.targets.contains_key(&decoy) {
            record(&mut self.harvest.decoys, decoy, candidate, self.source, self.content);
        }
    }
}

fn is_printable(byte: u8) -> bool {
    (0x20..0x7f).contains(&byte)
}

/// Maximal runs of printable ASCII at least [`MIN_CANDIDATE`] long.
fn ascii_runs(data: &[u8]) -> impl Iterator<Item = String> + '_ {
    data.split(|&b| !is_printable(b))
        .filter(|run| run.len() >= MIN_CANDIDATE)
        .map(|run| String::from_utf8_lossy(run).into_owned())
}

/// Runs of printable ASCII stored as UTF-16LE (each character followed by a zero byte).
fn utf16_runs(data: &[u8]) -> Vec<String> {
    let mut runs = Vec::new();
    for parity in 0..2 {
        let mut current = String::new();
        let mut i = parity;
        while i + 1 < data.len() {
            if is_printable(data[i]) && data[i + 1] == 0 {
                current.push(data[i] as char);
            } else if !current.is_empty() {
                if current.len() >= MIN_CANDIDATE {
                    runs.push(std::mem::take(&mut current));
                }
                current.clear();
            }
            i += 2;
        }
        if current.len() >= MIN_CANDIDATE {
            runs.push(current);
        }
    }
    runs
}

/// Characters kept inside identifier-like tokens (paths and dotted names included).
fn is_token_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '/' | '\\' | ':')
}

fn is_separator(c: char) -> bool {
    matches!(c, '-' | '.' | '/' | '\\' | ':')
}

/// Derive candidate identifiers from a printable run: the run itself, each identifier-like
/// token, the token without a leading length byte, its components, and path stems.
fn for_each_candidate(run: &str, mut emit: impl FnMut(&str)) {
    let trimmed = run.trim();
    emit(trimmed);
    for token in trimmed.split(|c| !is_token_char(c)) {
        let token = token.trim_matches(is_separator);
        if token.len() < MIN_CANDIDATE || token.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        if token != trimmed {
            emit(token);
        }
        // Serialized strings are often preceded by a length byte that happens to be printable.
        if let Some(rest) = token.get(1..).filter(|r| r.len() >= MIN_CANDIDATE) {
            emit(rest);
        }
        if token.contains(is_separator) {
            for part in token.split(is_separator) {
                emit(part);
            }
            emit_path_forms(token, &mut emit);
        }
    }
}

/// For `dir/name.ext`: `dir/name` and `name.ext`.
fn emit_path_forms(token: &str, emit: &mut impl FnMut(&str)) {
    let file = token.rsplit(['/', '\\']).next().unwrap_or(token);
    if file.len() != token.len() {
        emit(file);
    }
    if let Some(dot) = token.rfind('.').filter(|&d| d > token.len() - file.len()) {
        emit(&token[..dot]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn candidates(run: &str) -> Vec<String> {
        let mut out = Vec::new();
        for_each_candidate(run, |c| out.push(c.to_string()));
        out
    }

    #[test]
    fn splits_paths_and_tokens() {
        let found = candidates("x=common:/data/levels/gta6/vehicles.meta;");
        for expected in ["common:/data/levels/gta6/vehicles.meta", "vehicles.meta", "vehicles", "levels"] {
            assert!(found.iter().any(|c| c == expected), "missing {expected}: {found:?}");
        }
    }

    #[test]
    fn strips_glued_length_bytes() {
        assert!(candidates("$unlock_flow").iter().any(|c| c == "unlock_flow"));
        assert!(candidates("Kcheats_card").iter().any(|c| c == "cheats_card"));
    }

    #[test]
    fn finds_utf16_strings() {
        let data: Vec<u8> = "\u{1}Hello_World\u{0}".encode_utf16().flat_map(u16::to_le_bytes).collect();
        assert!(utf16_runs(&data).iter().any(|r| r == "Hello_World"));
    }

    #[test]
    fn rejects_non_hash_constants() {
        assert!(!is_hash_like(5));
        assert!(!is_hash_like(0xffff_fffe));
        assert!(!is_hash_like(1.5f32.to_bits()));
        assert!(!is_hash_like(100.0f32.to_bits()));
        assert!(!is_hash_like(0.25f32.to_bits()));
        assert!(is_hash_like(0xCA39_875F));
    }

    #[test]
    fn accepts_only_identifier_shaped_names() {
        assert!(is_plausible_name("weapon_mod"));
        assert!(is_plausible_name("bank jobs"));
        assert!(is_plausible_name("common:/data/x.meta"));
        assert!(!is_plausible_name("o&gk"));
        assert!(!is_plausible_name("vmvalue v_01c9cd_0 = 7;"));
        assert!(!is_plausible_name(".1234"));
        assert!(Content::Binary.accepts("farlod_structures_01"));
        assert!(!Content::Binary.accepts("dWxDWuKC"));
        assert!(!Content::Binary.accepts("ab_1"));
        assert!(Content::Binary.accepts("PROG_CHEATS"));
        assert!(Content::Binary.accepts("props/can_01.ydr"));
        assert!(Content::Binary.accepts("page5"));
        for junk in ["9m.tuz", "52qvd", "iy\\ct", "f8w7uh", "-nmwr", "x2t-z", "0heo4"] {
            assert!(!Content::Binary.accepts(junk), "{junk}");
        }
    }

    #[test]
    fn finds_known_name() {
        let targets = HashMap::from([(0xCA39_875F, 1)]);
        let mut scanner = Scanner::new(&targets);
        scanner.scan(0, b"\x00UnlockId\x00\x24\x00\x01unlock_flow_story000_story_complete\x00", Content::Binary);
        let harvest = scanner.finish();
        assert!(harvest.matches[&0xCA39_875F].contains_key("unlock_flow_story000_story_complete"));
    }
}
