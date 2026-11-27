//! Original type names verified against both serialized name hashes.
//!
//! The 64-bit identity is the first lane of MurmurHash3 x64_128, seed zero, over the
//! original case-sensitive UTF-8 bytes. The second hash is the engine's normalized JOAAT.
//! Requiring both avoids promoting an unrelated 32-bit dictionary collision to a type name.
use std::collections::HashMap;
use std::io::Read;
use std::sync::LazyLock;

const TABLE: &str = include_str!("../assets/type-names.tsv");

const SCRIPT_TABLE: &[u8] = include_bytes!("../assets/hashes/types.txt.gz");
type Identity = (u64, u32);

static NAMES: LazyLock<HashMap<Identity, &'static str>> = LazyLock::new(|| parse_tsv(TABLE));
static SCRIPT_NAMES: LazyLock<HashMap<Identity, &'static str>> = LazyLock::new(|| parse_spellings(&SCRIPT_TEXT));
static SCRIPT_TEXT: LazyLock<String> = LazyLock::new(|| {
    let mut text = String::new();
    flate2::read::GzDecoder::new(SCRIPT_TABLE).read_to_string(&mut text).expect("embedded script type table");
    text
});

fn parse_tsv(text: &str) -> HashMap<Identity, &str> {
    text.lines()
        .filter(|line| !line.starts_with('#'))
        .filter_map(|line| {
            let mut columns = line.split('\t');
            let hash64 = u64::from_str_radix(columns.next()?.trim_start_matches("0x"), 16).ok()?;
            let hash32 = u32::from_str_radix(columns.next()?.trim_start_matches("0x"), 16).ok()?;
            let name = columns.next()?;
            (murmur64(name.as_bytes()) == hash64 && crate::names::joaat(name.as_bytes()) == hash32)
                .then_some(((hash64, hash32), name))
        })
        .collect()
}

fn parse_spellings(text: &str) -> HashMap<Identity, &str> {
    text.lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|name| ((murmur64(name.as_bytes()), crate::names::joaat(name.as_bytes())), name))
        .collect()
}

/// Return an original-case name only when both fields agree with a verified table entry.
pub fn lookup(hash64: u64, hash32: u32) -> Option<&'static str> {
    script_lookup(hash64, hash32).or_else(|| legacy_lookup(hash64, hash32))
}

/// The original catalog also supplies builtin names. Keep its identifiers stable during lowering.
pub(crate) fn legacy_lookup(hash64: u64, hash32: u32) -> Option<&'static str> {
    NAMES.get(&(hash64, hash32)).copied()
}

pub(crate) fn script_lookup(hash64: u64, hash32: u32) -> Option<&'static str> {
    SCRIPT_NAMES.get(&(hash64, hash32)).copied()
}

pub(crate) fn script_names() -> impl Iterator<Item = (u64, &'static str)> {
    SCRIPT_NAMES.iter().map(|(&(hash64, _), &name)| (hash64, name))
}

/// First 64-bit lane of MurmurHash3 x64_128 with seed zero.
pub fn murmur64(bytes: &[u8]) -> u64 {
    const C1: u64 = 0x87c3_7b91_1142_53d5;
    const C2: u64 = 0x4cf5_ad43_2745_937f;
    let (mut h1, mut h2) = (0u64, 0u64);
    let mut blocks = bytes.chunks_exact(16);
    for block in &mut blocks {
        let k1 = u64::from_le_bytes(block[..8].try_into().unwrap());
        let k2 = u64::from_le_bytes(block[8..].try_into().unwrap());
        h1 ^= k1.wrapping_mul(C1).rotate_left(31).wrapping_mul(C2);
        h1 = h1.rotate_left(27).wrapping_add(h2).wrapping_mul(5).wrapping_add(0x52dc_e729);
        h2 ^= k2.wrapping_mul(C2).rotate_left(33).wrapping_mul(C1);
        h2 = h2.rotate_left(31).wrapping_add(h1).wrapping_mul(5).wrapping_add(0x3849_5ab5);
    }
    let tail = blocks.remainder();
    let read_tail =
        |part: &[u8]| part.iter().enumerate().fold(0u64, |value, (i, byte)| value | u64::from(*byte) << (8 * i));
    let k1 = read_tail(&tail[..tail.len().min(8)]);
    let k2 = if tail.len() > 8 { read_tail(&tail[8..]) } else { 0 };
    h1 ^= k1.wrapping_mul(C1).rotate_left(31).wrapping_mul(C2);
    h2 ^= k2.wrapping_mul(C2).rotate_left(33).wrapping_mul(C1);
    h1 ^= bytes.len() as u64;
    h2 ^= bytes.len() as u64;
    h1 = h1.wrapping_add(h2);
    h2 = h2.wrapping_add(h1);
    fmix(h1).wrapping_add(fmix(h2))
}

fn fmix(mut value: u64) -> u64 {
    value = (value ^ (value >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd);
    value = (value ^ (value >> 33)).wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    value ^ (value >> 33)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reproduces_executable_system_string_identity() {
        assert_eq!(murmur64(b"System.String"), 0x2405_6C9F_F378_E55C);
        assert_eq!(crate::names::joaat(b"System.String"), 0x819C_32AA);
        assert_eq!(murmur64(b""), 0);
        assert_eq!(murmur64(b"foo"), 0xe271_8657_01f5_4561);
        assert_ne!(murmur64(b"System.String"), murmur64(b"system.string"));
    }

    #[test]
    fn lookup_requires_both_hashes_and_preserves_source_case() {
        let name = "Vector3";
        let hash64 = murmur64(name.as_bytes());
        let hash32 = crate::names::joaat(name.as_bytes());
        assert_eq!(lookup(hash64, hash32), Some(name));
        assert_eq!(lookup(hash64 ^ 1, hash32), None);
        assert_eq!(lookup(hash64, hash32 ^ 1), None);
        assert_eq!(lookup(murmur64(b"vector3"), hash32), None);
    }

    #[test]
    fn corpus_table_rechecks_every_row_and_rejects_a_single_hash_match() {
        let rows = SCRIPT_TEXT.lines().filter(|line| !line.starts_with('#') && !line.is_empty()).count();
        assert_eq!(rows, 132_861);
        assert_eq!(SCRIPT_NAMES.len(), rows);
        let name = "RSGS.Story000.CompoundFinalChapterCarWash.CarWash";
        assert_eq!(lookup(0x01B04268E11CB637, 0xA07754DA), Some(name));
        assert_eq!(lookup(0x01B04268E11CB637, 0xA07754DB), None);
        assert_eq!(lookup(0x51326B9D06A77875, 0xEDFAA2A5), Some("System.Rage"));
        assert_eq!(lookup(0x15BDFDDE317C24D7, 0xB2FC53AF), Some("System.Reflection.BindingFlags"));
        assert!(parse_tsv("01B04268E11CB637\tA07754DA\tWrongName").is_empty());
    }

    #[test]
    fn every_embedded_row_passes_both_hashes_without_duplicate_identities() {
        let rows: Vec<_> = TABLE.lines().filter(|line| !line.starts_with('#') && !line.is_empty()).collect();
        assert!(!rows.is_empty());
        assert_eq!(NAMES.len(), rows.len(), "A malformed, mismatched or duplicate type-name row was rejected");
        for row in rows {
            let columns: Vec<_> = row.split('\t').collect();
            let hash64 = u64::from_str_radix(columns[0].trim_start_matches("0x"), 16).unwrap();
            let hash32 = u32::from_str_radix(columns[1].trim_start_matches("0x"), 16).unwrap();
            assert_eq!(lookup(hash64, hash32), Some(columns[2]));
        }
    }
}
