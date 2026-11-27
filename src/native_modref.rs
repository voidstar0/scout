//! Mod/Ref summaries of native pointer arguments (`assets/native-modref.tsv`, docs/modref.md).
//!
//! Each row states, for one native wrapper of the game executable, what the native's machine
//! code does with the 64-bit value of every script argument: `B:lo:hi:rw` when every use is a
//! read and/or write through it inside `[lo, hi)` bytes and the value is neither kept nor passed
//! to code that was not analysed, `U` otherwise. The table is generated offline by
//! a strict static analysis of the wrapper and of every function
//! the value is passed to. A row is installed only when the supplied executable has the same
//! native hash at that wrapper and the same bytes in every code range the analysis followed.
use std::collections::HashMap;
use std::sync::Arc;

use crate::lower::modref::Use;
use crate::rpf::pe::PeImage;
use crate::symbols::Symbols;

const TABLE: &str = include_str!("../assets/native-modref.tsv");

/// One verified native: argument count and per-argument use.
#[derive(Clone, Debug)]
pub struct NativeModRef {
    pub arguments: usize,
    pub uses: Arc<Vec<Use>>,
}

struct Row {
    rva: u32,
    hash: u64,
    arguments: usize,
    uses: Vec<Use>,
    ranges: Vec<(u32, usize)>,
    fingerprint: u64,
}

fn parse_use(text: &str) -> Option<Use> {
    if text == "U" {
        return Some(Use::Unbounded);
    }
    let mut parts = text.strip_prefix("B:")?.split(':');
    let lo: i64 = parts.next()?.parse().ok()?;
    let hi: i64 = parts.next()?.parse().ok()?;
    let access = parts.next()?;
    if parts.next().is_some() || lo < 0 || hi < lo || !access.bytes().all(|b| matches!(b, b'r' | b'w' | b'-')) {
        return None;
    }
    Some(Use::Bounded { lo, hi, reads: access.contains('r'), writes: access.contains('w') })
}

fn parse_row(line: &str) -> Option<Row> {
    let fields: Vec<&str> = line.split('\t').collect();
    let [rva, hash, arguments, uses, ranges, fingerprint] = fields.as_slice() else { return None };
    let uses: Vec<Use> = uses.split(' ').map(parse_use).collect::<Option<_>>()?;
    let arguments: usize = arguments.parse().ok()?;
    let ranges = ranges
        .split(',')
        .map(|range| {
            let (start, length) = range.split_once('+')?;
            Some((u32::from_str_radix(start, 16).ok()?, usize::from_str_radix(length, 16).ok()?))
        })
        .collect::<Option<Vec<_>>>()?;
    (uses.len() == arguments && !ranges.is_empty()).then_some(Row {
        rva: u32::from_str_radix(rva, 16).ok()?,
        hash: u64::from_str_radix(hash, 16).ok()?,
        arguments,
        uses,
        ranges,
        fingerprint: u64::from_str_radix(fingerprint, 16).ok()?,
    })
}

fn rows(table: &str) -> Vec<Row> {
    table.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()).filter_map(parse_row).collect()
}

/// FNV-1a over every range's start, length and bytes, in table order.
fn fingerprint(pe: &PeImage, ranges: &[(u32, usize)]) -> Option<u64> {
    let mut data = Vec::new();
    for &(start, length) in ranges {
        data.extend_from_slice(&start.to_le_bytes());
        data.extend_from_slice(&u32::try_from(length).ok()?.to_le_bytes());
        data.extend_from_slice(pe.bytes(start, length).ok()?);
    }
    Some(crate::natives::fingerprint(&data))
}

fn verified(pe: &PeImage, table: &str) -> HashMap<u64, NativeModRef> {
    rows(table)
        .into_iter()
        .filter(|row| crate::natives::wrapper_hash(pe, row.rva) == Some(row.hash))
        .filter(|row| fingerprint(pe, &row.ranges) == Some(row.fingerprint))
        .map(|row| (u64::from(row.rva), NativeModRef { arguments: row.arguments, uses: Arc::new(row.uses) }))
        .collect()
}

/// Install every row the executable confirms. Without the executable no native has a Mod/Ref summary.
pub fn install(symbols: &mut Symbols, pe: &PeImage) {
    symbols.native_modref = verified(pe, TABLE);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_table_parses_completely_and_rows_are_well_formed() {
        let lines = TABLE.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()).count();
        let rows = rows(TABLE);
        assert_eq!(rows.len(), lines, "every data line must parse");
        assert!(rows.len() > 100);
        for row in &rows {
            assert!(row.uses.iter().any(|u| matches!(u, Use::Bounded { lo, hi, .. } if hi > lo)), "{:08X}", row.rva);
            for use_ in &row.uses {
                if let Use::Bounded { lo, hi, reads, writes } = *use_ {
                    assert!(0 <= lo && lo <= hi && hi <= 1 << 16);
                    assert!((hi == lo) == !(reads || writes));
                }
            }
        }
    }

    #[test]
    fn malformed_rows_and_uses_are_rejected() {
        assert_eq!(parse_use("B:0:48:rw"), Some(Use::Bounded { lo: 0, hi: 48, reads: true, writes: true }));
        assert_eq!(parse_use("B:0:0:-"), Some(Use::Bounded { lo: 0, hi: 0, reads: false, writes: false }));
        for bad in ["", "B", "B:1:0:r", "B:-4:8:r", "B:0:8:x", "B:0:8:r:1", "u"] {
            assert_eq!(parse_use(bad), None, "{bad}");
        }
        let good = "04466C30\tA84D8DCE8C50DBB3\t3\tB:0:0:- B:0:0:- B:0:48:rw\t04466C30+59\t0123456789ABCDEF";
        assert!(parse_row(good).is_some());
        assert!(parse_row(&good.replace("\t3\t", "\t2\t")).is_none(), "argument count must match the uses");
        assert!(parse_row(&good.replace("04466C30+59", "")).is_none(), "a row without code ranges proves nothing");
    }

    /// Runs only where the executable is available (`SC_TEST_EXE`).
    #[test]
    fn rows_verify_against_the_executable_and_fail_on_any_changed_byte() {
        let Ok(exe) = std::env::var("SC_TEST_EXE") else {
            eprintln!("skipped: set SC_TEST_EXE");
            return;
        };
        let pe = PeImage::parse(std::fs::read(exe).unwrap()).unwrap();
        let all = rows(TABLE);
        let installed = verified(&pe, TABLE);
        assert_eq!(installed.len(), all.len(), "every row must verify against the executable it was generated from");
        let first = &all[0];
        let line = TABLE.lines().find(|line| line.starts_with(&format!("{:08X}\t", first.rva))).unwrap();
        let tampered = line.replace(&format!("{:016X}", first.fingerprint), &format!("{:016X}", first.fingerprint ^ 1));
        assert!(verified(&pe, &tampered).is_empty());
        let shifted =
            line.replacen(&format!("{:08X}+", first.ranges[0].0), &format!("{:08X}+", first.ranges[0].0 + 1), 1);
        assert!(verified(&pe, &shifted).is_empty());
    }
}
