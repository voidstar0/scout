//! Native port of the executable's archive block cipher.
//!
//! Both block routines (one used for CBC table-of-contents decryption, one for the CTR keystream
//! over member data) have the same AES-like shape:
//!
//! 1. each input byte goes through a per-position byte table (static, in the executable) and the
//!    bytes are packed into four big-endian words, then XORed with four key words;
//! 2. thirteen rounds, each combining four lookups into sixteen static 256-entry `u32` tables
//!    (indexed by `4 * source word + byte position`) with four round-key words;
//! 3. each output byte goes through a per-position byte table taken from the key blob.
//!
//! The routines differ only in their static tables and in the direction bytes are rotated
//! between words. Key blobs come from a registry in the executable.

use std::collections::HashMap;

use super::pe::PeImage;
use crate::error::{bail, Error, Result};
use crate::program::{read_u32, read_u64};

pub const BLOCK: usize = 16;
const ROUNDS: usize = 13;

/// Registry of key records: (id << 32 | kind, address, length), 24 of them.
const KEY_REGISTRY_RVA: u32 = 0x066e_5900;
const KEY_REGISTRY_ENTRIES: usize = 24;
const KEY_KIND: u64 = 0x0200_0000;
const KEY_BLOB_LEN: usize = 0x10f4;
const CBC_KEY_MAGIC: [u8; 4] = [0x8e, 0x9b, 0x3b, 0x4e];
const CTR_KEY_MAGIC: [u8; 4] = [0x5d, 0xce, 0x18, 0x27];

/// Offsets within a key blob (after its 4-byte magic).
const ROUND_KEYS_LEN: usize = 4 * (ROUNDS + 1);
const OUTPUT_TABLES: usize = 0xf0;

/// Static tables of one block routine.
struct RoutineTables {
    input_rva: u32,
    rounds_rva: u32,
    /// Word offset of the source of byte position `p` for output word `j`: `j + shift * p`.
    shift: isize,
}

/// The routine used for CBC (table of contents) decryption.
const CBC_ROUTINE: RoutineTables = RoutineTables { input_rva: 0x0603_6f30, rounds_rva: 0x0603_7f30, shift: -1 };
/// The routine used to produce the CTR keystream for member data.
const CTR_ROUTINE: RoutineTables = RoutineTables { input_rva: 0x0604_0f30, rounds_rva: 0x0604_1f30, shift: 1 };

struct Routine {
    input: [[u8; 256]; BLOCK],
    rounds: Box<[[u32; 256]; BLOCK]>,
    shift: isize,
}

impl Routine {
    fn load(pe: &PeImage, tables: &RoutineTables) -> Result<Self> {
        let mut input = [[0u8; 256]; BLOCK];
        for (i, table) in input.iter_mut().enumerate() {
            table.copy_from_slice(pe.bytes(tables.input_rva + (i as u32) * 0x100, 256)?);
        }
        let mut rounds = Box::new([[0u32; 256]; BLOCK]);
        for (i, table) in rounds.iter_mut().enumerate() {
            let raw = pe.bytes(tables.rounds_rva + (i as u32) * 0x400, 0x400)?;
            for (entry, bytes) in table.iter_mut().zip(raw.chunks_exact(4)) {
                *entry = u32::from_le_bytes(bytes.try_into().unwrap());
            }
        }
        Ok(Routine { input, rounds, shift: tables.shift })
    }

    /// Index of the word that byte position `position` of output word `word` comes from.
    fn source(&self, word: usize, position: usize) -> usize {
        (word as isize + self.shift * position as isize).rem_euclid(4) as usize
    }

    fn apply(&self, key: &Key, block: &[u8; BLOCK]) -> [u8; BLOCK] {
        let mut state = [0u32; 4];
        for (j, word) in state.iter_mut().enumerate() {
            let bytes: [u8; 4] = std::array::from_fn(|p| self.input[4 * j + p][block[4 * j + p] as usize]);
            *word = u32::from_be_bytes(bytes) ^ key.round_keys[j];
        }
        for round in 0..ROUNDS {
            let round_key = &key.round_keys[4 * (round + 1)..];
            state = std::array::from_fn(|j| {
                (0..4).fold(round_key[j], |acc, p| {
                    let source = self.source(j, p);
                    acc ^ self.rounds[4 * source + p][byte(state[source], p)]
                })
            });
        }
        std::array::from_fn(|i| {
            let (j, p) = (i / 4, i % 4);
            key.output[i][byte(state[self.source(j, p)], p)]
        })
    }
}

/// Byte `position` of a word, counting from the most significant.
fn byte(word: u32, position: usize) -> usize {
    (word >> (24 - 8 * position)) as usize & 0xff
}

struct Key {
    round_keys: [u32; ROUND_KEYS_LEN],
    output: Box<[[u8; 256]; BLOCK]>,
}

impl Key {
    fn parse(blob: &[u8]) -> Result<Self> {
        let material = &blob[4..];
        let mut round_keys = [0u32; ROUND_KEYS_LEN];
        for (i, word) in round_keys.iter_mut().enumerate() {
            *word = read_u32(material, 4 * i)?;
        }
        let mut output = Box::new([[0u8; 256]; BLOCK]);
        for (i, table) in output.iter_mut().enumerate() {
            let start = OUTPUT_TABLES + i * 0x100;
            table.copy_from_slice(&material[start..start + 0x100]);
        }
        Ok(Key { round_keys, output })
    }
}

/// The archive cipher: both routines and every key in the executable's registry.
pub struct Cipher {
    cbc: Routine,
    ctr: Routine,
    cbc_keys: HashMap<u32, Key>,
    ctr_keys: HashMap<u32, Key>,
}

impl Cipher {
    pub fn from_executable(pe: &PeImage) -> Result<Self> {
        let mut cbc_keys = HashMap::new();
        let mut ctr_keys = HashMap::new();
        let registry = pe.bytes(KEY_REGISTRY_RVA, KEY_REGISTRY_ENTRIES * 24)?;
        for record in registry.chunks_exact(24) {
            let (tag, address, length) = (read_u64(record, 0)?, read_u64(record, 8)?, read_u64(record, 16)?);
            if tag & 0xffff_ffff != KEY_KIND || length != KEY_BLOB_LEN as u64 {
                continue;
            }
            let blob = pe.bytes(pe.rva(address)?, KEY_BLOB_LEN)?;
            let id = (tag >> 32) as u32;
            match blob[..4].try_into().unwrap() {
                CBC_KEY_MAGIC => cbc_keys.insert(id, Key::parse(blob)?),
                CTR_KEY_MAGIC => ctr_keys.insert(id, Key::parse(blob)?),
                _ => None,
            };
        }
        if cbc_keys.is_empty() || ctr_keys.is_empty() {
            bail!("no archive keys found in the executable's key registry");
        }
        Ok(Cipher { cbc: Routine::load(pe, &CBC_ROUTINE)?, ctr: Routine::load(pe, &CTR_ROUTINE)?, cbc_keys, ctr_keys })
    }

    fn key(keys: &HashMap<u32, Key>, id: u32) -> Result<&Key> {
        keys.get(&id).ok_or_else(|| Error::new(format!("unknown archive key {id:#x}")))
    }

    /// CBC-decrypt `data` in place.
    pub fn cbc_decrypt(&self, key_id: u32, iv: &[u8; BLOCK], data: &mut [u8]) -> Result<()> {
        if !data.len().is_multiple_of(BLOCK) {
            bail!("CBC data length {:#x} is not a multiple of the block size", data.len());
        }
        let key = Self::key(&self.cbc_keys, key_id)?;
        let mut previous = *iv;
        for chunk in data.chunks_exact_mut(BLOCK) {
            let cipher_block: [u8; BLOCK] = chunk.try_into().unwrap();
            let plain = self.cbc.apply(key, &cipher_block);
            for (out, (p, v)) in chunk.iter_mut().zip(plain.iter().zip(previous)) {
                *out = p ^ v;
            }
            previous = cipher_block;
        }
        Ok(())
    }

    /// XOR the CTR keystream (counter = big-endian `iv` + block index) over `data[range]`.
    pub fn ctr_apply(&self, key_id: u32, iv: &[u8; BLOCK], data: &mut [u8], begin: usize, end: usize) -> Result<()> {
        if !begin.is_multiple_of(BLOCK) {
            bail!("unaligned CTR stripe start {begin:#x}");
        }
        let key = Self::key(&self.ctr_keys, key_id)?;
        let initial = u128::from_be_bytes(*iv);
        let end = end.min(data.len());
        let mut position = begin;
        while position < end {
            let counter = initial.wrapping_add((position / BLOCK) as u128).to_be_bytes();
            let stream = self.ctr.apply(key, &counter);
            let len = BLOCK.min(end - position);
            for (byte, k) in data[position..position + len].iter_mut().zip(stream) {
                *byte ^= k;
            }
            position += BLOCK;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Check the port against block outputs recorded from emulating the executable's routines.
    /// Runs only where the executable and recorded vectors are present.
    #[test]
    fn matches_emulated_routines() {
        let (Ok(exe), Ok(vectors)) = (std::env::var("SC_TEST_EXE"), std::env::var("SC_TEST_CIPHER_VECTORS")) else {
            eprintln!("skipped: set SC_TEST_EXE and SC_TEST_CIPHER_VECTORS");
            return;
        };
        let pe = PeImage::parse(std::fs::read(exe).unwrap()).unwrap();
        let cipher = Cipher::from_executable(&pe).unwrap();
        let vectors: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(vectors).unwrap()).unwrap();
        let hex = |value: &serde_json::Value| -> Vec<u8> {
            let text = value.as_str().unwrap();
            (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect()
        };
        let mut checked = 0;
        for (kind, routine, keys) in [("cbc", &cipher.cbc, &cipher.cbc_keys), ("ctr", &cipher.ctr, &cipher.ctr_keys)] {
            for vector in vectors[kind].as_array().unwrap() {
                let key = &keys[&(vector["key"].as_u64().unwrap() as u32)];
                let input: [u8; BLOCK] = hex(&vector["in"]).try_into().unwrap();
                assert_eq!(routine.apply(key, &input).to_vec(), hex(&vector["out"]), "{kind} block mismatch");
                checked += 1;
            }
        }
        assert_eq!(checked, 54);
    }
}
