//! RPF9 table of contents: decryption and the column-indexed member records.

use super::cipher::{Cipher, BLOCK};
use crate::error::{bail, Error, Result};
use crate::program::{read_u16, read_u32, read_u64};

pub const MAGIC: &[u8; 4] = b"9FPR";
const HEADER: usize = 0x40;
const MAX_TOC: u32 = 0x0800_0000;
/// CBC key used for the first pass over the table of contents.
const TOC_KEY: u32 = 0x1000_0001;
const TOC_IV: [u8; BLOCK] =
    [0xfa, 0x0e, 0xd6, 0x53, 0x4c, 0xad, 0x7a, 0xc1, 0x0e, 0xc6, 0x5f, 0xba, 0xae, 0xd6, 0x01, 0xd6];
const TOC_CODEC: u16 = 0x10;

/// Column kinds.
const STORAGE: u64 = 0x33f7_0dfa_f2c5_0989;
const RESOURCE: u64 = 0xba18_0afb_232d_1b4b;
const ALT_STORAGE: u64 = 0x4eaa_16dd_8299_95bc;
const CRYPTO: u64 = 0x2860_30a3_58a7_89fb;
const NAME64: u64 = 0x73bc_b72d_ce74_f11f;
const NAME32: u64 = 0xb707_6b62_45d3_5fb5;

/// Sizes and offsets are stored in 16-byte units.
const UNIT: u64 = 16;

pub fn align(value: usize, alignment: usize) -> usize {
    (value + alignment - 1) & alignment.wrapping_neg()
}

/// A key id, codec/family and IV, as stored in crypto descriptors.
pub struct Descriptor {
    pub key_id: u32,
    pub codec: u16,
    pub iv: [u8; BLOCK],
}

impl Descriptor {
    pub fn parse(data: &[u8], offset: usize) -> Result<Self> {
        let iv = data.get(offset + 6..offset + 6 + BLOCK).ok_or_else(|| Error::new("truncated crypto descriptor"))?;
        Ok(Descriptor {
            key_id: read_u32(data, offset)?,
            codec: read_u16(data, offset + 4)?,
            iv: iv.try_into().unwrap(),
        })
    }
}

/// Decrypt a table of contents. `read(offset, len)` reads from the archive's start.
pub fn decrypt(cipher: &Cipher, mut read: impl FnMut(usize, usize) -> Result<Vec<u8>>) -> Result<Vec<u8>> {
    let header = read(0, HEADER)?;
    if &header[..4] != MAGIC {
        bail!("not an RPF9 archive");
    }
    let (end, split) = (read_u32(&header, 4)?, read_u32(&header, 8)?);
    if !(HEADER as u32 <= split && split <= end && end <= MAX_TOC) {
        bail!("unsupported RPF9 header");
    }
    let (end, split) = (end as usize, split as usize);
    let mut toc = header;
    toc.extend(read(HEADER, end - HEADER)?);
    if toc.len() != end || toc[0x2e] != 9 || toc[0x2d] & 1 != 1 {
        bail!("truncated table of contents or unsupported format");
    }
    let format_count = read_u16(&toc, 0x1a)? as usize;
    let crypto_length = read_u32(&toc, 0x1c)? as usize;
    let crypto = HEADER + align(format_count * 8, 16);
    let pass_b = (crypto + crypto_length).checked_sub(read_u32(&toc, 0x30)? as usize);
    let Some(pass_b) = pass_b.filter(|&b| HEADER <= crypto && crypto <= b && b <= split) else {
        bail!("invalid table-of-contents section lengths");
    };

    // The game decrypts the first span as two consecutive calls on one CBC context.
    cipher.cbc_decrypt(TOC_KEY, &TOC_IV, &mut toc[HEADER..pass_b])?;
    let format_section = (0..format_count)
        .map(|i| Ok((read_u16(&toc, HEADER + i * 8)?, crypto + read_u32(&toc, HEADER + i * 8 + 4)? as usize)))
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .find(|&(kind, _)| kind == 1)
        .ok_or_else(|| Error::new("table of contents has no key descriptor"))?;
    let descriptor = Descriptor::parse(&toc, format_section.1)?;
    if descriptor.codec != TOC_CODEC {
        bail!("unsupported table-of-contents codec {:#x}", descriptor.codec);
    }
    cipher.cbc_decrypt(descriptor.key_id, &descriptor.iv, &mut toc[pass_b..split])?;
    cipher.cbc_decrypt(descriptor.key_id, &descriptor.iv, &mut toc[split..end])?;
    Ok(toc)
}

/// One archive member.
#[derive(Clone, Debug)]
pub struct Entry {
    pub index: usize,
    pub name64: Option<u64>,
    pub name32: Option<u32>,
    /// Offset from the start of the containing archive.
    pub offset: u64,
    pub stored: u64,
    pub size: u64,
    /// For resources: bytes of CPU-side (virtual) data, which precede the GPU-side data.
    pub virtual_size: u64,
    pub extension_id: u8,
    pub crypto: Option<Vec<u8>>,
    pub resource: bool,
}

impl Entry {
    pub fn identifier(&self) -> String {
        match (self.name64, self.name32) {
            (Some(name), _) => format!("{name:016x}"),
            (None, Some(name)) => format!("{name:08x}"),
            (None, None) => format!("entry-{}", self.index),
        }
    }
}

struct Column {
    index: usize,
    records: u32,
    relative: usize,
    width: usize,
}

struct Catalogue<'a> {
    toc: &'a [u8],
    count: usize,
    stride: usize,
    early_columns: usize,
    late_columns: usize,
    index_base: usize,
    record_base: usize,
    late_index_base: usize,
    late_record_base: usize,
    columns: Vec<(u64, Column)>,
}

impl<'a> Catalogue<'a> {
    fn parse(toc: &'a [u8]) -> Result<Self> {
        let column_count = read_u16(toc, 0x20)? as usize;
        let late_columns = read_u16(toc, 0x22)? as usize;
        let count = read_u32(toc, 0x24)? as usize;
        let stride = *toc.get(0x2c).ok_or_else(|| Error::new("truncated table of contents"))? as usize;
        if stride == 0 || late_columns > column_count {
            bail!("invalid catalogue layout");
        }
        let early_end = read_u32(toc, 8)? as usize;
        let directory = HEADER + align(read_u16(toc, 0x1a)? as usize * 8, 16) + read_u32(toc, 0x1c)? as usize;
        let early_columns = column_count - late_columns;
        let index_base = align(directory + column_count * 24, stride);
        let record_base = align(index_base + count * early_columns * stride, 8);
        let columns = (0..column_count)
            .map(|index| {
                let at = directory + index * 24;
                Ok((
                    read_u64(toc, at)?,
                    Column {
                        index,
                        records: read_u32(toc, at + 8)?,
                        relative: read_u32(toc, at + 12)? as usize,
                        width: read_u16(toc, at + 16)? as usize,
                    },
                ))
            })
            .collect::<Result<_>>()?;
        Ok(Catalogue {
            toc,
            count,
            stride,
            early_columns,
            late_columns,
            index_base,
            record_base,
            late_index_base: early_end,
            late_record_base: align(early_end + count * late_columns * stride, 8),
            columns,
        })
    }

    /// The `kind` attribute record of member `member`, if it has one.
    fn attribute(&self, member: usize, kind: u64) -> Result<Option<&'a [u8]>> {
        let Some((_, column)) = self.columns.iter().find(|(k, _)| *k == kind) else {
            return Ok(None);
        };
        let (index_base, columns, record_base, position) = if column.index < self.early_columns {
            (self.index_base, self.early_columns, self.record_base, column.index)
        } else {
            (self.late_index_base, self.late_columns, self.late_record_base, column.index - self.early_columns)
        };
        let at = index_base + (member * columns + position) * self.stride;
        let raw = self.toc.get(at..at + self.stride).ok_or_else(|| Error::new("catalogue index outside TOC"))?;
        let index = raw.iter().rev().fold(0u64, |acc, &b| (acc << 8) | u64::from(b));
        if index == (1u64 << (8 * self.stride.min(8))).wrapping_sub(1) {
            return Ok(None);
        }
        if index >= u64::from(column.records) {
            bail!("entry {member} column {kind:016x} index {index} outside {}", column.records);
        }
        let start = record_base + column.relative + index as usize * column.width;
        self.toc
            .get(start..start + column.width)
            .map(Some)
            .ok_or_else(|| Error::new(format!("entry {member} column {kind:016x} outside TOC")))
    }

    fn entry(&self, index: usize) -> Result<Entry> {
        let resource = self.attribute(index, RESOURCE)?;
        let mut virtual_size = 0;
        let (offset_units, size_units, size, extension_id) = if let Some(r) = resource {
            virtual_size = u64::from(read_u32(r, 0)? & 0x7fff_fff0);
            let size = virtual_size + u64::from(read_u32(r, 4)? & 0xffff_fff0);
            (u64::from(read_u32(r, 12)?), u64::from(read_u32(r, 8)?), size, r[16])
        } else if let Some(s) = self.attribute(index, STORAGE)? {
            const MASK40: u64 = (1 << 40) - 1;
            (read_u64(s, 0)? & MASK40, read_u64(s, 8)? & MASK40, read_u64(s, 16)? & ((1 << 44) - 1), s[5])
        } else if let Some(o) = self.attribute(index, ALT_STORAGE)? {
            (u64::from(read_u32(o, 4)?), u64::from(read_u32(o, 0)?), read_u64(o, 8)? & ((1 << 48) - 1), o[14])
        } else {
            bail!("entry {index} has no recognized storage record");
        };
        let name64 = self.attribute(index, NAME64)?.map(|b| b.iter().rev().fold(0u64, |a, &x| (a << 8) | u64::from(x)));
        let name32 = self.attribute(index, NAME32)?.map(|b| b.iter().rev().fold(0u32, |a, &x| (a << 8) | u32::from(x)));
        Ok(Entry {
            index,
            name64,
            name32,
            offset: offset_units * UNIT,
            stored: size_units * UNIT,
            size,
            virtual_size,
            extension_id,
            crypto: self.attribute(index, CRYPTO)?.map(<[u8]>::to_vec),
            resource: resource.is_some(),
        })
    }
}

/// Every member record in a decrypted table of contents.
pub fn entries(toc: &[u8]) -> Result<Vec<Entry>> {
    let catalogue = Catalogue::parse(toc)?;
    (0..catalogue.count).map(|index| catalogue.entry(index)).collect()
}
