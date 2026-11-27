//! Just enough of the PE format to read bytes at virtual addresses of the game executable.

use crate::error::{bail, Error, Result};
use crate::program::{read_u16, read_u32, read_u64};

struct Section {
    virtual_address: u32,
    virtual_size: u32,
    raw_offset: u32,
    raw_size: u32,
}

pub struct PeImage {
    data: Vec<u8>,
    pub image_base: u64,
    sections: Vec<Section>,
}

impl PeImage {
    pub fn parse(data: Vec<u8>) -> Result<Self> {
        if data.get(..2) != Some(b"MZ") {
            bail!("not a PE image (missing MZ header)");
        }
        let pe = read_u32(&data, 0x3c)? as usize;
        if data.get(pe..pe + 4) != Some(b"PE\0\0") {
            bail!("not a PE image (missing PE signature)");
        }
        let coff = pe + 4;
        let section_count = read_u16(&data, coff + 2)? as usize;
        let optional_size = read_u16(&data, coff + 16)? as usize;
        let optional = coff + 20;
        if read_u16(&data, optional)? != 0x20b {
            bail!("only PE32+ images are supported");
        }
        let image_base = read_u64(&data, optional + 24)?;
        let table = optional + optional_size;
        let sections = (0..section_count)
            .map(|i| {
                let at = table + i * 40;
                Ok(Section {
                    virtual_size: read_u32(&data, at + 8)?,
                    virtual_address: read_u32(&data, at + 12)?,
                    raw_size: read_u32(&data, at + 16)?,
                    raw_offset: read_u32(&data, at + 20)?,
                })
            })
            .collect::<Result<_>>()?;
        Ok(PeImage { data, image_base, sections })
    }

    /// `len` bytes at relative virtual address `rva`, which must lie in a section's file data.
    pub fn bytes(&self, rva: u32, len: usize) -> Result<&[u8]> {
        let end = u64::from(rva) + len as u64;
        let section = self.sections.iter().find(|s| {
            let size = s.virtual_size.max(s.raw_size);
            s.virtual_address <= rva && end <= u64::from(s.virtual_address) + u64::from(size)
        });
        let Some(section) = section else {
            bail!("RVA {rva:#x}+{len:#x} is outside every section");
        };
        let offset = rva - section.virtual_address;
        if u64::from(offset) + len as u64 > u64::from(section.raw_size) {
            bail!("RVA {rva:#x}+{len:#x} lies in uninitialised section data");
        }
        let start = section.raw_offset as usize + offset as usize;
        self.data
            .get(start..start + len)
            .ok_or_else(|| Error::new(format!("RVA {rva:#x}+{len:#x} is outside the file")))
    }

    /// Convert a virtual address to an RVA.
    pub fn rva(&self, address: u64) -> Result<u32> {
        address
            .checked_sub(self.image_base)
            .and_then(|rva| u32::try_from(rva).ok())
            .ok_or_else(|| Error::new(format!("address {address:#x} is outside the image")))
    }
}
