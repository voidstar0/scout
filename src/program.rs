//! The v0x6F VM program resource: header, tables, code and constant pool.

use crate::error::{bail, Error, Result};
use crate::instruction::{self, Instruction};
use crate::op::SLOT_BYTES;

/// Version and signature words stored at header offset 0x18.
pub(crate) const SIGNATURE: [u32; 3] = [0x6f, 0xeadb_ce67, 0x5936_cab2];
pub(crate) const SIGNATURE_OFFSET: usize = 0x18;
pub(crate) const HEADER_SIZE: usize = 0x180;

/// `scrProgram` header field offsets (verified against `scrProgram::scrProgram` / `Init`).
#[allow(dead_code)]
pub(crate) mod field {
    pub const BLOCK_MAP: usize = 0x008;
    pub const IDENTIFIER: usize = 0x010;
    pub const REFCOUNT: usize = 0x014;
    pub const CONTENT_HASH: usize = 0x024;
    pub const TYPE_COUNT: usize = 0x028;
    pub const TYPE_CAPACITY: usize = 0x02c;
    pub const TYPE_TABLE: usize = 0x030;
    pub const ARRAY_INITS: usize = 0x098;
    pub const MAIN_PC: usize = 0x0bc;
    pub const SECONDARY_INIT_PC: usize = 0x0c0;
    pub const INIT_FLAGS: usize = 0x0c4;
    pub const EXPORT_COUNT: usize = 0x0c8;
    pub const ARRAY_INIT_COUNT: usize = 0x0cc;
    pub const CODE: usize = 0x0e8;
    pub const CONSTANTS: usize = 0x0f0;
    pub const CODE_SIZE: usize = 0x0f8;
    pub const CONSTANTS_SIZE: usize = 0x0fc;
    pub const EXPORTS: usize = 0x100;
    pub const SCRIPT_FLAGS: usize = 0x110;
    pub const GLOBALS_ALIGN: usize = 0x120;
    pub const GLOBALS_SIZE: usize = 0x124;
    pub const STATICS_SIZE: usize = 0x128;
    pub const STATICS_ALIGN: usize = 0x12c;
    pub const EXPORT_FLAGS: usize = 0x130;
    pub const IMPORT_CAPACITY: usize = 0x140;
    pub const IMPORT_COUNT: usize = 0x144;
    pub const IMPORTS: usize = 0x148;
    pub const GLOBAL_GC_BITMAP: usize = 0x160;
    pub const GLOBAL_GC_WORDS: usize = 0x16c;
}

/// Serialized `0x88`-byte type descriptor field offsets.
#[allow(dead_code)]
pub(crate) mod type_field {
    pub const GC_BITMAP: usize = 0x08;
    pub const NAME_HASH64: usize = 0x10;
    pub const NAME_HASH32: usize = 0x18;
    pub const FLAGS: usize = 0x6c;
    pub const SIZE: usize = 0x70;
}

pub(crate) const IMPORT_RECORD: usize = 24;
pub(crate) const EXPORT_RECORD: usize = 12;
pub(crate) const TYPE_RECORD: usize = 0x88;

/// Tag in the top nibble of a 32-bit header pointer that marks a payload-relative offset.
pub(crate) const PAYLOAD_POINTER_TAG: u64 = 5;
pub(crate) const PAYLOAD_POINTER_BASE: u64 = PAYLOAD_POINTER_TAG << 28;
pub(crate) const POINTER_OFFSET_MASK: u64 = 0x0fff_ffff;

/// Constant-pool layout of a `System.String` object.
pub(crate) mod string_object {
    pub const LENGTH: usize = 0x08;
    pub const FLAGS: usize = 0x14;
    pub const CHARS: usize = 0x28;
    pub const INDIRECT_FLAG: u8 = 4;
}

/// An import table record. Every field is decoded, though the lowering only needs some of them.
#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub struct Import {
    pub module_hash: u64,
    pub program_id: u32,
    pub global_base: u32,
    pub type_start: u32,
    pub type_end: u32,
}

impl Import {
    pub fn provides_type(&self, index: u64) -> bool {
        u64::from(self.type_start) <= index && index < u64::from(self.type_end)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Export {
    pub name: u32,
    pub pc: u32,
    pub flags: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeInfo {
    pub name: String,
    pub size: u64,
    pub flags: u64,
}

impl TypeInfo {
    /// Number of 8-byte stack slots a value of this type occupies.
    pub fn slots(&self) -> u64 {
        self.size.div_ceil(SLOT_BYTES)
    }
}

pub struct Program {
    data: Vec<u8>,
    pub identifier: u32,
    code: std::ops::Range<usize>,
    constants: std::ops::Range<usize>,
    pub imports: Vec<Import>,
    pub type_count: u32,
    pub type_offset: usize,
    pub exports: Vec<Export>,
}

/// Whether `data` starts with a v0x6F program header.
pub fn has_signature(data: &[u8]) -> bool {
    SIGNATURE.iter().enumerate().all(|(i, &word)| read_u32(data, SIGNATURE_OFFSET + 4 * i).is_ok_and(|v| v == word))
}

impl Program {
    pub fn parse(data: Vec<u8>) -> Result<Self> {
        if data.len() < HEADER_SIZE || !has_signature(&data) {
            bail!("Unsupported or truncated v0x6F script header");
        }
        let header = Header { data: &data };
        let identifier = header.u32(field::IDENTIFIER)?;
        let code = header.region(field::CODE, header.u32(field::CODE_SIZE)?.into())?;
        let constants = header.region(field::CONSTANTS, header.u32(field::CONSTANTS_SIZE)?.into())?;
        let imports = header.records(field::IMPORTS, field::IMPORT_COUNT, IMPORT_RECORD, |at| {
            Ok(Import {
                module_hash: read_u64(&data, at)?,
                program_id: read_u32(&data, at + 8)?,
                global_base: read_u32(&data, at + 12)?,
                type_start: read_u32(&data, at + 16)?,
                type_end: read_u32(&data, at + 20)?,
            })
        })?;
        let type_count = header.u32(field::TYPE_COUNT)?;
        let type_offset = header.pointer(field::TYPE_TABLE, u64::from(type_count) * TYPE_RECORD as u64)?;
        let exports = header.records(field::EXPORTS, field::EXPORT_COUNT, EXPORT_RECORD, |at| {
            Ok(Export { name: read_u32(&data, at)?, pc: read_u32(&data, at + 4)?, flags: read_u32(&data, at + 8)? })
        })?;
        Ok(Program { data, identifier, code, constants, imports, type_count, type_offset, exports })
    }

    /// Original payload, for bounds-checked analysis of optional VM metadata.
    pub fn data(&self) -> &[u8] {
        &self.data
    }

    /// Startup can lack an ENTER opcode and is distinct from the exported script entry.
    pub fn main_pc(&self) -> Option<u32> {
        let pc = read_u32(&self.data, field::MAIN_PC).ok()?;
        ((pc as usize) < self.code.len()).then_some(pc)
    }

    /// Byte size of the program's static data block (`field::STATICS_SIZE`). Opcodes `1C3..1CB`
    /// and `1F8` address it through `[program + 0x158]`; see `docs/vm-semantics.md`.
    pub fn statics_size(&self) -> u64 {
        read_u32(&self.data, field::STATICS_SIZE).map_or(0, u64::from)
    }

    pub fn code(&self) -> &[u8] {
        &self.data[self.code.clone()]
    }

    pub fn constants(&self) -> &[u8] {
        &self.data[self.constants.clone()]
    }

    /// The bytes copied by opcode `ARRAY_INIT` (`0x17C`) for a literal initializer descriptor.
    pub fn array_initializer(&self, index: u64) -> Option<&[u8]> {
        let descriptor = u64::from(u32::try_from(index).ok()?) * SLOT_BYTES;
        let table = Header { data: &self.data }.pointer(field::ARRAY_INITS, descriptor.checked_add(SLOT_BYTES)?).ok()?;
        let at = table.checked_add(usize::try_from(descriptor).ok()?)?;
        let offset = read_u32(&self.data, at).ok()? as usize;
        let bytes = read_u32(&self.data, at + 4).ok()? as usize;
        self.constants().get(offset..offset.checked_add(bytes)?)
    }

    pub fn data_offset(&self) -> usize {
        self.constants.start
    }

    pub fn instructions(&self) -> Result<Vec<Instruction>> {
        instruction::decode(self.code())
    }

    /// The program id that import slot `import` refers to; slot 0 is this program.
    pub fn import_provider(&self, import: u64) -> Option<u32> {
        match import {
            0 if !self.imports.is_empty() => Some(self.identifier),
            _ => self.imports.get(usize::try_from(import).ok()?).map(|imp| imp.program_id),
        }
    }

    /// Resolve an imported type index against `dependencies`, returning `(provider, local_index)`.
    pub fn imported_type<'a>(
        &self,
        index: u64,
        dependencies: &'a crate::symbols::Dependencies,
    ) -> Option<(&'a Program, u64)> {
        let import = self.imports.iter().skip(1).find(|imp| imp.provides_type(index))?;
        let provider = dependencies.get(&import.program_id)?;
        Some((provider.as_ref(), index - u64::from(import.type_start)))
    }

    /// The local type record at `index`.
    pub fn type_info(&self, index: u64) -> Option<TypeInfo> {
        if index >= u64::from(self.type_count) {
            return None;
        }
        let offset = self.type_offset + TYPE_RECORD * index as usize;
        let (name_hash, name_hash32) = self.type_identity(index)?;
        let name = crate::type_names::legacy_lookup(name_hash, name_hash32)
            .map(str::to_owned)
            .unwrap_or_else(|| format!("type_{name_hash:016X}"));
        let flags = read_u32(&self.data, offset + type_field::FLAGS).ok()?;
        let size = read_u16(&self.data, offset + type_field::SIZE).ok()?;
        Some(TypeInfo { name, size: size.into(), flags: flags.into() })
    }

    /// Both serialized hashes of a local descriptor.
    pub(crate) fn type_identity(&self, index: u64) -> Option<(u64, u32)> {
        if index >= u64::from(self.type_count) {
            return None;
        }
        let offset = self.type_offset + TYPE_RECORD * index as usize;
        Some((
            read_u64(&self.data, offset + type_field::NAME_HASH64).ok()?,
            read_u32(&self.data, offset + type_field::NAME_HASH32).ok()?,
        ))
    }

    /// The 64-bit name hash of the local type record at `index`: the type's cross-program identity.
    pub fn type_name_hash(&self, index: u64) -> Option<u64> {
        if index >= u64::from(self.type_count) {
            return None;
        }
        read_u64(&self.data, self.type_offset + TYPE_RECORD * index as usize + type_field::NAME_HASH64).ok()
    }

    /// Read the inline bytes of the `System.String` object loaded by opcode 0x034.
    pub fn string_literal(&self, offset: u64) -> Result<&[u8]> {
        let constants = self.constants();
        let chars = offset.checked_add(string_object::CHARS as u64);
        let Some(chars) = chars.filter(|&c| c < constants.len() as u64).map(|c| c as usize) else {
            bail!("String header at pool +{offset:#x} outside constant pool");
        };
        let offset = offset as usize;
        let length = read_u32(constants, offset + string_object::LENGTH)? as usize;
        if constants[offset + string_object::FLAGS] & string_object::INDIRECT_FLAG != 0 {
            bail!("String at pool +{offset:#x} uses indirect character storage");
        }
        let end = chars + length;
        if constants.get(end) != Some(&0) {
            bail!("String at pool +{offset:#x} lacks a terminator at its declared length");
        }
        Ok(&constants[chars..end])
    }
}

/// Bounds-checked access to header fields during parsing.
struct Header<'a> {
    data: &'a [u8],
}

impl Header<'_> {
    fn u32(&self, offset: usize) -> Result<u32> {
        read_u32(self.data, offset)
    }

    /// Resolve the tagged pointer at `field`, checking that `size` bytes fit behind it.
    fn pointer(&self, field: usize, size: u64) -> Result<usize> {
        let tag = read_u64(self.data, field)?;
        if tag == 0 && size == 0 {
            return Ok(0);
        }
        if tag >> 28 != PAYLOAD_POINTER_TAG {
            bail!("Unsupported pointer {tag:#x} at header +{field:#x}");
        }
        let offset = tag & POINTER_OFFSET_MASK;
        if offset + size > self.data.len() as u64 {
            bail!("Pointer at header +{field:#x} outside payload ({offset:#x}+{size:#x})");
        }
        Ok(offset as usize)
    }

    fn region(&self, field: usize, size: u64) -> Result<std::ops::Range<usize>> {
        let offset = self.pointer(field, size)?;
        if offset as u64 + size > self.data.len() as u64 {
            bail!("Payload span {offset:#x}+{size:#x} outside {:#x} bytes", self.data.len());
        }
        Ok(offset..offset + size as usize)
    }

    fn records<T>(
        &self,
        table: usize,
        count_field: usize,
        record_size: usize,
        read: impl Fn(usize) -> Result<T>,
    ) -> Result<Vec<T>> {
        let count = self.u32(count_field)? as usize;
        let base = self.pointer(table, (count * record_size) as u64)?;
        (0..count).map(|index| read(base + index * record_size)).collect()
    }
}

fn read_array<const N: usize>(data: &[u8], offset: usize) -> Result<[u8; N]> {
    offset
        .checked_add(N)
        .and_then(|end| data.get(offset..end))
        .map(|bytes| bytes.try_into().expect("slice has length N"))
        .ok_or_else(|| Error::new(format!("Read of {N} bytes at {offset:#x} outside {:#x} bytes", data.len())))
}

pub fn read_u16(data: &[u8], offset: usize) -> Result<u16> {
    read_array(data, offset).map(u16::from_le_bytes)
}

pub fn read_u32(data: &[u8], offset: usize) -> Result<u32> {
    read_array(data, offset).map(u32::from_le_bytes)
}

pub fn read_u64(data: &[u8], offset: usize) -> Result<u64> {
    read_array(data, offset).map(u64::from_le_bytes)
}
