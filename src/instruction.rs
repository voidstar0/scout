//! Instruction decoding for the v0x6F code segment.

use crate::error::{bail, Result};
use crate::opcodes;

/// Largest operand count any opcode uses; also the length of the operand mask.
pub const MAX_OPERANDS: usize = 16;

pub(crate) const OPERAND_MASK: [u8; MAX_OPERANDS] =
    [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2, 0x0d, 0x1c, 0x2f, 0x3e, 0x49, 0x58, 0x6b, 0x7a];

/// Multiplier that maps an encoded 16-bit opcode to its table index.
pub(crate) const OPCODE_MULTIPLIER: u16 = 0x3315;

/// Multiplier applied to each masked operand byte.
pub(crate) const OPERAND_MULTIPLIER: u8 = 0x6d;

/// Per-position operand decoding tables: `((byte ^ mask[position]) * 0x6d) & 0xff`.
const OPERAND_TRANSFORMS: [[u8; 256]; MAX_OPERANDS] = {
    let mut table = [[0u8; 256]; MAX_OPERANDS];
    let mut position = 0;
    while position < MAX_OPERANDS {
        let mut byte = 0;
        while byte < 256 {
            table[position][byte] = ((byte as u8) ^ OPERAND_MASK[position]).wrapping_mul(OPERAND_MULTIPLIER);
            byte += 1;
        }
        position += 1;
    }
    table
};

/// A decoded instruction with its plain operand bytes.
#[derive(Clone, Copy, Debug, Default)]
pub struct Instruction {
    pub pc: u32,
    pub opcode: u16,
    width: u8,
    operands: [u8; MAX_OPERANDS],
}

impl Instruction {
    pub fn operands(&self) -> &[u8] {
        &self.operands[..self.width as usize]
    }

    /// Unsigned little-endian value of up to `size` operand bytes starting at `offset`.
    ///
    /// Out-of-range bytes are ignored, so reads past the end yield zero.
    pub fn u(&self, offset: usize, size: usize) -> u64 {
        let operands = self.operands();
        let start = offset.min(operands.len());
        let end = offset.saturating_add(size).min(operands.len());
        little_endian(&operands[start..end])
    }

    /// Unsigned little-endian value of the operand bytes from `offset` to the end.
    pub fn u_from(&self, offset: usize) -> u64 {
        self.u(offset, usize::MAX)
    }

    /// Signed little-endian value of all operand bytes.
    pub fn s(&self) -> i64 {
        let len = self.operands().len().min(8);
        if len == 0 {
            return 0;
        }
        let unused_bits = 64 - 8 * len as u32;
        ((self.u_from(0) << unused_bits) as i64) >> unused_bits
    }

    /// Operand bytes as lowercase hex, joined by `separator`.
    pub fn hex(&self, separator: &str) -> String {
        let bytes: Vec<String> = self.operands().iter().map(|b| format!("{b:02x}")).collect();
        bytes.join(separator)
    }
}

/// Lowering never reads more than eight operand bytes as one value.
fn little_endian(bytes: &[u8]) -> u64 {
    bytes.iter().take(8).rev().fold(0, |acc, &b| (acc << 8) | u64::from(b))
}

/// Decode an entire code segment.
pub fn decode(code: &[u8]) -> Result<Vec<Instruction>> {
    let end = code.len();
    let mut instructions = Vec::with_capacity(end / 3);
    let mut pc = 0;
    while pc < end {
        if pc + 2 > end {
            bail!("Truncated opcode at PC {pc:#x}");
        }
        let raw = u16::from_le_bytes([code[pc], code[pc + 1]]);
        let opcode = raw.wrapping_mul(OPCODE_MULTIPLIER);
        let Some(info) = opcodes::info(opcode) else {
            bail!("Unknown opcode {raw:04x} ({opcode:#x}) at PC {pc:#x}");
        };
        let width = info.width as usize;
        let operands_start = pc + 2;
        if operands_start + width > end {
            bail!("Unknown or truncated operands for {opcode:#x} at PC {pc:#x}");
        }
        let mut operands = [0u8; MAX_OPERANDS];
        for (position, byte) in code[operands_start..operands_start + width].iter().enumerate() {
            operands[position] = OPERAND_TRANSFORMS[position][*byte as usize];
        }
        instructions.push(Instruction { pc: pc as u32, opcode, width: info.width, operands });
        pc = operands_start + width;
    }
    Ok(instructions)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn with_operands(bytes: &[u8]) -> Instruction {
        let mut operands = [0u8; MAX_OPERANDS];
        operands[..bytes.len()].copy_from_slice(bytes);
        Instruction { pc: 0, opcode: 0, width: bytes.len() as u8, operands }
    }

    #[test]
    fn reads_clamp_like_slices() {
        let ins = with_operands(&[0x34, 0x12, 0xff]);
        assert_eq!(ins.u(0, 2), 0x1234);
        assert_eq!(ins.u(2, 4), 0xff);
        assert_eq!(ins.u(5, 1), 0);
        assert_eq!(ins.u_from(1), 0xff12);
        assert_eq!(ins.s(), -0xedcc);
    }

    #[test]
    fn empty_operands_read_as_zero() {
        let ins = with_operands(&[]);
        assert_eq!(ins.u_from(0), 0);
        assert_eq!(ins.s(), 0);
    }
}
