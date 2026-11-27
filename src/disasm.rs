//! Lossless instruction listing: PC, opcode, decoded operands and handler RVA.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::io::Write;

use crate::analysis;
use crate::error::{bail, Result};
use crate::instruction::Instruction;
use crate::names::HashNames;
use crate::op;
use crate::opcodes;
use crate::program::Program;
use crate::text::{bytes_literal, hex_list};

pub fn disassemble(
    program: &Program,
    instructions: &[Instruction],
    out: &mut dyn Write,
    functions: Option<&HashSet<u64>>,
    names: &HashNames,
) -> Result<()> {
    let mut starts = analysis::entry_points(program, instructions);
    if let Some(first) = instructions.first() {
        starts.insert(first.pc);
    }
    if let Some(functions) = functions {
        let mut missing: Vec<u64> = functions
            .iter()
            .copied()
            .filter(|&pc| u32::try_from(pc).map_or(true, |pc| !starts.contains(&pc)))
            .collect();
        if !missing.is_empty() {
            missing.sort_unstable();
            bail!("Requested PCs are not function entries: {}", hex_list(&missing));
        }
    }
    for body in analysis::bodies(instructions, &starts) {
        if functions.is_some_and(|f| !f.contains(&u64::from(body[0].pc))) {
            continue;
        }
        let mut text = String::new();
        for ins in body {
            write_line(&mut text, program, names, ins);
        }
        out.write_all(text.as_bytes())?;
    }
    Ok(())
}

fn write_line(text: &mut String, program: &Program, names: &HashNames, ins: &Instruction) {
    let handler = opcodes::info(ins.opcode).map_or(0, |info| info.handler);
    let _ = write!(text, "{:06X} {:03X} {:47} sub_{handler:07X}", ins.pc, ins.opcode, ins.hex(" "));
    let hashes: Vec<&str> = match ins.opcode {
        0x2e | 0x2f => names.get(ins.u_from(0) as u32).into_iter().collect(),
        0x32 => (0..4).filter_map(|i| names.get(ins.u(4 * i, 4) as u32)).collect(),
        _ => Vec::new(),
    };
    if !hashes.is_empty() {
        let _ = write!(text, "  // {}", hashes.join(", "));
    }
    if ins.opcode == op::PUSH_STRING {
        let offset = ins.u_from(0);
        let _ = match program.string_literal(offset) {
            Ok(literal) => write!(text, "  // pool +{offset:#x}: {}", bytes_literal(literal)),
            Err(error) => write!(text, "  // {error}"),
        };
    }
    text.push('\n');
}
