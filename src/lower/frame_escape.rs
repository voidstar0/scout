//! Separate scalar locals from a frame whose only exposed addresses have proven byte access ranges.
//!
//! The backing array and every observed cell remain intact. Unknown pointer uses, physical-stack
//! spills, by-reference exposure, dynamic extents and unresolved instructions preserve the frame.
use std::collections::{HashMap, HashSet};
use std::ops::Range;

#[derive(Clone)]
struct Call {
    name: String,
    range: Range<usize>,
    arguments: Vec<Range<usize>>,
}

#[derive(Clone)]
struct Alias {
    line: usize,
    name: String,
    name_range: Range<usize>,
    value_range: Range<usize>,
    offset: u64,
}

fn tokens(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b[i..].starts_with(b"//") {
            break;
        }
        if b[i..].starts_with(b"/*") {
            i += 2;
            while i < b.len() && !b[i..].starts_with(b"*/") {
                i += 1;
            }
            i = (i + 2).min(b.len());
            continue;
        }
        let start = i;
        if matches!(b[i], b'"' | b'\'') {
            let quote = b[i];
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i] == quote {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else if b[i].is_ascii_alphanumeric() || matches!(b[i], b'_' | b'@') {
            i += 1;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else {
            i += 1;
        }
        spans.push(start..i);
    }
    spans
}

fn member(text: &str, range: &Range<usize>) -> bool {
    text[..range.start].trim_end().ends_with(['.', '@'])
}

fn identifier(text: &str) -> bool {
    !text.is_empty()
        && (text.as_bytes()[0].is_ascii_alphabetic() || text.starts_with('_'))
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn number(text: &str) -> Option<u64> {
    let text = text.trim().trim_end_matches(['u', 'U', 'l', 'L']);
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}

fn calls(text: &str) -> Vec<Call> {
    let t = tokens(text);
    let mut result = Vec::new();
    for i in 0..t.len().saturating_sub(1) {
        if !identifier(&text[t[i].clone()]) || &text[t[i + 1].clone()] != "(" {
            continue;
        }
        let mut start = i;
        while start >= 2 && &text[t[start - 1].clone()] == "." && identifier(&text[t[start - 2].clone()]) {
            start -= 2;
        }
        let name: String = t[start..=i].iter().map(|r| &text[r.clone()]).collect();
        let mut depth = vec![")"];
        let mut args = Vec::new();
        let mut begin = t[i + 1].end;
        for span in &t[i + 2..] {
            match &text[span.clone()] {
                "(" => depth.push(")"),
                "[" => depth.push("]"),
                "{" => depth.push("}"),
                ")" | "]" | "}" => {
                    if depth.pop() != Some(&text[span.clone()]) {
                        break;
                    }
                    if depth.is_empty() {
                        if !text[begin..span.start].trim().is_empty() {
                            args.push(begin..span.start);
                        }
                        result.push(Call { name, range: t[start].start..span.end, arguments: args });
                        break;
                    }
                }
                "," if depth.len() == 1 => {
                    args.push(begin..span.start);
                    begin = span.end;
                }
                _ => {}
            }
        }
    }
    result
}

fn trim_range(text: &str, range: Range<usize>) -> Range<usize> {
    let s = &text[range.clone()];
    let start = range.start + s.len() - s.trim_start().len();
    let end = range.end - (s.len() - s.trim_end().len());
    start..end
}

fn address(text: &str, range: Range<usize>, aliases: &HashMap<String, Alias>) -> Option<u64> {
    let range = trim_range(text, range);
    let expression = &text[range.clone()];
    if let Some(alias) = aliases.get(expression) {
        return Some(alias.offset);
    }
    let call = calls(expression).into_iter().find(|c| c.range == (0..expression.len()))?;
    match (call.name.as_str(), call.arguments.as_slice()) {
        ("Vm.Address", [array, index]) if expression[array.clone()].trim() == "locals" => {
            number(&expression[index.clone()])?.checked_mul(8)
        }
        ("byte_offset", [base, offset]) => {
            address(expression, base.clone(), aliases)?.checked_add(number(&expression[offset.clone()])?)
        }
        _ => None,
    }
}

fn alias_candidate(line: usize, text: &str, aliases: &HashMap<String, Alias>) -> Option<Alias> {
    let spans = tokens(text);
    if spans.len() < 5
        || &text[spans[0].clone()] != "VmValue"
        || &text[spans[2].clone()] != "="
        || &text[spans.last()?.clone()] != ";"
    {
        return None;
    }
    let name = &text[spans[1].clone()];
    if !(name.starts_with("v_") || name.starts_with("stack_")) || !identifier(name) {
        return None;
    }
    let value_range = spans[2].end..spans.last()?.start;
    let offset = address(text, value_range.clone(), aliases)?;
    Some(Alias { line, name: name.into(), name_range: spans[1].clone(), value_range, offset })
}

fn width(kind: &str) -> Option<u64> {
    match kind {
        "i8" | "u8" => Some(1),
        "i16" | "u16" => Some(2),
        "i32" | "u32" | "f32" => Some(4),
        "i64" | "u64" | "f64" | "ref" => Some(8),
        _ => None,
    }
}

fn observe(observed: &mut [bool], offset: u64, count: u64) -> Option<()> {
    let end = offset.checked_add(count)?;
    if end > (observed.len() as u64).checked_mul(8)? {
        return None;
    }
    if count != 0 {
        for slot in offset / 8..end.div_ceil(8) {
            observed[slot as usize] = true;
        }
    }
    Some(())
}

fn scalarize(lines: &[String]) -> Option<Vec<String>> {
    if lines.iter().any(|l| l.trim_start().starts_with("Unresolved(")) {
        return None;
    }
    let declarations: Vec<_> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, l)| {
            let count = l.trim().strip_prefix("VmValue[] locals = new VmValue[")?.strip_suffix("];")?;
            Some((i, number(count)?))
        })
        .collect();
    let [(array_line, count)] = declarations.as_slice() else {
        return None;
    };
    let count = usize::try_from(*count).ok().filter(|&n| n <= 1_048_576)?;
    let mut ref_lines = HashMap::<usize, usize>::new();
    for (i, line) in lines.iter().enumerate() {
        let Some(rest) = line.trim().strip_prefix("ref VmValue local_") else {
            continue;
        };
        let (index, rhs) = rest.split_once(" = ref locals[")?;
        let index = usize::try_from(number(index)?).ok()?;
        if index >= count || rhs.strip_suffix("];")? != index.to_string() || ref_lines.insert(index, i).is_some() {
            return None;
        }
    }
    if ref_lines.len() != count {
        return None;
    }
    let ignored: HashSet<_> = ref_lines.values().copied().chain([*array_line]).collect();
    let mut aliases = HashMap::<String, Alias>::new();
    for _ in 0..lines.len() {
        let mut changed = false;
        for (i, line) in lines.iter().enumerate() {
            if let Some(alias) = alias_candidate(i, line, &aliases) {
                if let Some(old) = aliases.get(&alias.name) {
                    if old.line != i || old.offset != alias.offset {
                        return None;
                    }
                } else {
                    aliases.insert(alias.name.clone(), alias);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut observed = vec![false; count];
    let mut indexed = Vec::<Vec<(Range<usize>, usize)>>::new();
    for (line_index, line) in lines.iter().enumerate() {
        let spans = tokens(line);
        let mut covered = Vec::<Range<usize>>::new();
        let mut indices = Vec::new();
        if ignored.contains(&line_index) {
            indexed.push(indices);
            continue;
        }
        // Parenthesized ref/out expressions and __makeref can expose a cell without a direct
        // Vm.Address call. They are outside the bounded byte-access proof.
        let by_reference = spans.iter().any(|r| matches!(&line[r.clone()], "ref" | "out" | "in" | "__makeref"));
        if let Some(alias) = aliases.values().find(|a| a.line == line_index) {
            covered.push(alias.name_range.clone());
            covered.push(alias.value_range.clone());
        }
        for call in calls(line) {
            let arg = |i: usize| call.arguments.get(i).cloned();
            if let Some(kind) = call.name.strip_prefix("load_").or_else(|| call.name.strip_prefix("store_")) {
                let store = call.name.starts_with("store_");
                if call.arguments.len() != if store { 3 } else { 2 } {
                    continue;
                }
                if let (Some(bytes), Some(base)) = (width(kind), address(line, arg(0)?, &aliases)) {
                    let offset = base.checked_add(number(&line[arg(1)?])?)?;
                    observe(&mut observed, offset, bytes)?;
                    covered.push(arg(0)?);
                }
            } else if call.name == "Vm.Intrinsic" {
                match call.arguments.len() {
                    4 if line[arg(0)?].trim() == "\"clear_bytes\"" && line[arg(1)?].trim() == "0" => {
                        if let Some(base) = address(line, arg(2)?, &aliases) {
                            observe(&mut observed, base, number(&line[arg(3)?])?)?;
                            covered.push(arg(2)?);
                        }
                    }
                    5 if line[arg(0)?].trim() == "\"copy_bytes\"" && line[arg(1)?].trim() == "0" => {
                        for i in [2, 3] {
                            if let Some(base) = address(line, arg(i)?, &aliases) {
                                observe(&mut observed, base, number(&line[arg(4)?])?)?;
                                covered.push(arg(i)?);
                            }
                        }
                    }
                    _ => {}
                }
            } else if call.name == "Array.Clear" && call.arguments.len() == 3 && line[arg(0)?].trim() == "locals" {
                observe(
                    &mut observed,
                    number(&line[arg(1)?])?.checked_mul(8)?,
                    number(&line[arg(2)?])?.checked_mul(8)?,
                )?;
                covered.push(arg(0)?);
            } else if call.name == "Array.Copy" && call.arguments.len() == 5 {
                for i in [0, 2] {
                    if line[arg(i)?].trim() == "locals" {
                        observe(
                            &mut observed,
                            number(&line[arg(i + 1)?])?.checked_mul(8)?,
                            number(&line[arg(4)?])?.checked_mul(8)?,
                        )?;
                        covered.push(arg(i)?);
                    }
                }
            }
        }
        for (index, span) in spans.iter().enumerate() {
            let token = &line[span.clone()];
            if member(line, span) {
                continue;
            }
            let previous = index.checked_sub(1).map(|i| &line[spans[i].clone()]).unwrap_or("");
            let next = spans.get(index + 1).map(|r| &line[r.clone()]).unwrap_or("");
            if token.starts_with("local_") && (by_reference || previous == "&" || matches!(next, "." | "[")) {
                return None;
            }
            if token != "locals" && !aliases.contains_key(token) {
                continue;
            }
            if covered.iter().any(|r| r.start <= span.start && span.end <= r.end) {
                // Definition LHS is permitted; all other alias uses must follow that immutable definition.
                if let Some(alias) = aliases.get(token) {
                    if alias.line > line_index {
                        return None;
                    }
                }
                continue;
            }
            if token == "locals" && !matches!(previous, "ref" | "out" | "in") {
                if by_reference || previous == "&" {
                    return None;
                }
                if let (Some(open), Some(value), Some(close)) =
                    (spans.get(index + 1), spans.get(index + 2), spans.get(index + 3))
                {
                    if &line[open.clone()] == "[" && &line[close.clone()] == "]" {
                        if spans.get(index + 4).is_some_and(|r| matches!(&line[r.clone()], "." | "[")) {
                            return None;
                        }
                        let slot = usize::try_from(number(&line[value.clone()])?).ok()?;
                        if slot >= count {
                            return None;
                        }
                        indices.push((span.start..close.end, slot));
                        continue;
                    }
                }
            }
            return None; // A pointer/frame value escapes its known consumer, including stack spills.
        }
        indexed.push(indices);
    }
    let mut output = lines.to_vec();
    for (slot, line) in ref_lines {
        if !observed[slot] {
            let indent = &lines[line][..lines[line].len() - lines[line].trim_start().len()];
            output[line] = format!("{indent}VmValue local_{slot} = default;");
        }
    }
    for (line, indices) in output.iter_mut().zip(indexed) {
        for (range, slot) in indices.into_iter().rev() {
            if !observed[slot] {
                line.replace_range(range, &format!("local_{slot}"));
            }
        }
    }
    Some(output)
}

/// Run after stack-slot recovery, before CFG copy propagation. All-or-nothing proof failure retains
/// the original function; successful proof separates only cells outside every observed Mod/Ref range.
pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    scalarize(&lines).unwrap_or(lines)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(count: usize, body: &str) -> String {
        let mut s = format!("VmValue[] locals = new VmValue[{count}];\n");
        for i in 0..count {
            s.push_str(&format!("ref VmValue local_{i} = ref locals[{i}];\n"));
        }
        s.push_str(body);
        s
    }
    fn run(text: &str) -> String {
        recover(text.lines().map(str::to_owned).collect()).join("\n")
    }
    #[test]
    fn direct_and_aliased_accesses_preserve_partial_and_cross_slot_modref() {
        let code = source(5,"locals[0] = 17;\nVmValue v_1 = Vm.Address(locals, 1);\nVmValue v_2 = byte_offset(v_1, 7);\nstore_i16(v_2, 0, 123);\nVmValue v_3 = load_i32(Vm.Address(locals, 4), 0);\nreturn locals[0];");
        let out = run(&code);
        for i in [0, 3] {
            assert!(out.contains(&format!("VmValue local_{i} = default;")), "{out}");
        }
        for i in [1, 2, 4] {
            assert!(out.contains(&format!("ref VmValue local_{i} = ref locals[{i}];")), "{out}");
        }
        assert!(out.contains("local_0 = 17;"));
        assert!(out.contains("return local_0;"));
    }
    #[test]
    fn copies_and_clears_cover_exact_bytes_and_keep_reference_barriers() {
        let code=source(6,"locals[0] = 8;\nVm.Intrinsic(\"clear_bytes\", 0, Vm.Address(locals, 1), 9);\nVm.Intrinsic(\"copy_bytes\", 0, Vm.Address(locals, 4), Vm.Address(locals, 1), 8);\nstore_ref(Vm.Address(locals, 3), 0, locals[0]);\nreturn locals[5];");
        let out = run(&code);
        for i in [1, 2, 3, 4] {
            assert!(out.contains(&format!("ref VmValue local_{i}")), "{out}");
        }
        assert!(out.contains("store_ref(Vm.Address(locals, 3), 0, local_0);"));
        assert!(out.contains("return local_5;"));
        let out =
            run(&source(5, "Array.Clear(locals, 1, 2);\nArray.Copy(locals, 0, locals, 3, 1);\nreturn locals[4];"));
        assert!(out.contains("VmValue local_4 = default;"));
        for i in 0..4 {
            assert!(out.contains(&format!("ref VmValue local_{i}")));
        }
    }
    #[test]
    fn unknown_pointer_uses_escapes_and_dynamic_modref_refuse_the_whole_function() {
        for body in [
            "Native(Vm.Address(locals, 1));",
            "VmValue v_1 = Vm.Address(locals, 1);\nstack[0] = v_1;",
            "VmValue v_1 = Vm.Address(locals, 1);\nslot_0 = v_1;",
            "VmValue v_1 = Vm.Address(locals, 1);\nreturn v_1;",
            "VmValue v_1 = Vm.Address(locals, 1);\nstore_ref(other,0,v_1);",
            "store_i32(Vm.Address(locals, 1), arg0, 4);",
            "Vm.Intrinsic(\"clear_bytes\",0,Vm.Address(locals,1),arg0);",
            "Native(locals);",
            "Native(ref local_0);",
            "Native(ref (locals[0]));",
            "Native(__makeref(local_0));",
            "Native(&local_0);",
            "local_0 = ref local_1;",
            "local_0.Escape();",
            "locals[0].Escape();",
            "ref VmValue alias = ref locals[0];",
            "return locals[arg0];",
            "VmValue v_1 = Vm.Address(locals, 1);\nv_1 = Other();\nstore_i32(v_1,0,4);",
            "Unresolved(1);",
            "store_i64(Vm.Address(locals, 2), 4, 1);",
        ] {
            let code = source(3, body);
            assert_eq!(run(&code), code, "{body}");
        }
    }
    #[test]
    fn comments_strings_members_and_looped_bounded_accesses_are_safe() {
        let code=source(3,"locals[0] = 0;\nL_1:\nVmValue v_1 = Vm.Address(locals, 2);\nstore_i32(v_1,0,locals[0]);\nlocals[0] = Next(locals[0]);\nif (Again(locals[0])) goto L_1;\nSay(\"Native(locals)\"); // Native(v_1)\nOther.locals = Other.local_1;\nreturn locals[0];");
        let out = run(&code);
        assert!(out.contains("local_0 = Next(local_0);"));
        assert!(out.contains("Say(\"Native(locals)\"); // Native(v_1)"));
        assert!(out.contains("Other.locals = Other.local_1;"));
    }
    #[test]
    fn export_compiled_regression_cases() {
        let Ok(directory) = std::env::var("SC_FRAME_STORAGE_TEST_DIR") else {
            return;
        };
        let cases = vec![
            source(3,"locals[0] = n;\nlocals[1] = 0x1122334455667788UL;\nstore_i32(Vm.Address(locals, 1), 0, n);\nlocals[2] = as_u64(locals[0]) + 9UL;\nreturn as_u64(locals[2]) + as_u64(load_i32(Vm.Address(locals, 1), 4));"),
            source(4,"locals[0] = n;\nlocals[1] = 0x1122334455667788UL;\nlocals[2] = 0x9988776655443322UL;\nVmValue v_1 = Vm.Address(locals, 1);\nVmValue v_2 = byte_offset(v_1, 7);\nstore_i16(v_2, 0, n);\nreturn as_u64(locals[0]) ^ as_u64(load_u64(v_1, 0)) ^ as_u64(locals[2]);"),
            source(4,"locals[0] = 0x1122334455667788UL;\nlocals[1] = 0x9988776655443322UL;\nlocals[2] = n;\nlocals[3] = n;\nVm.Intrinsic(\"copy_bytes\", 0, byte_offset(Vm.Address(locals, 0), 4), Vm.Address(locals, 0), 16);\nVm.Intrinsic(\"clear_bytes\", 0, byte_offset(Vm.Address(locals, 2), 3), 2);\nreturn as_u64(locals[0]) ^ as_u64(locals[1]) ^ as_u64(locals[2]) ^ as_u64(locals[3]);"),
            source(4,"locals[0] = n;\nVmValue v_1 = Vm.Address(locals, 2);\nstore_ref(v_1, 0, Effect(locals[0]));\nlocals[1] = n;\nreturn as_u64(load_u64(v_1, 0)) + as_u64(locals[1]);"),
            source(3,"locals[0] = n;\nlocals[1] = 2;\nNativeNeighbor(Vm.Address(locals, 0));\nreturn locals[1];"),
            source(3,"VmValue[] stack = new VmValue[1];\nlocals[0] = 0;\nlocals[1] = n;\nVmValue v_1 = Vm.Address(locals, 0);\nstack[0] = v_1;\nL_loop:\nNativeNeighbor(stack[0]);\nlocals[0] = as_u64(locals[0]) + 1UL;\nif (as_u64(locals[0]) < 3UL) goto L_loop;\nreturn locals[1];"),
            source(3,"locals[0] = 0;\nlocals[1] = n;\nL_loop:\nVmValue v_1 = Vm.Address(locals, 2);\nstore_i32(v_1, 0, Effect(locals[1]));\nlocals[0] = as_u64(locals[0]) + 1UL;\nif (as_u64(locals[0]) < 3UL) goto L_loop;\nreturn as_u64(load_i32(v_1, 0)) + as_u64(locals[0]);"),
            source(3,"locals[0] = n;\nlocals[1] = 8;\nVmValue v_1 = Vm.Address(locals, 1);\nstore_i8(v_1, n & 3, n);\nreturn as_u64(locals[0]) + as_u64(locals[1]);"),
            source(4,"locals[0] = n;\nlocals[1] = 2;\nlocals[2] = 3;\nlocals[3] = 4;\nArray.Copy(locals, 0, locals, 1, 2);\nArray.Clear(locals, 0, 1);\nreturn as_u64(locals[0]) + as_u64(locals[1]) + as_u64(locals[2]) + as_u64(locals[3]);"),
        ];
        let directory = std::path::Path::new(&directory);
        std::fs::create_dir_all(directory).unwrap();
        let mut csharp = String::from(
            r#"using System;
using System.Collections.Generic;
using static Vm;
public struct VmValue {
 public ulong Bits; public VmValue[]? Buffer; public int Offset;
 public static implicit operator VmValue(int v) => new() { Bits=unchecked((ulong)(long)v) };
 public static implicit operator VmValue(uint v) => new() { Bits=v };
 public static implicit operator VmValue(ulong v) => new() { Bits=v };
}
public static class Vm {
 public static List<string> Trace=new();
 public static ulong as_u64(VmValue v)=>v.Bits;
 public static VmValue Address(VmValue[] buffer,int index) {Trace.Add($"address:{index}");return new(){Buffer=buffer,Offset=index*8};}
 public static VmValue byte_offset(VmValue p,int offset){p.Offset+=offset;return p;}
 static byte ReadByte(VmValue p,int at){int x=p.Offset+at;return (byte)(p.Buffer![x/8].Bits>>((x%8)*8));}
 static void WriteByte(VmValue p,int at,byte v){int x=p.Offset+at;ref var slot=ref p.Buffer![x/8];int shift=(x%8)*8;slot.Bits=(slot.Bits&~(255UL<<shift))|((ulong)v<<shift);}
 static VmValue Load(VmValue p,int at,int width,bool signed){Trace.Add($"load:{p.Offset+at}:{width}:{signed}");ulong v=0;for(int i=0;i<width;i++)v|=(ulong)ReadByte(p,at+i)<<(i*8);if(signed&&width<8&&(v&(1UL<<(width*8-1)))!=0)v|=ulong.MaxValue<<(width*8);return v;}
 static void Store(VmValue p,int at,VmValue v,int width){Trace.Add($"store:{p.Offset+at}:{width}:{v.Bits}");for(int i=0;i<width;i++)WriteByte(p,at+i,(byte)(v.Bits>>(8*i)));}
 public static VmValue load_i32(VmValue p,int at)=>Load(p,at,4,true);
 public static VmValue load_u64(VmValue p,int at)=>Load(p,at,8,false);
 public static void store_i8(VmValue p,int at,VmValue v)=>Store(p,at,v,1);
 public static void store_i16(VmValue p,int at,VmValue v)=>Store(p,at,v,2);
 public static void store_i32(VmValue p,int at,VmValue v)=>Store(p,at,v,4);
 public static void store_ref(VmValue p,int at,VmValue v){Trace.Add("barrier");Store(p,at,v,8);}
 public static VmValue Intrinsic(string name,int returns,params VmValue[] args){int n=(int)args[^1].Bits;Trace.Add($"{name}:{n}");if(name=="clear_bytes"){for(int i=0;i<n;i++)WriteByte(args[0],i,0);}else if(name=="copy_bytes"){byte[] copy=new byte[n];for(int i=0;i<n;i++)copy[i]=ReadByte(args[1],i);for(int i=0;i<n;i++)WriteByte(args[0],i,copy[i]);}else throw new Exception(name);return default;}
 public static VmValue Effect(VmValue v){Trace.Add($"effect:{v.Bits}");return v.Bits+7UL;}
 public static void NativeNeighbor(VmValue p){Trace.Add("native-neighbor");var old=load_u64(p,8);store_ref(p,8,old.Bits+11UL);}
}
public static class Program {
"#,
        );
        for (i, source) in cases.iter().enumerate() {
            csharp.push_str(&format!(
                "static VmValue Raw{i}(int n) {{\n{source}\n}}\nstatic VmValue Clean{i}(int n) {{\n{}\n}}\n",
                run(source)
            ));
        }
        csharp.push_str("public static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            csharp.push_str(&format!("foreach(int n in new[]{{0,1,7,255,32767,-1,int.MinValue,int.MaxValue}}){{Trace.Clear();var a=Raw{i}(n);string before=string.Join(\"|\",Trace);Trace.Clear();var b=Clean{i}(n);string after=string.Join(\"|\",Trace);if(a.Bits!=b.Bits||before!=after)throw new Exception($\"case{i} input{{n}} differs\");count++;}}\n"));
        }
        csharp.push_str("Console.WriteLine($\"{count} frame storage value/effect/barrier comparisons matched.\");}\n}");
        std::fs::write(directory.join("Program.cs"), csharp).unwrap();
        std::fs::write(directory.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><Nullable>enable</Nullable><NoWarn>0162;0164;0219</NoWarn></PropertyGroup></Project>").unwrap();
        std::fs::write(
            directory.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
}
