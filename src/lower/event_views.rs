//! Explicitly opted-in borrowed event layouts. Every property performs its original VM load.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::{self, Write};
use std::ops::Range;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Kind {
    Membership,
    NamedResource,
}
impl Kind {
    fn type_name(self) -> &'static str {
        match self {
            Self::Membership => "MembershipEventView",
            Self::NamedResource => "NamedResourceView",
        }
    }
    fn local_name(self) -> &'static str {
        match self {
            Self::Membership => "membership",
            Self::NamedResource => "resource",
        }
    }
    fn fields(self) -> &'static [(&'static str, usize, &'static str)] {
        match self {
            Self::Membership => &[
                ("load_i32", 0x10, "RegistryId"),
                ("load_u8", 0x14, "IsMember"),
                ("load_u8", 0x15, "DispatchTransitionHooks"),
                ("load_u8", 0x16, "LatchMembershipBit"),
            ],
            Self::NamedResource => &[
                ("load_i32", 0x00, "NameKey"),
                ("load_i32", 0x04, "SectionKey"),
                ("load_i32", 0x08, "SelectionKey"),
                ("load_i32", 0x10, "KindHash"),
            ],
        }
    }
}
#[derive(Default)]
pub(crate) struct Definitions {
    name: Option<String>,
    fields: BTreeMap<Kind, BTreeSet<usize>>,
}
impl Definitions {
    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        let Some(name) = &self.name else {
            return Ok(());
        };
        writeln!(out, "    // Borrowed event views; each access performs the original VM load without caching.")?;
        writeln!(out, "    private static class {name}\n    {{")?;
        for (kind, fields) in &self.fields {
            let view = kind.type_name();
            writeln!(out,"        public readonly struct {view}\n        {{\n            private readonly VmValue address;\n            public {view}(VmValue address) {{ this.address = address; }}")?;
            for &index in fields {
                let (helper, offset, field) = kind.fields()[index];
                writeln!(out, "            public VmValue {field} => {helper}(address, 0x{offset:X}UL);")?;
            }
            writeln!(out, "        }}")?;
        }
        writeln!(out, "    }}\n")
    }
}

/// The caller must establish the record role independently; size or offsets alone are insufficient.
/// Uncertain parameter immutability uses a fresh value-type binding at each original load site.
pub(crate) fn recover(lines: Vec<String>, definitions: &mut Definitions, kind: Kind, parameter: &str) -> Vec<String> {
    if !identifier(parameter)
        || lines.iter().any(|line| !line.is_ascii() || unsafe_syntax(line))
        || shadowed_helpers(&lines)
    {
        return lines;
    }
    let identifiers: HashSet<_> = lines
        .iter()
        .flat_map(|line| tokens(line).into_iter().map(|r| line[r].trim_start_matches('@').to_string()))
        .collect();
    if definitions.name.as_ref().is_some_and(|name| identifiers.contains(name)) {
        return lines;
    }
    let mut edits = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        for call in calls(line) {
            if call.arguments.len() != 2 || line[call.arguments[0].clone()].trim() != parameter {
                continue;
            }
            let Some(offset) = literal(&line[call.arguments[1].clone()]) else {
                continue;
            };
            if let Some(field) = kind.fields().iter().position(|(helper, at, _)| *helper == call.name && *at == offset)
            {
                edits.push((i, call.range, field));
            }
        }
    }
    if edits.is_empty() {
        return lines;
    }
    if edits.windows(2).any(|p| p[0].0 == p[1].0 && p[0].1.end > p[1].1.start) {
        return lines;
    }
    let helper = definitions.name.clone().unwrap_or_else(|| available("EventViews", &identifiers));
    let mut reserved = identifiers;
    reserved.insert(helper.clone());
    let local = available(kind.local_name(), &reserved);
    let borrow = borrowed_insertion(&lines, parameter);
    let receiver =
        if borrow.is_some() { local.clone() } else { format!("new {helper}.{}({parameter})", kind.type_name()) };
    let mut output = lines;
    for (line, range, field) in edits.iter().rev() {
        output[*line].replace_range(range.clone(), &format!("{receiver}.{}", kind.fields()[*field].2));
    }
    if let Some(opening) = borrow {
        let line = &output[opening];
        let indent = &line[..line.len() - line.trim_start().len()];
        output
            .insert(opening + 1, format!("{indent}    var {local} = new {helper}.{}({parameter});", kind.type_name()));
    }
    definitions.name = Some(helper);
    definitions.fields.entry(kind).or_default().extend(edits.iter().map(|e| e.2));
    output
}

/// An entry binding is valid only for a by-value VmValue parameter whose complete use list
/// consists of ordinary by-value argument reads. Assignments, aliases, members, ref/out/in,
/// escaped spellings, or any unrecognized use fall back to per-access binding instead.
fn borrowed_insertion(lines: &[String], parameter: &str) -> Option<usize> {
    let headers: Vec<_> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, line)| {
            let text = line.trim();
            if !text.starts_with("public static ") {
                return None;
            }
            let opening = text.find('(')?;
            let name = &text[..opening];
            let args = call(text, name, false)?;
            (args.iter().filter(|arg| **arg == format!("VmValue {parameter}")).count() == 1).then_some(i)
        })
        .collect();
    if headers.len() != 1 {
        return None;
    }
    let header = headers[0];
    let opening = (header + 1..lines.len()).find(|&i| !lines[i].trim().is_empty())?;
    if lines[opening].trim() != "{" {
        return None;
    }
    for (i, line) in lines.iter().enumerate() {
        if i == header {
            continue;
        }
        let spans = tokens(line);
        if spans.iter().any(|r| line[r.clone()].trim_start_matches('@') == parameter)
            && spans.iter().any(|r| matches!(&line[r.clone()], "ref" | "out" | "in" | "__makeref" | "&"))
        {
            return None;
        }
        let reads: Vec<_> = calls(line)
            .into_iter()
            .filter(|call| call.name != "__makeref")
            .flat_map(|call| call.arguments)
            .filter(|range| line[range.clone()].trim() == parameter)
            .collect();
        for span in spans {
            if line[span.clone()].trim_start_matches('@') == parameter {
                if line[span.clone()] != *parameter || !reads.iter().any(|r| r.start <= span.start && r.end >= span.end)
                {
                    return None;
                }
            }
        }
    }
    Some(opening)
}

/// Inspect across physical lines: local function/delegate bindings named like a VM helper
/// would otherwise resolve differently inside the generated view's class. Only unambiguous
/// invocation positions are admitted; unsupported expression spellings fail closed as well.
fn shadowed_helpers(lines: &[String]) -> bool {
    let words: Vec<_> = lines.iter().flat_map(|line| tokens(line).into_iter().map(|r| &line[r])).collect();
    for (i, word) in words.iter().enumerate() {
        if !matches!(word.trim_start_matches('@'), "load_i32" | "load_u8") {
            continue;
        }
        let previous = i.checked_sub(1).map(|j| words[j]);
        if previous == Some(".") {
            continue;
        }
        if word.starts_with('@') || words.get(i + 1).copied() != Some("(") {
            return true;
        }
        if previous.is_some_and(|word| !matches!(word, "=" | "(" | "," | "return" | ";" | "{" | ":")) {
            return true;
        }
    }
    false
}

fn unsafe_syntax(text: &str) -> bool {
    if text.contains("\"\"\"") {
        return true;
    }
    let spans = tokens(text);
    if spans.iter().any(|r| matches!(&text[r.clone()], "$" | "@" | "\\" | "delegate")) {
        return true;
    }
    if spans.windows(2).any(|p| &text[p[0].clone()] == "=" && &text[p[1].clone()] == ">") {
        return true;
    }
    // Local helper declarations can shadow the VM bindings used by generated properties.
    if let Some(first_call) = calls(text).first() {
        let prefix = text[..first_call.range.start].trim();
        if !prefix.is_empty()
            && !prefix.contains('=')
            && !prefix.starts_with("public static ")
            && (prefix == "VmValue" || prefix == "VmValues" || prefix == "void" || prefix.starts_with("static "))
        {
            return true;
        }
    }
    false
}
fn identifier(text: &str) -> bool {
    text.as_bytes().first().is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn literal(text: &str) -> Option<usize> {
    let text = text.trim().trim_end_matches(['U', 'u', 'L', 'l']);
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        usize::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}
fn available(base: &str, names: &HashSet<String>) -> String {
    let mut value = base.to_string();
    let mut i = 2;
    while names.contains(&value) {
        value = format!("{base}{i}");
        i += 1;
    }
    value
}
struct Call {
    name: String,
    range: Range<usize>,
    arguments: Vec<Range<usize>>,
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

fn call<'a>(text: &'a str, name: &str, statement: bool) -> Option<Vec<&'a str>> {
    let text = if statement { text.trim().strip_suffix(';')?.trim() } else { text.trim() };
    let body = text.strip_prefix(name)?.trim_start().strip_prefix('(')?;
    let begin = text.len() - body.len();
    let mut end = vec![")"];
    let mut start = begin;
    let mut args = Vec::new();
    for r in tokens(text).into_iter().filter(|r| r.start >= begin) {
        match &text[r.clone()] {
            "(" => end.push(")"),
            "[" => end.push("]"),
            "{" => end.push("}"),
            t @ (")" | "]" | "}") => {
                if end.pop()? != t {
                    return None;
                }
                if end.is_empty() {
                    if r.end != text.len() {
                        return None;
                    }
                    if !text[start..r.start].trim().is_empty() {
                        args.push(text[start..r.start].trim());
                    }
                    return Some(args);
                }
            }
            "," if end.len() == 1 => {
                args.push(text[start..r.start].trim());
                start = r.end;
            }
            _ => {}
        }
    }
    None
}
fn tokens(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let mut out = Vec::new();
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
            let q = b[i];
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i] == q {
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
        out.push(start..i);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn method(body: &str) -> String {
        format!("public static VmValue Example(VmValue record, VmValue other)\n{{\n{body}\n}}")
    }
    fn run(source: &str, kind: Kind) -> (String, String) {
        let mut definitions = Definitions::default();
        let output = recover(source.lines().map(str::to_string).collect(), &mut definitions, kind, "record").join("\n");
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        (output, String::from_utf8(helpers).unwrap())
    }
    #[test]
    fn membership_fields_keep_repeated_reads_and_guid_source() {
        let source=method("VmValue first = load_i32(record, 0x10);\nCapture(byte_offset(record, 0));\nVmValue state = load_u8(record, 0x14);\nEffect(record);\nVmValue hooks = load_u8(record, 0x15);\nVmValue second = load_u8(record, 0x14);\nreturn Combine(first, state, hooks, second, load_u8(record, 0x16));");
        let (output, helpers) = run(&source, Kind::Membership);
        assert!(output.contains("var membership = new EventViews.MembershipEventView(record);"));
        assert_eq!(output.matches("membership.IsMember").count(), 2);
        assert!(output.contains("Capture(byte_offset(record, 0));"));
        assert!(helpers.contains("public VmValue IsMember => load_u8(address, 0x14UL)"));
        assert!(!helpers.contains("public bool"));
    }
    #[test]
    fn resource_accesses_remain_in_argument_order_and_do_not_cover_unknown_fields() {
        let source=method("return Combine(load_i32(record,0), load_i32(record,8), load_i32(record,4), load_i32(record,16), load_i32(record,12), load_u8(record,0));");
        let (output, helpers) = run(&source, Kind::NamedResource);
        assert!(output.contains("resource.NameKey, resource.SelectionKey, resource.SectionKey, resource.KindHash, load_i32(record,12), load_u8(record,0)"));
        assert_eq!(helpers.matches("public VmValue ").count(), 4);
    }
    #[test]
    fn rebinding_reference_and_member_uses_bind_current_parameter_at_each_access() {
        for mutation in [
            "record = other;",
            "(record)=other;",
            "@record = other;",
            "record.Bits = other.Bits;",
            "(record) . Redirect(other);",
            "Mutate(ref (record), other);",
            "ref VmValue alias = ref record;\nalias = other;",
            "VmValue alias = record;\nEffect(alias);",
            "VmValue ignored = Rebind(ref (record), other);",
        ] {
            let source = method(&format!(
                "VmValue first = load_i32(record,16);\n{mutation}\nreturn Combine(first, load_i32(record,16));"
            ));
            let (output, _) = run(&source, Kind::Membership);
            assert!(!output.contains("var membership ="), "{mutation}: {output}");
            assert_eq!(
                output.matches("new EventViews.MembershipEventView(record).RegistryId").count(),
                2,
                "{mutation}"
            );
        }
    }
    #[test]
    fn unsupported_syntax_and_nonmatching_helpers_stay_unchanged() {
        for source in [
            method("return Other.load_i32(record,16);"),
            method("return load_i64(record,16);"),
            method("return load_i32(record,12);"),
            method("VmValue load_i32(VmValue p, ulong offset)\n{\nreturn 0;\n}\nreturn load_i32(record,16);"),
            method("Func<VmValue> callback = () => load_i32(record,16);\nreturn callback();"),
            method("VmValue café = 0;\nreturn load_i32(record,16);"),
            method("CustomCell load_i32(VmValue p, ulong offset)\n{\nreturn default;\n}\nreturn load_i32(record,16);"),
        ]
        .into_iter()
        .chain(shadow_cases().into_iter().map(method))
        {
            assert_eq!(run(&source, Kind::Membership).0, source);
        }
    }
    fn shadow_cases() -> Vec<&'static str> {
        vec![
            "int load_i32(VmValue p, ulong offset)\n{\nreturn 7;\n}\nreturn load_i32(record,16);",
            "int\nload_i32(VmValue p, ulong offset)\n{\nreturn 7;\n}\nreturn load_i32(record,16);",
            "Func<VmValue, ulong, int> load_i32 = ConstantLoad;\nreturn load_i32(record,16);",
            "Func<VmValue, ulong, int> @load_i32 = ConstantLoad;\nreturn load_i32(record,16);",
            "VmValue[] load_i32(VmValue p, ulong offset)\n{\nreturn new[] {(VmValue)7};\n}\nreturn load_i32(record,16)[0];",
            "VmValue? load_i32(VmValue p, ulong offset)\n{\nreturn 7;\n}\nreturn load_i32(record,16).Value;",
        ]
    }
    #[test]
    fn generated_names_reserve_escaped_identifiers_and_definitions_share_fields() {
        let source = method("VmValue @EventViews = 0;\nVmValue @membership = 0;\nreturn load_i32(record,16);");
        let (output, helpers) = run(&source, Kind::Membership);
        assert!(output.contains("var membership2 = new EventViews2.MembershipEventView(record);"));
        assert!(helpers.contains("private static class EventViews2"));
        let mut definitions = Definitions::default();
        recover(
            method("return load_i32(record,16);").lines().map(str::to_string).collect(),
            &mut definitions,
            Kind::Membership,
            "record",
        );
        recover(
            method("return load_u8(record,20);").lines().map(str::to_string).collect(),
            &mut definitions,
            Kind::Membership,
            "record",
        );
        let mut bytes = Vec::new();
        definitions.write(&mut bytes).unwrap();
        let text = String::from_utf8(bytes).unwrap();
        assert_eq!(text.matches("struct MembershipEventView").count(), 1);
        assert!(text.contains("RegistryId"));
        assert!(text.contains("IsMember"));
    }
    #[test]
    fn compiled_regression_export() {
        let Ok(directory) = std::env::var("SC_EVENT_VIEWS_TEST_DIR") else {
            return;
        };
        let mut cases=vec![
            (Kind::Membership,method("VmValue id = load_i32(record,16);\nCapture(byte_offset(record,0));\nVmValue state = load_u8(record,20);\nEffect(record);\nVmValue hooks = load_u8(record,21);\nif (as_u32(hooks) == 0U) return Combine(id,state,hooks);\nVmValue again = load_u8(record,20);\nreturn Combine(id,state,again,load_u8(record,22));")),
            (Kind::NamedResource,method("VmValue kind = load_i32(record,16);\nEffect(record);\nVmValue first = Combine(load_i32(record,0),load_i32(record,8),load_i32(record,4));\nEffect(record);\nreturn Combine(kind,first,load_i32(record,0));")),
            (Kind::Membership,method("VmValue id = load_i32(record,16);\nreturn Combine(id,Rebind(ref (record),other),load_u8(record,20));")),
            (Kind::NamedResource,method("int count = 0;\nVmValue result = 0;\nL_again:\nresult = Combine(result,load_i32(record,0),load_i32(record,8),load_i32(record,4));\nEffect(record);\nif (++count < 3) goto L_again;\nreturn result;")),
            (Kind::Membership,method("VmValue @EventViews = 0;\nVmValue @membership = 0;\nreturn Combine(load_i32(record,16),load_u8(record,20));")),
        ];
        cases.extend(shadow_cases().into_iter().map(|body| (Kind::Membership, method(body))));
        for mutation in [
            "record = other;",
            "(record)=other;",
            "@record = other;",
            "record.Bits = other.Bits;",
            "(record) . Redirect(other);",
            "Mutate(ref (record), other);",
            "ref VmValue alias = ref record;\nalias = other;",
            "VmValue alias = record;\nEffect(alias);",
            "VmValue ignored = Rebind(ref (record), other);",
        ] {
            cases.push((Kind::Membership,method(&format!("VmValue first = load_i32(record,16);\n{mutation}\nreturn Combine(first,load_i32(record,16),load_u8(record,20));"))));
        }
        let mut definitions = Definitions::default();
        let mut code = String::from(RUNTIME);
        code.push_str("public static class Program {\n");
        for (i, (kind, original)) in cases.iter().enumerate() {
            let clean =
                recover(original.lines().map(str::to_string).collect(), &mut definitions, *kind, "record").join("\n");
            code.push_str(&original.replace("Example(", &format!("Raw{i}(")));
            code.push('\n');
            code.push_str(&clean.replace("Example(", &format!("Clean{i}(")));
            code.push('\n');
        }
        let mut helpers = Vec::new();
        definitions.write(&mut helpers).unwrap();
        code.push_str(&String::from_utf8(helpers).unwrap());
        code.push_str("static string Run(Func<VmValue,VmValue,VmValue> f,int n,int mode,int fail){Reset(n,mode,fail);string result;try{result=\"return:\"+f(First,Second).Bits;}catch(Exception e){result=e.GetType().Name+\":\"+e.Message;}return result+\"|\"+string.Join(\"|\",Trace)+\"|\"+Memory();}\npublic static void Main(){int count=0;\n");
        for i in 0..cases.len() {
            code.push_str(&format!("foreach(int n in new[]{{0,1,255,-1,int.MinValue,int.MaxValue}})for(int mode=0;mode<5;mode++)for(int fail=-1;fail<25;fail++){{string a=Run(Raw{i},n,mode,fail),b=Run(Clean{i},n,mode,fail);if(a!=b)throw new Exception($\"case{i} n{{n}} mode{{mode}} fail{{fail}}: {{a}} != {{b}}\");count++;}}\n"));
        }
        code.push_str("Console.WriteLine(count+\" borrowed-event comparisons matched: live reads, ordered/repeated loads, current parameter bindings, full memory and exceptions\");}}\n");
        let path = std::path::Path::new(&directory);
        std::fs::create_dir_all(path).unwrap();
        std::fs::write(path.join("Program.cs"), code).unwrap();
        std::fs::write(path.join("Check.csproj"),"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net8.0</TargetFramework><EnableDefaultCompileItems>false</EnableDefaultCompileItems><NoWarn>0162;0164;0219</NoWarn></PropertyGroup><ItemGroup><Compile Include=\"Program.cs\" /></ItemGroup></Project>").unwrap();
        std::fs::write(
            path.join("NuGet.Config"),
            "<configuration><packageSources><clear /></packageSources></configuration>",
        )
        .unwrap();
    }
    const RUNTIME: &str = r#"using System;using System.Linq;using System.Collections.Generic;using static Vm;
public struct VmValue {public ulong Bits;public static implicit operator VmValue(ulong v)=>new(){Bits=v};public static implicit operator VmValue(uint v)=>new(){Bits=v};public static implicit operator VmValue(int v)=>new(){Bits=unchecked((ulong)(long)v)};public void Redirect(VmValue other){Step("redirect:"+other.Bits);Bits=other.Bits;}}
public static class Vm {
public static List<string> Trace=new();public static int Mode,FailAt,Steps;static Dictionary<VmValue[],ulong> addresses=new();public static VmValue First,Second;
public static void Step(string s){Trace.Add(s);if(Steps++==FailAt)throw new InvalidOperationException("at:"+s);}
public static void Reset(int n,int mode,int fail){Trace.Clear();addresses.Clear();Mode=mode;FailAt=-1;Steps=0;var first=new VmValue[3];var second=new VmValue[3];for(int i=0;i<3;i++){first[i].Bits=unchecked((ulong)(long)n)^ (0x1122334455667788UL+(ulong)i*0x102030405060708UL);second[i].Bits=~first[i].Bits;}First=Address(first,0);Second=mode==3?First:Address(second,0);if(mode==4)First=0;Trace.Clear();Steps=0;FailAt=fail;}
public static string Memory()=>string.Join(";",addresses.Select(pair=>pair.Value+":"+string.Join(",",pair.Key.Select(x=>x.Bits))));
public static uint as_u32(VmValue v)=>unchecked((uint)v.Bits);public static ulong as_u64(VmValue v)=>v.Bits;
public static VmValue Address(VmValue[] a,int i){if(!addresses.TryGetValue(a,out ulong p)){p=(ulong)(addresses.Count+1)<<24;addresses.Add(a,p);}Step($"address:{p}:{i}");return p+(ulong)i*8;}
public static VmValue byte_offset(VmValue a,ulong off){Step($"offset:{a.Bits}:{off}");return a.Bits+off;}
static (VmValue[],int) Locate(ulong p){foreach(var kv in addresses)if(p>=kv.Value&&p<kv.Value+(ulong)kv.Key.Length*8)return(kv.Key,(int)(p-kv.Value));throw new InvalidOperationException("invalid:"+p);}
static byte Read(ulong p){var(a,b)=Locate(p);return(byte)(a[b/8].Bits>>((b%8)*8));}static void Write(ulong p,byte v){var(a,b)=Locate(p);int shift=b%8*8;a[b/8].Bits=(a[b/8].Bits&~(255UL<<shift))|((ulong)v<<shift);}
static ulong Get(ulong p,int count){ulong v=0;for(int i=0;i<count;i++)v|=(ulong)Read(p+(ulong)i)<<(i*8);return v;}
public static VmValue load_i32(VmValue a,ulong off){ulong bits=Get(a.Bits+off,4);Step($"i32:{a.Bits}:{off}:{bits}");AfterLoad();return unchecked((int)(uint)bits);}
public static VmValue load_u8(VmValue a,ulong off){ulong bits=Get(a.Bits+off,1);Step($"u8:{a.Bits}:{off}:{bits}");AfterLoad();return bits;}
static void AfterLoad(){if(Mode==1)foreach(var a in addresses.Keys){a[2].Bits^=0x0001020300000001UL;}}
public static void Effect(VmValue p){Step("effect:"+p.Bits);if(Mode==2){for(int i=0;i<24;i++)Write(p.Bits+(ulong)i,(byte)(Read(p.Bits+(ulong)i)^0x55));}}
public static void Capture(VmValue p){var bytes=new byte[16];for(int i=0;i<16;i++)bytes[i]=Read(p.Bits+(ulong)i);Step("capture:"+Convert.ToHexString(bytes));}
public static VmValue Combine(params VmValue[] values){Step("combine:"+string.Join(",",values.Select(x=>x.Bits)));ulong value=0;foreach(var x in values)value=unchecked(value*31+x.Bits);return value;}
public static void Mutate(ref VmValue target,VmValue value){Step("mutate:"+value.Bits);target=value;}
public static VmValue Rebind(ref VmValue target,VmValue value){Step("rebind:"+value.Bits);target=value;return 99;}
public static int ConstantLoad(VmValue target,ulong offset){Step($"constant-load:{target.Bits}:{offset}");return 7;}
}
"#;
}
