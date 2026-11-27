//! Splits a finished VM listing into functions and generated helper classes, and reads the
//! facts the helper classes carry (native hashes, virtual slots, hash plaintexts, view fields).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::LazyLock;

use regex::Regex;

#[derive(Clone, Debug)]
pub struct Param {
    pub ty: String,
    pub name: String,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub pc: u32,
    /// Comment lines above the attribute, without indentation.
    pub comments: Vec<String>,
    pub name: String,
    pub ret: String,
    pub params: Vec<Param>,
    /// Every line of the item as it stands in the listing.
    pub lines: Vec<String>,
    /// The text between the function's outer braces.
    pub body: String,
}

#[derive(Clone, Debug)]
pub struct Helper {
    /// Declared name of the class, struct or member.
    pub name: String,
    pub lines: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Listing {
    /// Comment lines before the `using` directives.
    pub preamble: Vec<String>,
    pub functions: Vec<Function>,
    pub helpers: Vec<Helper>,
}

#[derive(Clone, Debug)]
pub struct NativeInfo {
    pub arity: Option<usize>,
    pub scalar: bool,
    pub cells: Option<usize>,
    pub hash: String,
    pub rva: String,
}

#[derive(Clone, Debug)]
pub struct VirtualInfo {
    pub arity: usize,
    pub cells: usize,
    /// VM type name the call resolves through, e.g. `type_07B28667DC773562`.
    pub type_name: String,
    pub slot: u32,
}

#[derive(Clone, Debug)]
pub struct HashInfo {
    pub value: u64,
    /// Hash-matched plaintext, when the listing states one.
    pub text: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Width {
    W8,
    W16,
    W32,
    W64,
    Ref,
    F32,
    F64,
}

impl Width {
    pub fn of(access: &str) -> Option<Width> {
        Some(match access.to_ascii_lowercase().as_str() {
            "i8" | "u8" => Width::W8,
            "i16" | "u16" => Width::W16,
            "i32" | "u32" | "bits32" => Width::W32,
            "i64" | "u64" | "bits64" => Width::W64,
            "ref" => Width::Ref,
            "f32" => Width::F32,
            "f64" => Width::F64,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct View {
    /// VM type name from the view's allocation descriptor, if it has one.
    pub type_name: Option<String>,
    /// Member name -> (byte offset, access width).
    pub members: HashMap<String, (u64, Width)>,
    pub addresses: HashMap<String, u64>,
    pub spans: HashMap<u64, u64>,
}

#[derive(Clone, Debug, Default)]
pub struct Tables {
    /// `Natives.<name>`.
    pub natives: BTreeMap<String, NativeInfo>,
    /// `Class.Method` -> virtual call identity, for every forwarding wrapper.
    pub virtuals: HashMap<String, VirtualInfo>,
    /// `Hashes.<name>`.
    pub hashes: HashMap<String, HashInfo>,
    /// View class name -> view.
    pub views: HashMap<String, View>,
    /// `NewObject.<name>` / `NewArray.<name>` -> VM type name.
    pub allocations: HashMap<String, String>,
    pub boxes: HashMap<String, (String, usize)>,
    /// `Callbacks.<name>` -> (program, pc) of the bound function.
    pub bindings: HashMap<String, (u32, u32)>,
    /// Qualified address property -> (program, slot).
    pub global_addresses: HashMap<String, (u32, u32)>,
    /// Slots that also have a full-slot accessor.
    pub full_globals: HashSet<(u32, u32)>,
    /// Methods of the two-word handle struct that forward to `Natives.<same name>`.
    pub pair_methods: Vec<String>,
    pub scripts: HashMap<String, (u32, u32, usize, usize)>,
}

fn indent_of(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

static SIGNATURE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^public static ([\w.\[\]]+) (@?\w+)\((.*)\)$").expect("regex"));
static DECLARED: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\b(?:class|struct|enum|interface)\s+(\w+)|(\w+)\s*(?:\(|=>|=|;|\{)").expect("regex"));

fn parse_params(text: &str) -> Option<Vec<Param>> {
    let mut params = Vec::new();
    for part in text.split(',').map(str::trim).filter(|part| !part.is_empty()) {
        let (ty, name) = part.rsplit_once(' ')?;
        params.push(Param { ty: ty.trim().to_string(), name: name.to_string() });
    }
    Some(params)
}

/// Split the listing. `None` when the text is not a VM listing of the expected overall shape.
pub fn split(text: &str) -> Option<Listing> {
    let lines: Vec<&str> = text.lines().collect();
    let class_at = lines.iter().position(|line| line.starts_with("public static class "))?;
    if lines.get(class_at + 1).map(|line| line.trim()) != Some("{") {
        return None;
    }
    let mut listing = Listing {
        preamble: lines[..class_at].iter().take_while(|l| l.starts_with("//")).map(|l| l.to_string()).collect(),
        ..Listing::default()
    };
    let mut pending: Vec<String> = Vec::new();
    let mut i = class_at + 2;
    while i < lines.len() {
        let line = lines[i];
        let trimmed = line.trim();
        if line == "}" {
            break;
        }
        if trimmed.is_empty() {
            i += 1;
            continue;
        }
        if indent_of(line) != 4 {
            return None;
        }
        if trimmed.starts_with("//") || trimmed.starts_with('[') {
            pending.push(line.to_string());
            i += 1;
            continue;
        }
        // A declaration: find where it ends.
        let start = i;
        let end = if trimmed.ends_with(';') {
            i
        } else if lines.get(i + 1).is_some_and(|next| *next == "    {") {
            let close = (i + 2..lines.len()).find(|&j| lines[j] == "    }")?;
            close
        } else {
            // An expression body continued on the following, deeper lines.
            let mut j = i + 1;
            while j < lines.len() && indent_of(lines[j]) > 4 && !lines[j].trim_end().ends_with(';') {
                j += 1;
            }
            if j >= lines.len() || indent_of(lines[j]) <= 4 {
                return None;
            }
            j
        };
        let mut item: Vec<String> = std::mem::take(&mut pending);
        let head = item.len();
        item.extend(lines[start..=end].iter().map(|l| l.to_string()));
        let attribute = item[..head].iter().find_map(|l| {
            let pc = l.trim().strip_prefix("[VmFunction(0x")?.strip_suffix(")]")?;
            u32::from_str_radix(pc, 16).ok()
        });
        match attribute {
            Some(pc) => {
                let captures = SIGNATURE.captures(trimmed)?;
                if end < start + 2 {
                    return None;
                }
                listing.functions.push(Function {
                    pc,
                    comments: item[..head]
                        .iter()
                        .map(|l| l.trim().to_string())
                        .filter(|l| l.starts_with("//"))
                        .collect(),
                    name: captures[2].to_string(),
                    ret: captures[1].to_string(),
                    params: parse_params(&captures[3])?,
                    body: lines[start + 2..end].join("\n"),
                    lines: item,
                });
            }
            None => {
                let name = DECLARED
                    .captures(trimmed)
                    .and_then(|c| c.get(1).or(c.get(2)))
                    .map_or(String::new(), |m| m.as_str().to_string());
                listing.helpers.push(Helper { name, lines: item });
            }
        }
        i = end + 1;
    }
    Some(listing)
}

static NATIVE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"public static ([\w.\[\]]+) (\w+)\(([^)]*)\)\s*=>\s*Vm\.Native\((0x[0-9A-Fa-f]+)UL, (0x[0-9A-Fa-f]+)U, (\d+)[,)]")
        .expect("regex")
});
static VIRTUAL: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"public static ([\w.\[\]]+) (\w+)\(([^)]*)\)\s*=>\s*Vm\.Virtual\("([^"]+)", (\d+), (\d+), ([^)]*)\)"#)
        .expect("regex")
});
static SCRIPT: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"public static [\w.\[\]]+ (\w+)\(([^)]*)\)\s*=>\s*Vm\.Script\((0x[0-9A-Fa-f]+)U, (0x[0-9A-Fa-f]+), (\d+)(?:, ([^)]*))?\)")
        .expect("regex")
});
static HASH: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"public const (?:uint|ulong|int|long) (\w+) = (0x[0-9A-Fa-f]+)U?L?;(?:\s*//\s*(.*))?").expect("regex")
});
static HASH_TEXT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"^hash-matched name "((?:[^"\\]|\\.)*)""#).expect("regex"));
static VM_TYPE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r#"new VmType\("([^"]+)""#).expect("regex"));
static PROPERTY: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"public [\w.\[\]]+ (\w+)\s*(?:\{([^{}]*)\}|=>([^;]*);)").expect("regex"));
static ACCESS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?:load|store)_(\w+)\(handle, (0x[0-9A-Fa-f]+)").expect("regex"));
static VIEW_ADDRESS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^byte_offset\(handle, (0x[0-9A-Fa-f]+)(?:UL)?\)$").expect("regex"));
static BLOCK_SPAN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"(?s)public VmValues Value(\d+)_([0-9A-F]+)\s*\{\s*set\s*\{[^{}]*?Vm\.Intrinsic\("copy_bytes", 0, byte_offset\(handle, (0x[0-9A-Fa-f]+)\), Vm\.Address\(new VmValues\([^)]*\), 0\), (\d+)\);"#)
        .expect("regex")
});
static ALIAS: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"get\s*=>\s*(\w+);").expect("regex"));
static ALLOCATION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"public static VmValue (\w+)\([^)]*\)\s*=>\s*Vm\.New(?:Object|Array)\(new VmType\("([^"]+)""#)
        .expect("regex")
});
static BOXED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"public static VmValue (\w+)\(([^)]*)\)\s*=>\s*Vm\.Intrinsic\("box<(type_[0-9A-Fa-f]{16})>", 1, ([^)]*)\)\[0\];"#)
        .expect("regex")
});
static BINDING: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"public static VmValue (\w+)\(VmValue target\)\s*\{\s*VmValue function = Vm\.Function\(0x([0-9A-Fa-f]+)U, 0x([0-9A-Fa-f]+)\);",
    )
    .expect("regex")
});
static PAIR_METHOD: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"public [\w.\[\]]+ (\w+)\([^)]*\)\s*=>\s*Natives\.(\w+)\(Word0, Word1").expect("regex")
});

static GLOBAL_PROGRAM: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^// Global slots of program (0x[0-9A-Fa-f]{8}),").expect("regex"));
static GLOBAL_ADDRESS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"public static VmValue Slot(\d+)Address => Vm\.Address\(Vm\.Globals\((0x[0-9A-Fa-f]+)U\), (0x[0-9A-Fa-f]+)\);",
    )
    .expect("regex")
});
static FULL_GLOBAL: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"public static (?:VmValue Slot(\d+) =>|void StoreSlot(\d+)\()").expect("regex"));

fn hex(text: &str) -> Option<u64> {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

pub fn tables(listing: &Listing) -> Tables {
    let mut tables = Tables::default();
    for helper in &listing.helpers {
        let text = helper.lines.join("\n");
        let name = helper.name.as_str();
        if name == "Natives" {
            for c in NATIVE.captures_iter(&text) {
                tables.natives.insert(
                    c[2].to_string(),
                    NativeInfo {
                        arity: parse_params(&c[3]).map(|params| params.len()),
                        scalar: &c[1] == "VmValue",
                        hash: c[4].to_string(),
                        rva: c[5].to_string(),
                        cells: c[6].parse().ok(),
                    },
                );
            }
        }
        if name.starts_with("Program_") || matches!(name, "ScriptCalls" | "ThisProgram") {
            for c in SCRIPT.captures_iter(&text) {
                let Some(params) = parse_params(&c[2]) else { continue };
                let args = c.get(6).map_or("", |m| m.as_str());
                if !params.iter().map(|p| p.name.as_str()).eq(args.split(',').map(str::trim).filter(|s| !s.is_empty()))
                {
                    continue;
                }
                if let (Some(program), Some(pc), Ok(cells)) = (hex(&c[3]), hex(&c[4]), c[5].parse()) {
                    tables
                        .scripts
                        .insert(format!("{name}.{}", &c[1]), (program as u32, pc as u32, params.len(), cells));
                }
            }
        }
        for c in VIRTUAL.captures_iter(&text) {
            // Only plain forwarders: the wrapper's parameters are the call's arguments, in order.
            let params: Vec<&str> =
                c[3].split(',').filter_map(|p| p.trim().rsplit_once(' ').map(|(_, name)| name)).collect();
            let args: Vec<&str> = c[7].split(',').map(str::trim).filter(|a| !a.is_empty()).collect();
            if params == args && !params.is_empty() {
                if let (Ok(slot), Ok(cells)) = (c[5].parse(), c[6].parse()) {
                    tables.virtuals.insert(
                        format!("{name}.{}", &c[2]),
                        VirtualInfo { arity: params.len(), cells, type_name: c[4].to_string(), slot },
                    );
                }
            }
        }
        if name == "Hashes" {
            for c in HASH.captures_iter(&text) {
                let Some(value) = hex(&c[2]) else { continue };
                let plain = c.get(3).and_then(|m| HASH_TEXT.captures(m.as_str())).map(|m| m[1].to_string());
                tables.hashes.insert(c[1].to_string(), HashInfo { value, text: plain });
            }
        }
        if text.contains("private readonly VmValue handle;") {
            let mut view = View { type_name: VM_TYPE.captures(&text).map(|c| c[1].to_string()), ..View::default() };
            let mut aliases = Vec::new();
            for c in PROPERTY.captures_iter(&text) {
                let body = c.get(2).or(c.get(3)).map_or("", |m| m.as_str());
                if let Some(access) = ACCESS.captures(body) {
                    if let (Some(width), Some(offset)) = (Width::of(&access[1]), hex(&access[2])) {
                        view.members.insert(c[1].to_string(), (offset, width));
                    }
                } else if let Some(address) = VIEW_ADDRESS.captures(body.trim()) {
                    if let Some(offset) = hex(&address[1]) {
                        view.addresses.insert(c[1].to_string(), offset);
                    }
                } else if let Some(alias) = ALIAS.captures(body) {
                    aliases.push((c[1].to_string(), alias[1].to_string()));
                }
            }
            for (member, target) in aliases {
                if let Some(found) = view.members.get(&target).copied() {
                    view.members.insert(member, found);
                }
            }
            for matched in BLOCK_SPAN.captures_iter(&text) {
                let offset = u64::from_str_radix(&matched[2], 16).ok();
                let size = matched[1].parse::<u64>().ok();
                if offset == hex(&matched[3]) && size == matched[4].parse().ok() {
                    if let (Some(offset), Some(size)) = (offset, size) {
                        view.spans
                            .entry(offset)
                            .and_modify(|old| {
                                if *old != size {
                                    *old = 0;
                                }
                            })
                            .or_insert(size);
                    }
                }
            }
            tables.views.insert(name.to_string(), view);
        }
        if name == "NewObject" || name == "NewArray" {
            for c in ALLOCATION.captures_iter(&text) {
                tables.allocations.insert(format!("{name}.{}", &c[1]), c[2].to_string());
            }
        }
        if name == "Box" {
            for c in BOXED.captures_iter(&text) {
                let params: Vec<_> = c[2].split(", ").map(|p| p.strip_prefix("VmValue ")).collect();
                let args: Vec<_> = c[4].split(", ").map(Some).collect();
                if params == args {
                    tables.boxes.insert(format!("Box.{}", &c[1]), (c[3].to_string(), args.len()));
                }
            }
        }
        if name == "Callbacks" {
            for c in BINDING.captures_iter(&text) {
                if let (Some(program), Some(pc)) = (hex(&c[2]), hex(&c[3])) {
                    tables.bindings.insert(format!("Callbacks.{}", &c[1]), (program as u32, pc as u32));
                }
            }
        }
        if name.starts_with("Globals_") {
            for c in GLOBAL_ADDRESS.captures_iter(&text) {
                let Some(program) = hex(&c[2]).and_then(|value| u32::try_from(value).ok()) else { continue };
                let Ok(slot) = c[1].parse::<u32>() else { continue };
                if hex(&c[3]) == Some(u64::from(slot)) {
                    tables.global_addresses.insert(format!("{name}.Slot{slot}Address"), (program, slot));
                }
            }
            let program = helper.lines.iter().find_map(|line| {
                let capture = GLOBAL_PROGRAM.captures(line.trim())?;
                u32::try_from(hex(&capture[1])?).ok()
            });
            if let Some(program) = program {
                for c in FULL_GLOBAL.captures_iter(&text) {
                    if let Some(slot) = c.get(1).or_else(|| c.get(2)).and_then(|value| value.as_str().parse().ok()) {
                        tables.full_globals.insert((program, slot));
                    }
                }
            }
        }
        if name == "PairValues" {
            for c in PAIR_METHOD.captures_iter(&text) {
                if c[1] == c[2] {
                    tables.pair_methods.push(c[1].to_string());
                }
            }
        }
    }
    tables
}
