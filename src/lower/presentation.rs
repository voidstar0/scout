//! Final presentation pass. It runs after every other readable pass and replaces VM call and
//! constant scaffolding with generated helpers that perform the identical operation.
//!
//! Every rewrite is local to one expression and keeps its C# type, value, effects and operand
//! evaluation order (see `docs/presentation.md`). A line that does not lex as plain C#, or a
//! candidate whose context is not one of the proven shapes, is left exactly as it was.
use super::Emitter;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{self, Write};
use std::ops::Range;

/// Facts supplied by the emitter. Nothing here is inferred from text.
#[derive(Default)]
pub(crate) struct Context {
    /// Identifier of the listed program and the name of its enclosing C# class.
    pub program: u32,
    pub program_class: String,
    /// Hash-verified program names, already valid identifiers.
    pub program_names: HashMap<u32, String>,
    /// Names of local functions that are not emitted in this listing.
    pub local_names: HashMap<u32, String>,
    /// `Hashes` members exactly as written (including `@`): pushed bits and sign extension.
    pub hashes: HashMap<String, (u64, bool)>,
    /// Static classes, instance methods and plain functions whose parameters are all `VmValue`.
    pub value_classes: HashSet<String>,
    pub value_methods: HashSet<String>,
    pub value_functions: HashSet<String>,
    /// `(function, index)` of declared parameters whose type is a view class, not `VmValue`:
    /// an argument there keeps its explicit `(VmValue)` cast.
    pub typed_parameters: HashSet<(String, usize)>,
    /// Identifiers generated helper classes must not reuse.
    pub reserved: HashSet<String>,
    /// `(builtin, method)` of resolved builtin calls: how their wrapper is named.
    pub builtins: HashMap<(u64, u64), BuiltinName>,
    /// `Hashes` members (as written) that the names table marks as not being hashes.
    pub non_hashes: HashSet<String>,
    /// `(function, index)` of `VmValue` parameters of emitted functions whose every use is
    /// the whole operand of `as_u32(...)` / `as_i32(...)`: bits 32..63 of the argument are
    /// never observed by the callee.
    pub low_parameters: HashSet<(String, usize)>,
}

/// Naming of one builtin method wrapper; every part comes from verified tables.
#[derive(Clone, Debug)]
pub(crate) struct BuiltinName {
    /// Helper class name, e.g. `Builtin_System_Guid` or `Builtin71`.
    pub class: String,
    /// Wrapper name: a hash-verified .NET method name, or `MethodN`.
    pub method: String,
    /// Comment written once above the helper class.
    pub comment: String,
}

/// Decisions of [`unify_hashes`], consumed by the constant writer.
#[derive(Default)]
pub(crate) struct HashPlan {
    /// Sign-extended `Hashes` members declared `uint` because a 32-bit use exists.
    pub narrowed: HashSet<String>,
    /// Class holding pushed constants that are not hashes, when the scheme applies.
    pub constants_class: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    /// Whole statement, no returned slots.
    Void,
    /// One returned slot selected with `[0]` at the call site.
    Single,
    /// The complete `VmValues` result.
    Full,
}

struct HelperClass {
    order: u8,
    comment: String,
    taken: HashSet<(String, usize)>,
    members: BTreeMap<String, String>,
}

#[derive(Default)]
pub(crate) struct Definitions {
    classes: BTreeMap<String, HelperClass>,
    class_of: HashMap<String, String>,
    members: HashMap<String, String>,
    /// Set once the single hash class is in effect for this listing.
    hash_plan: Option<HashPlan>,
    /// Name of the sign-extension adapter, when a rewritten site uses it.
    sign_extend: Option<String>,
    /// Helper classes whose members another writer emits inside its own class of that name.
    external: HashSet<String>,
}

const PROPERTY: usize = usize::MAX;

impl Definitions {
    fn class(&mut self, context: &Context, category: &str, base: &str, order: u8, comment: &str) -> String {
        if let Some(name) = self.class_of.get(category) {
            return name.clone();
        }
        let mut name = base.to_owned();
        while context.reserved.contains(&name) || self.classes.contains_key(&name) || name == context.program_class {
            name.push('_');
        }
        self.class_of.insert(category.to_owned(), name.clone());
        self.classes.insert(
            name.clone(),
            HelperClass { order, comment: comment.to_owned(), taken: HashSet::new(), members: BTreeMap::new() },
        );
        name
    }

    /// Returns `Class.member` for `key`, creating the member with `text(member_name)` once.
    fn member(
        &mut self,
        class: &str,
        key: String,
        base: &str,
        arity: usize,
        sort: String,
        text: impl FnOnce(&str) -> String,
    ) -> String {
        if let Some(qualified) = self.members.get(&key) {
            return qualified.clone();
        }
        let helper = self.classes.get_mut(class).expect("helper class is created before its members");
        let mut name = base.to_owned();
        if name == class {
            name.push('_');
        }
        let bare = |name: &str| name.trim_start_matches('@').to_owned();
        let mut serial = 2;
        // A property and a method, or two methods with the same parameter list, cannot share a name.
        while helper.taken.iter().any(|(old, old_arity)| {
            *old == bare(&name) && (*old_arity == arity || *old_arity == PROPERTY || arity == PROPERTY)
        }) {
            name = format!("{}_{serial}", bare(base));
            serial += 1;
        }
        helper.taken.insert((bare(&name), arity));
        helper.members.insert(format!("{sort}|{}|{arity:020}", bare(&name)), text(&name));
        let qualified = format!("{class}.{name}");
        self.members.insert(key, qualified.clone());
        qualified
    }

    fn call_wrapper(&mut self, class: &str, key: String, base: &str, sort: String, call: &Call) -> String {
        let mut base = base.to_owned();
        if call.shape == Shape::Full && call.returns <= 1 {
            base.push_str("_Values");
        }
        let key = format!("{key}|{}|{:?}", call.parameters.len(), call.shape);
        let parameters = call.parameters.iter().map(|name| format!("VmValue {name}")).collect::<Vec<_>>().join(", ");
        let passed: String = call.parameters.iter().map(|name| format!(", {name}")).collect();
        let (kind, tail) = match call.shape {
            Shape::Void => ("void", ""),
            Shape::Single => ("VmValue", "[0]"),
            Shape::Full => ("VmValues", ""),
        };
        let prefix = call.prefix.clone();
        self.member(class, key, &base, call.parameters.len(), sort, |name| {
            format!("        public static {kind} {name}({parameters}) =>\n            {prefix}{passed}){tail};")
        })
    }

    pub(crate) fn hash_plan(&self) -> Option<&HashPlan> {
        self.hash_plan.as_ref()
    }

    /// Members generated for a class that its owner writes itself (see `external`).
    pub(crate) fn external_members(&self, class: &str) -> Vec<&str> {
        match self.classes.get(class) {
            Some(helper) if self.external.contains(class) => helper.members.values().map(String::as_str).collect(),
            _ => Vec::new(),
        }
    }

    pub(crate) fn write(&self, out: &mut dyn Write) -> io::Result<()> {
        if let Some(name) = &self.sign_extend {
            writeln!(out, "    // A key the bytecode pushes as a signed 32-bit integer: bits 32..63 repeat bit 31.")?;
            writeln!(out, "    private static ulong {name}(uint key) => unchecked((ulong)(int)key);")?;
        }
        let mut classes: Vec<_> = self.classes.iter().collect();
        classes.sort_by_key(|(name, class)| (class.order, name.as_str()));
        for (name, class) in classes {
            if class.members.is_empty() || self.external.contains(name) {
                continue;
            }
            writeln!(out, "    // {}", class.comment)?;
            writeln!(out, "    private static class {name}\n    {{")?;
            for member in class.members.values() {
                writeln!(out, "{member}")?;
            }
            writeln!(out, "    }}")?;
        }
        Ok(())
    }
}

struct Call {
    /// Exact original call text up to, not including, the first forwarded argument.
    prefix: String,
    parameters: Vec<String>,
    returns: u64,
    shape: Shape,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Ident,
    Number,
    Text,
    Comment,
    Punct,
}

#[derive(Clone, Debug)]
struct Token {
    range: Range<usize>,
    kind: Kind,
}

/// Lex one line of emitted C#. Interpolated and raw strings, unterminated literals and
/// non-ASCII text are refused so that nothing inside them can be mistaken for code.
fn lex(line: &str) -> Option<Vec<Token>> {
    if !line.is_ascii() {
        return None;
    }
    const DOUBLE: [&[u8]; 22] = [
        b"==", b"!=", b"<=", b">=", b"&&", b"||", b"=>", b"++", b"--", b"+=", b"-=", b"*=", b"/=", b"%=", b"&=", b"|=",
        b"^=", b"<<", b">>", b"??", b"?.", b"::",
    ];
    let bytes = line.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let start = i;
        let kind = if bytes[i..].starts_with(b"//") {
            i = bytes.len();
            Kind::Comment
        } else if bytes[i..].starts_with(b"/*") {
            i = line[i + 2..].find("*/")? + i + 4;
            Kind::Comment
        } else if c == b'$' || bytes[i..].starts_with(b"\"\"\"") {
            return None;
        } else if bytes[i..].starts_with(b"@\"") {
            i += 2;
            loop {
                match bytes.get(i)? {
                    b'"' if bytes.get(i + 1) == Some(&b'"') => i += 2,
                    b'"' => break,
                    _ => i += 1,
                }
            }
            i += 1;
            Kind::Text
        } else if c == b'"' || c == b'\'' {
            i += 1;
            loop {
                match *bytes.get(i)? {
                    b'\\' => i += 2,
                    end if end == c => break,
                    _ => i += 1,
                }
            }
            i += 1;
            Kind::Text
        } else if c.is_ascii_alphabetic() || c == b'_' || c == b'@' {
            i += 1;
            if c == b'@' && !bytes.get(i).is_some_and(|n| n.is_ascii_alphabetic() || *n == b'_') {
                return None;
            }
            while bytes.get(i).is_some_and(|n| n.is_ascii_alphanumeric() || *n == b'_') {
                i += 1;
            }
            Kind::Ident
        } else if c.is_ascii_digit() {
            while bytes.get(i).is_some_and(|n| {
                n.is_ascii_alphanumeric()
                    || *n == b'_'
                    || *n == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
            }) {
                i += 1;
            }
            Kind::Number
        } else {
            i += if DOUBLE.iter().any(|op| bytes[i..].starts_with(op)) { 2 } else { 1 };
            Kind::Punct
        };
        tokens.push(Token { range: start..i, kind });
    }
    Some(tokens)
}

struct Lexed<'a> {
    line: &'a str,
    tokens: Vec<Token>,
}

impl<'a> Lexed<'a> {
    fn new(line: &'a str) -> Option<Self> {
        Some(Lexed { line, tokens: lex(line)? })
    }
    fn text(&self, index: usize) -> &'a str {
        self.tokens.get(index).map_or("", |token| &self.line[token.range.clone()])
    }
    fn kind(&self, index: usize) -> Option<Kind> {
        self.tokens.get(index).map(|token| token.kind)
    }
    fn punct(&self, index: usize, text: &str) -> bool {
        self.kind(index) == Some(Kind::Punct) && self.text(index) == text
    }
    fn ident(&self, index: usize, text: &str) -> bool {
        self.kind(index) == Some(Kind::Ident) && self.text(index) == text
    }
    fn sequence(&self, start: usize, items: &[&str]) -> bool {
        items.iter().enumerate().all(|(offset, item)| {
            self.text(start + offset) == *item
                && matches!(self.kind(start + offset), Some(Kind::Ident | Kind::Punct | Kind::Number))
        })
    }
    /// Byte range covering tokens `range`.
    fn span(&self, range: Range<usize>) -> Range<usize> {
        self.tokens[range.start].range.start..self.tokens[range.end - 1].range.end
    }
    fn slice(&self, range: Range<usize>) -> &'a str {
        &self.line[self.span(range)]
    }
    /// Previous and next tokens ignoring block comments.
    fn previous(&self, index: usize) -> Option<usize> {
        (0..index).rev().find(|i| self.tokens[*i].kind != Kind::Comment)
    }
    fn next(&self, index: usize) -> Option<usize> {
        (index..self.tokens.len()).find(|i| self.tokens[*i].kind != Kind::Comment)
    }
    /// Arguments of the list opened at `open`: closing token and one token range per argument.
    fn arguments(&self, open: usize) -> Option<(usize, Vec<Range<usize>>)> {
        if !self.punct(open, "(") {
            return None;
        }
        let mut stack = vec![")"];
        let mut arguments = Vec::new();
        let mut start = open + 1;
        for index in open + 1..self.tokens.len() {
            if self.tokens[index].kind != Kind::Punct {
                continue;
            }
            match self.text(index) {
                "(" => stack.push(")"),
                "[" => stack.push("]"),
                close @ (")" | "]") => {
                    if stack.pop() != Some(close) {
                        return None;
                    }
                    if stack.is_empty() {
                        if start < index {
                            arguments.push(start..index);
                        } else if !arguments.is_empty() {
                            return None;
                        }
                        return Some((index, arguments));
                    }
                }
                "," if stack.len() == 1 => {
                    if start == index {
                        return None;
                    }
                    arguments.push(start..index);
                    start = index + 1;
                }
                "{" | "}" | ";" | "=>" => return None,
                _ => {}
            }
        }
        None
    }
    /// The single non-comment token of an argument, if it has exactly one token.
    fn single(&self, argument: &Range<usize>) -> Option<usize> {
        (argument.len() == 1 && self.tokens[argument.start].kind != Kind::Comment).then_some(argument.start)
    }
    /// The call whose argument list directly contains token `at`: its `(` and the argument index.
    fn enclosing(&self, at: usize) -> Option<(usize, usize)> {
        let (mut depth, mut commas) = (0usize, 0usize);
        for index in (0..at).rev() {
            if self.tokens[index].kind != Kind::Punct {
                continue;
            }
            match self.text(index) {
                ")" | "]" | "}" => depth += 1,
                "(" if depth == 0 => return Some((index, commas)),
                "[" | "{" | ";" if depth == 0 => return None,
                "(" | "[" | "{" => depth -= 1,
                "," if depth == 0 => commas += 1,
                _ => {}
            }
        }
        None
    }
    /// Only block or line comments follow `index`.
    fn ends_statement(&self, index: usize) -> bool {
        self.punct(index, ";") && self.tokens[index + 1..].iter().all(|token| token.kind == Kind::Comment)
    }
}

enum Callee<'a> {
    Static(&'a str, &'a str),
    Method(&'a str),
    Function(&'a str),
    New(&'a str),
    Other,
}

fn callee<'a>(lexed: &Lexed<'a>, open: usize) -> Callee<'a> {
    if open == 0 || lexed.kind(open - 1) != Some(Kind::Ident) {
        return Callee::Other;
    }
    let name = lexed.text(open - 1);
    if open >= 2 && lexed.punct(open - 2, ".") {
        if open >= 3 && lexed.kind(open - 3) == Some(Kind::Ident) && !(open >= 4 && lexed.punct(open - 4, ".")) {
            return Callee::Static(lexed.text(open - 3), name);
        }
        return Callee::Method(name);
    }
    if open >= 2 && lexed.ident(open - 2, "new") {
        return Callee::New(name);
    }
    // `Type name(` declares something; only expression keywords may precede a called function.
    if open >= 2
        && matches!(lexed.kind(open - 2), Some(Kind::Ident | Kind::Number | Kind::Text))
        && !matches!(lexed.text(open - 2), "return" | "throw" | "else" | "in" | "is" | "as" | "case")
    {
        return Callee::Other;
    }
    Callee::Function(name)
}

/// The parameter receiving argument `index` of this callee is a `VmValue` (or, for the
/// fixed runtime helpers, a `VmValue`/`ulong` pair that no view or `uint` can bind differently).
fn value_parameter(callee: &Callee, index: usize, context: &Context, definitions: &Definitions) -> bool {
    const RUNTIME: [&str; 5] = ["byte_offset", "as_i32", "as_u32", "as_i64", "as_u64"];
    match *callee {
        Callee::Static("Vm", method) => match method {
            "Script" | "Virtual" | "Native" | "Builtin" => index >= 3,
            "Intrinsic" => index >= 2,
            "NewArray" => index == 1,
            _ => false,
        },
        Callee::Static(class, method) => {
            context.value_classes.contains(class)
                || definitions.classes.get(class).is_some_and(|helper| helper.order != ORDER_HASHES)
                || context.value_methods.contains(method)
        }
        Callee::Method(method) => context.value_methods.contains(method),
        Callee::Function(name) => {
            context.value_functions.contains(name) && !context.typed_parameters.contains(&(name.to_owned(), index))
                || RUNTIME.contains(&name)
                || ["load_", "store_"].iter().any(|prefix| {
                    name.strip_prefix(prefix).is_some_and(|kind| {
                        matches!(
                            kind,
                            "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" | "f32" | "f64" | "ref"
                        )
                    })
                })
        }
        Callee::New(name) => name == "VmValues",
        Callee::Other => false,
    }
}

const ORDER_HASHES: u8 = 0;
const ORDER_SCRIPT: u8 = 1;
const ORDER_VIRTUAL: u8 = 2;
const ORDER_GLOBALS: u8 = 3;
const ORDER_OBJECTS: u8 = 4;
const ORDER_INTRINSICS: u8 = 5;
const ORDER_BUILTINS: u8 = 6;

/// Receiver type of the dispatcher interface that `named.rs` gives role names to. Its other
/// slots are written into the same `Dispatchers` class, so one vtable has one spelling.
pub(crate) const DISPATCHER_TYPE: &str = "type_3E0AE66C72C1603A";
pub(crate) const DISPATCHER_CLASS: &str = "Dispatchers";

struct Pass<'a> {
    context: &'a Context,
    definitions: &'a mut Definitions,
    /// The enclosing function is declared to return one `VmValue` and has no nested bodies.
    returns_value: bool,
    /// Parameters and locals of this function declared with the static type `VmValue`.
    values: HashSet<String>,
    /// Locals of this function declared `VmValue[]`.
    arrays: HashSet<String>,
}

type Edit = (Range<usize>, String);

enum Constant {
    Literal(u32),
    /// A `Hashes` member: its low 32 bits and whether its declaration is sign-extended.
    Hash {
        member: String,
        low: u32,
        wide: bool,
    },
    /// A key this pass already introduced.
    Key(String),
}

/// Run on one emitted function. Lines are rewritten independently; none is added or removed.
pub(crate) fn recover(mut lines: Vec<String>, context: &Context, definitions: &mut Definitions) -> Vec<String> {
    let lexed: Vec<_> = lines.iter().map(|line| Lexed::new(line)).collect();
    // Lambdas, delegates and local functions may return something other than the declared type.
    let lambda = lexed.iter().flatten().any(|line| {
        (0..line.tokens.len()).any(|i| line.punct(i, "=>") || line.ident(i, "delegate") || line.ident(i, "yield"))
    });
    let headers = lexed.iter().flatten().filter(|line| declaration_header(line)).count();
    let nested = lambda || headers != 1;
    let signature = lexed.iter().flatten().find_map(|line| {
        let at = (0..line.tokens.len()).find(|i| line.ident(*i, "static"))?;
        (line.kind(at + 2) == Some(Kind::Ident) && line.punct(at + 3, "(")).then(|| line.text(at + 1))
    });
    let returns_value = !nested && signature == Some("VmValue");
    // Static types this pass can see: `VmValue name` and `VmValue[] name` declarations.
    let mut values = HashSet::new();
    let mut arrays = HashSet::new();
    for line in lexed.iter().flatten() {
        for at in 0..line.tokens.len() {
            if !line.ident(at, "VmValue") || at > 0 && (line.punct(at - 1, ".") || line.ident(at - 1, "new")) {
                continue;
            }
            let (name, set) = if line.punct(at + 1, "[") && line.punct(at + 2, "]") {
                (at + 3, &mut arrays)
            } else {
                (at + 1, &mut values)
            };
            if line.kind(name) == Some(Kind::Ident)
                && [";", "=", ",", ")"].iter().any(|next| line.punct(name + 1, next))
            {
                set.insert(line.text(name).to_owned());
            }
        }
    }
    let mut pass = Pass { context, definitions, returns_value, values, arrays };
    let mut edited_lines: Vec<(usize, String)> = Vec::new();
    for (idx, (line, initial_lexed)) in lines.iter().zip(lexed).enumerate() {
        let mut owned: Option<String> = None;
        for step in 0..2 {
            // Each edit removes the scaffolding it matched, so the loop terminates; the bound
            // only protects against an unforeseen self-reproducing rewrite.
            for _ in 0..256 {
                let edits = if let Some(ref text) = owned {
                    let Some(lex) = Lexed::new(text) else { break };
                    if step == 0 { pass.constant_edit(&lex) } else { pass.wrapper_edit(&lex) }
                } else {
                    let Some(lex) = initial_lexed.as_ref() else { break };
                    if step == 0 { pass.constant_edit(lex) } else { pass.wrapper_edit(lex) }
                };
                let Some(mut edits) = edits else { break };
                let text = owned.get_or_insert_with(|| line.clone());
                edits.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
                for (range, repl) in edits {
                    text.replace_range(range, &repl);
                }
            }
        }
        if let Some(text) = owned {
            edited_lines.push((idx, text));
        }
    }
    for (idx, text) in edited_lines {
        lines[idx] = text;
    }
    lines
}

/// `Type name(` or `modifiers Type name(` at the start of a line: a method or local function.
fn declaration_header(line: &Lexed) -> bool {
    let Some(open) = (0..line.tokens.len()).find(|i| line.kind(*i) != Some(Kind::Ident)) else { return false };
    open >= 2
        && line.punct(open, "(")
        && !matches!(
            line.text(0),
            "return"
                | "else"
                | "throw"
                | "new"
                | "case"
                | "goto"
                | "await"
                | "yield"
                | "in"
                | "is"
                | "as"
                | "out"
                | "ref"
        )
}

fn hex_literal(text: &str) -> Option<u32> {
    let digits = text.strip_prefix("0x")?;
    let digits = match digits.len() {
        9 => digits.strip_suffix('U')?,
        18 => digits.strip_suffix("UL")?,
        _ => return None,
    };
    digits
        .bytes()
        .all(|c| c.is_ascii_hexdigit())
        .then(|| u64::from_str_radix(digits, 16).ok())
        .flatten()
        .map(|v| v as u32)
}

impl Pass<'_> {
    fn hash_class(&mut self) -> String {
        self.definitions.class(
            self.context,
            "hashes",
            "Hash32",
            ORDER_HASHES,
            "Unsigned 32-bit hash keys: the low 32 bits of the Hashes constants with the same names. Hashes holds each value as the bytecode pushes it, sign-extended to 64 bits when bit 31 is set.",
        )
    }

    /// A constant whose low 32 bits are known, starting at token `at`, and the token after it.
    /// Recognition has no effect; `key` creates the `uint` constant once a rewrite is certain.
    fn constant(&self, lexed: &Lexed, at: usize) -> Option<(usize, Constant)> {
        if lexed.kind(at) == Some(Kind::Number) {
            return hex_literal(lexed.text(at)).map(|bits| (at + 1, Constant::Literal(bits)));
        }
        if lexed.kind(at) != Some(Kind::Ident) || !lexed.punct(at + 1, ".") || lexed.kind(at + 2) != Some(Kind::Ident) {
            return None;
        }
        if at > 0 && lexed.punct(at - 1, ".") || lexed.punct(at + 3, ".") || lexed.punct(at + 3, "(") {
            return None;
        }
        let member = lexed.text(at + 2);
        if lexed.text(at) == "Hashes" {
            let (bits, wide) = *self.context.hashes.get(member)?;
            if !wide && bits > u64::from(u32::MAX) {
                return None;
            }
            return Some((at + 3, Constant::Hash { member: member.to_owned(), low: bits as u32, wide }));
        }
        let class = self.definitions.class_of.get("hashes")?;
        let qualified = format!("{class}.{member}");
        (lexed.text(at) == class && self.definitions.members.values().any(|known| *known == qualified))
            .then_some((at + 3, Constant::Key(qualified)))
    }

    /// `(ulong)as_u32(K)` or `K`, as accepted inside `as_i32(...)` / `as_u32(...)`.
    fn truncated_constant(&self, lexed: &Lexed, at: usize) -> Option<(usize, Constant)> {
        if lexed.sequence(at, &["(", "ulong", ")", "as_u32", "("]) {
            let (end, value) = self.constant(lexed, at + 5)?;
            return lexed.punct(end, ")").then_some((end + 1, value));
        }
        self.constant(lexed, at)
    }

    /// The `uint` expression holding the low 32 bits of `constant`.
    fn key(&mut self, constant: Constant) -> String {
        match constant {
            Constant::Literal(bits) => format!("0x{bits:08X}U"),
            Constant::Key(qualified) => qualified,
            Constant::Hash { member, low, wide } => {
                // Sign-extended constants are `ulong`; the others already are `uint` with these bits.
                let value = if wide { format!("unchecked((uint)Hashes.{member})") } else { format!("Hashes.{member}") };
                let class = self.hash_class();
                let key = format!("hash|{member}");
                self.definitions.member(&class, key, &member, PROPERTY, format!("{low:08X}"), |name| {
                    format!("        public const uint {name} = {value}; // 0x{low:08X}")
                })
            }
        }
    }

    /// The expression `[start, end)` is converted, by itself, to a `VmValue`-compatible target.
    fn value_context(&self, lexed: &Lexed, start: usize, end: usize) -> bool {
        let (Some(before), Some(after)) = (lexed.previous(start), lexed.next(end)) else { return false };
        if before + 1 != start || after != end {
            return false;
        }
        if (lexed.punct(before, "(") || lexed.punct(before, ","))
            && (lexed.punct(after, ")") || lexed.punct(after, ","))
        {
            let Some((open, index)) = lexed.enclosing(start) else { return false };
            return lexed.arguments(open).is_some()
                && value_parameter(&callee(lexed, open), index, self.context, self.definitions);
        }
        if !lexed.ends_statement(after) {
            return false;
        }
        if before == 0 && lexed.ident(0, "return") {
            return self.returns_value;
        }
        if !lexed.punct(before, "=") || before == 0 {
            return false;
        }
        if before == 2 && lexed.ident(0, "VmValue") && lexed.kind(1) == Some(Kind::Ident) {
            return true;
        }
        // Assignment to an existing variable, member or element.
        if lexed.kind(0) != Some(Kind::Ident) || matches!(lexed.text(0), "var" | "ref" | "return" | "new") {
            return false;
        }
        // The target must be VmValue-typed, or a `uint` in place of the `ulong` (or a view in
        // place of its cast) could convert differently: boxed into an `object`, or not at all.
        // A local is checked against its declaration and an element against its array's.
        // Members are those of generated helper classes, whose assignable members are VmValue.
        let target = lexed.text(0);
        if before == 1 {
            return target == "_" || self.values.contains(target);
        }
        let mut at = 1;
        let mut element = false;
        let mut links = 0;
        while at < before {
            if lexed.punct(at, ".") && lexed.kind(at + 1) == Some(Kind::Ident) && at + 1 < before {
                at += 2;
                element = false;
            } else if lexed.punct(at, "[") {
                let Some(close) = close_bracket(lexed, at) else { return false };
                if close >= before {
                    return false;
                }
                at = close + 1;
                element = true;
            } else {
                return false;
            }
            links += 1;
        }
        !element || links == 1 && self.arrays.contains(target)
    }

    fn constant_edit(&mut self, lexed: &Lexed) -> Option<Vec<Edit>> {
        const BEFORE_BOOL: [&str; 8] = ["(", ",", "=", "return", "&&", "||", "?", ":"];
        const AFTER_BOOL: [&str; 7] = [")", ",", ";", "&&", "||", "?", ":"];
        const BEFORE_VALUE: [&str; 15] =
            ["(", ",", "=", "==", "!=", "return", "case", "&&", "||", "?", ":", "<", ">", "<=", ">="];
        const AFTER_VALUE: [&str; 13] = [")", ",", ";", ":", "==", "!=", "&&", "||", "?", "<", ">", "<=", ">="];
        for at in 0..lexed.tokens.len() {
            if lexed.tokens[at].kind == Kind::Comment || at > 0 && lexed.punct(at - 1, ".") {
                continue;
            }
            // (ulong)as_u32(K) in a VmValue context.
            if lexed.sequence(at, &["(", "ulong", ")", "as_u32", "("]) {
                if let Some((end, value)) = self.truncated_constant(lexed, at) {
                    if self.value_context(lexed, at, end) {
                        return Some(vec![(lexed.span(at..end), self.key(value))]);
                    }
                }
            }
            // unchecked((uint)K): already a uint constant with these bits.
            if lexed.sequence(at, &["unchecked", "(", "(", "uint", ")"]) {
                if let Some((end, value)) = self.constant(lexed, at + 5) {
                    if lexed.punct(end, ")") {
                        return Some(vec![(lexed.span(at..end + 1), self.key(value))]);
                    }
                }
            }
            // as_i32(A) == as_i32(B) with a constant operand: equality of the low 32 bits.
            if lexed.ident(at, "as_i32") && lexed.punct(at + 1, "(") {
                if let Some(edit) = self.equality(lexed, at, &BEFORE_BOOL, &AFTER_BOOL) {
                    return Some(edit);
                }
            }
            // as_u32(K): a uint with these bits wherever it is not an arithmetic operand.
            if lexed.ident(at, "as_u32") && lexed.punct(at + 1, "(") {
                if let Some((end, value)) = self.truncated_constant(lexed, at + 2) {
                    let before = lexed.previous(at).map(|i| lexed.text(i));
                    let after = lexed.next(end + 1).map(|i| lexed.text(i));
                    // Inside a grouping or cast parenthesis the constant could become an operand
                    // of constant arithmetic or of a constant conversion outside it, which the
                    // compiler rejects on overflow. A call or keyword parenthesis cannot.
                    let grouped = lexed.previous(at).is_some_and(|open| {
                        lexed.punct(open, "(")
                            && (open == 0
                                || lexed.kind(open - 1) != Some(Kind::Ident)
                                || matches!(
                                    lexed.text(open - 1),
                                    "return" | "throw" | "case" | "else" | "in" | "is" | "as" | "do" | "goto" | "new"
                                ))
                    });
                    if lexed.punct(end, ")")
                        && !grouped
                        && before.is_some_and(|text| BEFORE_VALUE.contains(&text))
                        && after.is_some_and(|text| AFTER_VALUE.contains(&text))
                    {
                        return Some(vec![(lexed.span(at..end + 1), self.key(value))]);
                    }
                }
            }
            // ((VmValue)name): the implicit conversion is the same one the cast performs.
            if lexed.sequence(at, &["(", "(", "VmValue", ")"])
                && lexed.kind(at + 4) == Some(Kind::Ident)
                && lexed.punct(at + 5, ")")
                && !lexed.punct(at + 6, ".")
                && !lexed.punct(at + 6, "[")
            {
                let name = lexed.text(at + 4);
                if self.value_context(lexed, at, at + 6) {
                    return Some(vec![(lexed.span(at..at + 6), name.to_owned())]);
                }
                let before = lexed.previous(at).map(|i| lexed.text(i));
                let after = lexed.next(at + 6).map(|i| lexed.text(i));
                if before.is_some_and(|text| matches!(text, "(" | "," | "=" | "return"))
                    && after.is_some_and(|text| matches!(text, ")" | "," | ";"))
                    && lexed.previous(at).is_some_and(|i| i + 1 == at)
                {
                    return Some(vec![(lexed.span(at..at + 6), format!("(VmValue){name}"))]);
                }
            }
        }
        None
    }

    fn equality(&mut self, lexed: &Lexed, at: usize, before: &[&str], after: &[&str]) -> Option<Vec<Edit>> {
        let (left_close, left) = lexed.arguments(at + 1)?;
        let operator = left_close + 1;
        if left.len() != 1 || !(lexed.punct(operator, "==") || lexed.punct(operator, "!=")) {
            return None;
        }
        if !lexed.ident(operator + 1, "as_i32") {
            return None;
        }
        let (right_close, right) = lexed.arguments(operator + 2)?;
        if right.len() != 1 {
            return None;
        }
        let previous = lexed.previous(at).map(|i| lexed.text(i))?;
        let next = lexed.next(right_close + 1).map(|i| lexed.text(i))?;
        if !before.contains(&previous) || !after.contains(&next) {
            return None;
        }
        let whole = |argument: &Range<usize>| {
            self.truncated_constant(lexed, argument.start)
                .filter(|(end, _)| *end == argument.end)
                .map(|(_, value)| value)
        };
        let (left_constant, right_constant) = (whole(&left[0]), whole(&right[0]));
        if left_constant.is_none() && right_constant.is_none() {
            return None;
        }
        let mut operand = |constant: Option<Constant>, name: usize, close: usize| match constant {
            Some(value) => (lexed.span(name..close + 1), self.key(value)),
            None => (lexed.tokens[name].range.clone(), "as_u32".to_owned()),
        };
        Some(vec![operand(left_constant, at, left_close), operand(right_constant, operator + 1, right_close)])
    }

    fn wrapper_edit(&mut self, lexed: &Lexed) -> Option<Vec<Edit>> {
        for at in 0..lexed.tokens.len() {
            if at > 0 && lexed.punct(at - 1, ".") {
                continue;
            }
            if lexed.ident(at, "store_u64") && at == 0 {
                if let Some(edit) = self.global_store(lexed) {
                    return Some(edit);
                }
            }
            if !lexed.ident(at, "Vm") || !lexed.punct(at + 1, ".") || lexed.kind(at + 2) != Some(Kind::Ident) {
                continue;
            }
            let edit = match lexed.text(at + 2) {
                "Script" => self.script(lexed, at),
                "Virtual" => self.virtual_call(lexed, at),
                "Builtin" => self.builtin(lexed, at),
                "Intrinsic" => self.intrinsic(lexed, at),
                "Globals" => self.global_read(lexed, at),
                "Address" => self.global_address(lexed, at),
                "NewObject" | "NewArray" => self.allocation(lexed, at),
                _ => None,
            };
            if edit.is_some() {
                return edit;
            }
        }
        None
    }

    /// Classify the use of the call `Vm.X(...)` starting at token `at` with closing token `close`.
    /// Returns the shape and the token after the replaced expression.
    fn shape(&self, lexed: &Lexed, at: usize, close: usize, returns: u64) -> (Shape, usize) {
        if returns == 1 && lexed.punct(close + 1, "[") && lexed.text(close + 2) == "0" && lexed.punct(close + 3, "]") {
            (Shape::Single, close + 4)
        } else if returns == 0 && at == 0 && lexed.ends_statement(close + 1) {
            (Shape::Void, close + 1)
        } else {
            (Shape::Full, close + 1)
        }
    }

    fn forward(
        &mut self,
        lexed: &Lexed,
        at: usize,
        fixed: usize,
        first: &str,
        returns: u64,
    ) -> Option<(Call, usize, Vec<String>)> {
        let (close, arguments) = lexed.arguments(at + 3)?;
        let forwarded = &arguments[fixed..];
        // A sole variadic argument that is `default`, `null` or an array binds to the `params`
        // array itself; a wrapper parameter would turn it into one VmValue element.
        if let [only] = forwarded {
            let first = lexed.text(only.start);
            let array = match lexed.single(only) {
                Some(token) => matches!(first, "default" | "null") || self.arrays.contains(lexed.text(token)),
                None => first == "new" || lexed.sequence(only.start, &["Vm", ".", "Globals", "("]),
            };
            if array {
                return None;
            }
        }
        let (shape, end) = self.shape(lexed, at, close, returns);
        let parameters = (0..forwarded.len())
            .map(|index| if index == 0 && !first.is_empty() { first.to_owned() } else { format!("arg{index}") })
            .collect();
        let prefix =
            lexed.line[lexed.tokens[at].range.start..lexed.tokens[arguments[fixed - 1].end - 1].range.end].to_owned();
        let passed = forwarded.iter().map(|argument| lexed.slice(argument.clone()).to_owned()).collect();
        Some((Call { prefix, parameters, returns, shape }, end, passed))
    }

    fn script(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let (_, arguments) = lexed.arguments(at + 3)?;
        if arguments.len() < 3 {
            return None;
        }
        let literal = |index: usize| lexed.single(&arguments[index]).map(|token| lexed.text(token));
        let program_text = literal(0)?;
        let program = hex_literal(program_text).filter(|_| program_text.len() == 11)?;
        let pc = u32::from_str_radix(literal(1)?.strip_prefix("0x")?, 16).ok()?;
        let returns: u64 = literal(2)?.parse().ok()?;
        let (call, end, passed) = self.forward(lexed, at, 3, "", returns)?;
        let context = self.context;
        let (class, method) = if program == context.program {
            let class = self.definitions.class(
                context,
                "script|self",
                "ThisProgram",
                ORDER_SCRIPT,
                "Calls to functions of this program that are not part of this listing. Each wrapper forwards the identical Vm.Script call; the bytecode address is retained.",
            );
            (class, context.local_names.get(&pc).cloned().unwrap_or_else(|| format!("func_{pc:06X}")))
        } else {
            let name = context.program_names.get(&program).cloned().unwrap_or_else(|| format!("{program:08X}"));
            let class = self.definitions.class(
                context,
                &format!("script|{program:08X}"),
                &format!("Program_{name}"),
                ORDER_SCRIPT,
                &format!("Functions of program 0x{program:08X}. Each wrapper forwards the identical Vm.Script call; func_XXXXXX is the callee's bytecode address, not a recovered name."),
            );
            (class, format!("func_{pc:06X}"))
        };
        let qualified = self.definitions.call_wrapper(
            &class,
            format!("script|{program:08X}|{pc:06X}|{returns}"),
            &method,
            format!("{pc:08X}"),
            &call,
        );
        let mut edits = vec![(lexed.span(at..end), format!("{qualified}({})", passed.join(", ")))];
        // The wrapper name now carries the address that the trailing comment repeated.
        let calls = (0..lexed.tokens.len()).filter(|i| lexed.sequence(*i, &["Vm", ".", "Script", "("])).count();
        let note = format!("func_{pc:06X}");
        if call.shape == Shape::Single {
            if lexed.kind(end) == Some(Kind::Comment) && lexed.text(end) == format!("/* {note} */") {
                edits.push((lexed.tokens[end - 1].range.end..lexed.tokens[end].range.end, String::new()));
            }
        } else if calls == 1 && lexed.ends_statement(end) {
            let last = lexed.tokens.len() - 1;
            if last == end + 1 && lexed.kind(last) == Some(Kind::Comment) && lexed.text(last) == format!("// {note}") {
                edits.push((lexed.tokens[end].range.end..lexed.tokens[last].range.end, String::new()));
            }
        }
        Some(edits)
    }

    fn virtual_call(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let (_, arguments) = lexed.arguments(at + 3)?;
        if arguments.len() < 3 {
            return None;
        }
        let type_name = plain_string(lexed, lexed.single(&arguments[0])?)?;
        let decimal =
            |index: usize| lexed.single(&arguments[index]).and_then(|token| lexed.text(token).parse::<u64>().ok());
        let (slot, returns) = (decimal(1)?, decimal(2)?);
        let (call, end, passed) = self.forward(lexed, at, 3, "receiver", returns)?;
        let class = if type_name == DISPATCHER_TYPE {
            // `named.rs` owns this class and writes these members beside its role-named ones.
            let category = format!("virtual|{type_name}");
            self.definitions.class_of.insert(category, DISPATCHER_CLASS.to_owned());
            self.definitions.external.insert(DISPATCHER_CLASS.to_owned());
            self.definitions.classes.entry(DISPATCHER_CLASS.to_owned()).or_insert_with(|| HelperClass {
                order: ORDER_VIRTUAL,
                comment: String::new(),
                taken: ["Inferred_RegisterFactory", "Inferred_RegisterParticipant"]
                    .into_iter()
                    .map(|name| (name.to_owned(), 3))
                    .collect(),
                members: BTreeMap::new(),
            });
            DISPATCHER_CLASS.to_owned()
        } else {
            self.definitions.class(
                self.context,
                &format!("virtual|{type_name}"),
                &format!("Virtual_{}", identifier(type_name).trim_start_matches('@')),
                ORDER_VIRTUAL,
                &format!("Virtual methods resolved through \"{type_name}\". Each wrapper forwards the identical Vm.Virtual call; slot numbers are retained, not recovered method names."),
            )
        };
        let qualified = self.definitions.call_wrapper(
            &class,
            format!("virtual|{type_name}|{slot}|{returns}"),
            &format!("Slot{slot}"),
            format!("{slot:020}"),
            &call,
        );
        Some(vec![(lexed.span(at..end), format!("{qualified}({})", passed.join(", ")))])
    }

    /// `Vm.Builtin(type, method, returns, args...)` with a resolved signature.
    fn builtin(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let (_, arguments) = lexed.arguments(at + 3)?;
        if arguments.len() < 3 {
            return None;
        }
        let decimal =
            |index: usize| lexed.single(&arguments[index]).and_then(|token| lexed.text(token).parse::<u64>().ok());
        let (builtin, method, returns) = (decimal(0)?, decimal(1)?, decimal(2)?);
        let name = self.context.builtins.get(&(builtin, method))?.clone();
        let (call, end, passed) = self.forward(lexed, at, 3, "", returns)?;
        let class = self.definitions.class(
            self.context,
            &format!("builtin|{builtin}"),
            &name.class,
            ORDER_BUILTINS,
            &name.comment,
        );
        let qualified = self.definitions.call_wrapper(
            &class,
            format!("builtin|{builtin}|{method}|{returns}"),
            &name.method,
            format!("{method:020}"),
            &call,
        );
        Some(vec![(lexed.span(at..end), format!("{qualified}({})", passed.join(", ")))])
    }

    fn intrinsic(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let (_, arguments) = lexed.arguments(at + 3)?;
        if arguments.len() < 2 {
            return None;
        }
        let name = plain_string(lexed, lexed.single(&arguments[0])?)?;
        let returns: u64 = lexed.text(lexed.single(&arguments[1])?).parse().ok()?;
        let (call, end, passed) = self.forward(lexed, at, 2, "", returns)?;
        let generic = name.strip_suffix('>').and_then(|rest| rest.split_once('<')).filter(|(operation, inner)| {
            !operation.is_empty() && !inner.is_empty() && operation.bytes().all(|c| c.is_ascii_lowercase() || c == b'_')
        });
        let (class, method) = match generic {
            Some((operation, inner)) => {
                let base: String = operation
                    .split('_')
                    .map(|word| {
                        format!("{}{}", word[..word.len().min(1)].to_ascii_uppercase(), &word[word.len().min(1)..])
                    })
                    .collect();
                let class = self.definitions.class(
                    self.context,
                    &format!("intrinsic|{operation}"),
                    &base,
                    ORDER_INTRINSICS,
                    &format!("Typed \"{operation}<T>\" VM intrinsics, one wrapper per type; each forwards the identical Vm.Intrinsic call."),
                );
                (class, identifier(inner))
            }
            None => {
                let class = self.definitions.class(
                    self.context,
                    "intrinsic",
                    "Intrinsics",
                    ORDER_INTRINSICS,
                    "VM intrinsics. Each wrapper forwards the identical Vm.Intrinsic call.",
                );
                (class, identifier(name))
            }
        };
        let qualified = self.definitions.call_wrapper(
            &class,
            format!("intrinsic|{name}|{returns}"),
            &method,
            name.to_owned(),
            &call,
        );
        Some(vec![(lexed.span(at..end), format!("{qualified}({})", passed.join(", ")))])
    }

    fn globals_class(&mut self, program: u32) -> String {
        let context = self.context;
        let name = if program == context.program {
            "ThisProgram".to_owned()
        } else {
            context.program_names.get(&program).cloned().unwrap_or_else(|| format!("{program:08X}"))
        };
        self.definitions.class(
            context,
            &format!("globals|{program:08X}"),
            &format!("Globals_{name}"),
            ORDER_GLOBALS,
            &format!("Global slots of program 0x{program:08X}, numbered in decimal. Each member performs the identical Vm.Globals access."),
        )
    }

    /// `Vm.Globals(P)` at `at`: the program, its literal text and the closing token.
    fn globals(&self, lexed: &Lexed, at: usize) -> Option<(u32, String, usize)> {
        if !lexed.sequence(at, &["Vm", ".", "Globals", "("]) || !lexed.punct(at + 5, ")") {
            return None;
        }
        let text = lexed.text(at + 4);
        let program = hex_literal(text).filter(|_| lexed.kind(at + 4) == Some(Kind::Number) && text.len() == 11)?;
        Some((program, text.to_owned(), at + 5))
    }

    fn global_read(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let (program, literal, close) = self.globals(lexed, at)?;
        if !lexed.punct(close + 1, "[") || !lexed.punct(close + 3, "]") {
            return None;
        }
        let index_text = lexed.text(close + 2);
        let index = integer(lexed, close + 2)?;
        // Only plain reads: writes, references and member access keep the array element form.
        let before = lexed.previous(at).map(|i| lexed.text(i)).unwrap_or("");
        let after = lexed.next(close + 4).map(|i| lexed.text(i)).unwrap_or("");
        if matches!(before, "ref" | "out" | "in" | "&" | "++" | "--")
            || matches!(
                after,
                "=" | "+="
                    | "-="
                    | "*="
                    | "/="
                    | "%="
                    | "&="
                    | "|="
                    | "^="
                    | "<<"
                    | ">>"
                    | "++"
                    | "--"
                    | "."
                    | "["
                    | "?."
                    | "??"
            )
        {
            return None;
        }
        let class = self.globals_class(program);
        let qualified = self.definitions.member(
            &class,
            format!("global|{program:08X}|{index}|read"),
            &format!("Slot{index}"),
            PROPERTY,
            format!("{index:020}a"),
            |name| format!("        public static VmValue {name} => Vm.Globals({literal})[{index_text}];"),
        );
        Some(vec![(lexed.span(at..close + 4), qualified)])
    }

    /// `Vm.Address(Vm.Globals(P), i)` at `at`: program, literal, index text, index, closing token.
    fn global_cell(&self, lexed: &Lexed, at: usize) -> Option<(u32, String, String, u64, usize)> {
        if !lexed.sequence(at, &["Vm", ".", "Address", "("]) {
            return None;
        }
        let (program, literal, close) = self.globals(lexed, at + 4)?;
        if !lexed.punct(close + 1, ",") || !lexed.punct(close + 3, ")") {
            return None;
        }
        Some((program, literal, lexed.text(close + 2).to_owned(), integer(lexed, close + 2)?, close + 3))
    }

    fn global_address(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let (program, literal, index_text, index, close) = self.global_cell(lexed, at)?;
        let class = self.globals_class(program);
        let qualified = self.definitions.member(
            &class,
            format!("global|{program:08X}|{index}|address"),
            &format!("Slot{index}Address"),
            PROPERTY,
            format!("{index:020}b"),
            |name| format!("        public static VmValue {name} => Vm.Address(Vm.Globals({literal}), {index_text});"),
        );
        Some(vec![(lexed.span(at..close + 1), qualified)])
    }

    /// A number, or a parameter or local declared `VmValue`: reading it has no effect and needs
    /// no conversion, so a wrapper may evaluate it earlier than the raw call did. A view local
    /// would run its conversion operator at the new position.
    fn plain_value(&self, lexed: &Lexed, token: usize) -> bool {
        match lexed.kind(token) {
            Some(Kind::Number) => true,
            Some(Kind::Ident) => self.values.contains(lexed.text(token)),
            _ => false,
        }
    }

    /// `store_u64(Vm.Address(Vm.Globals(P), i), 0, value);` where `value` is one VmValue local or
    /// a literal. Such a value has no effects, so evaluating it before the address cannot be
    /// observed.
    fn global_store(&mut self, lexed: &Lexed) -> Option<Vec<Edit>> {
        if !lexed.punct(1, "(") {
            return None;
        }
        let (program, literal, index_text, index, close) = self.global_cell(lexed, 2)?;
        if !lexed.punct(close + 1, ",")
            || lexed.text(close + 2) != "0"
            || !lexed.punct(close + 3, ",")
            || !self.plain_value(lexed, close + 4)
            || !lexed.punct(close + 5, ")")
            || !lexed.ends_statement(close + 6)
        {
            return None;
        }
        let class = self.globals_class(program);
        let qualified = self.definitions.member(
            &class,
            format!("global|{program:08X}|{index}|store"),
            &format!("StoreSlot{index}"),
            1,
            format!("{index:020}c"),
            |name| {
                format!(
                    "        public static void {name}(VmValue value) =>\n            store_u64(Vm.Address(Vm.Globals({literal}), {index_text}), 0, value);"
                )
            },
        );
        Some(vec![(lexed.span(0..close + 6), format!("{qualified}({})", lexed.text(close + 4)))])
    }

    /// `Vm.NewObject(new VmType(...))`, and `Vm.NewArray(new VmType(...), length)` when the
    /// length is one local or literal (its evaluation cannot be reordered observably).
    fn allocation(&mut self, lexed: &Lexed, at: usize) -> Option<Vec<Edit>> {
        let array = lexed.text(at + 2) == "NewArray";
        let (close, arguments) = lexed.arguments(at + 3)?;
        if arguments.len() != 1 + usize::from(array) {
            return None;
        }
        let descriptor = &arguments[0];
        if !lexed.sequence(descriptor.start, &["new", "VmType", "("]) {
            return None;
        }
        let (descriptor_close, fields) = lexed.arguments(descriptor.start + 2)?;
        if descriptor_close + 1 != descriptor.end || fields.len() != 4 {
            return None;
        }
        let type_name = plain_string(lexed, lexed.single(&fields[0])?)?;
        if fields[1..]
            .iter()
            .any(|field| lexed.single(field).is_none_or(|token| lexed.kind(token) != Some(Kind::Number)))
        {
            return None;
        }
        let descriptor_text = lexed.slice(descriptor.clone()).to_owned();
        let length = if array {
            let token = lexed.single(&arguments[1])?;
            if !self.plain_value(lexed, token) {
                return None;
            }
            Some(lexed.text(token))
        } else {
            None
        };
        let (category, base, comment) = if array {
            ("new_array", "NewArray", "Array allocations. Each wrapper forwards the identical Vm.NewArray call with its original element type descriptor.")
        } else {
            ("new_object", "NewObject", "Object allocations. Each wrapper performs the identical Vm.NewObject call with its original type descriptor.")
        };
        let class = self.definitions.class(self.context, category, base, ORDER_OBJECTS, comment);
        let qualified = self.definitions.member(
            &class,
            format!("{category}|{descriptor_text}"),
            &identifier(type_name),
            usize::from(array),
            type_name.to_owned(),
            |name| {
                if array {
                    format!("        public static VmValue {name}(VmValue length) =>\n            Vm.NewArray({descriptor_text}, length);")
                } else {
                    format!("        public static VmValue {name}() =>\n            Vm.NewObject({descriptor_text});")
                }
            },
        );
        Some(vec![(lexed.span(at..close + 1), format!("{qualified}({})", length.unwrap_or("")))])
    }
}

fn close_bracket(lexed: &Lexed, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for index in open..lexed.tokens.len() {
        if lexed.tokens[index].kind != Kind::Punct {
            continue;
        }
        match lexed.text(index) {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth -= 1;
                if depth == 0 {
                    return (lexed.text(index) == "]").then_some(index);
                }
            }
            _ => {}
        }
    }
    None
}

fn integer(lexed: &Lexed, at: usize) -> Option<u64> {
    if lexed.kind(at) != Some(Kind::Number) {
        return None;
    }
    let text = lexed.text(at);
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => text.parse().ok(),
    }
}

/// Contents of an ordinary string literal without escapes.
fn plain_string<'a>(lexed: &Lexed<'a>, at: usize) -> Option<&'a str> {
    let text = lexed.text(at);
    let inner = text.strip_prefix('"')?.strip_suffix('"')?;
    (lexed.kind(at) == Some(Kind::Text) && !inner.is_empty() && !inner.contains(['\\', '"'])).then_some(inner)
}

/// A valid member name for arbitrary type or intrinsic text; keywords are `@`-escaped.
fn identifier(text: &str) -> String {
    super::source::identifier(text.trim_end_matches(|c: char| !c.is_ascii_alphanumeric()))
}

/// Every simple name used by the emitted functions; helper classes avoid all of them.
pub(crate) fn identifiers(functions: &[Vec<String>]) -> HashSet<String> {
    let mut names = HashSet::new();
    for line in functions.iter().flatten() {
        let Some(lexed) = Lexed::new(line) else { continue };
        for index in 0..lexed.tokens.len() {
            // Member names after a dot cannot hide or collide with a nested helper class.
            if lexed.kind(index) == Some(Kind::Ident) && !(index > 0 && lexed.punct(index - 1, ".")) {
                names.insert(lexed.text(index).trim_start_matches('@').to_owned());
            }
        }
    }
    names
}

/// Parameters of the emitted functions that are declared with a type other than `VmValue`.
pub(crate) fn typed_parameters(functions: &[Vec<String>]) -> HashSet<(String, usize)> {
    let mut typed = HashSet::new();
    for lines in functions {
        for line in lines {
            let Some(lexed) = Lexed::new(line) else { continue };
            if !(lexed.sequence(0, &["public", "static"])
                && matches!(lexed.text(2), "void" | "VmValue" | "VmValues")
                && lexed.kind(3) == Some(Kind::Ident)
                && lexed.punct(4, "("))
            {
                continue;
            }
            if let Some((_, parameters)) = lexed.arguments(4) {
                for (index, parameter) in parameters.iter().enumerate() {
                    if !(parameter.len() == 2 && lexed.ident(parameter.start, "VmValue")) {
                        typed.insert((lexed.text(3).to_owned(), index));
                    }
                }
            }
            break;
        }
    }
    typed
}

/// Names of the functions declared by these emitted bodies.
pub(crate) fn declared_functions(functions: &[Vec<String>]) -> HashSet<String> {
    let mut names = HashSet::new();
    for lines in functions {
        for line in lines {
            let Some(lexed) = Lexed::new(line) else { continue };
            if lexed.sequence(0, &["public", "static"])
                && matches!(lexed.text(2), "void" | "VmValue" | "VmValues")
                && lexed.kind(3) == Some(Kind::Ident)
                && lexed.punct(4, "(")
            {
                names.insert(lexed.text(3).to_owned());
                break;
            }
        }
    }
    names
}

/// `VmValue` parameters of the emitted functions whose every mention is the whole operand of
/// `as_u32(...)` or `as_i32(...)`. Such a function cannot observe bits 32..63 of the argument.
pub(crate) fn low_parameters(functions: &[Vec<String>]) -> HashSet<(String, usize)> {
    let mut low = HashSet::new();
    for lines in functions {
        let Some(signature) = lines.iter().position(|line| {
            Lexed::new(line).is_some_and(|lexed| {
                lexed.sequence(0, &["public", "static"])
                    && matches!(lexed.text(2), "void" | "VmValue" | "VmValues")
                    && lexed.kind(3) == Some(Kind::Ident)
                    && lexed.punct(4, "(")
            })
        }) else {
            continue;
        };
        let header = Lexed::new(&lines[signature]).expect("the signature lexed above");
        let Some((_, parameters)) = header.arguments(4) else { continue };
        let function = header.text(3);
        'parameter: for (index, parameter) in parameters.iter().enumerate() {
            if !(parameter.len() == 2 && header.ident(parameter.start, "VmValue")) {
                continue;
            }
            let name = header.text(parameter.start + 1);
            let bare = name.trim_start_matches('@');
            for line in &lines[signature + 1..] {
                if !line.contains(bare) {
                    continue;
                }
                // An unreadable line that mentions the name could use it in any way.
                let Some(lexed) = Lexed::new(line) else { continue 'parameter };
                for at in 0..lexed.tokens.len() {
                    let token = lexed.text(at);
                    if lexed.kind(at) == Some(Kind::Comment) && token.contains(bare) {
                        continue;
                    }
                    if lexed.kind(at) != Some(Kind::Ident) || token.trim_start_matches('@') != bare {
                        continue;
                    }
                    let member = at > 0 && lexed.punct(at - 1, ".");
                    let truncated = at >= 2
                        && lexed.punct(at - 1, "(")
                        && matches!(lexed.text(at - 2), "as_u32" | "as_i32")
                        && lexed.kind(at - 2) == Some(Kind::Ident)
                        && !(at >= 3 && lexed.punct(at - 3, "."))
                        && lexed.punct(at + 1, ")");
                    if !member && !truncated {
                        continue 'parameter;
                    }
                }
            }
            low.insert((function.to_owned(), index));
        }
    }
    low
}

/// Give every key one name in one class.
///
/// `recover` leaves two spellings: `Hashes.X`, the constant as the bytecode pushes it (`ulong`
/// when sign-extended), and the marker class member `Hash32.X` wherever only the low 32 bits
/// are used. Here each sign-extended member is declared the way most of its uses read it.
/// Declared `uint` (at least as many 32-bit uses as pushed ones): 32-bit uses are `Hashes.X`
/// and each use of the pushed value is wrapped in the sign-extension adapter, which yields the
/// identical `ulong`. Kept as the pushed `ulong` (no 32-bit use, or fewer): pushed uses keep
/// their text and each 32-bit use is `as_u32(Hashes.X)`, the same `uint`. Members that are not
/// sign-extended already are `uint` with the same bits in both spellings. Constants the names table marks as
/// not being hashes move to a separate class under the same rules.
///
/// Nothing is changed unless every line that mentions either class lexes and every member is
/// known: the two-class form stays valid C# with the same values.
pub(crate) fn unify_hashes(functions: &mut [Vec<String>], context: &Context, definitions: &mut Definitions) {
    let marker = definitions.class_of.get("hashes").cloned();
    // Marker member name -> `Hashes` member name, both exactly as written.
    let aliases: HashMap<String, String> = definitions
        .members
        .iter()
        .filter_map(|(key, qualified)| {
            let member = key.strip_prefix("hash|")?;
            Some((qualified.rsplit('.').next()?.to_owned(), member.to_owned()))
        })
        .collect();
    let mentions = |line: &str| line.contains("Hashes") || marker.as_ref().is_some_and(|marker| line.contains(marker));
    let is_class =
        |lexed: &Lexed, at: usize, class: &str| lexed.ident(at, class) && !(at > 0 && lexed.punct(at - 1, "."));
    // Per member: uses of the low 32 bits, and uses of the pushed value that would need the
    // sign-extension adapter if the member were declared `uint`.
    let mut narrow_uses: HashMap<String, usize> = HashMap::new();
    let mut pushed_uses: HashMap<String, usize> = HashMap::new();
    let mut referenced = false;
    for line in functions.iter().flatten().filter(|line| mentions(line)) {
        let Some(lexed) = Lexed::new(line) else { return };
        for at in 0..lexed.tokens.len() {
            let hashes = is_class(&lexed, at, "Hashes");
            let marked = marker.as_ref().is_some_and(|marker| is_class(&lexed, at, marker));
            if !hashes && !marked {
                continue;
            }
            if !lexed.punct(at + 1, ".") || lexed.kind(at + 2) != Some(Kind::Ident) || lexed.punct(at + 3, "(") {
                return;
            }
            let member = lexed.text(at + 2);
            referenced = true;
            if hashes {
                let Some((_, wide)) = context.hashes.get(member) else { return };
                if *wide && !low_argument(&lexed, at, context) {
                    *pushed_uses.entry(member.to_owned()).or_default() += 1;
                }
            } else {
                let Some(original) = aliases.get(member) else { return };
                *narrow_uses.entry(original.clone()).or_default() += 1;
            }
        }
    }
    if !referenced {
        return;
    }
    // The declaration follows the majority, so the adapter lands on the rarer kind of use.
    let narrowed: HashSet<String> = context
        .hashes
        .iter()
        .filter(|(member, (_, wide))| {
            let narrow = narrow_uses.get(*member).copied().unwrap_or(0);
            *wide && narrow > 0 && narrow >= pushed_uses.get(*member).copied().unwrap_or(0)
        })
        .map(|(member, _)| member.clone())
        .collect();
    let taken = |base: &str, definitions: &Definitions| {
        let mut name = base.to_owned();
        while context.reserved.contains(&name)
            || definitions.classes.contains_key(&name)
            || name == context.program_class
        {
            name.push('_');
        }
        name
    };
    let constants = (!context.non_hashes.is_empty()).then(|| taken("Constants", definitions));
    let adapter = taken("SignExtended", definitions);
    let mut adapter_used = false;
    for line in functions.iter_mut().flatten().filter(|line| mentions(line)) {
        let lexed = Lexed::new(line).expect("every mentioning line lexed above");
        let mut edits: Vec<Edit> = Vec::new();
        for at in 0..lexed.tokens.len() {
            let hashes = is_class(&lexed, at, "Hashes");
            let marked = marker.as_ref().is_some_and(|marker| is_class(&lexed, at, marker));
            if !hashes && !marked {
                continue;
            }
            let written = lexed.text(at + 2);
            let member = if hashes { written } else { aliases[written].as_str() };
            let class = match &constants {
                Some(class) if context.non_hashes.contains(member) => class.as_str(),
                _ => "Hashes",
            };
            let key = format!("{class}.{member}");
            let wide = context.hashes.get(member).is_some_and(|(_, wide)| *wide);
            // Anywhere inside a case label (`case Hashes.X:` and the 64-bit form
            // `case unchecked((ulong)Hashes.X):`), a `goto case` or a `const` declaration the
            // use must stay a constant expression: no adapter call there (audit PR1).
            let label = constant_context(&lexed, at);
            let text = if !wide || hashes != narrowed.contains(member) {
                // The use and the declaration agree: a 32-bit use of a `uint`, or a pushed use
                // of the pushed `ulong`.
                key
            } else if !hashes {
                // A 32-bit use of a member kept as pushed. A case label needs a constant.
                if label {
                    format!("unchecked((uint){key})")
                } else {
                    format!("as_u32({key})")
                }
            } else if label
                && at >= 5
                && ["unchecked", "(", "(", "ulong", ")"]
                    .iter()
                    .enumerate()
                    .all(|(i, piece)| lexed.text(at - 5 + i) == *piece)
            {
                // Already inside `unchecked((ulong)...)`: the inner cast alone sign-extends.
                format!("(int){key}")
            } else if label {
                // The same sign extension as a constant cast.
                format!("unchecked((ulong)(int){key})")
            } else if low_argument(&lexed, at, context) {
                key
            } else {
                adapter_used = true;
                format!("{adapter}({key})")
            };
            edits.push((lexed.span(at..at + 3), text));
        }
        drop(lexed);
        for (range, text) in edits.into_iter().rev() {
            line.replace_range(range, &text);
        }
    }
    if let Some(marker) = &marker {
        definitions.classes.remove(marker);
    }
    if adapter_used {
        definitions.sign_extend = Some(adapter);
    }
    definitions.hash_plan = Some(HashPlan { narrowed, constants_class: constants });
}

/// The token at `at` sits where C# requires a constant expression: in a `case` label, after
/// `goto case`, or in a `const` declaration.
fn constant_context(lexed: &Lexed, at: usize) -> bool {
    (0..at).any(|before| {
        lexed.kind(before) == Some(Kind::Ident)
            && matches!(lexed.text(before), "case" | "const")
            && !(before > 0 && lexed.punct(before - 1, "."))
    })
}

/// `Hashes.X` at `at` is, by itself, an operand whose bits 32..63 are never observed: the
/// operand of `as_u32(...)` / `as_i32(...)`, or the argument of a direct call to an emitted
/// function whose parameter there is only ever read through those two.
fn low_argument(lexed: &Lexed, at: usize, context: &Context) -> bool {
    let (Some(before), Some(after)) = (lexed.previous(at), lexed.next(at + 3)) else { return false };
    if before + 1 != at
        || !(lexed.punct(before, "(") || lexed.punct(before, ","))
        || !(lexed.punct(after, ")") || lexed.punct(after, ","))
    {
        return false;
    }
    let Some((open, index)) = lexed.enclosing(at) else { return false };
    match callee(lexed, open) {
        // The runtime's own 32-bit reads: the whole operand of `as_u32(...)` / `as_i32(...)`.
        Callee::Function("as_u32" | "as_i32") => {
            index == 0 && lexed.punct(before, "(") && lexed.punct(after, ")") && before == open
        }
        Callee::Function(name) => {
            lexed.arguments(open).is_some() && context.low_parameters.contains(&(name.to_owned(), index))
        }
        _ => false,
    }
}

/// Add a spelling to a full-width Murmur64 literal without changing its value or lowering.
pub(super) fn annotate_field_hashes(text: &str) -> String {
    let mut output = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let mut start = 0;
        if line.contains("UL") {
            for token in lex(line).into_iter().flatten().filter(|token| token.kind == Kind::Number) {
                let literal = &line[token.range.clone()];
                let spelling = literal
                    .strip_prefix("0x")
                    .and_then(|text| text.strip_suffix("UL"))
                    .filter(|digits| digits.len() == 16)
                    .and_then(|digits| u64::from_str_radix(digits, 16).ok())
                    .and_then(crate::names::field_constant);
                if let Some(spelling) = spelling {
                    let end = token.range.end;
                    output.push_str(&line[start..end]);
                    output.push_str(&format!(" /* {} (Murmur64) */", crate::text::ascii_string_literal(spelling)));
                    start = end;
                }
            }
        }
        output.push_str(&line[start..]);
    }
    output
}

/// Shorten the 16-digit type hashes inside generated identifiers (`Object_<hash>`,
/// `type_<hash>` and names built from them) to their shortest unique prefix of at least eight
/// digits. String literals keep the full name, so every `VmType("type_<hash>", ...)` descriptor
/// and wrapper comment still states the identity once. This is a consistent renaming of
/// identifiers over the whole listing; a hash whose short form would meet an existing
/// identifier is left alone.
pub(crate) fn shorten_type_hashes(text: &str) -> String {
    // Identifier tokens outside string literals, with comments included (their quoted strings
    // are skipped too).
    fn identifiers(text: &str) -> Vec<Range<usize>> {
        let bytes = text.as_bytes();
        let mut ranges = Vec::new();
        let mut i = 0;
        let mut comment = false;
        while i < bytes.len() {
            let c = bytes[i];
            if c == b'\n' {
                comment = false;
                i += 1;
            } else if !comment && bytes[i..].starts_with(b"//") {
                comment = true;
                i += 2;
            } else if c == b'"' || (c == b'\'' && !comment) {
                i += 1;
                while i < bytes.len() && bytes[i] != c && bytes[i] != b'\n' {
                    i += if bytes[i] == b'\\' && !comment { 2 } else { 1 };
                }
                i = (i + 1).min(bytes.len());
            } else if c.is_ascii_alphabetic() || c == b'_' {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                ranges.push(start..i);
            } else if c.is_ascii_digit() {
                // Numbers, including hex literals and suffixes, are not identifiers.
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                i += 1;
            }
        }
        ranges
    }
    // Positions of `Object_<16 hex>` / `type_<16 hex>` segments inside one identifier.
    fn hashes(name: &str) -> Vec<Range<usize>> {
        let bytes = name.as_bytes();
        let mut found = Vec::new();
        for prefix in ["Object_", "type_"] {
            let mut from = 0;
            while let Some(offset) = name[from..].find(prefix) {
                let start = from + offset;
                let digits = start + prefix.len();
                let boundary = start == 0 || bytes[start - 1] == b'_';
                let hex = name
                    .get(digits..digits + 16)
                    .is_some_and(|hash| hash.bytes().all(|c| c.is_ascii_digit() || (b'A'..=b'F').contains(&c)));
                let ends = bytes.get(digits + 16).is_none_or(|c| *c == b'_');
                if boundary && hex && ends {
                    found.push(digits..digits + 16);
                }
                from = digits;
            }
        }
        found.sort_by_key(|range| range.start);
        found
    }
    let tokens = identifiers(text);
    let existing: HashSet<&str> = tokens.iter().map(|range| &text[range.clone()]).collect();
    let mut all: Vec<&str> =
        existing.iter().flat_map(|name| hashes(name).into_iter().map(|range| &name[range])).collect();
    all.sort_unstable();
    all.dedup();
    if all.is_empty() {
        return text.to_owned();
    }
    let mut short: HashMap<&str, &str> = all
        .iter()
        .map(|hash| {
            let length =
                (8..16).find(|length| all.iter().filter(|other| other[..*length] == hash[..*length]).count() == 1);
            (*hash, &hash[..length.unwrap_or(16)])
        })
        .collect();
    let rename = |name: &str, short: &HashMap<&str, &str>| {
        let mut renamed = name.to_owned();
        for range in hashes(name).into_iter().rev() {
            renamed.replace_range(range.clone(), short[&name[range]]);
        }
        renamed
    };
    // A shortened identifier must not coincide with one that already exists.
    loop {
        let clash: Vec<&str> = existing
            .iter()
            .filter(|name| {
                let renamed = rename(name, &short);
                renamed != **name && existing.contains(renamed.as_str())
            })
            .flat_map(|name| hashes(name).into_iter().map(|range| &name[range]))
            .collect();
        if clash.is_empty() {
            break;
        }
        for hash in clash {
            short.insert(hash, hash);
        }
    }
    let mut output = String::with_capacity(text.len());
    let mut at = 0;
    for range in tokens {
        let name = &text[range.clone()];
        if name.len() < 21 {
            continue;
        }
        let renamed = rename(name, &short);
        if renamed != name {
            output.push_str(&text[at..range.start]);
            output.push_str(&renamed);
            at = range.end;
        }
    }
    output.push_str(&text[at..]);
    output
}

/// Break `//` comment lines longer than `limit` at word boundaries, keeping the indentation.
/// Only whole-line comments are touched, so code and trailing comments are unaffected.
pub(crate) fn wrap_comments(text: &str, limit: usize) -> String {
    let mut output = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let body = line.trim_end_matches('\n');
        let indent = &body[..body.len() - body.trim_start().len()];
        let Some(comment) = body.trim_start().strip_prefix("// ") else {
            output.push_str(line);
            continue;
        };
        if body.len() <= limit || !body.is_ascii() {
            output.push_str(line);
            continue;
        }
        let width = limit.saturating_sub(indent.len() + 3).max(40);
        let mut current = String::new();
        for word in comment.split(' ') {
            if !current.is_empty() && current.len() + 1 + word.len() > width {
                output.push_str(&format!("{indent}// {current}\n"));
                current.clear();
            }
            if !current.is_empty() {
                current.push(' ');
            }
            current.push_str(word);
        }
        output.push_str(&format!("{indent}// {current}"));
        if line.ends_with('\n') {
            output.push('\n');
        }
    }
    output
}

impl Emitter<'_> {
    /// Last whole-script readable pass.
    pub(super) fn present(&mut self, functions: &mut [Vec<String>]) {
        let program = self.context.program;
        let names = &self.context.symbols.hash_names;
        let verified = |hash: u32| {
            names
                .for_program(program.identifier, hash)
                .filter(|name| !name.starts_with('?') && crate::names::joaat(name.as_bytes()) == hash)
                .map(|name| super::source::identifier(name).trim_start_matches('@').to_owned())
        };
        let mut program_names = HashMap::new();
        for import in &program.imports {
            if let Some(name) = verified(import.program_id) {
                program_names.insert(import.program_id, name);
            }
        }
        let program_class = verified(program.identifier)
            .map_or_else(|| format!("Program_{:08X}", program.identifier), |name| format!("Program_{name}"));
        let mut value_classes: HashSet<String> =
            ["Natives", "ScriptCalls", "Callbacks", "Dispatchers"].into_iter().map(str::to_owned).collect();
        value_classes.extend(self.helpers.collections.class_names().map(str::to_owned));
        let context = Context {
            program: program.identifier,
            program_class,
            program_names,
            local_names: self.function_names.clone(),
            hashes: self.helpers.hash_constants.values().map(|constant| constant.member()).collect(),
            value_classes,
            value_methods: self.helpers.handle_pairs.forwarding_methods().map(str::to_owned).collect(),
            value_functions: declared_functions(functions),
            typed_parameters: typed_parameters(functions),
            reserved: identifiers(functions),
            builtins: self.builtin_names(),
            non_hashes: self.helpers.hash_constants.values().filter_map(|constant| constant.non_hash_member()).collect(),
            low_parameters: low_parameters(functions),
        };
        for lines in functions.iter_mut() {
            *lines = recover(std::mem::take(lines), &context, &mut self.helpers.presentation);
        }
        unify_hashes(functions, &context, &mut self.helpers.presentation);
    }

    /// Wrapper names for the resolved builtin methods. The class is named from the builtin's
    /// dual-hash verified type name, the method from its hash-verified .NET name; whatever is
    /// not verified stays numeric.
    fn builtin_names(&self) -> HashMap<(u64, u64), BuiltinName> {
        let symbols = self.context.symbols;
        let mut overload_counts: HashMap<(u64, &str, u64), usize> = HashMap::new();
        for (&(b, m), &name) in &symbols.builtin_method_names {
            if let Some(sig) = symbols.builtins.get(&(b, m)) {
                *overload_counts.entry((b, name, sig.arguments)).or_default() += 1;
            }
        }
        let mut names = HashMap::new();
        for (&(builtin, method), signature) in &symbols.builtins {
            let type_name = self
                .type_info(crate::symbols::BUILTIN_TYPE_BASE | builtin)
                .map(|info| info.name)
                .filter(|name| !name.starts_with("type_"));
            let (class, identity) = match &type_name {
                Some(name) => (
                    format!("Builtin_{}", identifier(name).trim_start_matches('@')),
                    format!("\"{name}\" (both type-name hashes verified)"),
                ),
                None => (format!("Builtin{builtin}"), "whose type name is not recovered".to_owned()),
            };
            let verified = symbols.builtin_method_names.get(&(builtin, method)).copied();
            let method_name = match verified {
                Some(name) => {
                    let base = if name == ".ctor" { "Ctor".to_owned() } else { identifier(name) };
                    // Overloads that a wrapper signature cannot tell apart keep their index.
                    let overloads = overload_counts.get(&(builtin, name, signature.arguments)).copied().unwrap_or(0);
                    if overloads > 1 {
                        format!("{}_{method}", base.trim_start_matches('@'))
                    } else {
                        base
                    }
                }
                None => format!("Method{method}"),
            };
            let comment = format!(
                "Builtin type {builtin}, {identity}. A method carries its .NET name when the case-sensitive hash of that name equals the name hash registered for the method (a numeric suffix is the method index of an overload); MethodN has no match. Each wrapper forwards the identical Vm.Builtin call."
            );
            names.insert((builtin, method), BuiltinName { class, method: method_name, comment });
        }
        names
    }
}

#[cfg(test)]
mod tests;
