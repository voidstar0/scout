//! Late, order-preserving inlining of single-use anonymous temporaries.
//!
//! `copy_prop` forwards only atoms, so a load or call keeps its own temporary. After the record,
//! pair and event passes many of those temporaries sit directly before their only consumer.
//! This pass folds such a declaration into the consumer when C# left-to-right evaluation keeps
//! every load, call and possible fault in its original position relative to all other effects.
//! Anything the pass does not fully parse is left unchanged. See `docs/late-values.md`.
use std::collections::{HashMap, HashSet};
use std::ops::Range;

/// Longest consumer statement (without indentation or a trailing comment) produced by inlining.
const MAX_WIDTH: usize = 180;
/// Longest declaration run examined before one consumer.
const MAX_RUN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Ident,
    Number,
    Text,
    Comment,
    Punct,
}

#[derive(Clone, Debug)]
pub(super) struct Token {
    pub kind: Kind,
    pub range: Range<usize>,
}

/// Tokenize one emitted C# line. Returns `None` for constructs this module never rewrites
/// (non-ASCII text, verbatim/interpolated strings, unterminated literals or comments).
pub(super) fn lex(text: &str) -> Option<Vec<Token>> {
    if !text.is_ascii() {
        return None;
    }
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let kind = if bytes[i..].starts_with(b"//") {
            i = bytes.len();
            Kind::Comment
        } else if bytes[i..].starts_with(b"/*") {
            i += 2;
            while !bytes[i..].starts_with(b"*/") {
                if i >= bytes.len() {
                    return None;
                }
                i += 1;
            }
            i += 2;
            Kind::Comment
        } else if c == b'"' || c == b'\'' {
            i += 1;
            loop {
                match bytes.get(i) {
                    None => return None,
                    Some(b'\\') => i += 2,
                    Some(&b) if b == c => break,
                    Some(_) => i += 1,
                }
            }
            i += 1;
            Kind::Text
        } else if c == b'$' || (c == b'@' && bytes.get(i + 1) == Some(&b'"')) {
            return None;
        } else if c.is_ascii_alphabetic()
            || c == b'_'
            || c == b'@' && bytes.get(i + 1).is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            Kind::Ident
        } else if c.is_ascii_digit() {
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || bytes[i] == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit))
            {
                i += 1;
            }
            Kind::Number
        } else {
            // `TWO_CHAR` holds the compound assignments the passes built on this tokenizer model as
            // writes. Any other one (`%=`, `<<=`, `>>=`, `>>>=`, `??=`) would be split into an
            // operator and `=` and its target taken for a read, so such a line is rejected directly.
            let rem = &bytes[i..];
            if (c == b'%' && rem.starts_with(b"%="))
                || (c == b'<' && rem.starts_with(b"<<="))
                || (c == b'>' && (rem.starts_with(b">>=") || rem.starts_with(b">>>=")))
                || (c == b'?' && rem.starts_with(b"??="))
            {
                return None;
            }
            let two = matches!(
                rem.get(..2),
                Some(
                    b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||" | b"<<" | b">>" | b"++" | b"--" | b"=>"
                        | b"+=" | b"-=" | b"*=" | b"/=" | b"|=" | b"&=" | b"^=" | b"??" | b"->"
                )
            );
            i += if two { 2 } else { 1 };
            Kind::Punct
        };
        if i > bytes.len() {
            return None;
        }
        tokens.push(Token { kind, range: start..i });
    }
    Some(tokens)
}

/// Tokens of the statement itself: block comments and a trailing line comment are removed.
pub(super) fn code_tokens(text: &str) -> Option<Vec<Token>> {
    Some(lex(text)?.into_iter().filter(|token| token.kind != Kind::Comment).collect())
}

pub(super) fn indentation(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

/// Facts about one emitted function that every late value pass relies on.
pub(super) struct Scope {
    /// Parameters and locals declared by a form this module understands.
    pub declared: HashSet<String>,
    /// The subset declared with the static type `VmValue`.
    pub values: HashSet<String>,
    /// Ref locals and every name on a line that uses `ref`, `out` or `in`.
    pub unstable: HashSet<String>,
    /// Line indices of the statements between the function braces.
    pub body: Range<usize>,
    /// The function's declared return type is exactly `VmValue`.
    pub returns_value: bool,
}

const PLAIN_TYPES: [&str; 10] =
    ["VmValue", "VmValues", "var", "bool", "int", "uint", "long", "ulong", "float", "double"];
const HEADERS: [&str; 10] = ["if", "else", "switch", "while", "for", "foreach", "do", "try", "catch", "finally"];
const REFUSED_WORDS: [&str; 9] =
    ["delegate", "unsafe", "fixed", "stackalloc", "await", "yield", "checked", "lock", "using"];

/// Parse the function frame. `None` means some line is outside the understood dialect (local
/// functions, lambdas, multi-line statements, ...) and the caller must leave the function alone.
pub(super) fn scope(lines: &[String]) -> Option<Scope> {
    let signature = lines.iter().position(|line| {
        let text = line.trim_start();
        text.starts_with("public static ") || text.starts_with("private static ")
    })?;
    if lines.get(signature + 1)?.trim() != "{" {
        return None;
    }
    let end = lines.iter().rposition(|line| line.trim() == "}")?;
    let body = signature + 2..end;
    if body.start > body.end || lines[end + 1..].iter().any(|line| !line.trim().is_empty()) {
        return None;
    }
    let mut declared = HashSet::new();
    let mut values = HashSet::new();
    let mut unstable = HashSet::new();

    let header = &lines[signature];
    let tokens = code_tokens(header)?;
    let word = |token: &Token| &header[token.range.clone()];
    let open = tokens.iter().position(|token| word(token) == "(")?;
    if open < 3 || word(tokens.last()?) != ")" || tokens[open - 1].kind != Kind::Ident {
        return None;
    }
    let returns_value = word(&tokens[open - 2]) == "VmValue" && open == 4;
    let parameters = &tokens[open + 1..tokens.len() - 1];
    for parameter in parameters.split(|token| word(token) == ",") {
        match parameter {
            [] if parameters.is_empty() => {}
            [kind, name] if word(kind) == "VmValue" && name.kind == Kind::Ident => {
                declared.insert(word(name).to_owned());
                values.insert(word(name).to_owned());
            }
            _ => return None,
        }
    }

    for line in &lines[body.clone()] {
        let text = line.trim();
        if text.is_empty() || text == "{" || text == "}" || text.starts_with("//") {
            continue;
        }
        let tokens = code_tokens(line)?;
        let word = |token: &Token| &line[token.range.clone()];
        let Some(first) = tokens.first() else { return None };
        let last = word(tokens.last()?);
        // An escaped local (`@name`) may also be spelled without the escape; member names may not.
        let escaped_local = tokens
            .iter()
            .enumerate()
            .any(|(index, token)| word(token).starts_with('@') && (index == 0 || word(&tokens[index - 1]) != "."));
        if escaped_local
            || tokens.iter().any(|token| token.kind == Kind::Ident && REFUSED_WORDS.contains(&word(token)))
            || tokens.iter().any(|token| matches!(word(token), "=>" | "->" | "@" | "{" | "}" | "#"))
        {
            return None;
        }
        let statement = last == ";";
        let label = last == ":" && (tokens.len() == 2 || matches!(word(first), "case" | "default"));
        let header = HEADERS.contains(&word(first));
        if !(statement || label || header) {
            return None;
        }
        // `Type Name(` at the start of a line is a local function, which may capture any local.
        if tokens.len() > 2
            && first.kind == Kind::Ident
            && tokens[1].kind == Kind::Ident
            && word(&tokens[2]) == "("
            && !matches!(word(first), "return" | "new" | "else" | "throw" | "goto" | "case")
        {
            return None;
        }
        if tokens.iter().any(|token| token.kind == Kind::Ident && matches!(word(token), "ref" | "out" | "in")) {
            unstable
                .extend(tokens.iter().filter(|token| token.kind == Kind::Ident).map(|token| word(token).to_owned()));
        }
        if !statement {
            continue;
        }
        let mut at = 0;
        if word(first) == "ref" {
            at = 1;
        }
        let Some(kind) = tokens.get(at) else { continue };
        if !PLAIN_TYPES.contains(&word(kind)) {
            continue;
        }
        let mut value = word(kind) == "VmValue";
        at += 1;
        if tokens.get(at).is_some_and(|token| word(token) == "[")
            && tokens.get(at + 1).is_some_and(|token| word(token) == "]")
        {
            at += 2;
            value = false;
        }
        if let (Some(name), Some(next)) = (tokens.get(at), tokens.get(at + 1)) {
            if name.kind == Kind::Ident && matches!(word(next), "=" | ";") {
                declared.insert(word(name).to_owned());
                if value {
                    values.insert(word(name).to_owned());
                }
            }
        }
    }
    Some(Scope { declared, values, unstable, body, returns_value })
}

/// Occurrences of every identifier that is not a member name.
pub(super) fn variable_counts(lines: &[String]) -> Option<HashMap<String, usize>> {
    let mut counts = HashMap::new();
    for line in lines {
        let tokens = code_tokens(line)?;
        for (index, token) in tokens.iter().enumerate() {
            if token.kind == Kind::Ident && (index == 0 || &line[tokens[index - 1].range.clone()] != ".") {
                *counts.entry(line[token.range.clone()].to_owned()).or_insert(0) += 1;
            }
        }
    }
    Some(counts)
}

pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    let Some(scope) = scope(&lines) else { return lines };
    let Some(counts) = variable_counts(&lines) else { return lines };
    let mut output: Vec<String> = Vec::with_capacity(lines.len());
    for (index, line) in lines.into_iter().enumerate() {
        let mut current = line;
        if scope.body.contains(&index) {
            while let Some((consumed, replacement)) = inline_into(&output, &current, &scope, &counts) {
                output.truncate(output.len() - consumed);
                current = replacement;
            }
        }
        output.push(current);
    }
    output
}

struct Declaration {
    name: String,
    rhs: String,
}

/// Generated value temporaries only; role names assigned by earlier passes stay visible.
fn temporary_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("v_") else { return false };
    let Some((pc, serial)) = rest.split_once('_') else { return false };
    pc.len() == 6
        && pc.bytes().all(|b| b.is_ascii_digit() || (b'A'..=b'F').contains(&b))
        && !serial.is_empty()
        && serial.bytes().all(|b| b.is_ascii_digit())
}

fn declaration(line: &str) -> Option<Declaration> {
    let text = line.trim();
    let (name, rhs) = text.strip_prefix("VmValue ")?.strip_suffix(';')?.split_once(" = ")?;
    if !temporary_name(name) || rhs.trim() != rhs || rhs.is_empty() {
        return None;
    }
    // A trailing line comment would otherwise have hidden the terminator.
    let tokens = lex(text)?;
    (text[tokens.last()?.range.clone()] == *";").then(|| Declaration { name: name.to_owned(), rhs: rhs.to_owned() })
}

fn inline_into(
    output: &[String],
    current: &str,
    scope: &Scope,
    counts: &HashMap<String, usize>,
) -> Option<(usize, String)> {
    let tokens = code_tokens(current)?;
    let mut run = Vec::new();
    for line in output.iter().rev().take(MAX_RUN) {
        let Some(declaration) = declaration(line) else { break };
        let uses = tokens
            .iter()
            .enumerate()
            .filter(|(index, token)| {
                token.kind == Kind::Ident
                    && current[token.range.clone()] == declaration.name
                    && (*index == 0 || &current[tokens[index - 1].range.clone()] != ".")
            })
            .count();
        if indentation(line) != indentation(current)
            || counts.get(&declaration.name) != Some(&2)
            || uses != 1
            || scope.unstable.contains(&declaration.name)
        {
            break;
        }
        run.push(declaration);
    }
    run.reverse();
    (0..run.len()).find_map(|start| Some((run.len() - start, attempt(&run[start..], current, &tokens, scope)?)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Paren {
    Group,
    Pure,
    /// `unchecked(...)`: arithmetic and integer casts inside cannot raise an overflow.
    Unchecked,
    Call,
}

const PURE_FUNCTIONS: [&str; 11] =
    ["as_i8", "as_u8", "as_i16", "as_u16", "as_i32", "as_u32", "as_i64", "as_u64", "as_f32", "as_f64", "unchecked"];
const INTEGER_CASTS: [&str; 8] = ["int", "uint", "long", "ulong", "short", "ushort", "byte", "sbyte"];

/// `(target)source(...)` cannot overflow: every value the reading wrapper returns fits.
fn lossless_cast(target: &str, source: &str) -> bool {
    matches!(
        (target, source),
        ("ulong", "as_u8" | "as_u16" | "as_u32" | "as_u64")
            | ("long", "as_i8" | "as_u8" | "as_i16" | "as_u16" | "as_i32" | "as_u32" | "as_i64")
            | ("uint", "as_u8" | "as_u16" | "as_u32")
            | ("int", "as_i8" | "as_u8" | "as_i16" | "as_u16" | "as_i32")
            | ("ushort", "as_u8" | "as_u16")
            | ("short", "as_i8" | "as_u8" | "as_i16")
            | ("byte", "as_u8")
            | ("sbyte", "as_i8")
    )
}

/// The token at `index` is an operation whose result depends on the overflow-checking context
/// it is compiled in: `+ - * / %` (other than the sign of a literal) or an integer cast that
/// is not a lossless widening of a reading wrapper. In a `CheckForOverflowUnderflow` project
/// such an operation can throw unless an `unchecked(...)` encloses it lexically.
fn overflow_site(text: &str, tokens: &[Token], index: usize) -> bool {
    let word = |at: usize| tokens.get(at).map_or("", |token: &Token| &text[token.range.clone()]);
    let token = &tokens[index];
    match token.kind {
        Kind::Punct => match word(index) {
            "*" | "/" | "%" => true,
            "+" | "-" => {
                // A sign directly before a literal, where no operand precedes it, is constant.
                let unary = index == 0
                    || !(matches!(tokens[index - 1].kind, Kind::Ident | Kind::Number | Kind::Text)
                        || matches!(word(index - 1), ")" | "]"));
                !(unary && tokens.get(index + 1).is_some_and(|next| next.kind == Kind::Number))
            }
            _ => false,
        },
        Kind::Ident => {
            INTEGER_CASTS.contains(&word(index))
                && index > 0
                && word(index - 1) == "("
                && word(index + 1) == ")"
                && !(index > 1 && matches!(word(index - 2), "typeof" | "sizeof" | "default" | "nameof"))
                && !(word(index + 3) == "(" && lossless_cast(word(index), word(index + 2)))
        }
        _ => false,
    }
}

/// Some operation in `text` is outside every `unchecked(...)` of the text itself, so its
/// behavior follows the context the text is placed in. Unparsed text counts as sensitive.
pub(super) fn context_sensitive(text: &str) -> bool {
    let Some(tokens) = code_tokens(text) else { return true };
    let word = |at: usize| &text[tokens[at].range.clone()];
    let mut stack: Vec<bool> = Vec::new();
    for index in 0..tokens.len() {
        match word(index) {
            "(" => stack.push(index > 0 && word(index - 1) == "unchecked"),
            ")" => drop(stack.pop()),
            _ => {}
        }
        if !stack.contains(&true) && overflow_site(text, &tokens, index) {
            return true;
        }
    }
    false
}

/// The identifier at `index` is only read as a value. It is not a receiver, an indexed or
/// null-forgiven operand, an assignment or increment target, or a by-reference argument.
/// Grouping and cast parentheses are looked through, so `(cur).Advance()` and `((T)cur)[0]`
/// count as uses that may change `cur`; a call's closing parenthesis ends the operand, because
/// the callee received a copy.
fn value_read(text: &str, tokens: &[Token], index: usize) -> bool {
    let word = |at: usize| tokens.get(at).map_or("", |token: &Token| &text[token.range.clone()]);
    if index > 0 && matches!(word(index - 1), "++" | "--" | "ref" | "out" | "in") {
        return false;
    }
    let mut next = index + 1;
    while word(next) == ")" {
        // Find the parenthesis this one closes.
        let mut depth = 0usize;
        let mut open = None;
        for at in (0..next).rev() {
            match word(at) {
                ")" | "]" => depth += 1,
                "(" | "[" if depth > 0 => depth -= 1,
                "(" => {
                    open = Some(at);
                    break;
                }
                "[" => return false,
                _ => {}
            }
        }
        let Some(open) = open else { return false };
        let callee =
            open.checked_sub(1).filter(|&at| tokens[at].kind == Kind::Ident).map(|at| word(at)).filter(|name| {
                !keyword(name) && !matches!(*name, "new" | "in" | "out" | "ref" | "case" | "else" | "do")
            });
        if callee.is_some() {
            return true;
        }
        next += 1;
    }
    !matches!(word(next), "." | "[" | "!" | "=" | "++" | "--" | "+=" | "-=" | "*=" | "/=" | "|=" | "&=" | "^=")
}

/// Members generated by `object_views` as set accessors (`REF_10`, `I32_08`, `Value48_18`).
/// A set accessor runs after the assigned expression. A ref-returning member would be evaluated
/// before it, so only this grammar may receive an expression with effects.
fn setter_member(name: &str) -> bool {
    let Some((kind, offset)) = name.rsplit_once('_') else { return false };
    let hex = !offset.is_empty() && offset.bytes().all(|b| b.is_ascii_digit() || (b'A'..=b'F').contains(&b));
    let scalar = matches!(kind, "I8" | "U8" | "I16" | "U16" | "I32" | "U32" | "I64" | "U64" | "F32" | "F64" | "REF");
    let aggregate =
        kind.strip_prefix("Value").is_some_and(|bytes| !bytes.is_empty() && bytes.bytes().all(|b| b.is_ascii_digit()));
    hex && (scalar || aggregate)
}
const CAST_TYPES: [&str; 9] = ["VmValue", "int", "uint", "long", "ulong", "short", "ushort", "byte", "sbyte"];
const ORDERED_OPERATORS: [&str; 16] =
    ["+", "-", "*", "&", "|", "^", "~", "!", "<", ">", "==", "!=", "<=", ">=", "<<", ">>"];

struct Walk<'a> {
    text: &'a str,
    tokens: &'a [Token],
    scope: &'a Scope,
}

impl Walk<'_> {
    fn word(&self, index: usize) -> &str {
        self.tokens.get(index).map_or("", |token| &self.text[token.range.clone()])
    }

    /// Checks tokens `[start, end)`. Every sub-expression that finishes inside the range must be
    /// free of effects and faults: literals, stable locals, named hash constants and pure
    /// conversions of those. A call may only be *open* (its arguments still being evaluated)
    /// when `open_calls` is set; `skip` marks the temporaries being replaced, and `changed`
    /// names locals that an expression inlined later in the statement could mutate.
    fn ordered(
        &self,
        start: usize,
        end: usize,
        open_calls: bool,
        skip: &HashSet<usize>,
        changed: &dyn Fn(usize, &str) -> bool,
    ) -> bool {
        let mut stack = Vec::new();
        let mut i = start;
        while i < end {
            let token = &self.tokens[i];
            let word = self.word(i);
            if skip.contains(&i) {
                i += 1;
                continue;
            }
            // In a checked project this operation can throw, which is an ordered effect.
            if !stack.contains(&Paren::Unchecked) && overflow_site(self.text, self.tokens, i) {
                return false;
            }
            match token.kind {
                Kind::Comment | Kind::Number | Kind::Text => {}
                Kind::Punct => match word {
                    "(" => stack.push(Paren::Group),
                    ")" => match stack.pop() {
                        Some(Paren::Group | Paren::Pure | Paren::Unchecked) => {}
                        Some(Paren::Call) | None => return false,
                    },
                    "," => {}
                    _ if ORDERED_OPERATORS.contains(&word) => {}
                    _ => return false,
                },
                Kind::Ident => {
                    let next = self.word(i + 1);
                    if i > 0 && self.word(i - 1) == "." {
                        return false;
                    }
                    if CAST_TYPES.contains(&word) {
                        if !(i > 0 && self.word(i - 1) == "(" && next == ")") {
                            return false;
                        }
                    } else if matches!(word, "default" | "true" | "false" | "null") {
                    } else if word == "new" {
                        // `new Type(` or `new Outer.Type(`: arguments first, then the constructor.
                        let mut at = i + 1;
                        if self.tokens.get(at).is_none_or(|token| token.kind != Kind::Ident) {
                            return false;
                        }
                        at += 1;
                        if self.word(at) == "." && self.tokens.get(at + 1).is_some_and(|t| t.kind == Kind::Ident) {
                            at += 2;
                        }
                        if self.word(at) != "(" || !open_calls || at >= end {
                            return false;
                        }
                        stack.push(Paren::Call);
                        i = at;
                    } else if next == "(" {
                        if i + 1 >= end {
                            return false;
                        }
                        if word == "unchecked" {
                            stack.push(Paren::Unchecked);
                        } else if PURE_FUNCTIONS.contains(&word) {
                            stack.push(Paren::Pure);
                        } else if open_calls && !keyword(word) {
                            stack.push(Paren::Call);
                        } else {
                            return false;
                        }
                        i += 1;
                    } else if next == "." {
                        if self.tokens.get(i + 2).is_none_or(|token| token.kind != Kind::Ident) {
                            return false;
                        }
                        match self.word(i + 3) {
                            "(" => {
                                // The receiver is read before the arguments; the call happens after.
                                // An undeclared capitalized qualifier is a generated static class.
                                let receiver = if self.scope.declared.contains(word) {
                                    !self.scope.unstable.contains(word)
                                } else {
                                    word.as_bytes()[0].is_ascii_uppercase()
                                };
                                if !receiver || !open_calls || i + 3 >= end {
                                    return false;
                                }
                                stack.push(Paren::Call);
                                i += 3;
                            }
                            "." | "[" => return false,
                            _ if word == "Hashes" && !self.scope.declared.contains(word) => i += 2,
                            _ => return false,
                        }
                    } else if !self.stable(word) || changed(i, word) {
                        return false;
                    }
                }
            }
            i += 1;
        }
        true
    }

    fn stable(&self, name: &str) -> bool {
        self.scope.declared.contains(name) && !self.scope.unstable.contains(name)
    }
}

fn keyword(word: &str) -> bool {
    matches!(
        word,
        "if" | "switch"
            | "while"
            | "for"
            | "foreach"
            | "return"
            | "typeof"
            | "sizeof"
            | "nameof"
            | "default"
            | "catch"
            | "throw"
            | "is"
            | "as"
            | "base"
            | "this"
    )
}

struct Candidate<'a> {
    declaration: &'a Declaration,
    tokens: Vec<Token>,
    pure: bool,
    /// Names whose state an impure expression may change through a member, index or `!` use.
    receivers: HashSet<String>,
    at: usize,
}

fn attempt(run: &[Declaration], current: &str, tokens: &[Token], scope: &Scope) -> Option<String> {
    let word = |index: usize| tokens.get(index).map_or("", |token: &Token| &current[token.range.clone()]);
    let walk = Walk { text: current, tokens, scope };

    // A label on the consumer's own line is a second entry: the statement can then run more
    // often than the declarations above it, which would re-evaluate whatever is folded in.
    if tokens.len() > 1 && word(1) == ":" {
        return None;
    }
    // Statement shape: where the evaluated expression starts and which tokens may hold a use.
    let first = word(0);
    let mut member_target = None;
    let (start, limit, assignment, declares_var) = match first {
        "if" | "switch" => {
            if word(1) != "(" {
                return None;
            }
            let mut depth = 0usize;
            let mut close = None;
            for index in 1..tokens.len() {
                match word(index) {
                    "(" => depth += 1,
                    ")" => {
                        depth -= 1;
                        if depth == 0 {
                            close = Some(index);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            (2, close?, None, false)
        }
        "return" => (1, tokens.len(), None, false),
        _ if keyword(first) || HEADERS.contains(&first) || matches!(first, "goto" | "break" | "continue" | "case") => {
            return None
        }
        _ => {
            if word(tokens.len() - 1) != ";" {
                return None;
            }
            // Only `=` at depth zero is an assignment; compound assignments lex as other tokens.
            let mut depth = 0usize;
            let mut assign = None;
            for index in 0..tokens.len() {
                match word(index) {
                    "(" | "[" => depth += 1,
                    ")" | "]" => depth = depth.checked_sub(1)?,
                    "=" if depth == 0 => {
                        assign = Some(index);
                        break;
                    }
                    _ => {}
                }
            }
            match assign {
                None => (0, tokens.len(), None, false),
                Some(assign) => {
                    let target: Vec<&str> = (0..assign).map(word).collect();
                    let identifier = |index: usize| tokens[index].kind == Kind::Ident && !keyword(word(index));
                    let var = match target.as_slice() {
                        // A declared local (or a discard) is a variable: nothing is evaluated
                        // to reach it. Any other bare name could be a member with an accessor.
                        [name] if identifier(0) && (scope.declared.contains(*name) || *name == "_") => false,
                        [_, ".", member] if identifier(0) && identifier(2) && !scope.unstable.contains(word(0)) => {
                            member_target = Some(*member);
                            false
                        }
                        [kind, _] if PLAIN_TYPES.contains(kind) && identifier(1) => *kind == "var",
                        _ => return None,
                    };
                    (assign + 1, tokens.len(), Some(assign), var)
                }
            }
        }
    };

    // An assignment, increment or compound assignment nested in the consumer could change a
    // local between the declaration's old position and its new one.
    let nested_write = (0..tokens.len()).any(|index| {
        Some(index) != assignment
            && matches!(word(index), "=" | "++" | "--" | "+=" | "-=" | "*=" | "/=" | "|=" | "&=" | "^=")
    });
    if nested_write {
        return None;
    }

    let mut candidates = Vec::new();
    for declaration in run {
        let at = (0..tokens.len()).find(|&index| {
            tokens[index].kind == Kind::Ident
                && word(index) == declaration.name
                && (index == 0 || word(index - 1) != ".")
        })?;
        if at < start || at >= limit {
            return None;
        }
        let rhs_tokens = lex(&declaration.rhs)?;
        let rhs_word = |token: &Token| &declaration.rhs[token.range.clone()];
        if rhs_tokens.iter().any(|token| token.kind == Kind::Comment && rhs_word(token).starts_with("//")) {
            return None;
        }
        let rhs_tokens: Vec<Token> = rhs_tokens.into_iter().filter(|token| token.kind != Kind::Comment).collect();
        // A bare view local would arrive with its own static type instead of `VmValue`.
        if let [only] = rhs_tokens.as_slice() {
            if only.kind == Kind::Ident && !scope.values.contains(rhs_word(only)) {
                return None;
            }
        }
        if rhs_tokens.first().is_some_and(|token| rhs_word(token) == "new")
            && rhs_tokens.get(1).is_some_and(|token| rhs_word(token) == "(")
        {
            return None;
        }
        let mut depth = 0isize;
        for token in &rhs_tokens {
            match rhs_word(token) {
                "(" | "[" => depth += 1,
                ")" | "]" => depth -= 1,
                "=" | "=>" | "++" | "--" | ";" | "{" | "}" | "@" | "->" | "+=" | "-=" | "*=" | "/=" | "|=" | "&="
                | "^=" => return None,
                "ref" | "out" | "in" | "await" | "stackalloc" | "default" | "null" | "new"
                    if token.kind == Kind::Ident && rhs_tokens.len() == 1 =>
                {
                    return None
                }
                "ref" | "out" | "in" | "await" | "stackalloc" | "delegate" if token.kind == Kind::Ident => return None,
                _ => {}
            }
            if depth < 0 {
                return None;
            }
        }
        if depth != 0 {
            return None;
        }
        let rhs_walk = Walk { text: &declaration.rhs, tokens: &rhs_tokens, scope };
        let pure = rhs_walk.ordered(0, rhs_tokens.len(), false, &HashSet::new(), &|_, _| false);
        let receivers = rhs_tokens
            .iter()
            .enumerate()
            .filter(|(index, token)| {
                token.kind == Kind::Ident
                    && (*index == 0 || rhs_word(&rhs_tokens[index - 1]) != ".")
                    && !value_read(&declaration.rhs, &rhs_tokens, *index)
            })
            .map(|(_, token)| rhs_word(token).to_owned())
            .collect();
        candidates.push(Candidate { declaration, tokens: rhs_tokens, pure, receivers, at });
    }

    // Effects keep their declaration order, and nothing with an effect finishes before them.
    let impure: Vec<&Candidate> = candidates.iter().filter(|candidate| !candidate.pure).collect();
    // `local.Member = effect` keeps its order only when Member is a set accessor.
    if !impure.is_empty() && member_target.is_some_and(|member| !setter_member(member)) {
        return None;
    }
    if impure.windows(2).any(|pair| pair[0].at >= pair[1].at) {
        return None;
    }
    let skip: HashSet<usize> = candidates.iter().map(|candidate| candidate.at).collect();
    if let Some(last) = impure.last() {
        let changed = |index: usize, name: &str| {
            impure.iter().any(|candidate| candidate.at > index && candidate.receivers.contains(name))
        };
        if !walk.ordered(start, last.at, true, &skip, &changed) {
            return None;
        }
    }
    // A pure expression may move freely unless something evaluated before its new position
    // could change a local it reads: an inlined effect, or a member, index or `!` use of that
    // local already present in the consumer (for example from an earlier fold).
    for candidate in candidates.iter().filter(|candidate| candidate.pure) {
        let reads: Vec<&str> =
            candidate.tokens.iter().map(|token| &candidate.declaration.rhs[token.range.clone()]).collect();
        if reads.iter().any(|name| impure.iter().any(|other| other.receivers.contains(*name))) {
            return None;
        }
        let touched = (start..candidate.at).any(|index| {
            tokens[index].kind == Kind::Ident
                && (index == 0 || word(index - 1) != ".")
                && reads.contains(&word(index))
                && !value_read(current, tokens, index)
        });
        if touched {
            return None;
        }
    }

    // An `unchecked(...)` already open around a use covers whatever is folded in there. An
    // expression whose own operations are not all inside `unchecked` would change context.
    let covered = |at: usize| {
        let mut enclosing = Vec::new();
        for index in 0..at {
            match word(index) {
                "(" => enclosing.push(index > 0 && word(index - 1) == "unchecked"),
                ")" => drop(enclosing.pop()),
                _ => {}
            }
        }
        enclosing.contains(&true)
    };
    if candidates.iter().any(|candidate| covered(candidate.at) && context_sensitive(&candidate.declaration.rhs)) {
        return None;
    }

    // Each use is a whole VmValue-typed operand, so the inlined expression converts exactly as
    // the declaration did.
    for candidate in &candidates {
        if !value_operand(current, tokens, candidate.at, scope) {
            return None;
        }
        if declares_var && Some(candidate.at - 1) == assignment {
            return None;
        }
    }

    let mut text = current.to_owned();
    let mut order: Vec<&Candidate> = candidates.iter().collect();
    order.sort_by_key(|candidate| std::cmp::Reverse(candidate.at));
    for candidate in order {
        let at = candidate.at;
        let rhs = &candidate.declaration.rhs;
        let wrapper = (at >= 2 && word(at - 1) == "(" && word(at + 1) == ")" && (at < 3 || word(at - 3) != "."))
            .then(|| word(at - 2))
            .filter(|name| matches!(*name, "as_i32" | "as_u32" | "as_i64" | "as_u64"));
        // An `unchecked(...)` already open around the use covers the inlined operators too.
        let covered = covered(at);
        match wrapper.and_then(|wrapper| unwrap_conversion(wrapper, rhs)) {
            Some(simplified) => {
                let simplified = match strip_unchecked(&simplified).filter(|_| covered) {
                    Some(inner) if primary(inner) || inner.strip_prefix('~').is_some_and(primary) => inner.to_owned(),
                    Some(inner) => format!("({inner})"),
                    None => simplified,
                };
                text.replace_range(tokens[at - 2].range.start..tokens[at + 1].range.end, &simplified)
            }
            None => {
                let whole = strip_unchecked(rhs).filter(|_| covered).unwrap_or(rhs);
                text.replace_range(tokens[at].range.clone(), whole)
            }
        }
    }
    let code = text[..text.len() - (current.len() - tokens.last()?.range.end)].trim_start();
    (code.len() <= MAX_WIDTH).then_some(text)
}

/// Index of the statement's assignment `=` when its target is a plain variable, a declaration
/// or a `local.Member` property. Compound assignments lex as different tokens.
pub(super) fn assignment(text: &str, tokens: &[Token], scope: &Scope) -> Option<usize> {
    let word = |index: usize| tokens.get(index).map_or("", |token: &Token| &text[token.range.clone()]);
    let mut depth = 0usize;
    let assign = (0..tokens.len()).find(|&index| {
        match word(index) {
            "(" | "[" => depth += 1,
            ")" | "]" => depth = depth.saturating_sub(1),
            "=" => return depth == 0,
            _ => {}
        }
        false
    })?;
    let identifier = |index: usize| tokens[index].kind == Kind::Ident && !keyword(word(index));
    let target: Vec<&str> = (0..assign).map(word).collect();
    match target.as_slice() {
        [_] if identifier(0) => Some(assign),
        [_, ".", _] if identifier(0) && identifier(2) && !scope.unstable.contains(word(0)) => Some(assign),
        [kind, _] if PLAIN_TYPES.contains(kind) && identifier(1) => Some(assign),
        _ => None,
    }
}

/// The token at `at` is an entire operand whose target type is `VmValue`: a whole call
/// argument, the whole right side of the statement's assignment, or a whole `VmValue` return.
/// Every emitted API parameter that accepts a `VmValue` argument is declared `VmValue`;
/// `Vm.Address` takes an untyped buffer and is excluded, as are casts and keyword forms.
pub(super) fn value_operand(text: &str, tokens: &[Token], at: usize, scope: &Scope) -> bool {
    let word = |index: usize| tokens.get(index).map_or("", |token: &Token| &text[token.range.clone()]);
    let Some(previous) = at.checked_sub(1) else { return false };
    let right = word(at + 1);
    match word(previous) {
        "=" => right == ";" && word(tokens.len() - 1) == ";" && assignment(text, tokens, scope) == Some(previous),
        "return" => previous == 0 && right == ";" && scope.returns_value,
        "(" | "," => {
            if !matches!(right, "," | ")") {
                return false;
            }
            let mut depth = 0usize;
            let mut open = None;
            for index in (0..at).rev() {
                match word(index) {
                    ")" | "]" => depth += 1,
                    "(" | "[" if depth > 0 => depth -= 1,
                    "(" => {
                        open = Some(index);
                        break;
                    }
                    "[" => return false,
                    _ => {}
                }
            }
            let Some(callee) = open.and_then(|open| open.checked_sub(1)) else { return false };
            tokens[callee].kind == Kind::Ident
                && !keyword(word(callee))
                && !matches!(word(callee), "Address" | "unchecked" | "checked" | "new")
                && !CAST_TYPES.contains(&word(callee))
                && !HEADERS.contains(&word(callee))
        }
        _ => false,
    }
}

/// Static C# type of a small conversion/arithmetic expression, when every leaf agrees.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Numeric {
    Int,
    UInt,
    Long,
    ULong,
}

impl Numeric {
    fn of_wrapper(name: &str) -> Option<Self> {
        Some(match name {
            "as_i32" => Self::Int,
            "as_u32" => Self::UInt,
            "as_i64" => Self::Long,
            "as_u64" => Self::ULong,
            _ => return None,
        })
    }
    fn of_cast(name: &str) -> Option<Self> {
        Some(match name {
            "int" => Self::Int,
            "uint" => Self::UInt,
            "long" => Self::Long,
            "ulong" => Self::ULong,
            _ => return None,
        })
    }
}

/// Type of an integer literal under the C# rules (suffixes, then the first type that fits).
pub(super) fn literal_type(text: &str) -> Option<(Numeric, u64)> {
    let lower = text.to_ascii_lowercase();
    let (digits, unsigned, long) = if let Some(d) = lower.strip_suffix("ul").or_else(|| lower.strip_suffix("lu")) {
        (d, true, true)
    } else if let Some(d) = lower.strip_suffix('u') {
        (d, true, false)
    } else if let Some(d) = lower.strip_suffix('l') {
        (d, false, true)
    } else {
        (lower.as_str(), false, false)
    };
    let value = match digits.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok()?,
        None => digits.parse::<u64>().ok()?,
    };
    let kind = match (unsigned, long) {
        (true, true) => Numeric::ULong,
        (true, false) if value <= u64::from(u32::MAX) => Numeric::UInt,
        (true, false) => Numeric::ULong,
        (false, true) if value <= i64::MAX as u64 => Numeric::Long,
        (false, true) => Numeric::ULong,
        (false, false) if value <= i32::MAX as u64 => Numeric::Int,
        (false, false) if value <= u64::from(u32::MAX) => Numeric::UInt,
        (false, false) if value <= i64::MAX as u64 => Numeric::Long,
        (false, false) => Numeric::ULong,
    };
    Some((kind, value))
}

/// The common static type of an expression built only from same-typed leaves joined by
/// `+ - * & | ^ ~`, parentheses and `unchecked(...)`. Those operators are closed over each of
/// `int`, `uint`, `long` and `ulong`, so grouping and precedence do not affect the result type.
pub(super) fn numeric_type(text: &str) -> Option<Numeric> {
    let tokens = code_tokens(text)?;
    let word = |index: usize| tokens.get(index).map_or("", |token: &Token| &text[token.range.clone()]);
    let skip_group = |open: usize| -> Option<usize> {
        let mut depth = 0usize;
        for index in open..tokens.len() {
            match word(index) {
                "(" | "[" => depth += 1,
                ")" | "]" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        return Some(index + 1);
                    }
                }
                _ => {}
            }
        }
        None
    };
    let mut found: Option<Numeric> = None;
    let mut operand = true;
    let mut depth = 0usize;
    let mut i = 0;
    while i < tokens.len() {
        let current = word(i);
        let leaf = if operand {
            match tokens[i].kind {
                Kind::Number => {
                    i += 1;
                    Some(literal_type(current)?.0)
                }
                Kind::Ident if current == "unchecked" && word(i + 1) == "(" => {
                    depth += 1;
                    i += 2;
                    continue;
                }
                Kind::Ident if word(i + 1) == "(" && (i == 0 || word(i - 1) != ".") => {
                    let kind = Numeric::of_wrapper(current)?;
                    i = skip_group(i + 1)?;
                    Some(kind)
                }
                Kind::Punct if current == "(" && word(i + 2) == ")" && Numeric::of_cast(word(i + 1)).is_some() => {
                    // A cast fixes the type of its unary operand, whatever that operand is.
                    let kind = Numeric::of_cast(word(i + 1))?;
                    i += 3;
                    match tokens.get(i)?.kind {
                        Kind::Number => i += 1,
                        Kind::Ident if word(i + 1) == "(" => i = skip_group(i + 1)?,
                        Kind::Ident if !matches!(word(i + 1), "." | "[") => i += 1,
                        Kind::Punct if word(i) == "(" => i = skip_group(i)?,
                        _ => return None,
                    }
                    Some(kind)
                }
                Kind::Punct if current == "(" => {
                    depth += 1;
                    i += 1;
                    continue;
                }
                Kind::Punct if current == "~" => {
                    i += 1;
                    continue;
                }
                _ => return None,
            }
        } else {
            match current {
                ")" => {
                    depth = depth.checked_sub(1)?;
                    i += 1;
                    continue;
                }
                "+" | "-" | "*" | "&" | "|" | "^" => {
                    operand = true;
                    i += 1;
                    continue;
                }
                _ => return None,
            }
        };
        if found.is_some_and(|kind| Some(kind) != leaf) {
            return None;
        }
        found = leaf;
        operand = false;
    }
    (depth == 0 && !operand).then_some(found).flatten()
}

/// The operand of an expression that is exactly one `unchecked(...)`.
fn strip_unchecked(text: &str) -> Option<&str> {
    primary(text).then(|| text.strip_prefix("unchecked(")?.strip_suffix(')')).flatten()
}

fn primary(text: &str) -> bool {
    let Some(tokens) = code_tokens(text) else { return false };
    let word = |index: usize| &text[tokens[index].range.clone()];
    match tokens.len() {
        0 => false,
        1 => true,
        len => {
            if tokens[0].kind != Kind::Ident || word(1) != "(" || word(len - 1) != ")" {
                return false;
            }
            let mut depth = 0usize;
            (1..len).all(|index| {
                match word(index) {
                    "(" => depth += 1,
                    ")" => depth -= 1,
                    _ => {}
                }
                depth > 0 || index == len - 1
            })
        }
    }
}

/// `wrapper(expression)` where the expression's VmValue round trip is the identity for the
/// observed width. Returns the replacement for the whole wrapper call.
pub(super) fn unwrap_conversion(wrapper: &str, expression: &str) -> Option<String> {
    let target = Numeric::of_wrapper(wrapper)?;
    if numeric_type(expression) == Some(target) {
        return Some(if primary(expression) { expression.to_owned() } else { format!("({expression})") });
    }
    if !matches!(target, Numeric::Int | Numeric::UInt) {
        return None;
    }
    // A widening cast of a 32-bit reading keeps its low 32 bits; only those are observed.
    let (inner, unchecked) = match expression.strip_prefix("unchecked(").and_then(|rest| rest.strip_suffix(')')) {
        Some(inner) if primary(expression) => (inner, true),
        _ => (expression, false),
    };
    for (cast, source, needs_unchecked) in [
        ("(ulong)", "as_u32", false),
        ("(long)", "as_i32", false),
        ("(long)", "as_u32", false),
        ("(ulong)", "as_i32", true),
    ] {
        let Some(call) = inner.strip_prefix(cast) else { continue };
        if call.starts_with(source)
            && call[source.len()..].starts_with('(')
            && primary(call)
            && (unchecked || !needs_unchecked)
        {
            let argument = &call[source.len()..];
            // The removed `unchecked(...)` also covered the argument's own operations.
            return Some(if unchecked && context_sensitive(argument) {
                format!("unchecked({wrapper}{argument})")
            } else {
                format!("{wrapper}{argument}")
            });
        }
    }
    None
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    /// Wraps statements in an emitted function frame and returns the transformed statements.
    pub(in crate::lower) fn frame(body: &str, returns: &str) -> Vec<String> {
        let mut lines = vec![
            "    [VmFunction(0x000000)]".to_owned(),
            format!("    public static {returns} func_000000(VmValue arg0, VmValue arg1)"),
            "    {".to_owned(),
        ];
        lines.extend(body.lines().map(|line| format!("        {line}")));
        lines.push("    }".to_owned());
        lines.push(String::new());
        lines
    }
    pub(in crate::lower) fn body(lines: &[String]) -> String {
        lines[3..lines.len() - 2]
            .iter()
            .map(|line| line.strip_prefix("        ").unwrap())
            .collect::<Vec<_>>()
            .join("\n")
    }
    fn run(source: &str) -> String {
        body(&recover(frame(source, "VmValue")))
    }
    fn unchanged(source: &str) {
        assert_eq!(run(source), source, "must be refused");
    }

    #[test]
    fn folds_adjacent_loads_in_declaration_order() {
        assert_eq!(
            run("VmValue local = default;\nVmValue v_000001_0 = load_i32(arg0, 0x18);\nlocal = (ulong)as_u32(v_000001_0);\nreturn local;"),
            "VmValue local = default;\nlocal = (ulong)as_u32(load_i32(arg0, 0x18));\nreturn local;"
        );
        assert_eq!(
            run("VmValue v_000001_0 = load_u64(arg0, 0x10);\nVmValue v_000002_0 = load_i32(arg0, 0x8);\nVmValue v_000003_1 = byte_offset(arg0, 0x18);\nVm.Script(0x36E7F7BDU, 0x02AFE0, 0, v_000001_0, arg1, v_000002_0, \"text, with )\", v_000003_1); // func_02AFE0\nreturn 0;"),
            "Vm.Script(0x36E7F7BDU, 0x02AFE0, 0, load_u64(arg0, 0x10), arg1, load_i32(arg0, 0x8), \"text, with )\", byte_offset(arg0, 0x18)); // func_02AFE0\nreturn 0;"
        );
        // A chain folds from the consumer upward; block comments travel with their expression.
        assert_eq!(
            run("VmValue v_000001_0 = Vm.Script(1U, 2, 1, arg0)[0] /* func_000002 */;\nVmValue v_000002_0 = Natives.Get(arg1, v_000001_0);\nreturn v_000002_0;"),
            "return Natives.Get(arg1, Vm.Script(1U, 2, 1, arg0)[0] /* func_000002 */);"
        );
    }

    #[test]
    fn folds_into_conditions_switches_returns_and_property_targets() {
        assert_eq!(
            run("var view = Object_A.Create();\nVmValue v_000001_0 = view.KindHash;\nswitch (as_u32(v_000001_0))\n{\n    default:\n    {\n        break;\n    }\n}\nVmValue v_000002_0 = load_u64(arg0, 0x8);\nview.REF_10 = v_000002_0;\nVmValue v_000003_0 = load_i32(arg1, 0x0);\nif (as_i32(v_000003_0) != 4) goto L_000009;\nreturn 1;\nL_000009:\nreturn 0;"),
            "var view = Object_A.Create();\nswitch (as_u32(view.KindHash))\n{\n    default:\n    {\n        break;\n    }\n}\nview.REF_10 = load_u64(arg0, 0x8);\nif (as_i32(load_i32(arg1, 0x0)) != 4) goto L_000009;\nreturn 1;\nL_000009:\nreturn 0;"
        );
        assert_eq!(
            run("var ped = PairValues.Capture(arg0);\nVmValue v_000001_0 = Inferred_Get_000FBE(arg0, arg1);\nped.Assign((ulong)as_u32(v_000001_0), 0);\nVmValue v_000002_0 = ped.Read();\n_ = v_000002_0;\nreturn 0;"),
            "var ped = PairValues.Capture(arg0);\nped.Assign((ulong)as_u32(Inferred_Get_000FBE(arg0, arg1)), 0);\n_ = ped.Read();\nreturn 0;"
        );
    }

    #[test]
    fn pure_conversions_may_cross_effects_and_redundant_round_trips_disappear() {
        // The hash conversion has no effect or fault, so the native call may now precede it.
        assert_eq!(
            run("VmValue v_000001_0 = unchecked((long)as_i32(Natives.Get(arg0, arg1)));\nVmValue v_000002_0 = (ulong)as_u32(Hashes.Key);\n_ = Natives.Set(arg0, v_000002_0, v_000001_0);\nreturn 0;"),
            "_ = Natives.Set(arg0, (ulong)as_u32(Hashes.Key), unchecked((long)as_i32(Natives.Get(arg0, arg1))));\nreturn 0;"
        );
        // The moved expression itself is opaque: only what precedes its use is constrained.
        assert_eq!(
            run("var ped = PairValues.Capture(arg0);\nVmValue v_000001_0 = ped.sub_03C09E00();\nVmValue v_000002_0 = (ulong)as_u32(Hashes.finalchapter);\nif (as_i32(v_000001_0) == as_i32(v_000002_0))\n{\n    return 1;\n}\nreturn 0;"),
            "var ped = PairValues.Capture(arg0);\nif (as_i32(ped.sub_03C09E00()) == as_i32(Hashes.finalchapter))\n{\n    return 1;\n}\nreturn 0;"
        );
        assert_eq!(
            run("VmValue mask = arg0;\nVmValue v_000001_0 = unchecked(~as_u64(arg1));\nmask = unchecked(as_u64(mask) & as_u64(v_000001_0));\nVmValue v_000002_0 = unchecked(as_u32(load_i32(arg0, 0x20)) | as_u32(2));\nstore_i32(arg0, 0x20, v_000002_0);\nVmValue v_000003_0 = unchecked(as_u32(arg0) + 1U);\nreturn unchecked(as_u32(v_000003_0) * 2U);"),
            "VmValue mask = arg0;\nmask = unchecked(as_u64(mask) & ~as_u64(arg1));\nstore_i32(arg0, 0x20, unchecked(as_u32(load_i32(arg0, 0x20)) | as_u32(2)));\nreturn unchecked((as_u32(arg0) + 1U) * 2U);"
        );
    }

    #[test]
    fn conversion_types_follow_the_csharp_rules() {
        assert_eq!(numeric_type("unchecked(as_u32(a) + 1U)"), Some(Numeric::UInt));
        assert_eq!(numeric_type("unchecked(~as_u64(a) & 0xFFFFFFFFFFFFFFFDUL)"), Some(Numeric::ULong));
        assert_eq!(numeric_type("(as_i32(a) * 3) - 2147483647"), Some(Numeric::Int));
        assert_eq!(numeric_type("(ulong)as_u32(Hashes.Key)"), Some(Numeric::ULong));
        assert_eq!(numeric_type("unchecked((long)as_i32(Call(a, b)))"), Some(Numeric::Long));
        for mixed in [
            "as_u32(a) + 1",
            "as_u32(a) + as_i32(b)",
            "-as_i32(a)",
            "as_u32(a) << 2",
            "as_i32(a) / 2",
            "2147483648",
            "as_i32(a) == 1",
            "a",
            "Call(a)",
            "x.as_u32(a)",
            "1.5f",
            "(ulong)a.b",
        ] {
            assert_ne!(numeric_type(mixed), Some(Numeric::Int), "{mixed}");
            assert!(numeric_type(mixed).is_none() || mixed == "2147483648", "{mixed}");
        }
        assert_eq!(literal_type("2147483648"), Some((Numeric::UInt, 2147483648)));
        assert_eq!(literal_type("0xFFFFFFFFFFFFFFFF"), Some((Numeric::ULong, u64::MAX)));
        assert_eq!(literal_type("0x7FFFFFFF"), Some((Numeric::Int, 0x7FFF_FFFF)));
        assert_eq!(literal_type("5L"), Some((Numeric::Long, 5)));
        assert_eq!(unwrap_conversion("as_i32", "(ulong)as_u32(Hashes.Key)").as_deref(), Some("as_i32(Hashes.Key)"));
        assert_eq!(unwrap_conversion("as_u32", "unchecked((long)as_i32(Call(a)))").as_deref(), Some("as_u32(Call(a))"));
        assert_eq!(unwrap_conversion("as_u32", "unchecked((ulong)as_i32(a))").as_deref(), Some("as_u32(a)"));
        // Unsigned widening of a signed reading throws in a checked project unless marked.
        assert_eq!(unwrap_conversion("as_u32", "(ulong)as_i32(a)"), None);
        assert_eq!(unwrap_conversion("as_u64", "(ulong)as_u32(a)").as_deref(), Some("((ulong)as_u32(a))"));
        assert_eq!(unwrap_conversion("as_i64", "(ulong)as_u32(a)"), None);
        assert_eq!(unwrap_conversion("as_i32", "(ulong)as_u32(a) + 1UL"), None);
        assert_eq!(
            unwrap_conversion("as_i32", "unchecked(as_i32(a) + 1)").as_deref(),
            Some("unchecked(as_i32(a) + 1)")
        );
    }

    #[test]
    fn loads_used_in_reverse_order_keep_the_first_one_in_place() {
        // Folding both would swap the loads. The later one may fold: the earlier still runs first.
        assert_eq!(
            run("VmValue v_000001_0 = load_i32(arg0, 0x8);\nVmValue v_000002_0 = load_i32(arg1, 0x8);\nreturn Natives.Get(v_000002_0, v_000001_0);"),
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(load_i32(arg1, 0x8), v_000001_0);"
        );
        // A copy may fold only while the call that could change its source stays in front.
        assert_eq!(
            run("VmValue cell = arg1;\nVmValue v_000001_0 = cell.Advance();\nVmValue v_000002_0 = cell;\nreturn Natives.Get(v_000002_0, v_000001_0);"),
            "VmValue cell = arg1;\nVmValue v_000001_0 = cell.Advance();\nreturn Natives.Get(cell, v_000001_0);"
        );
        // Found by the compiled fuzz cases: after the mutating call has folded into the consumer,
        // a copy taken before that call must not follow it there.
        assert_eq!(
            run("VmValue cell = arg1;\nVmValue v_000001_0 = cell;\nVmValue v_000002_0 = load_u64(arg1, 0x10);\nVmValue v_000003_0 = cell.Advance();\nreturn Natives.Get(v_000002_0, v_000003_0, v_000001_0);"),
            "VmValue cell = arg1;\nVmValue v_000001_0 = cell;\nreturn Natives.Get(load_u64(arg1, 0x10), cell.Advance(), v_000001_0);"
        );
        // The earlier one cannot fold alone, and nothing may fold across the remaining load.
        unchanged("VmValue v_000001_0 = load_i32(arg0, 0x8);\nVmValue v_000002_0 = load_i32(arg1, 0x8);\nNatives.Touch(v_000001_0);\nreturn v_000002_0;");
    }

    #[test]
    fn refuses_reordered_or_conditional_evaluation() {
        for source in [
            // Used twice.
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(v_000001_0, v_000001_0);",
            // An effect, a label or a block boundary separates declaration and use.
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nNatives.Touch(arg1);\nreturn v_000001_0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nL_000004:\nreturn v_000001_0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_u32(arg1) != 0)\n{\n    return v_000001_0;\n}\nreturn 0;",
            // A call, member read, indexer, ref cell or faulting operator would run first.
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(Natives.Next(), v_000001_0);",
            "var view = Object_A.Create();\nVmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(view.Field, v_000001_0);",
            "VmValues values = Natives.Pair();\nVmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(values[0], v_000001_0);",
            "VmValue[] locals = new VmValue[4];\nref VmValue local_2 = ref locals[2];\nVmValue v_000001_0 = Natives.Write(Vm.Address(locals, 2));\nreturn Natives.Get(local_2, v_000001_0);",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(as_i32(arg0) / as_i32(arg1), v_000001_0);",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(as_i32(arg0) % as_i32(arg1), v_000001_0);",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(new VmValues(arg0), v_000001_0);",
            "var record = Records.Create();\nVmValue v_000001_0 = load_i32(arg0, 0x8);\nrecord.Ref_00.Store(v_000001_0);\nreturn 0;",
            "var record = Records.Create();\nVmValue v_000001_0 = load_i32(arg0, 0x8);\nRecords.Record24.Store(v_000001_0);\nreturn 0;",
            // An unknown or by-reference receiver, and a struct the inlined call may mutate.
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn helper.Get(v_000001_0);",
            "var pair = PairValues.Capture(arg0);\nNatives.Fill(ref pair);\nVmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn pair.Get(v_000001_0);",
            "var pair = PairValues.Capture(arg0);\nVmValue v_000001_0 = pair.Advance();\nreturn Natives.Get(pair, v_000001_0);",
            // Short-circuit and conditional evaluation, loop tests and guarded statements.
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_u32(arg1) != 0 && as_u32(v_000001_0) != 0) return 1;\nreturn 0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_u32(arg1) != 0 || as_u32(v_000001_0) != 0) return 1;\nreturn 0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(as_u32(arg1) != 0 ? 1U : 0U, v_000001_0);",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nwhile (as_i32(arg1) < as_i32(v_000001_0))\n{\n    arg1 = Natives.Next();\n}\nreturn 0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_u32(arg1) != 0) return v_000001_0;\nreturn 0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_u32(arg1) != 0) Natives.Touch(v_000001_0);\nreturn 0;",
        ] {
            unchanged(source);
        }
    }

    #[test]
    fn refuses_contexts_that_could_change_the_static_type() {
        for source in [
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nvar copy = v_000001_0;\nreturn Natives.Get(copy);",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn Vm.Address(v_000001_0, 0);",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn unchecked(v_000001_0);",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn (v_000001_0);",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn (VmValue)v_000001_0;",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn v_000001_0 == arg1;",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn nameof(v_000001_0);",
            "VmValue v_000001_0 = (ulong)as_u32(arg0);\nreturn Natives.Get(v_000001_0.Bits);",
            "VmValue[] locals = new VmValue[4];\nVmValue v_000001_0 = (ulong)as_u32(arg0);\nlocals[0] = v_000001_0;\nreturn 0;",
            "VmValue total = arg1;\nVmValue v_000001_0 = (ulong)as_u32(arg0);\ntotal += v_000001_0;\nreturn total;",
            "VmValue v_000001_0 = default;\nreturn v_000001_0;",
            // A view local converts through its own operator; its static type is not VmValue.
            "var pair = PairValues.Capture(arg0);\nVmValue v_000001_0 = pair;\nreturn Natives.Get(v_000001_0);",
            "VmValue[] locals = new VmValue[4];\nVmValue v_000001_0 = locals;\nreturn Natives.Get(v_000001_0);",
            "VmValue v_000001_0 = new();\nreturn v_000001_0;",
            "VmValue v_000001_0 = Natives.Next(ref arg1);\nreturn v_000001_0;",
            "VmValue v_000001_0 = Natives.Next(out VmValue other);\nreturn v_000001_0;",
            "VmValue v_000001_0 = (arg1 = Natives.Next());\nreturn v_000001_0;",
            "VmValue v_000001_0 = Natives.Next(arg1++);\nreturn v_000001_0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8); // keep\nreturn v_000001_0;",
            "VmValue v_000001_0 = load_i32(arg0, 0x8); /* keep */\nreturn v_000001_0;",
            // Role names from earlier passes stay.
            "VmValue factory = Callbacks.Bind(arg0);\nreturn factory;",
            "VmValue v_factory = Callbacks.Bind(arg0);\nreturn v_factory;",
        ] {
            unchanged(source);
        }
        // A VmValues function cannot return the temporary's type unchanged.
        let source = "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn v_000001_0;";
        assert_eq!(body(&recover(frame(source, "VmValues"))), source);
    }

    // Audit round 23, finding L1: a checked project turns arithmetic and narrowing casts into
    // possible faults, and `unchecked(...)` is a lexical context.
    #[test]
    fn checked_context_operations_keep_their_position_and_their_context() {
        // Not pure: the cast or sum can throw, so it stays ahead of the call it preceded.
        assert_eq!(
            run("VmValue v_000001_0 = (ulong)as_i32(arg0);\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Set(v_000002_0, v_000001_0);"),
            "VmValue v_000001_0 = (ulong)as_i32(arg0);\nreturn Natives.Set(Natives.Next(), v_000001_0);"
        );
        assert_eq!(
            run("VmValue v_000001_0 = as_i32(arg0) + 2147483647;\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Get(v_000002_0, v_000001_0);"),
            "VmValue v_000001_0 = as_i32(arg0) + 2147483647;\nreturn Natives.Get(Natives.Next(), v_000001_0);"
        );
        // A lossless widening and an explicitly unchecked sum cannot throw and still move.
        assert_eq!(
            run("VmValue v_000001_0 = (ulong)as_u32(arg0);\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Set(v_000002_0, v_000001_0);"),
            "return Natives.Set(Natives.Next(), (ulong)as_u32(arg0));"
        );
        assert_eq!(
            run("VmValue v_000001_0 = unchecked(as_i32(arg0) + 2147483647);\nVmValue v_000002_0 = Natives.Next();\nreturn Natives.Get(v_000002_0, v_000001_0);"),
            "return Natives.Get(Natives.Next(), unchecked(as_i32(arg0) + 2147483647));"
        );
        // Never into an `unchecked(...)` that did not cover the expression before.
        unchanged("VmValue v_000001_0 = (ulong)as_i32(arg0);\nreturn unchecked(as_u64(v_000001_0) + 1UL);");
        unchanged("VmValue v_000001_0 = as_i32(arg0) + as_i32(arg1);\nreturn unchecked(as_i32(v_000001_0) * 2);");
        unchanged("VmValue v_000001_0 = Natives.Get(as_i32(arg0) + 1);\nreturn unchecked(as_u64(v_000001_0) + 1UL);");
        unchanged("VmValue v_000001_0 = (int)as_u32(arg0);\nreturn unchecked(as_u32(Natives.Get(v_000001_0)) + 1U);");
        // A load may not move behind an operation of the consumer that could throw first.
        unchanged("VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(as_i32(arg1) + 1, v_000001_0);");
        unchanged("VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get((int)as_u32(arg1), v_000001_0);");
        assert_eq!(
            run("VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn Natives.Get(unchecked(as_i32(arg1) + 1), -1, (long)as_u32(arg1), v_000001_0);"),
            "return Natives.Get(unchecked(as_i32(arg1) + 1), -1, (long)as_u32(arg1), load_i32(arg0, 0x8));"
        );
        for (text, sensitive) in [
            ("as_i32(a) + 1", true),
            ("unchecked(as_i32(a) + 1)", false),
            ("unchecked(as_i32(a)) + 1", true),
            ("Natives.Get(unchecked(a - b), a * b)", true),
            ("(ulong)as_i32(a)", true),
            ("(ulong)as_u32(a)", false),
            ("(long)as_i32(a)", false),
            ("(int)as_f32(a)", true),
            ("(uint)x", true),
            ("unchecked((uint)x)", false),
            ("Natives.Get(-1, a << 3, ~b, a == -2147483648)", false),
            ("a - 1", true),
            ("a / b", true),
            ("\"unterminated", true),
        ] {
            assert_eq!(context_sensitive(text), sensitive, "{text}");
        }
    }

    // Finding L6: removing a redundant round trip must not remove the `unchecked` that covered
    // the operations inside it.
    #[test]
    fn a_removed_round_trip_keeps_the_unchecked_context_of_its_argument() {
        assert_eq!(
            run("VmValue v_000001_0 = unchecked(as_u32(arg0) - 1U);\nVmValue v_000002_0 = unchecked((long)as_i32(v_000001_0));\nreturn as_u32(v_000002_0);"),
            "return unchecked(as_u32(as_u32(arg0) - 1U));"
        );
        assert_eq!(
            run("VmValue v_000001_0 = unchecked(as_i32(arg0) * as_i32(arg1));\nVmValue v_000002_0 = unchecked(as_u32(v_000001_0) + 1U);\nVmValue v_000003_0 = unchecked((ulong)as_i32(v_000002_0));\nif (as_i32(v_000003_0) == as_i32(arg1))\n{\n    return 1;\n}\nreturn 0;"),
            "if (unchecked(as_i32(as_u32(as_i32(arg0) * as_i32(arg1)) + 1U)) == as_i32(arg1))\n{\n    return 1;\n}\nreturn 0;"
        );
        assert_eq!(
            run("VmValue v_000001_0 = unchecked((long)as_i32(arg0));\nreturn as_u32(v_000001_0);"),
            "return as_u32(arg0);"
        );
        assert_eq!(
            unwrap_conversion("as_u32", "unchecked((long)as_i32(as_u32(a) - 1U))").as_deref(),
            Some("unchecked(as_u32(as_u32(a) - 1U))")
        );
        assert_eq!(unwrap_conversion("as_i32", "unchecked((ulong)as_i32(Get(a)))").as_deref(), Some("as_i32(Get(a))"));
    }

    // Finding L2: a write nested in the consumer runs before the folded expression would.
    #[test]
    fn refuses_consumers_that_write_a_local_themselves() {
        unchanged("VmValue x = arg0;\nVmValue v_000001_0 = unchecked(as_u32(x) + 1U);\nreturn Natives.Get(x = arg1, v_000001_0);");
        unchanged("int sp = 0;\nVmValue v_000001_0 = unchecked((long)sp);\nreturn Natives.Get(sp++, v_000001_0, sp);");
        unchanged("int sp = 0;\nVmValue v_000001_0 = unchecked((long)sp);\nreturn Natives.Get(--sp, v_000001_0);");
        unchanged("VmValue x = arg0;\nVmValue v_000001_0 = x;\nreturn Natives.Get(x = Natives.Next(), v_000001_0);");
        unchanged(
            "int n = 3;\nVmValue v_000001_0 = unchecked((long)n);\nreturn Natives.Get(n += as_i32(arg1), v_000001_0);",
        );
        unchanged("int n = 3;\nVmValue v_000001_0 = unchecked((long)n);\nreturn Natives.Get(n <<= 1, v_000001_0);");
        unchanged("VmValue x = arg0;\nVmValue v_000001_0 = load_i32(arg0, 0x8);\nif (as_i32(v_000001_0) == 1) x = arg1;\nreturn x;");
        // The statement's own target is written after its right side in both forms.
        assert_eq!(
            run("VmValue x = arg0;\nVmValue v_000001_0 = unchecked(as_u32(x) + 1U);\nx = Natives.Get(v_000001_0, x);\nreturn x;"),
            "VmValue x = arg0;\nx = Natives.Get(unchecked(as_u32(x) + 1U), x);\nreturn x;"
        );
    }

    // Finding L3: a ref-returning member is evaluated before the assigned expression.
    #[test]
    fn effects_fold_only_into_variables_and_generated_set_accessors() {
        unchanged("var slot = new TracedSlot();\nVmValue v_000001_0 = Natives.Next();\nslot.Word0 = v_000001_0;\nreturn slot.Word0;");
        unchanged("var pair = PairValues.Bind16(arg0, 0);\nVmValue v_000001_0 = load_i32(arg0, 0x8);\npair.Word1 = v_000001_0;\nreturn 0;");
        unchanged("VmValue v_000001_0 = Natives.Next();\nUnknown = v_000001_0;\nreturn 0;");
        // An expression without effects or faults may follow the member's evaluation.
        assert_eq!(
            run("var slot = new TracedSlot();\nVmValue v_000001_0 = (ulong)as_u32(arg0);\nslot.Word0 = v_000001_0;\nreturn 0;"),
            "var slot = new TracedSlot();\nslot.Word0 = (ulong)as_u32(arg0);\nreturn 0;"
        );
        assert_eq!(
            run("var view = Object_A.Create();\nVmValue local = default;\nVmValue v_000001_0 = Natives.Next();\nview.REF_10 = v_000001_0;\nVmValue v_000002_0 = Natives.Next();\nview.Value48_18 = v_000002_0;\nVmValue v_000003_0 = Natives.Next();\nlocal = v_000003_0;\nVmValue v_000004_0 = Natives.Next();\n_ = v_000004_0;\nreturn local;"),
            "var view = Object_A.Create();\nVmValue local = default;\nview.REF_10 = Natives.Next();\nview.Value48_18 = Natives.Next();\nlocal = Natives.Next();\n_ = Natives.Next();\nreturn local;"
        );
        for (name, setter) in [
            ("REF_10", true),
            ("I32_08", true),
            ("U64_A0", true),
            ("Value136_18", true),
            ("Word0", false),
            ("Value", false),
            ("Value_18", false),
            ("REF_", false),
            ("REF_1g", false),
            ("SlotAsFactory", false),
        ] {
            assert_eq!(setter_member(name), setter, "{name}");
        }
    }

    // Finding L4: grouping and cast parentheses do not hide a receiver.
    #[test]
    fn parenthesized_receivers_count_as_uses_that_may_change_the_local() {
        unchanged(
            "VmValue cell = arg1;\nVmValue v_000001_0 = (cell).Advance();\nreturn Natives.Get(cell, v_000001_0);",
        );
        unchanged("VmValue cell = arg1;\nVmValue v_000001_0 = ((VmValue)cell).Advance();\nreturn Natives.Get(cell, v_000001_0);");
        unchanged("VmValue cell = arg1;\nVmValue v_000001_0 = ((cell))[0];\nreturn Natives.Get(cell, v_000001_0);");
        // The pure reading of `cell` may not move behind the parenthesized mutation.
        assert_eq!(
            run("VmValue cell = arg1;\nVmValue v_000001_0 = unchecked(as_u64(cell) + 1UL);\nVmValue v_000002_0 = (cell).Advance();\nreturn Natives.Get(v_000002_0, v_000001_0);"),
            "VmValue cell = arg1;\nVmValue v_000001_0 = unchecked(as_u64(cell) + 1UL);\nreturn Natives.Get((cell).Advance(), v_000001_0);"
        );
        unchanged("VmValue cell = arg1;\nVmValue v_000001_0 = unchecked(as_u64(cell) + 1UL);\nreturn Natives.Get((cell).Advance(), v_000001_0);");
        // A call received a copy: its closing parenthesis ends the operand.
        assert_eq!(
            run("VmValue cell = arg1;\nVmValue v_000001_0 = unchecked(as_u64(cell) + 1UL);\nVmValue v_000002_0 = Vm.Script(1U, 2, 1, as_u32(cell))[0];\nreturn Natives.Get(v_000002_0, v_000001_0);"),
            "VmValue cell = arg1;\nreturn Natives.Get(Vm.Script(1U, 2, 1, as_u32(cell))[0], unchecked(as_u64(cell) + 1UL));"
        );
    }

    // Finding L5: a labelled consumer can run again without its declarations.
    #[test]
    fn refuses_a_consumer_that_carries_its_own_label() {
        unchanged("VmValue x = arg0;\nVmValue v_000001_0 = unchecked(as_u32(x) + 1U);\nL_1: Natives.Touch(v_000001_0);\nx = unchecked(as_u32(x) * 3U);\nif (as_u32(x) < 300U) goto L_1;\nreturn x;");
        unchanged("VmValue v_000001_0 = Natives.Next();\nL_1: return v_000001_0;");
        // A label on its own line separates the declaration from the statement after it.
        unchanged("VmValue v_000001_0 = Natives.Next();\nL_1:\nNatives.Touch(v_000001_0);\nif (as_u32(arg0) != 0) goto L_1;\nreturn 0;");
    }

    #[test]
    fn leaves_functions_outside_the_parsed_dialect_alone() {
        let simple = "VmValue v_000001_0 = load_i32(arg0, 0x8);\nreturn v_000001_0;";
        assert_eq!(run(simple), "return load_i32(arg0, 0x8);");
        for extra in [
            "Action later = () => arg0 = 3;",
            "void Rebind()\n{\n    arg0 = 3;\n}",
            "VmValue Local(VmValue x) { return x; }",
            "VmValue @v_000009_0 = 3;",
            "Observe($\"{arg0}\");",
            "Observe(@\"text\");",
            "Observe(\"caf\u{e9}\");",
            "unsafe { }",
            "Natives.Touch(arg0,\n    arg1);",
            "checked(as_i32(arg0) + 1);",
        ] {
            let source = format!("{extra}\n{simple}");
            assert_eq!(run(&source), source, "{extra}");
        }
        // Hashes.@base is a member, not an escaped local.
        assert_eq!(
            run(&format!("Natives.Touch(Hashes.@base);\n{simple}")),
            "Natives.Touch(Hashes.@base);\nreturn load_i32(arg0, 0x8);"
        );
        // Parameter lists other than plain VmValue values are not analyzed.
        let mut lines = frame(simple, "VmValue");
        lines[1] = "    public static VmValue func_000000(ref VmValue arg0, VmValue arg1)".to_owned();
        assert_eq!(body(&recover(lines)), simple);
    }

    #[test]
    fn a_long_statement_keeps_the_leading_temporaries() {
        let long = "Natives.A_rather_long_native_name_for_the_first_argument_position_in_this_listing(arg0, arg1, arg0, arg1, arg0, arg1)";
        let source = format!("VmValue v_000001_0 = {long};\nVmValue v_000002_0 = load_i32(arg0, 0x8);\n_ = Natives.Set(v_000001_0, v_000002_0, \"padding padding padding padding padding padding padding padding\");\nreturn 0;");
        let output = run(&source);
        assert!(
            output.starts_with(&format!(
                "VmValue v_000001_0 = {long};\n_ = Natives.Set(v_000001_0, load_i32(arg0, 0x8), "
            )),
            "{output}"
        );
    }

    /// Reports how much of an emitted listing lies inside the parsed dialect:
    /// `SC_LATE_VALUES_LISTING=listing.cs cargo test --lib scope_coverage -- --nocapture`.
    #[test]
    fn scope_coverage_report() {
        let Ok(path) = std::env::var("SC_LATE_VALUES_LISTING") else { return };
        let text = std::fs::read_to_string(path).unwrap();
        let mut functions: Vec<Vec<String>> = Vec::new();
        let mut inside = false;
        for line in text.lines() {
            if line.starts_with("    [VmFunction(") {
                functions.push(Vec::new());
                inside = true;
            }
            if inside {
                functions.last_mut().unwrap().push(line.to_owned());
                if line == "    }" {
                    functions.last_mut().unwrap().push(String::new());
                    inside = false;
                }
            }
        }
        let mut reasons: HashMap<String, usize> = HashMap::new();
        let mut accepted = 0;
        for lines in &functions {
            if scope(lines).is_some() {
                accepted += 1;
                continue;
            }
            // Blank one statement at a time to find a line that keeps the function out.
            let culprit = (2..lines.len().saturating_sub(2)).find(|&index| {
                let mut trial = lines.clone();
                trial[index] = String::new();
                scope(&trial).is_some()
            });
            let key = culprit.map_or("several lines or the signature".to_owned(), |index| {
                let line = lines[index].trim();
                let head: String = line.chars().take_while(|c| c.is_ascii_alphabetic() || *c == '_').collect();
                if line.contains("=>") {
                    "lambda".to_owned()
                } else if head.is_empty() {
                    line.chars().take(12).collect()
                } else {
                    head
                }
            });
            *reasons.entry(key).or_insert(0) += 1;
        }
        let mut reasons: Vec<_> = reasons.into_iter().collect();
        reasons.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
        eprintln!("{accepted} of {} functions are inside the parsed dialect; refusals: {reasons:?}", functions.len());
    }
}
