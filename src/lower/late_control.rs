//! Late control-flow structuring on the statement tree of one emitted function.
//!
//! The function body is parsed into a tree of statements, labels, jumps, `if` chains, loops and
//! `switch` sections. Every rewrite below preserves which statements execute, in which order,
//! and how often each condition is evaluated; a function that does not parse and print back
//! exactly, or that contains unresolved sites or a dynamic operand stack, is left untouched.
//! See `docs/control-flow.md` for the rule-by-rule argument.
//!
//! [`recover`] runs last in the per-function pipeline.

use std::collections::{HashMap, HashSet};
use std::ops::Range;

use super::expr_prop::{code_tokens, lex, Kind, Token};

const BASE: usize = 8;
const MAX_REWRITES: usize = 20_000;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Item {
    Comment(String),
    Stmt(String),
    Label(String),
    /// `goto L;` (unconditional) or `if (cond) goto L; | return ...; | break; | continue;`.
    Jump {
        cond: Option<String>,
        action: String,
    },
    If {
        arms: Vec<(String, Vec<Item>)>,
        otherwise: Option<Vec<Item>>,
    },
    Loop {
        header: String,
        body: Vec<Item>,
    },
    /// `do { body } while (cond);`
    DoWhile {
        body: Vec<Item>,
        cond: String,
    },
    Switch {
        header: String,
        sections: Vec<(Vec<String>, Vec<Item>)>,
    },
}

// ---------------------------------------------------------------------------------------------
// Lexical helpers
// ---------------------------------------------------------------------------------------------

fn word<'a>(text: &'a str, token: &Token) -> &'a str {
    &text[token.range.clone()]
}

fn is_punct(text: &str, token: &Token, what: &str) -> bool {
    token.kind == Kind::Punct && word(text, token) == what
}

/// Index of the token closing the parenthesis opened at `open`.
fn closing(text: &str, tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (index, token) in tokens.iter().enumerate().skip(open) {
        if token.kind != Kind::Punct {
            continue;
        }
        match word(text, token) {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth -= 1;
                if depth == 0 {
                    return Some(index);
                }
                if depth < 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Whole-identifier mentions of `name` in code (comments and literals excluded).
fn mentions_in(text: &str, name: &str) -> usize {
    let Some(tokens) = code_tokens(text) else { return usize::from(text.contains(name)) };
    tokens.iter().filter(|token| token.kind == Kind::Ident && word(text, token).trim_start_matches('@') == name).count()
}

/// Tokens of an expression or header: block comments are skipped, a line comment refuses.
fn code(text: &str) -> Option<Vec<Token>> {
    let tokens = lex(text)?;
    if tokens.iter().any(|token| token.kind == Kind::Comment && word(text, token).starts_with("//")) {
        return None;
    }
    Some(tokens.into_iter().filter(|token| token.kind != Kind::Comment).collect())
}

fn goto_target(action: &str) -> Option<&str> {
    action.strip_prefix("goto ")?.strip_suffix(';').filter(|name| identifier(name))
}

fn first_word(text: &str) -> &str {
    let end = text.bytes().position(|c| !(c.is_ascii_alphanumeric() || c == b'_')).unwrap_or(text.len());
    &text[..end]
}

/// `return;` or `return <name or literal>;`.
fn trivial_return(text: &str) -> bool {
    let Some(tokens) = lex(text) else { return false };
    match tokens.as_slice() {
        [r, semi] => word(text, r) == "return" && is_punct(text, semi, ";"),
        [r, value, semi] => {
            word(text, r) == "return"
                && matches!(value.kind, Kind::Ident | Kind::Number)
                && !word(text, value).starts_with('@')
                && is_punct(text, semi, ";")
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Parsing and printing
// ---------------------------------------------------------------------------------------------

struct Parser<'a> {
    lines: &'a [String],
    at: usize,
}

const REFUSED: [&str; 14] = [
    "try", "catch", "finally", "lock", "using", "fixed", "unsafe", "checked", "else", "case", "default", "yield",
    "await", "goto",
];

impl<'a> Parser<'a> {
    fn line(&self, depth: usize) -> Option<&'a str> {
        let line: &'a String = self.lines.get(self.at)?;
        let text = line.trim_start();
        (line.len() - text.len() == BASE + 4 * depth && !text.is_empty() && text == text.trim_end()).then_some(text)
    }

    fn expect(&mut self, depth: usize, what: &str) -> Option<()> {
        (self.line(depth)? == what).then(|| self.at += 1)
    }

    fn block(&mut self, depth: usize) -> Option<Vec<Item>> {
        self.expect(depth, "{")?;
        let items = self.items(depth + 1)?;
        self.expect(depth, "}")?;
        Some(items)
    }

    /// `keyword (condition)` with the parenthesis closing at the last token.
    fn header<'t>(text: &'t str, tokens: &[Token], open: usize) -> Option<&'t str> {
        if !is_punct(text, tokens.get(open)?, "(") || closing(text, tokens, open)? != tokens.len() - 1 {
            return None;
        }
        Some(&text[tokens[open].range.end..tokens[tokens.len() - 1].range.start])
    }

    fn items(&mut self, depth: usize) -> Option<Vec<Item>> {
        let mut items = Vec::new();
        while self.at < self.lines.len() {
            if depth > 0 && self.lines[self.at].trim_start() == "}" {
                return Some(items);
            }
            let text = self.line(depth)?;
            let all = lex(text)?;
            if text.starts_with("//") {
                items.push(Item::Comment(text.to_owned()));
                self.at += 1;
                continue;
            }
            let commented = all.iter().any(|token| token.kind == Kind::Comment);
            // A block comment inside a condition (`/* func_PC */`) is part of its text; a line
            // comment after a header or jump is not modelled.
            let trailing = all.iter().any(|token| token.kind == Kind::Comment && word(text, token).starts_with("//"))
                || all.last().is_some_and(|token| token.kind == Kind::Comment);
            let tokens: Vec<Token> = all.into_iter().filter(|token| token.kind != Kind::Comment).collect();
            let first = word(text, tokens.first()?);
            // Lambdas and anonymous methods carry their own control flow.
            if tokens.iter().any(|token| matches!(word(text, token), "=>" | "delegate")) {
                return None;
            }
            self.at += 1;
            // `L: ;` is a label with the empty statement the emitter gives a block-final label.
            let empty = tokens.len() == 3 && is_punct(text, &tokens[2], ";") && text.ends_with(": ;");
            if tokens.len() >= 2 && tokens[0].kind == Kind::Ident && is_punct(text, &tokens[1], ":") {
                if tokens.len() > 2 && !empty {
                    return None;
                }
                if commented || matches!(first, "default" | "case") || first.starts_with('@') {
                    return None;
                }
                items.push(Item::Label(first.to_owned()));
                if empty {
                    items.push(Item::Stmt(";".into()));
                }
            } else if first == "if" {
                if trailing || !is_punct(text, tokens.get(1)?, "(") {
                    return None;
                }
                let close = closing(text, &tokens, 1)?;
                let cond = text[tokens[1].range.end..tokens[close].range.start].to_owned();
                if close == tokens.len() - 1 {
                    let mut arms = vec![(cond, self.block(depth)?)];
                    let mut otherwise = None;
                    while let Some(next) = self.line(depth) {
                        if next == "else" {
                            self.at += 1;
                            otherwise = Some(self.block(depth)?);
                            break;
                        }
                        let Some(rest) = next.strip_prefix("else if (") else { break };
                        let tokens = code(next)?;
                        if !next.ends_with(')') {
                            return None;
                        }
                        let cond = Self::header(next, &tokens, 2)?.to_owned();
                        debug_assert!(rest.len() > cond.len());
                        self.at += 1;
                        arms.push((cond, self.block(depth)?));
                    }
                    items.push(Item::If { arms, otherwise });
                } else {
                    let action = &text[tokens[close + 1].range.start..];
                    let valid = match first_word(action) {
                        "goto" => goto_target(action).is_some(),
                        "break" | "continue" => matches!(action, "break;" | "continue;"),
                        "return" => {
                            is_punct(text, tokens.last()?, ";")
                                && !tokens[close + 1..tokens.len() - 1].iter().any(|t| is_punct(text, t, ";"))
                        }
                        _ => false,
                    };
                    if !valid {
                        return None;
                    }
                    items.push(Item::Jump { cond: Some(cond), action: action.to_owned() });
                }
            } else if matches!(first, "while" | "for" | "foreach") {
                if trailing {
                    return None;
                }
                Self::header(text, &tokens, 1)?;
                items.push(Item::Loop { header: text.to_owned(), body: self.block(depth)? });
            } else if text == "do" {
                let body = self.block(depth)?;
                let tail = self.line(depth)?;
                let tokens = code(tail)?;
                if !tail.ends_with(';') {
                    return None;
                }
                if tokens.len() < 5
                    || word(tail, &tokens[0]) != "while"
                    || !is_punct(tail, &tokens[tokens.len() - 1], ";")
                    || closing(tail, &tokens, 1)? != tokens.len() - 2
                {
                    return None;
                }
                let cond = tail[tokens[1].range.end..tokens[tokens.len() - 2].range.start].to_owned();
                self.at += 1;
                items.push(Item::DoWhile { body, cond });
            } else if first == "switch" {
                if trailing {
                    return None;
                }
                Self::header(text, &tokens, 1)?;
                self.expect(depth, "{")?;
                let mut sections = Vec::new();
                loop {
                    let mut labels = Vec::new();
                    while let Some(label) = self.line(depth + 1) {
                        if !(label.starts_with("case ") || label == "default:") || !label.ends_with(':') {
                            break;
                        }
                        lex(label)?;
                        labels.push(label.to_owned());
                        self.at += 1;
                    }
                    if labels.is_empty() {
                        break;
                    }
                    sections.push((labels, self.block(depth + 1)?));
                }
                self.expect(depth, "}")?;
                items.push(Item::Switch { header: text.to_owned(), sections });
            } else if first == "goto" {
                if commented || tokens.len() != 3 || goto_target(text).is_none() {
                    return None;
                }
                items.push(Item::Jump { cond: None, action: text.to_owned() });
            } else if REFUSED.contains(&first) || first == "do" || !is_punct(text, tokens.last()?, ";") {
                return None;
            } else {
                // One complete statement: braces and parentheses balance within the line.
                let mut depth = 0i32;
                for token in &tokens {
                    if token.kind == Kind::Punct {
                        match word(text, token) {
                            "(" | "[" | "{" => depth += 1,
                            ")" | "]" | "}" => depth -= 1,
                            _ => {}
                        }
                    }
                    if depth < 0 {
                        return None;
                    }
                }
                if depth != 0 {
                    return None;
                }
                items.push(Item::Stmt(text.to_owned()));
            }
        }
        (depth == 0).then_some(items)
    }
}

fn print(items: &[Item], depth: usize, out: &mut Vec<String>) {
    let pad = " ".repeat(BASE + 4 * depth);
    let braces = |body: &[Item], out: &mut Vec<String>| {
        out.push(format!("{pad}{{"));
        print(body, depth + 1, out);
        out.push(format!("{pad}}}"));
    };
    for (index, item) in items.iter().enumerate() {
        match item {
            // The empty statement of a block-final label shares the label's line.
            Item::Stmt(text) if text == ";" && index > 0 && matches!(items[index - 1], Item::Label(_)) => {}
            Item::Label(name) if matches!(items.get(index + 1), Some(Item::Stmt(text)) if text == ";") => {
                out.push(format!("{pad}{name}: ;"))
            }
            Item::Comment(text) | Item::Stmt(text) => out.push(format!("{pad}{text}")),
            Item::Label(name) => out.push(format!("{pad}{name}:")),
            Item::Jump { cond: None, action } => out.push(format!("{pad}{action}")),
            Item::Jump { cond: Some(cond), action } => out.push(format!("{pad}if ({cond}) {action}")),
            Item::If { arms, otherwise } => {
                for (index, (cond, body)) in arms.iter().enumerate() {
                    out.push(format!("{pad}{}if ({cond})", if index == 0 { "" } else { "else " }));
                    braces(body, out);
                }
                if let Some(body) = otherwise {
                    out.push(format!("{pad}else"));
                    braces(body, out);
                }
            }
            Item::Loop { header, body } => {
                out.push(format!("{pad}{header}"));
                braces(body, out);
            }
            Item::DoWhile { body, cond } => {
                out.push(format!("{pad}do"));
                braces(body, out);
                out.push(format!("{pad}while ({cond});"));
            }
            Item::Switch { header, sections } => {
                out.push(format!("{pad}{header}"));
                out.push(format!("{pad}{{"));
                for (labels, body) in sections {
                    for label in labels {
                        out.push(format!("{pad}    {label}"));
                    }
                    out.push(format!("{pad}    {{"));
                    print(body, depth + 2, out);
                    out.push(format!("{pad}    }}"));
                }
                out.push(format!("{pad}}}"));
            }
        }
    }
}

/// The parsed body of one emitted function, with the lines around it.
struct Function {
    open: usize,
    close: usize,
    void: bool,
    body: Vec<Item>,
}

fn parse(lines: &[String]) -> Option<Function> {
    parse_or_reason(lines).ok()
}

/// The parsed function, or why (and at which line) this module leaves it alone.
fn parse_or_reason(lines: &[String]) -> Result<Function, String> {
    let open = lines.iter().position(|line| line == "    {").ok_or("no body")?;
    let close = lines.iter().rposition(|line| line == "    }").ok_or("no body")?;
    if open == 0 || close <= open {
        return Err("no body".into());
    }
    let inner = &lines[open + 1..close];
    // Unresolved sites and the dynamic operand stack have no statement-level control flow.
    if inner.iter().any(|line| line.contains("Unresolved(") || line.contains("stack[sp") || line.contains("int sp")) {
        return Err("unresolved or dynamic stack".into());
    }
    let signature = lines[open - 1].trim_start();
    if !signature.starts_with("public static ") {
        return Err("signature".into());
    }
    let mut parser = Parser { lines: inner, at: 0 };
    let Some(body) = parser.items(0) else {
        let at = parser.at;
        let line = |at: usize| inner.get(at).map_or("<end>", |line| line.trim());
        return Err(format!("line: {} <- {}", line(at), line(at.wrapping_sub(1))));
    };
    let mut printed = Vec::new();
    print(&body, 0, &mut printed);
    if printed != inner {
        return Err("round trip".into());
    }
    let mut seen = HashSet::new();
    let mut unique = true;
    each_item(&body, &mut |item| {
        if let Item::Label(name) = item {
            unique &= seen.insert(name.clone());
        }
    });
    if !unique {
        return Err("duplicate label".into());
    }
    Ok(Function { open, close, void: signature.starts_with("public static void "), body })
}

fn rebuild(lines: &[String], function: &Function) -> Vec<String> {
    let mut output = lines[..=function.open].to_vec();
    print(&function.body, 0, &mut output);
    output.extend_from_slice(&lines[function.close..]);
    output
}

// ---------------------------------------------------------------------------------------------
// Tree queries
// ---------------------------------------------------------------------------------------------

fn children(item: &Item) -> Vec<&Vec<Item>> {
    match item {
        Item::If { arms, otherwise } => arms.iter().map(|(_, body)| body).chain(otherwise.iter()).collect(),
        Item::Loop { body, .. } | Item::DoWhile { body, .. } => vec![body],
        Item::Switch { sections, .. } => sections.iter().map(|(_, body)| body).collect(),
        _ => Vec::new(),
    }
}

fn children_mut(item: &mut Item) -> Vec<&mut Vec<Item>> {
    match item {
        Item::If { arms, otherwise } => arms.iter_mut().map(|(_, body)| body).chain(otherwise.iter_mut()).collect(),
        Item::Loop { body, .. } | Item::DoWhile { body, .. } => vec![body],
        Item::Switch { sections, .. } => sections.iter_mut().map(|(_, body)| body).collect(),
        _ => Vec::new(),
    }
}

fn each_item<'a>(items: &'a [Item], visit: &mut dyn FnMut(&'a Item)) {
    for item in items {
        visit(item);
        for body in children(item) {
            each_item(body, visit);
        }
    }
}

/// Every piece of code text an item carries itself (not its nested statements).
fn texts(item: &Item) -> Vec<&str> {
    match item {
        Item::Comment(_) | Item::Label(_) => Vec::new(),
        Item::Stmt(text) => vec![text],
        Item::Jump { cond, action } => cond.iter().map(String::as_str).chain([action.as_str()]).collect(),
        Item::If { arms, .. } => arms.iter().map(|(cond, _)| cond.as_str()).collect(),
        Item::Loop { header, .. } => vec![header],
        Item::DoWhile { cond, .. } => vec![cond],
        Item::Switch { header, sections } => [header.as_str()]
            .into_iter()
            .chain(sections.iter().flat_map(|(labels, _)| labels.iter().map(String::as_str)))
            .collect(),
    }
}

fn mentions(items: &[Item], name: &str) -> usize {
    let mut count = 0;
    each_item(items, &mut |item| count += texts(item).iter().map(|text| mentions_in(text, name)).sum::<usize>());
    count
}

#[derive(Default)]
struct Labels {
    refs: HashMap<String, usize>,
    /// Label → the trivial `return` that directly follows it.
    returns: HashMap<String, String>,
}

impl Labels {
    fn of(body: &[Item]) -> Self {
        let mut labels = Self::default();
        count_jumps(body, &mut labels.refs);
        fn lists(items: &[Item], labels: &mut Labels) {
            for (index, item) in items.iter().enumerate() {
                if let Item::Label(name) = item {
                    let next =
                        items[index + 1..].iter().find(|item| !matches!(item, Item::Label(_) | Item::Comment(_)));
                    if let Some(Item::Stmt(text)) = next {
                        if trivial_return(text) {
                            labels.returns.insert(name.clone(), text.clone());
                        }
                    }
                }
                for body in children(item) {
                    lists(body, labels);
                }
            }
        }
        lists(body, &mut labels);
        labels
    }

    fn refs(&self, name: &str) -> usize {
        self.refs.get(name).copied().unwrap_or(0)
    }
}

fn count_jumps(items: &[Item], refs: &mut HashMap<String, usize>) {
    each_item(items, &mut |item| {
        if let Item::Jump { action, .. } = item {
            if let Some(target) = goto_target(action) {
                *refs.entry(target.to_owned()).or_default() += 1;
            }
        }
    });
}

/// Every label inside `items` is referenced only from inside `items`.
fn closed(items: &[Item], labels: &Labels) -> bool {
    let mut inside = HashMap::new();
    count_jumps(items, &mut inside);
    let mut result = true;
    each_item(items, &mut |item| {
        if let Item::Label(name) = item {
            result &= labels.refs(name) == inside.get(name).copied().unwrap_or(0);
        }
    });
    result
}

fn executable(item: &Item) -> bool {
    !matches!(item, Item::Comment(_))
}

/// The item can never complete normally (control never reaches the statement after it).
fn exits(item: &Item) -> bool {
    match item {
        Item::Stmt(text) => matches!(first_word(text), "return" | "throw" | "break" | "continue"),
        Item::Jump { cond: None, .. } => true,
        Item::If { arms, otherwise: Some(otherwise) } => {
            arms.iter().all(|(_, body)| list_exits(body)) && list_exits(otherwise)
        }
        _ => false,
    }
}

fn list_exits(items: &[Item]) -> bool {
    items.iter().rev().find(|item| executable(item)).is_some_and(exits)
}

/// `break`/`continue` in `items` that bind to a loop or switch outside `items`.
fn unbound_exit(items: &[Item]) -> bool {
    fn scan(items: &[Item], in_loop: bool, in_switch: bool) -> bool {
        items.iter().any(|item| match item {
            Item::Stmt(text) => match first_word(text) {
                "break" => !in_loop && !in_switch,
                "continue" => !in_loop,
                _ => false,
            },
            Item::Jump { action, .. } => match first_word(action) {
                "break" => !in_loop && !in_switch,
                "continue" => !in_loop,
                _ => false,
            },
            Item::If { .. } => children(item).into_iter().any(|body| scan(body, in_loop, in_switch)),
            Item::Loop { body, .. } | Item::DoWhile { body, .. } => scan(body, true, false),
            Item::Switch { sections, .. } => sections.iter().any(|(_, body)| scan(body, in_loop, true)),
            _ => false,
        })
    }
    scan(items, false, false)
}

/// Labels reached by falling through from position `from` of `items`; `follow` are the labels
/// reached by falling off the end of `items`.
fn following(items: &[Item], from: usize, follow: &[String]) -> Vec<String> {
    let mut result = Vec::new();
    for item in &items[from.min(items.len())..] {
        match item {
            Item::Label(name) => result.push(name.clone()),
            Item::Comment(_) => {}
            Item::Stmt(text) if text == ";" => {}
            _ => return result,
        }
    }
    result.extend_from_slice(follow);
    result
}

// ---------------------------------------------------------------------------------------------
// Declarations
// ---------------------------------------------------------------------------------------------

const SCALARS: [&str; 8] = ["VmValue", "int", "uint", "long", "ulong", "bool", "float", "double"];

struct Declaration {
    kind: String,
    name: String,
    /// Byte offset of the initializer expression, if the declaration has one.
    value: Option<usize>,
    reference: bool,
}

/// `[ref] Type name = value;` / `Type name;` at statement level.
fn declaration(text: &str) -> Option<Declaration> {
    let tokens = code_tokens(text)?;
    let reference = word(text, tokens.first()?) == "ref";
    let mut at = usize::from(reference);
    let start = tokens.get(at)?.range.start;
    if tokens[at].kind != Kind::Ident || keyword(word(text, &tokens[at])) {
        return None;
    }
    at += 1;
    while is_punct(text, tokens.get(at)?, ".") && tokens.get(at + 1)?.kind == Kind::Ident {
        at += 2;
    }
    if is_punct(text, tokens.get(at)?, "[") && is_punct(text, tokens.get(at + 1)?, "]") {
        at += 2;
    }
    let kind = text[start..tokens[at - 1].range.end].to_owned();
    let name = tokens.get(at)?;
    if name.kind != Kind::Ident || keyword(word(text, name)) {
        return None;
    }
    let after = tokens.get(at + 1)?;
    let value = if is_punct(text, after, "=") {
        Some(tokens.get(at + 2)?.range.start)
    } else if is_punct(text, after, ";") && at + 2 == tokens.len() {
        None
    } else {
        return None;
    };
    Some(Declaration { kind, name: word(text, name).trim_start_matches('@').to_owned(), value, reference })
}

fn keyword(text: &str) -> bool {
    matches!(
        text,
        "return"
            | "throw"
            | "new"
            | "goto"
            | "break"
            | "continue"
            | "if"
            | "else"
            | "while"
            | "for"
            | "foreach"
            | "switch"
            | "case"
            | "default"
            | "do"
            | "await"
            | "yield"
            | "_"
            | "is"
            | "as"
            | "in"
            | "out"
            | "typeof"
            | "sizeof"
            | "checked"
            | "unchecked"
            | "true"
            | "false"
            | "null"
            | "this"
            | "base"
    )
}

/// Declarations at the top level of `inner` whose names are used by `after` must move in front
/// of the new block. Returns `None` when one of them cannot be split into a default-initialized
/// declaration and an assignment.
fn hoist(inner: &mut [Item], after: &[Item]) -> Option<Vec<Item>> {
    let mut hoisted = Vec::new();
    let mut edits = Vec::new();
    // After a label the declaration can execute again; its reset must then stay in place.
    let mut reentrant = false;
    for (index, item) in inner.iter().enumerate() {
        reentrant |= matches!(item, Item::Label(_));
        let Item::Stmt(text) = item else { continue };
        let Some(declared) = declaration(text) else { continue };
        if mentions(after, &declared.name) == 0 {
            continue;
        }
        if declared.reference || !SCALARS.contains(&declared.kind.as_str()) || text.contains("//") {
            return None;
        }
        hoisted.push(Item::Stmt(format!("{} {} = default;", declared.kind, declared.name)));
        let assignment = declared
            .value
            .map(|at| format!("{} = {}", declared.name, &text[at..]))
            .filter(|text| reentrant || *text != format!("{} = default;", declared.name));
        edits.push((index, assignment));
    }
    for (index, assignment) in edits.into_iter().rev() {
        inner[index] = match assignment {
            Some(text) => Item::Stmt(text),
            None => Item::Comment(String::new()),
        };
    }
    Some(hoisted)
}

fn drop_placeholders(items: &mut Vec<Item>) {
    items.retain(|item| !matches!(item, Item::Comment(text) if text.is_empty()));
}

// ---------------------------------------------------------------------------------------------
// Conditions
// ---------------------------------------------------------------------------------------------

#[derive(Default)]
struct Shape {
    or: Vec<Range<usize>>,
    and: Vec<Range<usize>>,
    compare: Vec<Range<usize>>,
    /// A top-level operator that binds less tightly than a comparison, a ternary, an
    /// assignment, a type test, or text this module does not model.
    other: bool,
    /// The whole text is one parenthesized group.
    grouped: bool,
}

fn shape(text: &str) -> Option<Shape> {
    let tokens = code(text)?;
    let mut shape = Shape::default();
    let mut depth = 0i32;
    for (index, token) in tokens.iter().enumerate() {
        match token.kind {
            Kind::Comment => return None,
            Kind::Ident if depth == 0 && matches!(word(text, token), "is" | "as" | "new" | "await") => {
                shape.other = true
            }
            Kind::Punct => match word(text, token) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    depth -= 1;
                    if depth < 0 {
                        return None;
                    }
                    if depth == 0 && index + 1 == tokens.len() && is_punct(text, &tokens[0], "(") {
                        shape.grouped = word(text, token) == ")" && closing(text, &tokens, 0) == Some(tokens.len() - 1);
                    }
                }
                "||" if depth == 0 => shape.or.push(token.range.clone()),
                "&&" if depth == 0 => shape.and.push(token.range.clone()),
                "==" | "!=" | "<" | ">" | "<=" | ">=" if depth == 0 => shape.compare.push(token.range.clone()),
                "?" | "??" | ":" | "=" | "=>" | "&" | "|" | "^" | "+=" | "-=" | "*=" | "/=" | "|=" | "&=" | "^="
                | "++" | "--" | ";" | ","
                    if depth == 0 =>
                {
                    shape.other = true
                }
                _ => {}
            },
            _ => {}
        }
    }
    shape.grouped &= text.starts_with('(') && text.ends_with(')');
    (depth == 0).then_some(shape)
}

fn split<'a>(text: &'a str, at: &[Range<usize>]) -> Vec<&'a str> {
    let mut parts = Vec::new();
    let mut start = 0;
    for range in at {
        parts.push(text[start..range.start].trim());
        start = range.end;
    }
    parts.push(text[start..].trim());
    parts
}

/// A name, member chain, call or literal: nothing a surrounding operator could split.
fn atom(text: &str) -> bool {
    let Some(tokens) = code(text) else { return false };
    let mut depth = 0i32;
    if tokens.is_empty() || !matches!(tokens[0].kind, Kind::Ident | Kind::Number) {
        return false;
    }
    for token in &tokens {
        match token.kind {
            Kind::Comment => return false,
            Kind::Punct => match word(text, token) {
                "(" | "[" => depth += 1,
                ")" | "]" => depth -= 1,
                "." => {}
                _ if depth > 0 => {}
                _ => return false,
            },
            Kind::Ident
                if depth == 0 && keyword(word(text, token)) && !matches!(word(text, token), "true" | "false") =>
            {
                return false
            }
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

fn group(text: &str) -> String {
    let negated_atom = text.strip_prefix('!').is_some_and(|rest| atom(rest.trim_start()));
    if atom(text) || negated_atom || shape(text).is_some_and(|shape| shape.grouped) {
        text.to_owned()
    } else {
        format!("({text})")
    }
}

fn integral(text: &str) -> bool {
    let text = text.trim();
    if ["as_i32(", "as_u32(", "as_i64(", "as_u64("].iter().any(|cast| text.starts_with(cast)) {
        return atom(text);
    }
    let literal = text.strip_prefix('-').unwrap_or(text);
    literal.as_bytes().first().is_some_and(u8::is_ascii_digit)
        && literal.bytes().all(|c| c.is_ascii_hexdigit() || matches!(c, b'x' | b'X' | b'U' | b'L'))
}

/// The logical negation, evaluating the same operands in the same order with the same
/// short-circuit behavior. `==`/`!=` flip (exact for NaN); relational operators flip only
/// between integral operands; `&&`/`||` chains use De Morgan; anything else is wrapped.
fn negate(condition: &str) -> String {
    negate_depth(condition.trim(), 0)
}

fn negate_depth(condition: &str, depth: usize) -> String {
    let wrapped = || if atom(condition) { format!("!{condition}") } else { format!("!({condition})") };
    let Some(shape) = shape(condition) else { return format!("!({condition})") };
    if depth > 24 || shape.other {
        return wrapped();
    }
    if !shape.or.is_empty() || !shape.and.is_empty() {
        let (at, joiner, same) =
            if shape.or.is_empty() { (&shape.and, " || ", " && ") } else { (&shape.or, " && ", " || ") };
        let _ = same;
        let parts: Vec<String> = split(condition, at)
            .into_iter()
            .map(|part| {
                let negated = negate_depth(part, depth + 1);
                chain_operand(&negated, joiner.trim())
            })
            .collect();
        return parts.join(joiner);
    }
    if shape.grouped {
        return negate_depth(condition[1..condition.len() - 1].trim(), depth + 1);
    }
    if let Some(rest) = condition.strip_prefix('!') {
        let rest = rest.trim();
        if atom(rest) {
            return rest.to_owned();
        }
        if self::shape(rest).is_some_and(|shape| shape.grouped) {
            return rest[1..rest.len() - 1].trim().to_owned();
        }
        return wrapped();
    }
    if condition == "true" {
        return "false".into();
    }
    if condition == "false" {
        return "true".into();
    }
    if let [range] = shape.compare.as_slice() {
        let (lhs, rhs) = (condition[..range.start].trim(), condition[range.end..].trim());
        let floating = condition.contains("as_f32(") || condition.contains("as_f64(");
        let exact = !floating && integral(lhs) && integral(rhs);
        let opposite = match &condition[range.clone()] {
            "==" => Some("!="),
            "!=" => Some("=="),
            "<" if exact => Some(">="),
            ">" if exact => Some("<="),
            "<=" if exact => Some(">"),
            ">=" if exact => Some("<"),
            _ => None,
        };
        if let (Some(opposite), false, false) = (opposite, lhs.is_empty(), rhs.is_empty()) {
            return format!("{lhs} {opposite} {rhs}");
        }
    }
    wrapped()
}

/// `text` as one operand of a chain joined by `joiner` (`&&` or `||`).
fn chain_operand(text: &str, joiner: &str) -> String {
    match shape(text) {
        Some(shape) if !shape.other => {
            let (own, foreign) = if joiner == "&&" { (&shape.and, &shape.or) } else { (&shape.or, &shape.and) };
            if !own.is_empty() && foreign.is_empty() {
                return text.to_owned();
            }
            group(text)
        }
        _ => format!("({text})"),
    }
}

fn both(a: &str, b: &str) -> String {
    format!("{} && {}", chain_operand(a.trim(), "&&"), chain_operand(b.trim(), "&&"))
}

fn either(a: &str, b: &str) -> String {
    format!("{} || {}", chain_operand(a.trim(), "||"), chain_operand(b.trim(), "||"))
}

const PURE_WRAPPERS: [&str; 7] = ["as_i32", "as_u32", "as_i64", "as_u64", "as_f32", "as_f64", "unchecked"];
const TYPE_WORDS: [&str; 12] =
    ["int", "uint", "long", "ulong", "byte", "sbyte", "short", "ushort", "float", "double", "VmValue", "bool"];

/// Evaluating the expression reads only locals and constants: no call, member load, index,
/// cast or arithmetic that could fault or have an effect.
fn inert(text: &str) -> bool {
    let Some(tokens) = lex(text) else { return false };
    let mut index = 0;
    while index < tokens.len() {
        let token = &tokens[index];
        let text_of = word(text, token);
        let next = tokens.get(index + 1).map(|next| word(text, next));
        match token.kind {
            Kind::Comment | Kind::Text => return false,
            Kind::Number => {}
            Kind::Ident => {
                if PURE_WRAPPERS.contains(&text_of) {
                    if next != Some("(") {
                        return false;
                    }
                } else if matches!(text_of, "Hashes" | "Hash32") {
                    if next != Some(".") || tokens.get(index + 2).is_none_or(|t| t.kind != Kind::Ident) {
                        return false;
                    }
                    if matches!(tokens.get(index + 3).map(|t| word(text, t)), Some("(" | "." | "[")) {
                        return false;
                    }
                    index += 2;
                } else if TYPE_WORDS.contains(&text_of)
                    || text_of.starts_with('@')
                    || (keyword(text_of) && !matches!(text_of, "true" | "false" | "default"))
                    || matches!(next, Some("(" | "." | "["))
                {
                    return false;
                }
            }
            Kind::Punct => match text_of {
                "(" | "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||" | "!" | "&" | "|" | "^" | "~" => {}
                // A closing parenthesis directly followed by an operand is a cast.
                ")" => {
                    if tokens.get(index + 1).is_some_and(|t| t.kind != Kind::Punct || word(text, t) == "(") {
                        return false;
                    }
                }
                _ => return false,
            },
        }
        index += 1;
    }
    true
}

// ---------------------------------------------------------------------------------------------
// Rewrites
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Context {
    Function,
    Arm,
    Loop,
    Section,
}

type Rule<'a> = dyn FnMut(&mut Vec<Item>, &[String], Context) -> bool + 'a;

/// Apply `rule` to every statement list, outermost first, stopping at the first rewrite.
fn visit(items: &mut Vec<Item>, follow: &[String], context: Context, rule: &mut Rule) -> bool {
    if rule(items, follow, context) {
        return true;
    }
    for index in 0..items.len() {
        let (after, inner) = match &items[index] {
            Item::If { .. } => (following(items, index + 1, follow), Context::Arm),
            Item::Loop { .. } | Item::DoWhile { .. } => (Vec::new(), Context::Loop),
            Item::Switch { .. } => (Vec::new(), Context::Section),
            _ => continue,
        };
        for body in children_mut(&mut items[index]) {
            if visit(body, &after, inner, rule) {
                return true;
            }
        }
    }
    false
}

fn jump_to(item: &Item) -> Option<(&Option<String>, &str)> {
    match item {
        Item::Jump { cond, action } => goto_target(action).map(|target| (cond, target)),
        _ => None,
    }
}

/// Unreferenced labels disappear; a lone `;` exists only to give a block-final label a statement.
fn tidy_labels(items: &mut Vec<Item>, labels: &Labels) -> bool {
    let before = items.len();
    items.retain(|item| !matches!(item, Item::Label(name) if labels.refs(name) == 0));
    let mut index = 0;
    while index < items.len() {
        if matches!(&items[index], Item::Stmt(text) if text == ";")
            && !items[..index].iter().rev().find(|item| executable(item)).is_some_and(|i| matches!(i, Item::Label(_)))
        {
            items.remove(index);
        } else {
            index += 1;
        }
    }
    items.len() != before
}

/// A jump to the label control reaches anyway.
fn jump_to_next(items: &mut Vec<Item>, follow: &[String]) -> bool {
    for index in 0..items.len() {
        let Some((cond, target)) = jump_to(&items[index]) else { continue };
        if !following(items, index + 1, follow).iter().any(|label| label == target) {
            continue;
        }
        match cond.clone() {
            None => {
                items.remove(index);
            }
            Some(cond) if inert(&cond) => {
                items.remove(index);
            }
            Some(cond) => items[index] = Item::Stmt(format!("_ = {cond};")),
        }
        return true;
    }
    false
}

/// Statements between one that always leaves and the next label can never execute. They are
/// removed unless one of them declares a name (a later statement may still refer to it).
fn drop_unreachable(items: &mut Vec<Item>) -> bool {
    for index in 0..items.len() {
        if !exits(&items[index]) {
            continue;
        }
        let end = items[index + 1..]
            .iter()
            .position(|item| matches!(item, Item::Label(_)))
            .map_or(items.len(), |offset| index + 1 + offset);
        let dead = &items[index + 1..end];
        if !dead.iter().any(executable)
            || dead.iter().any(|item| matches!(item, Item::Stmt(text) if declaration(text).is_some()))
        {
            continue;
        }
        items.drain(index + 1..end);
        return true;
    }
    false
}

/// Adjacent conditional jumps with the same action, and `if` blocks holding only a jump or
/// only another `if`, are one short-circuit condition.
fn merge_conditions(items: &mut Vec<Item>) -> bool {
    for index in 0..items.len() {
        if let (
            Some(Item::Jump { cond: Some(first), action }),
            Some(Item::Jump { cond: Some(second), action: other }),
        ) = (items.get(index), items.get(index + 1))
        {
            if action == other {
                let merged = Item::Jump { cond: Some(either(first, second)), action: action.clone() };
                items.splice(index..index + 2, [merged]);
                return true;
            }
        }
        let Item::If { arms, otherwise: None } = &items[index] else { continue };
        let [(outer, body)] = arms.as_slice() else { continue };
        let replacement = match body.as_slice() {
            [Item::Jump { cond: Some(inner), action }] => {
                Item::Jump { cond: Some(both(outer, inner)), action: action.clone() }
            }
            [Item::Jump { cond: None, action }] => Item::Jump { cond: Some(outer.clone()), action: action.clone() },
            [Item::Stmt(text)] if trivial_return(text) || matches!(text.as_str(), "break;" | "continue;") => {
                Item::Jump { cond: Some(outer.clone()), action: text.clone() }
            }
            [Item::If { arms: inner_arms, otherwise: None }] if inner_arms.len() == 1 => {
                Item::If { arms: vec![(both(outer, &inner_arms[0].0), inner_arms[0].1.clone())], otherwise: None }
            }
            _ => continue,
        };
        items[index] = replacement;
        return true;
    }
    false
}

const SMALL: usize = 8;

fn size(items: &[Item]) -> usize {
    let mut lines = Vec::new();
    print(items, 0, &mut lines);
    lines.len()
}

/// `if (c) goto L; X; L:` → `if (!c) { X } L:`, where `L` follows in the same list or is where
/// control falls after the end of this list.
fn skip_forward(items: &mut Vec<Item>, follow: &[String], context: Context, labels: &Labels) -> bool {
    for index in 0..items.len() {
        let Some((Some(cond), target)) = jump_to(&items[index]) else { continue };
        let (cond, target) = (cond.clone(), target.to_owned());
        let end = match items[index + 1..].iter().position(|item| matches!(item, Item::Label(name) if *name == target))
        {
            Some(offset) => index + 1 + offset,
            None if context == Context::Arm && follow.contains(&target) => items.len(),
            None => continue,
        };
        if !items[index + 1..end].iter().any(|item| executable(item) && !matches!(item, Item::Label(_))) {
            continue;
        }
        // A long guarded region before a plain return reads better as an early return.
        if labels.returns.contains_key(&target) && size(&items[index + 1..end]) > SMALL {
            continue;
        }
        if !closed(&items[index + 1..end], labels) {
            continue;
        }
        let (head, tail) = items.split_at_mut(end);
        let Some(hoisted) = hoist(&mut head[index + 1..], tail) else { continue };
        let mut inner: Vec<Item> = items.drain(index + 1..end).collect();
        drop_placeholders(&mut inner);
        finish_block(&mut inner);
        items[index] = Item::If { arms: vec![(negate(&cond), inner)], otherwise: None };
        items.splice(index..index, hoisted);
        return true;
    }
    false
}

/// A block may not end in a label.
fn finish_block(items: &mut Vec<Item>) {
    if items.iter().rev().find(|item| executable(item)).is_some_and(|item| matches!(item, Item::Label(_))) {
        items.push(Item::Stmt(";".into()));
    }
}

/// `if (p) { A; goto L; } X; L:` → `if (p) { A; goto L; } else { X } L:` when no arm can fall
/// into `X`; the jump then targets the next statement and is removed by [`jump_to_next`].
fn introduce_else(items: &mut Vec<Item>, follow: &[String], context: Context, labels: &Labels) -> bool {
    for index in 0..items.len() {
        let Item::If { arms, .. } = &items[index] else { continue };
        if !arms.iter().all(|(_, body)| list_exits(body)) {
            continue;
        }
        // (arm, position of a conditional jump to normalize, label the arm leaves to)
        let mut candidates = Vec::new();
        for (arm, (_, body)) in arms.iter().enumerate() {
            let last = body.iter().rposition(executable).map(|at| &body[at]);
            if let Some((None, target)) = last.and_then(jump_to) {
                candidates.push((arm, None, target.to_owned()));
            } else if let Some((at, target)) = conditional_tail(body, labels) {
                candidates.push((arm, Some(at), target));
            }
        }
        let Some((end, target)) = candidates.iter().find_map(|(_, _, target)| {
            let end =
                match items[index + 1..].iter().position(|item| matches!(item, Item::Label(name) if name == target)) {
                    Some(offset) => index + 1 + offset,
                    None if context == Context::Arm && follow.contains(target) => items.len(),
                    None => return None,
                };
            Some((end, target.clone()))
        }) else {
            continue;
        };
        if !items[index + 1..end].iter().any(|item| executable(item) && !matches!(item, Item::Label(_))) {
            continue;
        }
        if labels.returns.contains_key(&target) && size(&items[index + 1..end]) > SMALL {
            continue;
        }
        if !closed(&items[index + 1..end], labels) {
            continue;
        }
        let (head, tail) = items.split_at_mut(end);
        let Some(hoisted) = hoist(&mut head[index + 1..], tail) else { continue };
        let mut moved: Vec<Item> = items.drain(index + 1..end).collect();
        drop_placeholders(&mut moved);
        let Item::If { arms, otherwise } = &mut items[index] else { unreachable!() };
        for (arm, at, leaves_to) in candidates {
            let (Some(at), true) = (at, leaves_to == target) else { continue };
            let body = &mut arms[arm].1;
            let Item::Jump { cond: Some(cond), action } = body[at].clone() else { unreachable!() };
            let mut rest: Vec<Item> = body.drain(at + 1..).collect();
            finish_block(&mut rest);
            body[at] = Item::If { arms: vec![(negate(&cond), rest)], otherwise: None };
            body.push(Item::Jump { cond: None, action });
        }
        let target = otherwise.get_or_insert_with(Vec::new);
        target.extend(moved);
        finish_block(target);
        items.splice(index..index, hoisted);
        return true;
    }
    false
}

/// Position of the last conditional `goto` in `body` when the statements after it always
/// leave: the arm is then `if (!c) { REST } goto L;`.
fn conditional_tail(body: &[Item], labels: &Labels) -> Option<(usize, String)> {
    let at = body.iter().rposition(|item| matches!(jump_to(item), Some((Some(_), _))))?;
    let (_, target) = jump_to(&body[at])?;
    let rest = &body[at + 1..];
    (list_exits(rest) && closed(rest, labels)).then(|| (at, target.to_owned()))
}

/// A jump to a label that is directly followed by a bare `return` is that `return`.
fn return_directly(items: &mut Vec<Item>, labels: &Labels) -> bool {
    for item in items.iter_mut() {
        let Some((cond, target)) = jump_to(item) else { continue };
        let Some(text) = labels.returns.get(target) else { continue };
        *item = match cond {
            None => Item::Stmt(text.clone()),
            Some(cond) => Item::Jump { cond: Some(cond.clone()), action: text.clone() },
        };
        return true;
    }
    false
}

/// A label entered only by its single jump, heading statements that always leave, moves to
/// that jump.
fn inline_tail(items: &mut Vec<Item>, labels: &Labels) -> bool {
    for start in 0..items.len() {
        let Item::Label(name) = &items[start] else { continue };
        if labels.refs(name) != 1 || !items[..start].iter().rev().find(|item| executable(item)).is_some_and(exits) {
            continue;
        }
        let name = name.clone();
        let Some(end) = (start + 1..items.len()).find(|&at| {
            exits(&items[at])
                && items[at + 1..]
                    .iter()
                    .find(|item| executable(item))
                    .is_none_or(|item| matches!(item, Item::Label(_)))
        }) else {
            continue;
        };
        let region = &items[start + 1..=end];
        let mut inside = HashMap::new();
        count_jumps(region, &mut inside);
        if inside.contains_key(&name) || !closed(region, labels) {
            continue;
        }
        // The jump is inside this list (a `goto` cannot enter a block); find how it is nested.
        let Some(crosses) = jump_nesting(&items[..start], &name).or_else(|| jump_nesting(&items[end + 1..], &name))
        else {
            continue;
        };
        if crosses && unbound_exit(region) {
            continue;
        }
        let outside = |name: &str| mentions(&items[..start], name) + mentions(&items[end + 1..], name) > 0;
        if region
            .iter()
            .any(|item| matches!(item, Item::Stmt(text) if declaration(text).is_some_and(|d| outside(&d.name))))
        {
            continue;
        }
        // A name the region uses may not be declared after the jump's position in this list.
        let late = items[..start].iter().position(|item| jump_nesting(std::slice::from_ref(item), &name).is_some());
        if let Some(late) = late {
            let declared_late = |item: &Item| match item {
                Item::Stmt(text) => declaration(text).is_some_and(|d| mentions(region, &d.name) > 0),
                _ => false,
            };
            if items[late..start].iter().any(declared_late) {
                continue;
            }
        }
        let region: Vec<Item> = items.drain(start..=end).skip(1).collect();
        let placed = place(items, &name, &mut Some(region));
        debug_assert!(placed);
        return true;
    }
    false
}

/// Whether the single jump to `label` in `items` sits inside a loop or switch (relative to
/// `items`); `None` when there is no such jump.
fn jump_nesting(items: &[Item], label: &str) -> Option<bool> {
    for item in items {
        if jump_to(item).is_some_and(|(_, target)| target == label) {
            return Some(false);
        }
        let binds = matches!(item, Item::Loop { .. } | Item::DoWhile { .. } | Item::Switch { .. });
        for body in children(item) {
            if let Some(crosses) = jump_nesting(body, label) {
                return Some(crosses || binds);
            }
        }
    }
    None
}

fn place(items: &mut Vec<Item>, label: &str, region: &mut Option<Vec<Item>>) -> bool {
    for index in 0..items.len() {
        if let Some((cond, target)) = jump_to(&items[index]) {
            if target == label {
                let region = region.take().unwrap();
                match cond.clone() {
                    None => {
                        items.splice(index..=index, region);
                    }
                    Some(cond) => items[index] = Item::If { arms: vec![(cond, region)], otherwise: None },
                }
                return true;
            }
        }
        for body in children_mut(&mut items[index]) {
            if place(body, label, region) {
                return true;
            }
        }
    }
    false
}

/// `while (true) { if (c) break; ... }` → `while (!c) { ... }`, and the same test at the end of
/// a body without `continue` → `do { ... } while (!c);`.
fn loop_conditions(items: &mut Vec<Item>) -> bool {
    for item in items.iter_mut() {
        let Item::Loop { header, body } = item else { continue };
        if header != "while (true)" {
            continue;
        }
        if let Some(Item::Jump { cond: Some(cond), action }) = body.first() {
            if action == "break;" {
                *header = format!("while ({})", negate(cond));
                body.remove(0);
                return true;
            }
        }
        if let Some(Item::Jump { cond: Some(cond), action }) = body.last() {
            let scoped = body.iter().any(|item| match item {
                Item::Stmt(text) => declaration(text).is_some_and(|d| mentions_in(cond, &d.name) > 0),
                _ => false,
            });
            if action == "break;" && body.len() > 1 && !scoped && !continues(&body[..body.len() - 1]) {
                let cond = negate(cond);
                let mut body = std::mem::take(body);
                body.pop();
                *item = Item::DoWhile { body, cond };
                return true;
            }
        }
    }
    false
}

/// A `continue` in `items` that binds to the loop directly around `items`.
fn continues(items: &[Item]) -> bool {
    items.iter().any(|item| match item {
        Item::Stmt(text) => first_word(text) == "continue",
        Item::Jump { action, .. } => first_word(action) == "continue",
        Item::If { .. } | Item::Switch { .. } => children(item).into_iter().any(|body| continues(body)),
        _ => false,
    })
}

/// `else { if ... }` → `else if ...`; an `if` with an empty body keeps only its condition.
fn tidy_ifs(items: &mut Vec<Item>) -> bool {
    for index in 0..items.len() {
        let Item::If { arms, otherwise } = &mut items[index] else { continue };
        if let Some(body) = otherwise {
            if let [Item::If { .. }] = body.as_slice() {
                let Some(Item::If { arms: more, otherwise: last }) = body.pop() else { unreachable!() };
                arms.extend(more);
                *otherwise = last;
                return true;
            }
            if body.is_empty() {
                *otherwise = None;
                return true;
            }
        }
        if otherwise.is_none() && arms.len() == 1 && arms[0].1.is_empty() {
            let cond = arms[0].0.clone();
            if inert(&cond) {
                items.remove(index);
            } else {
                items[index] = Item::Stmt(format!("_ = {cond};"));
            }
            return true;
        }
        // `if (c) { } else { B }` → `if (!c) { B }`.
        if arms.len() == 1 && arms[0].1.is_empty() {
            if let Some(body) = otherwise.take() {
                arms[0] = (negate(&arms[0].0), body);
                return true;
            }
        }
    }
    false
}

/// A `default` section that only breaks does nothing a missing section would not.
fn tidy_switches(items: &mut Vec<Item>) -> bool {
    for item in items.iter_mut() {
        let Item::Switch { sections, .. } = item else { continue };
        if sections.len() < 2 {
            continue;
        }
        let empty = |(labels, body): &(Vec<String>, Vec<Item>)| {
            labels.len() == 1
                && labels[0] == "default:"
                && matches!(body.as_slice(), [Item::Stmt(text)] if text == "break;")
        };
        if let Some(at) = sections.iter().position(empty) {
            sections.remove(at);
            return true;
        }
    }
    false
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub(super) struct Summary {
    pub labels: usize,
    pub next: usize,
    pub merged: usize,
    pub skipped: usize,
    pub elses: usize,
    pub returns: usize,
    pub inlined: usize,
    pub loops: usize,
    pub tidied: usize,
}

impl Summary {
    fn total(&self) -> usize {
        self.labels
            + self.next
            + self.merged
            + self.skipped
            + self.elses
            + self.returns
            + self.inlined
            + self.loops
            + self.tidied
    }
}

fn structure(function: &mut Function) -> Summary {
    let mut summary = Summary::default();
    let body = &mut function.body;
    for _ in 0..MAX_REWRITES {
        let labels = Labels::of(body);
        let mut run = |rule: &mut Rule| visit(body, &[], Context::Function, rule);
        if run(&mut |items, _, _| tidy_labels(items, &labels)) {
            summary.labels += 1;
        } else if run(&mut |items, follow, _| jump_to_next(items, follow)) {
            summary.next += 1;
        } else if run(&mut |items, _, _| drop_unreachable(items)) {
            summary.tidied += 1;
        } else if run(&mut |items, _, _| merge_conditions(items)) {
            summary.merged += 1;
        } else if run(&mut |items, follow, context| skip_forward(items, follow, context, &labels)) {
            summary.skipped += 1;
        } else if run(&mut |items, follow, context| introduce_else(items, follow, context, &labels)) {
            summary.elses += 1;
        } else if run(&mut |items, _, _| return_directly(items, &labels)) {
            summary.returns += 1;
        } else if run(&mut |items, _, _| inline_tail(items, &labels)) {
            summary.inlined += 1;
        } else if run(&mut |items, _, _| loop_conditions(items)) {
            summary.loops += 1;
        } else if run(&mut |items, _, _| tidy_ifs(items) || tidy_switches(items)) {
            summary.tidied += 1;
        } else {
            break;
        }
    }
    // The final `return;` of a void function.
    if function.void && matches!(body.last(), Some(Item::Stmt(text)) if text == "return;") {
        let before = body[..body.len() - 1].iter().rev().find(|item| executable(item));
        if !matches!(before, Some(Item::Label(_))) {
            body.pop();
            summary.tidied += 1;
        }
    }
    summary
}

/// Remove jumps from one emitted function. Returns the input when nothing applies.
#[cfg(test)]
pub(super) fn recover(lines: Vec<String>) -> Vec<String> {
    recover_with_summary(lines).0
}

pub(super) fn recover_with_summary(lines: Vec<String>) -> (Vec<String>, Summary) {
    let mut function = match parse_or_reason(&lines) {
        Ok(function) => function,
        Err(reason) => {
            if std::env::var_os("SC_LATE_CONTROL_STATS").is_some() {
                eprintln!("late-control-refused\t{reason}");
            }
            return (lines, Summary::default());
        }
    };
    let summary = structure(&mut function);
    if summary.total() == 0 {
        return (lines, summary);
    }
    let output = rebuild(&lines, &function);
    // The result must itself be a function this module reads back identically.
    match parse(&output) {
        Some(_) => (output, summary),
        None => (lines, Summary::default()),
    }
}

#[cfg(test)]
mod tests;
