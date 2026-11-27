//! Owned syntax tree for the C# subset the VM listing uses, with a parser and a printer.
//!
//! The parser never guesses: a simple statement it cannot read becomes `Stmt::Raw` with its
//! original text, and a block structure it cannot read fails the whole body (`parse_body`
//! returns `None`), which the caller then emits verbatim.

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    /// Numeric literal, as written.
    Num(String),
    /// String or character literal, including its quotes.
    Text(String),
    Name(String),
    Member(Box<Expr>, String),
    Call(Box<Expr>, Vec<Expr>),
    NamedArg(String, Box<Expr>),
    Index(Box<Expr>, Vec<Expr>),
    Cast(String, Box<Expr>),
    /// Prefix operator: `!`, `~`, `-`, `+`, `++`, `--`, `ref`, `out`.
    Unary(String, Box<Expr>),
    /// Postfix `++`, `--` or `!`.
    Postfix(Box<Expr>, String),
    Binary(String, Box<Expr>, Box<Expr>),
    Assign(String, Box<Expr>, Box<Expr>),
    Ternary(Box<Expr>, Box<Expr>, Box<Expr>),
    Unchecked(Box<Expr>),
    /// `new T(args)`, `new T[args]` (`array`), optionally with an initializer list.
    New {
        ty: String,
        args: Vec<Expr>,
        array: bool,
        init: Option<Vec<(Option<String>, Expr)>>,
    },
    /// Text printed as is; `atom` says it needs no parentheses as an operand.
    Raw(String, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Local {
        ty: String,
        name: String,
        init: Option<Expr>,
        by_ref: bool,
    },
    /// Recovered delegate binding, emitted after all expression cleanup.
    LambdaLocal {
        ty: String,
        name: String,
        params: Vec<(String, String)>,
        pc: u32,
        cached: bool,
        body: Vec<Stmt>,
    },
    Expr(Expr),
    If {
        cond: Expr,
        then: Vec<Stmt>,
        otherwise: Option<Vec<Stmt>>,
    },
    While {
        cond: Expr,
        body: Vec<Stmt>,
    },
    DoWhile {
        body: Vec<Stmt>,
        cond: Expr,
    },
    For {
        init: Option<Box<Stmt>>,
        cond: Option<Expr>,
        step: Option<Expr>,
        body: Vec<Stmt>,
    },
    Switch {
        subject: Expr,
        sections: Vec<Section>,
    },
    Return(Option<Expr>),
    Throw(Option<Expr>),
    Empty,
    Break,
    Continue,
    Goto(String),
    Label(String),
    Block(Vec<Stmt>),
    Comment(String),
    Raw(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Section {
    /// `None` is `default:`.
    pub labels: Vec<Option<Expr>>,
    pub body: Vec<Stmt>,
}

pub fn name(text: &str) -> Expr {
    Expr::Name(text.to_string())
}

pub fn call(callee: Expr, args: Vec<Expr>) -> Expr {
    Expr::Call(Box::new(callee), args)
}

pub fn member(object: Expr, field: &str) -> Expr {
    Expr::Member(Box::new(object), field.to_string())
}

impl Expr {
    /// `A.B.C` as text when the expression is a plain dotted name.
    pub fn dotted(&self) -> Option<String> {
        match self {
            Expr::Name(name) => Some(name.clone()),
            Expr::Member(object, field) => Some(format!("{}.{field}", object.dotted()?)),
            _ => None,
        }
    }

    /// The callee's dotted name and the arguments, for `A.B(args)`.
    pub fn as_call(&self) -> Option<(String, &[Expr])> {
        match self {
            Expr::Call(callee, args) => Some((callee.dotted()?, args)),
            _ => None,
        }
    }

    pub fn is_name(&self, text: &str) -> bool {
        matches!(self, Expr::Name(name) if name == text)
    }

    /// Visit every sub-expression, children first.
    pub fn walk_mut(&mut self, visit: &mut dyn FnMut(&mut Expr)) {
        match self {
            Expr::Num(_) | Expr::Text(_) | Expr::Name(_) | Expr::Raw(..) => {}
            Expr::Member(inner, _)
            | Expr::Cast(_, inner)
            | Expr::Unary(_, inner)
            | Expr::Postfix(inner, _)
            | Expr::NamedArg(_, inner)
            | Expr::Unchecked(inner) => inner.walk_mut(visit),
            Expr::Call(callee, args) | Expr::Index(callee, args) => {
                callee.walk_mut(visit);
                args.iter_mut().for_each(|arg| arg.walk_mut(visit));
            }
            Expr::Binary(_, left, right) | Expr::Assign(_, left, right) => {
                left.walk_mut(visit);
                right.walk_mut(visit);
            }
            Expr::Ternary(a, b, c) => {
                a.walk_mut(visit);
                b.walk_mut(visit);
                c.walk_mut(visit);
            }
            Expr::New { args, init, .. } => {
                args.iter_mut().for_each(|arg| arg.walk_mut(visit));
                if let Some(init) = init {
                    init.iter_mut().for_each(|(_, value)| value.walk_mut(visit));
                }
            }
        }
        visit(self);
    }

    pub fn walk<'a>(&'a self, visit: &mut dyn FnMut(&'a Expr)) {
        match self {
            Expr::Num(_) | Expr::Text(_) | Expr::Name(_) | Expr::Raw(..) => {}
            Expr::Member(inner, _)
            | Expr::Cast(_, inner)
            | Expr::Unary(_, inner)
            | Expr::Postfix(inner, _)
            | Expr::NamedArg(_, inner)
            | Expr::Unchecked(inner) => inner.walk(visit),
            Expr::Call(callee, args) | Expr::Index(callee, args) => {
                callee.walk(visit);
                args.iter().for_each(|arg| arg.walk(visit));
            }
            Expr::Binary(_, left, right) | Expr::Assign(_, left, right) => {
                left.walk(visit);
                right.walk(visit);
            }
            Expr::Ternary(a, b, c) => {
                a.walk(visit);
                b.walk(visit);
                c.walk(visit);
            }
            Expr::New { args, init, .. } => {
                args.iter().for_each(|arg| arg.walk(visit));
                if let Some(init) = init {
                    init.iter().for_each(|(_, value)| value.walk(visit));
                }
            }
        }
        visit(self);
    }
}

/// Apply `visit` to every expression of the statements, including nested blocks.
pub fn walk_exprs_mut(stmts: &mut [Stmt], visit: &mut dyn FnMut(&mut Expr)) {
    for stmt in stmts {
        match stmt {
            Stmt::Local { init, .. } => {
                if let Some(init) = init {
                    init.walk_mut(visit);
                }
            }
            Stmt::Expr(expr) => expr.walk_mut(visit),
            Stmt::If { cond, then, otherwise } => {
                cond.walk_mut(visit);
                walk_exprs_mut(then, visit);
                if let Some(otherwise) = otherwise {
                    walk_exprs_mut(otherwise, visit);
                }
            }
            Stmt::While { cond, body } | Stmt::DoWhile { body, cond } => {
                cond.walk_mut(visit);
                walk_exprs_mut(body, visit);
            }
            Stmt::For { init, cond, step, body } => {
                if let Some(init) = init {
                    walk_exprs_mut(std::slice::from_mut(&mut **init), visit);
                }
                if let Some(cond) = cond {
                    cond.walk_mut(visit);
                }
                if let Some(step) = step {
                    step.walk_mut(visit);
                }
                walk_exprs_mut(body, visit);
            }
            Stmt::Switch { subject, sections } => {
                subject.walk_mut(visit);
                for section in sections {
                    for label in section.labels.iter_mut().flatten() {
                        label.walk_mut(visit);
                    }
                    walk_exprs_mut(&mut section.body, visit);
                }
            }
            Stmt::Return(Some(value)) | Stmt::Throw(Some(value)) => value.walk_mut(visit),
            Stmt::Block(body) | Stmt::LambdaLocal { body, .. } => walk_exprs_mut(body, visit),
            _ => {}
        }
    }
}

pub fn walk_exprs<'a>(stmts: &'a [Stmt], visit: &mut dyn FnMut(&'a Expr)) {
    for stmt in stmts {
        match stmt {
            Stmt::Local { init, .. } => {
                if let Some(init) = init {
                    init.walk(visit);
                }
            }
            Stmt::Expr(expr) => expr.walk(visit),
            Stmt::If { cond, then, otherwise } => {
                cond.walk(visit);
                walk_exprs(then, visit);
                if let Some(otherwise) = otherwise {
                    walk_exprs(otherwise, visit);
                }
            }
            Stmt::While { cond, body } | Stmt::DoWhile { body, cond } => {
                cond.walk(visit);
                walk_exprs(body, visit);
            }
            Stmt::For { init, cond, step, body } => {
                if let Some(init) = init {
                    walk_exprs(std::slice::from_ref(&**init), visit);
                }
                if let Some(cond) = cond {
                    cond.walk(visit);
                }
                if let Some(step) = step {
                    step.walk(visit);
                }
                walk_exprs(body, visit);
            }
            Stmt::Switch { subject, sections } => {
                subject.walk(visit);
                for section in sections {
                    for label in section.labels.iter().flatten() {
                        label.walk(visit);
                    }
                    walk_exprs(&section.body, visit);
                }
            }
            Stmt::Return(Some(value)) | Stmt::Throw(Some(value)) => value.walk(visit),
            Stmt::Block(body) | Stmt::LambdaLocal { body, .. } => walk_exprs(body, visit),
            _ => {}
        }
    }
}

/// Apply `visit` to every statement list, innermost first.
pub fn walk_blocks_mut(stmts: &mut Vec<Stmt>, visit: &mut dyn FnMut(&mut Vec<Stmt>)) {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If { then, otherwise, .. } => {
                walk_blocks_mut(then, visit);
                if let Some(otherwise) = otherwise {
                    walk_blocks_mut(otherwise, visit);
                }
            }
            Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::For { body, .. }
            | Stmt::Block(body)
            | Stmt::LambdaLocal { body, .. } => walk_blocks_mut(body, visit),
            Stmt::Switch { sections, .. } => {
                for section in sections {
                    walk_blocks_mut(&mut section.body, visit);
                }
            }
            _ => {}
        }
    }
    visit(stmts);
}

// ---------------------------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Ident,
    Number,
    Text,
    Comment,
    Punct,
}

#[derive(Clone, Debug)]
struct Token {
    kind: Kind,
    text: String,
    /// First token on its source line.
    leading: bool,
    /// Byte range in the source text.
    start: usize,
    end: usize,
}

const PUNCT3: [&str; 3] = ["<<=", ">>=", "??="];
const PUNCT2: [&str; 22] = [
    "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "++", "--", "=>", "+=", "-=", "*=", "/=", "|=", "&=", "^=", "%=",
    "??", "->", "?.",
];

fn lex(text: &str) -> Option<Vec<Token>> {
    if !text.is_ascii() {
        return None;
    }
    let bytes = text.as_bytes();
    let mut tokens: Vec<Token> = Vec::new();
    let mut i = 0;
    let mut leading = true;
    while i < bytes.len() {
        let c = bytes[i];
        if c == b'\n' {
            leading = true;
            i += 1;
            continue;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let start = i;
        let kind = if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            Kind::Comment
        } else if bytes[i..].starts_with(b"/*") {
            // `0x3F800000U /* 1.0f bits */`: the listing states the constant's float value.
            let close = text[i..].find("*/")? + i;
            let comment = text[i + 2..close].trim();
            if let (Some(value), Some(previous)) = (comment.strip_suffix(" bits"), tokens.last_mut()) {
                let float =
                    value.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'-' | b'f' | b'e' | b'E' | b'+'));
                if previous.kind == Kind::Number && float && !value.is_empty() {
                    previous.text = value.to_string();
                }
            }
            if text[i..close].contains('\n') {
                leading = true;
            }
            i = close + 2;
            continue;
        } else if c == b'"' || c == b'\'' {
            i += 1;
            loop {
                match bytes.get(i) {
                    None | Some(b'\n') => return None,
                    Some(b'\\') => i += 2,
                    Some(&d) if d == c => {
                        i += 1;
                        break;
                    }
                    Some(_) => i += 1,
                }
            }
            Kind::Text
        } else if c == b'@' || c == b'$' {
            if bytes.get(i + 1) == Some(&b'"') {
                return None;
            }
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            Kind::Ident
        } else if c.is_ascii_alphabetic() || c == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            Kind::Ident
        } else if c.is_ascii_digit() {
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || (bytes[i] == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit))
                    || ((bytes[i] == b'+' || bytes[i] == b'-')
                        && matches!(bytes[i - 1], b'e' | b'E')
                        && !text[start..i].starts_with("0x")))
            {
                i += 1;
            }
            Kind::Number
        } else {
            let rest = &text[i..];
            i += if PUNCT3.iter().any(|p| rest.starts_with(p)) {
                3
            } else if PUNCT2.iter().any(|p| rest.starts_with(p)) {
                2
            } else {
                1
            };
            Kind::Punct
        };
        tokens.push(Token { kind, text: text[start..i].to_string(), leading, start, end: i });
        leading = false;
    }
    Some(tokens)
}

// ---------------------------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------------------------

const BUILTIN_TYPES: [&str; 14] = [
    "int", "uint", "long", "ulong", "short", "ushort", "byte", "sbyte", "float", "double", "bool", "char", "VmValue",
    "object",
];
const STATEMENT_WORDS: [&str; 14] = [
    "return", "goto", "break", "continue", "if", "else", "while", "do", "for", "switch", "case", "default", "new",
    "throw",
];
const REFUSED: [&str; 12] =
    ["is", "as", "await", "sizeof", "nameof", "checked", "stackalloc", "delegate", "throw", "switch", "with", "when"];

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token>,
    at: usize,
}

type Parsed<T> = Option<T>;

impl Parser<'_> {
    fn peek(&self) -> &str {
        self.tokens.get(self.at).map_or("", |token| token.text.as_str())
    }

    fn peek_at(&self, offset: usize) -> &str {
        self.tokens.get(self.at + offset).map_or("", |token| token.text.as_str())
    }

    fn kind_at(&self, offset: usize) -> Option<Kind> {
        self.tokens.get(self.at + offset).map(|token| token.kind)
    }

    fn done(&self) -> bool {
        self.at >= self.tokens.len()
    }

    fn eat(&mut self, word: &str) -> bool {
        if self.peek() == word {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, word: &str) -> Parsed<()> {
        self.eat(word).then_some(())
    }

    fn ident(&mut self) -> Parsed<String> {
        if self.kind_at(0) == Some(Kind::Ident) {
            self.at += 1;
            Some(self.tokens[self.at - 1].text.clone())
        } else {
            None
        }
    }

    // ---- expressions ----

    fn expression(&mut self) -> Parsed<Expr> {
        let left = self.ternary()?;
        const ASSIGN: [&str; 12] = ["=", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<=", ">>=", "??="];
        if let Some(op) = ASSIGN.iter().find(|op| self.peek() == **op) {
            self.at += 1;
            let right = self.expression()?;
            return Some(Expr::Assign(op.to_string(), Box::new(left), Box::new(right)));
        }
        Some(left)
    }

    fn ternary(&mut self) -> Parsed<Expr> {
        let cond = self.binary(0)?;
        if self.peek() == "?" {
            self.at += 1;
            let yes = self.expression()?;
            self.expect(":")?;
            let no = self.expression()?;
            return Some(Expr::Ternary(Box::new(cond), Box::new(yes), Box::new(no)));
        }
        Some(cond)
    }

    fn binary(&mut self, minimum: usize) -> Parsed<Expr> {
        let mut left = self.unary()?;
        loop {
            let op = self.peek().to_string();
            let Some(level) = level(&op) else { break };
            if level < minimum || self.kind_at(0) != Some(Kind::Punct) {
                break;
            }
            self.at += 1;
            // `??` is right-associative; everything else groups to the left.
            let right = self.binary(if op == "??" { level } else { level + 1 })?;
            left = Expr::Binary(op, Box::new(left), Box::new(right));
        }
        Some(left)
    }

    /// Whether `(` at the cursor opens a cast.
    fn cast_ahead(&self) -> Option<(String, usize)> {
        let mut i = 1;
        let mut ty = String::new();
        if self.kind_at(i) != Some(Kind::Ident) {
            return None;
        }
        ty.push_str(self.peek_at(i));
        i += 1;
        while self.peek_at(i) == "." && self.kind_at(i + 1) == Some(Kind::Ident) {
            ty.push('.');
            ty.push_str(self.peek_at(i + 1));
            i += 2;
        }
        if self.peek_at(i) == "[" && self.peek_at(i + 1) == "]" {
            ty.push_str("[]");
            i += 2;
        }
        if self.peek_at(i) != ")" {
            return None;
        }
        let next = self.peek_at(i + 1);
        let next_kind = self.kind_at(i + 1);
        let builtin = BUILTIN_TYPES.contains(&ty.as_str());
        let starts_operand = matches!(next_kind, Some(Kind::Ident | Kind::Number | Kind::Text))
            && !REFUSED.contains(&next)
            || next == "("
            || next == "!"
            || next == "~";
        if starts_operand || (builtin && (next == "-" || next == "+")) {
            // `(name)(...)` and `(name) ident` are only casts for type-like names.
            if !builtin && !ty.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                return None;
            }
            return Some((ty, i + 1));
        }
        None
    }

    fn unary(&mut self) -> Parsed<Expr> {
        let word = self.peek().to_string();
        if self.kind_at(0) == Some(Kind::Punct) && ["!", "~", "-", "+", "++", "--"].contains(&word.as_str()) {
            self.at += 1;
            return Some(Expr::Unary(word, Box::new(self.unary()?)));
        }
        if (word == "ref" || word == "out") && self.kind_at(0) == Some(Kind::Ident) {
            self.at += 1;
            return Some(Expr::Unary(word, Box::new(self.unary()?)));
        }
        if word == "(" {
            if let Some((ty, skip)) = self.cast_ahead() {
                self.at += skip;
                return Some(Expr::Cast(ty, Box::new(self.unary()?)));
            }
        }
        self.postfix()
    }

    fn arguments(&mut self, close: &str) -> Parsed<Vec<Expr>> {
        let mut args = Vec::new();
        if self.eat(close) {
            return Some(args);
        }
        loop {
            let argument = if close == ")" && self.kind_at(0) == Some(Kind::Ident) && self.peek_at(1) == ":" {
                let label = self.ident()?;
                self.expect(":")?;
                Expr::NamedArg(label, Box::new(self.expression()?))
            } else {
                self.expression()?
            };
            args.push(argument);
            if self.eat(close) {
                return Some(args);
            }
            self.expect(",")?;
        }
    }

    fn postfix(&mut self) -> Parsed<Expr> {
        let mut node = self.primary()?;
        loop {
            match self.peek() {
                "." if self.kind_at(1) == Some(Kind::Ident) => {
                    self.at += 1;
                    node = Expr::Member(Box::new(node), self.ident()?);
                }
                "(" => {
                    self.at += 1;
                    node = Expr::Call(Box::new(node), self.arguments(")")?);
                }
                "[" => {
                    self.at += 1;
                    node = Expr::Index(Box::new(node), self.arguments("]")?);
                }
                "++" | "--" => {
                    let op = self.peek().to_string();
                    self.at += 1;
                    node = Expr::Postfix(Box::new(node), op);
                }
                "!" if self.peek_at(1) != "=" && matches!(self.peek_at(1), "." | ")" | "," | ";" | "") => {
                    self.at += 1;
                    node = Expr::Postfix(Box::new(node), "!".to_string());
                }
                _ => return Some(node),
            }
        }
    }

    fn type_name(&mut self) -> Parsed<String> {
        let mut ty = self.ident()?;
        loop {
            if self.peek() == "." && self.kind_at(1) == Some(Kind::Ident) {
                self.at += 1;
                ty.push('.');
                ty.push_str(&self.ident()?);
            } else if self.peek() == "<" {
                // Generic arguments: accept a flat list of type names.
                let mut i = 1;
                let mut text = String::from("<");
                loop {
                    if self.kind_at(i) != Some(Kind::Ident) {
                        return Some(ty);
                    }
                    text.push_str(self.peek_at(i));
                    i += 1;
                    match self.peek_at(i) {
                        "," => {
                            text.push_str(", ");
                            i += 1;
                        }
                        "." => {
                            text.push('.');
                            i += 1;
                        }
                        ">" => {
                            text.push('>');
                            i += 1;
                            break;
                        }
                        _ => return Some(ty),
                    }
                }
                self.at += i;
                ty.push_str(&text);
            } else {
                return Some(ty);
            }
        }
    }

    fn primary(&mut self) -> Parsed<Expr> {
        let token = self.tokens.get(self.at)?.clone();
        match token.kind {
            Kind::Number => {
                self.at += 1;
                Some(Expr::Num(token.text))
            }
            Kind::Text => {
                self.at += 1;
                Some(Expr::Text(token.text))
            }
            Kind::Comment => None,
            Kind::Punct => {
                if token.text == "(" {
                    self.at += 1;
                    let inner = self.expression()?;
                    self.expect(")")?;
                    // Grouping is implied by the tree; the printer restores what is needed.
                    Some(inner)
                } else {
                    None
                }
            }
            Kind::Ident => {
                let word = token.text.as_str();
                if REFUSED.contains(&word) || STATEMENT_WORDS.contains(&word) && word != "new" && word != "default" {
                    return None;
                }
                self.at += 1;
                match word {
                    "unchecked" => {
                        self.expect("(")?;
                        let inner = self.expression()?;
                        self.expect(")")?;
                        Some(Expr::Unchecked(Box::new(inner)))
                    }
                    "default" | "typeof" => {
                        if self.peek() == "(" {
                            self.at += 1;
                            let ty = self.type_name()?;
                            self.expect(")")?;
                            Some(Expr::Raw(format!("{word}({ty})"), true))
                        } else if word == "default" {
                            Some(Expr::Name("default".to_string()))
                        } else {
                            None
                        }
                    }
                    "new" => {
                        let mut ty = self.type_name()?;
                        if self.eat("(") {
                            let args = self.arguments(")")?;
                            if self.peek() == "{" {
                                return None;
                            }
                            Some(Expr::New { ty, args, array: false, init: None })
                        } else if self.eat("[") {
                            let args = self.arguments("]")?;
                            while self.peek() == "[" && self.peek_at(1) == "]" {
                                self.at += 2;
                                ty.push_str("[]");
                            }
                            let init = if self.eat("{") {
                                Some(self.arguments("}")?.into_iter().map(|value| (None, value)).collect())
                            } else {
                                None
                            };
                            Some(Expr::New { ty, args, array: true, init })
                        } else {
                            None
                        }
                    }
                    _ => Some(Expr::Name(token.text)),
                }
            }
        }
    }

    // ---- statements ----

    /// Index just past the `;` that ends the simple statement starting at the cursor.
    fn statement_end(&self) -> Parsed<usize> {
        let mut depth = 0usize;
        for (i, token) in self.tokens.iter().enumerate().skip(self.at) {
            if token.kind != Kind::Punct {
                continue;
            }
            match token.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.checked_sub(1)?,
                ";" if depth == 0 => return Some(i + 1),
                _ => {}
            }
        }
        None
    }

    /// Source text of the tokens `from..to`, without comments, on one line.
    fn raw_text(&self, from: usize, to: usize) -> String {
        let mut text = String::new();
        let mut at = self.tokens[from].start;
        for token in &self.tokens[from..to] {
            if token.kind == Kind::Comment {
                text.push_str(&self.source[at..token.start]);
                at = token.end;
            }
        }
        text.push_str(&self.source[at..self.tokens[to - 1].end.max(at)]);
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    fn local_ahead(&self) -> bool {
        let mut i = 0;
        if self.peek() == "ref" {
            i += 1;
        }
        if self.kind_at(i) != Some(Kind::Ident) || STATEMENT_WORDS.contains(&self.peek_at(i)) {
            return false;
        }
        i += 1;
        while self.peek_at(i) == "." && self.kind_at(i + 1) == Some(Kind::Ident) {
            i += 2;
        }
        while self.peek_at(i) == "[" && self.peek_at(i + 1) == "]" {
            i += 2;
        }
        if self.peek_at(i) == "?" && self.kind_at(i + 1) == Some(Kind::Ident) {
            i += 1;
        }
        self.kind_at(i) == Some(Kind::Ident) && matches!(self.peek_at(i + 1), "=" | ";")
    }

    fn local(&mut self) -> Parsed<Stmt> {
        let by_ref = self.eat("ref");
        let mut ty = self.ident()?;
        while self.peek() == "." {
            self.at += 1;
            ty.push('.');
            ty.push_str(&self.ident()?);
        }
        while self.peek() == "[" && self.peek_at(1) == "]" {
            self.at += 2;
            ty.push_str("[]");
        }
        if self.eat("?") {
            ty.push('?');
        }
        let name = self.ident()?;
        let init = if self.eat("=") {
            if by_ref {
                self.expect("ref")?;
            }
            Some(self.expression()?)
        } else {
            None
        };
        Some(Stmt::Local { ty, name, init, by_ref })
    }

    /// A simple statement up to its `;`: a declaration or an expression, or raw text.
    fn simple(&mut self) -> Parsed<Stmt> {
        let end = self.statement_end()?;
        let start = self.at;
        let parsed = if self.local_ahead() { self.local() } else { self.expression().map(Stmt::Expr) };
        if let Some(stmt) = parsed {
            if self.at == end - 1 {
                self.at = end;
                return Some(stmt);
            }
        }
        self.at = end;
        Some(Stmt::Raw(self.raw_text(start, end)))
    }

    fn condition(&mut self) -> Parsed<Expr> {
        self.expect("(")?;
        let start = self.at;
        // Find the matching parenthesis first so an unreadable condition stays as text.
        let mut depth = 1usize;
        let mut close = None;
        for (i, token) in self.tokens.iter().enumerate().skip(self.at) {
            if token.kind != Kind::Punct {
                continue;
            }
            match token.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        let close = close?;
        let parsed = self.expression();
        let expr = match parsed {
            Some(expr) if self.at == close => expr,
            _ => Expr::Raw(self.raw_text(start, close), false),
        };
        self.at = close + 1;
        Some(expr)
    }

    /// The body of `if`/`while`/...: a braced block or one statement.
    fn embedded(&mut self) -> Parsed<Vec<Stmt>> {
        if self.eat("{") {
            self.block()
        } else {
            Some(vec![self.statement()?])
        }
    }

    /// Statements up to and including the closing `}`.
    fn block(&mut self) -> Parsed<Vec<Stmt>> {
        let mut stmts = Vec::new();
        loop {
            if self.done() {
                return None;
            }
            if self.eat("}") {
                return Some(stmts);
            }
            stmts.push(self.statement()?);
        }
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        let token = self.tokens.get(self.at)?.clone();
        if token.kind == Kind::Comment {
            self.at += 1;
            // A comment that trails code on its line is dropped; a comment line is kept.
            return Some(if token.leading { Stmt::Comment(token.text) } else { Stmt::Block(Vec::new()) });
        }
        match token.text.as_str() {
            "{" => {
                self.at += 1;
                Some(Stmt::Block(self.block()?))
            }
            ";" => {
                self.at += 1;
                Some(Stmt::Empty)
            }
            "if" => {
                self.at += 1;
                let cond = self.condition()?;
                let then = self.embedded()?;
                self.skip_trailing_comments();
                let otherwise = if self.eat("else") {
                    Some(if self.peek() == "if" { vec![self.statement()?] } else { self.embedded()? })
                } else {
                    None
                };
                Some(Stmt::If { cond, then, otherwise })
            }
            "while" => {
                self.at += 1;
                let cond = self.condition()?;
                Some(Stmt::While { cond, body: self.embedded()? })
            }
            "do" => {
                self.at += 1;
                let body = self.embedded()?;
                self.expect("while")?;
                let cond = self.condition()?;
                self.expect(";")?;
                Some(Stmt::DoWhile { body, cond })
            }
            "for" => {
                self.at += 1;
                self.expect("(")?;
                let init = if self.peek() == ";" {
                    self.at += 1;
                    None
                } else {
                    Some(Box::new(self.simple()?))
                };
                let cond = if self.peek() == ";" { None } else { Some(self.expression()?) };
                self.expect(";")?;
                let step = if self.peek() == ")" { None } else { Some(self.expression()?) };
                self.expect(")")?;
                Some(Stmt::For { init, cond, step, body: self.embedded()? })
            }
            "switch" => {
                self.at += 1;
                let subject = self.condition()?;
                self.expect("{")?;
                let mut sections: Vec<Section> = Vec::new();
                loop {
                    self.skip_trailing_comments();
                    if self.eat("}") {
                        break;
                    }
                    let mut labels = Vec::new();
                    loop {
                        if self.eat("case") {
                            labels.push(Some(self.expression()?));
                            self.expect(":")?;
                        } else if self.peek() == "default" && self.peek_at(1) == ":" {
                            self.at += 2;
                            labels.push(None);
                        } else {
                            break;
                        }
                    }
                    if labels.is_empty() {
                        return None;
                    }
                    let mut body = Vec::new();
                    while !matches!(self.peek(), "case" | "}") && !(self.peek() == "default" && self.peek_at(1) == ":")
                    {
                        if self.done() {
                            return None;
                        }
                        body.push(self.statement()?);
                    }
                    sections.push(Section { labels, body });
                }
                Some(Stmt::Switch { subject, sections })
            }
            "return" | "throw" => {
                let jump = if token.text == "return" { Stmt::Return } else { Stmt::Throw };
                self.at += 1;
                if self.eat(";") {
                    return Some(jump(None));
                }
                let end = self.statement_end()?;
                let start = self.at;
                match self.expression() {
                    Some(value) if self.at == end - 1 => {
                        self.at = end;
                        Some(jump(Some(value)))
                    }
                    _ => {
                        self.at = end;
                        Some(jump(Some(Expr::Raw(self.raw_text(start, end - 1), false))))
                    }
                }
            }
            "break" if self.peek_at(1) == ";" => {
                self.at += 2;
                Some(Stmt::Break)
            }
            "continue" if self.peek_at(1) == ";" => {
                self.at += 2;
                Some(Stmt::Continue)
            }
            "goto" => {
                let end = self.statement_end()?;
                let text = self.raw_text(self.at + 1, end - 1);
                self.at = end;
                Some(Stmt::Goto(text))
            }
            // Constructs with their own block structure that the dialect does not cover.
            "try" | "using" | "lock" | "foreach" | "fixed" | "unsafe" | "checked" | "else" | "case" => None,
            _ => {
                if token.kind == Kind::Ident && self.peek_at(1) == ":" && self.peek_at(2) != ":" {
                    self.at += 2;
                    return Some(Stmt::Label(token.text));
                }
                // A local function or lambda body would hide braces inside a "simple" statement.
                let end = self.statement_end()?;
                if self.tokens[self.at..end].iter().any(|t| t.kind == Kind::Punct && t.text == "{")
                    && !self.tokens[self.at..end].iter().any(|t| t.text == "new")
                {
                    return None;
                }
                self.simple()
            }
        }
    }

    fn skip_trailing_comments(&mut self) {
        while self.tokens.get(self.at).is_some_and(|token| token.kind == Kind::Comment && !token.leading) {
            self.at += 1;
        }
    }
}

fn level(op: &str) -> Option<usize> {
    Some(match op {
        "??" => 0,
        "||" => 1,
        "&&" => 2,
        "|" => 3,
        "^" => 4,
        "&" => 5,
        "==" | "!=" => 6,
        "<" | ">" | "<=" | ">=" => 7,
        "<<" | ">>" => 8,
        "+" | "-" => 9,
        "*" | "/" | "%" => 10,
        _ => return None,
    })
}

/// Parse the statements of a function body (the text between its outer braces).
pub fn parse_body(text: &str) -> Option<Vec<Stmt>> {
    let tokens = lex(text)?;
    let mut parser = Parser { source: text, tokens, at: 0 };
    let mut stmts = Vec::new();
    while !parser.done() {
        stmts.push(parser.statement()?);
    }
    flatten(&mut stmts);
    Some(stmts)
}

/// Where a body stopped being readable: the source text at the statement that failed.
pub fn failure(text: &str) -> String {
    let Some(tokens) = lex(text) else { return "text outside the dialect (non-ASCII or block comment)".to_string() };
    let mut parser = Parser { source: text, tokens, at: 0 };
    let mut last = 0;
    while !parser.done() {
        last = parser.at;
        if parser.statement().is_none() {
            break;
        }
    }
    let start = parser.tokens.get(last).map_or(text.len(), |token| token.start);
    text[start..].lines().next().unwrap_or("").chars().take(70).collect()
}

/// Self-check of the parser and printer on one body: printing the parsed statements and
/// parsing the result must give the same tree, and must keep every token of the original
/// apart from grouping, braces and comments.
pub fn roundtrip(text: &str) -> Result<(), String> {
    let Some(mut first) = parse_body(text) else { return Ok(()) };
    let mut lines = Vec::new();
    print_stmts(&first, 0, &mut lines);
    let printed = lines.join("\n");
    let Some(second) = parse_body(&printed) else { return Err("printed text does not parse".to_string()) };
    walk_blocks_mut(&mut first, &mut |block| {
        for stmt in block {
            if let Stmt::Switch { sections, .. } = stmt {
                for section in sections {
                    if let [Stmt::Block(inner)] = section.body.as_mut_slice() {
                        if unscoped_case(inner) {
                            section.body = std::mem::take(inner);
                        }
                    }
                }
            }
        }
    });
    if first != second {
        return Err("printed text parses to a different tree".to_string());
    }
    let significant = |source: &str| -> Vec<String> {
        lex(source)
            .unwrap_or_default()
            .into_iter()
            .filter(|token| token.kind != Kind::Comment && !matches!(token.text.as_str(), "(" | ")" | "{" | "}"))
            .map(|token| token.text)
            .collect()
    };
    let (before, after) = (significant(text), significant(&printed));
    if before != after {
        let at = before.iter().zip(&after).position(|(a, b)| a != b).unwrap_or(before.len().min(after.len()));
        let context = |tokens: &[String]| tokens[at.saturating_sub(4)..(at + 4).min(tokens.len())].join(" ");
        return Err(format!("tokens differ: `{}` became `{}`", context(&before), context(&after)));
    }
    Ok(())
}

#[cfg(test)]
pub fn parse_expression(text: &str) -> Option<Expr> {
    let tokens = lex(text)?;
    let mut parser = Parser { source: text, tokens, at: 0 };
    let expr = parser.expression()?;
    parser.done().then_some(expr)
}

/// Remove empty blocks left by dropped comments.
fn flatten(stmts: &mut Vec<Stmt>) {
    walk_blocks_mut(stmts, &mut |block| block.retain(|stmt| !matches!(stmt, Stmt::Block(inner) if inner.is_empty())));
}

// ---------------------------------------------------------------------------------------------
// Printer
// ---------------------------------------------------------------------------------------------

const TERNARY: usize = 0;
const UNARY: usize = 12;
const POSTFIX: usize = 13;

fn precedence(expr: &Expr) -> usize {
    match expr {
        Expr::Assign(..) => 0,
        Expr::Ternary(..) => TERNARY + 1,
        Expr::Binary(op, ..) => level(op).unwrap_or(0) + 2,
        Expr::Unary(..) | Expr::Cast(..) => UNARY + 2,
        Expr::Raw(_, atom) => {
            if *atom {
                POSTFIX + 2
            } else {
                0
            }
        }
        _ => POSTFIX + 2,
    }
}

fn operand(expr: &Expr, minimum: usize) -> String {
    let text = print_expr(expr);
    if precedence(expr) < minimum {
        format!("({text})")
    } else {
        text
    }
}

fn arguments(args: &[Expr]) -> String {
    args.iter().map(print_expr).collect::<Vec<_>>().join(", ")
}

pub fn print_expr(expr: &Expr) -> String {
    match expr {
        Expr::Num(text) | Expr::Text(text) | Expr::Name(text) | Expr::Raw(text, _) => text.clone(),
        Expr::Member(object, field) => format!("{}.{field}", operand(object, POSTFIX + 2)),
        Expr::Call(callee, args) => format!("{}({})", operand(callee, POSTFIX + 2), arguments(args)),
        Expr::NamedArg(label, value) => format!("{label}: {}", print_expr(value)),
        Expr::Index(object, args) => format!("{}[{}]", operand(object, POSTFIX + 2), arguments(args)),
        Expr::Cast(ty, inner) => format!("({ty}){}", operand(inner, UNARY + 2)),
        Expr::Unary(op, inner) => {
            let text = operand(inner, UNARY + 2);
            if op == "ref" || op == "out" {
                format!("{op} {text}")
            } else if (op == "-" || op == "+") && text.starts_with(op.as_str()) {
                format!("{op}({text})")
            } else {
                format!("{op}{text}")
            }
        }
        Expr::Postfix(inner, op) => format!("{}{op}", operand(inner, POSTFIX + 2)),
        Expr::Binary(op, left, right) => {
            let own = precedence(expr);
            // Mixed `&&`/`||` and bitwise operands of comparisons keep explicit grouping.
            let mixed = |child: &Expr| match child {
                Expr::Binary(inner, ..) => {
                    (matches!(op.as_str(), "||" | "&&") && matches!(inner.as_str(), "||" | "&&") && inner != op)
                        || (matches!(op.as_str(), "|" | "&" | "^")
                            && matches!(inner.as_str(), "|" | "&" | "^")
                            && inner != op)
                        || (matches!(op.as_str(), "<<" | ">>") || matches!(inner.as_str(), "<<" | ">>")) && inner != op
                }
                _ => false,
            };
            let side = |child: &Expr, minimum: usize| {
                if mixed(child) {
                    format!("({})", print_expr(child))
                } else {
                    operand(child, minimum)
                }
            };
            let right_minimum = if op == "??" { own } else { own + 1 };
            format!("{} {op} {}", side(left, own), side(right, right_minimum))
        }
        Expr::Assign(op, left, right) => format!("{} {op} {}", operand(left, UNARY + 2), print_expr(right)),
        Expr::Ternary(cond, yes, no) => {
            format!("{} ? {} : {}", operand(cond, TERNARY + 2), operand(yes, TERNARY + 1), operand(no, TERNARY + 1))
        }
        Expr::Unchecked(inner) => format!("unchecked({})", print_expr(inner)),
        Expr::New { ty, args, array, init } => {
            let mut text = if *array {
                format!(
                    "new {}[{}]{}",
                    ty.trim_end_matches("[]"),
                    arguments(args),
                    &ty[ty.trim_end_matches("[]").len()..]
                )
            } else if args.is_empty() && init.is_some() {
                format!("new {ty}")
            } else {
                format!("new {ty}({})", arguments(args))
            };
            if let Some(init) = init {
                let items: Vec<String> = init
                    .iter()
                    .map(|(field, value)| match field {
                        Some(field) => format!("{field} = {}", print_expr(value)),
                        None => print_expr(value),
                    })
                    .collect();
                text.push_str(&format!(" {{ {} }}", items.join(", ")));
            }
            text
        }
    }
}

/// Maximum line width before a call's arguments are wrapped.
const WIDTH: usize = 110;

fn push_line(out: &mut Vec<String>, indent: usize, text: &str) {
    let pad = "    ".repeat(indent);
    if pad.len() + text.len() > WIDTH && !text.starts_with("//") {
        if let Some(lines) = wrap(text, indent) {
            out.extend(lines);
            return;
        }
    }
    out.push(format!("{pad}{text}"));
}

/// Break an over-long line after top-level commas of its last parenthesised list.
fn wrap(text: &str, indent: usize) -> Option<Vec<String>> {
    let pad = "    ".repeat(indent);
    let inner = "    ".repeat(indent + 1);
    let budget = WIDTH.saturating_sub(inner.len()).max(40);
    let bytes = text.as_bytes();
    // Candidate break points: after a comma at parenthesis depth 1 (outside strings).
    let mut depth = 0i32;
    let mut in_text = false;
    let mut points = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if in_text {
            if c == b'\\' {
                i += 1;
            } else if c == b'"' {
                in_text = false;
            }
        } else {
            match c {
                b'"' => in_text = true,
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                b',' if depth == 1 => points.push(i + 1),
                b'|' | b'&' if depth == 1 && bytes.get(i + 1) == Some(&c) && bytes.get(i + 2) == Some(&b' ') => {
                    points.push(i + 2)
                }
                _ => {}
            }
        }
        i += 1;
    }
    if points.is_empty() {
        return None;
    }
    let mut lines = Vec::new();
    let mut start = 0;
    let mut last = None;
    let mut first = true;
    for point in points.iter().copied().chain(std::iter::once(text.len())) {
        let limit = if first { WIDTH.saturating_sub(pad.len()) } else { budget };
        if point - start > limit {
            if let Some(cut) = last {
                let piece = text[start..cut].trim();
                lines.push(format!("{}{piece}", if first { &pad } else { &inner }));
                first = false;
                start = cut;
            }
        }
        last = Some(point);
    }
    let piece = text[start..].trim();
    lines.push(format!("{}{piece}", if first { &pad } else { &inner }));
    (lines.len() > 1).then_some(lines)
}

fn is_jump(stmt: &Stmt) -> bool {
    matches!(stmt, Stmt::Return(_) | Stmt::Throw(_) | Stmt::Break | Stmt::Continue | Stmt::Goto(_))
}

fn simple_text(stmt: &Stmt) -> Option<String> {
    Some(match stmt {
        Stmt::Local { ty, name, init, by_ref } => {
            let prefix = if *by_ref { "ref " } else { "" };
            match init {
                Some(init) => format!("{prefix}{ty} {name} = {prefix}{};", print_expr(init)),
                None => format!("{prefix}{ty} {name};"),
            }
        }
        Stmt::Expr(expr) => format!("{};", print_expr(expr)),
        Stmt::Return(None) => "return;".to_string(),
        Stmt::Return(Some(value)) => format!("return {};", print_expr(value)),
        Stmt::Throw(None) => "throw;".to_string(),
        Stmt::Throw(Some(value)) => format!("throw {};", print_expr(value)),
        Stmt::Empty => ";".to_string(),
        Stmt::Break => "break;".to_string(),
        Stmt::Continue => "continue;".to_string(),
        Stmt::Goto(label) => format!("goto {label};"),
        Stmt::Raw(text) => text.clone(),
        _ => return None,
    })
}

fn print_block(body: &[Stmt], indent: usize, out: &mut Vec<String>) {
    push_line(out, indent, "{");
    print_stmts(body, indent + 1, out);
    push_line(out, indent, "}");
}

pub fn print_stmts(stmts: &[Stmt], indent: usize, out: &mut Vec<String>) {
    for stmt in stmts {
        print_stmt(stmt, indent, out);
    }
}

fn print_if(
    cond: &Expr,
    then: &[Stmt],
    otherwise: &Option<Vec<Stmt>>,
    indent: usize,
    prefix: &str,
    out: &mut Vec<String>,
) {
    let head = format!("{prefix}if ({})", print_expr(cond));
    if otherwise.is_none() && then.len() == 1 && is_jump(&then[0]) && prefix.is_empty() {
        let line = format!("{head} {}", simple_text(&then[0]).unwrap_or_default());
        if "    ".repeat(indent).len() + line.len() <= WIDTH {
            push_line(out, indent, &line);
            return;
        }
    }
    push_line(out, indent, &head);
    print_block(then, indent, out);
    match otherwise.as_deref() {
        None => {}
        Some([Stmt::If { cond, then, otherwise }]) => print_if(cond, then, otherwise, indent, "else ", out),
        Some(body) => {
            push_line(out, indent, "else");
            print_block(body, indent, out);
        }
    }
}

fn unscoped_case(body: &[Stmt]) -> bool {
    body.iter().all(|stmt| !matches!(stmt, Stmt::Local { .. } | Stmt::LambdaLocal { .. } | Stmt::Raw(_)))
}

pub fn print_stmt(stmt: &Stmt, indent: usize, out: &mut Vec<String>) {
    if let Some(text) = simple_text(stmt) {
        push_line(out, indent, &text);
        return;
    }
    match stmt {
        Stmt::If { cond, then, otherwise } => print_if(cond, then, otherwise, indent, "", out),
        Stmt::While { cond, body } => {
            push_line(out, indent, &format!("while ({})", print_expr(cond)));
            print_block(body, indent, out);
        }
        Stmt::DoWhile { body, cond } => {
            push_line(out, indent, "do");
            print_block(body, indent, out);
            push_line(out, indent, &format!("while ({});", print_expr(cond)));
        }
        Stmt::For { init, cond, step, body } => {
            let init = init.as_deref().and_then(simple_text).unwrap_or_else(|| ";".to_string());
            let cond = cond.as_ref().map(print_expr).unwrap_or_default();
            let step = step.as_ref().map(print_expr).unwrap_or_default();
            push_line(out, indent, &format!("for ({init} {cond}; {step})"));
            print_block(body, indent, out);
        }
        Stmt::Switch { subject, sections } => {
            push_line(out, indent, &format!("switch ({})", print_expr(subject)));
            push_line(out, indent, "{");
            for (i, section) in sections.iter().enumerate() {
                if i > 0 {
                    out.push(String::new());
                }
                for label in &section.labels {
                    match label {
                        Some(value) => push_line(out, indent + 1, &format!("case {}:", print_expr(value))),
                        None => push_line(out, indent + 1, "default:"),
                    }
                }
                match section.body.as_slice() {
                    [Stmt::Block(body)] if unscoped_case(body) => print_stmts(body, indent + 2, out),
                    [Stmt::Block(body)] => print_block(body, indent + 1, out),
                    body => print_stmts(body, indent + 2, out),
                }
            }
            push_line(out, indent, "}");
        }
        Stmt::LambdaLocal { ty, name, params, pc, cached, body } => {
            let args: Vec<_> = params.iter().map(|(ty, name)| format!("{ty} {name}")).collect();
            let modifier = if *cached { "static " } else { "" };
            push_line(out, indent, &format!("{ty} {name} = {modifier}({}) => // 0x{pc:06X}", args.join(", ")));
            push_line(out, indent, "{");
            print_stmts(body, indent + 1, out);
            push_line(out, indent, "};");
        }
        Stmt::Label(label) => out.push(format!("{}{label}:", "    ".repeat(indent.saturating_sub(1)))),
        Stmt::Block(body) => print_block(body, indent, out),
        Stmt::Comment(text) => push_line(out, indent, text),
        _ => {}
    }
}
