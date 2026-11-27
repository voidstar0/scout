//! Identities and display names supplied to the source view.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, BufRead, BufReader};
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Key {
    Native(u64),
    Type(u64),
    Method(u64, u32),
    Field(u64, u64),
    Function(u32, u32),
    Global(u32, u32),
    Hash(u32),
    InlinedSetter(u64, u64),
    InlinedSubscription(u64, u32, u32),
}

pub fn hex(text: &str, width: Option<usize>) -> Option<u64> {
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"))?;
    if width.is_some_and(|width| digits.len() != width) || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u64::from_str_radix(digits, 16).ok()
}

fn decimal(text: &str) -> Option<u32> {
    text.bytes().all(|b| b.is_ascii_digit()).then(|| text.parse().ok()).flatten()
}

impl Key {
    fn parse(kind: &str, key: &str) -> Option<Self> {
        let hash64 = |text| hex(text, Some(16));
        let hash32 = |text| hex(text, Some(8)).map(|hash| hash as u32);
        Some(match kind {
            "native" => Self::Native(hash64(key)?),
            "type" => Self::Type(hash64(key)?),
            "method" => {
                let (ty, slot) = key.split_once('#')?;
                Self::Method(hash64(ty)?, decimal(slot)?)
            }
            "field" | "inlined-setter" => {
                let (ty, offset) = key.split_once('+')?;
                let (ty, offset) = (hash64(ty)?, hex(offset, None)?);
                if kind == "field" {
                    Self::Field(ty, offset)
                } else {
                    Self::InlinedSetter(ty, offset)
                }
            }
            "inlined-subscription" => {
                let (ty, factory) = key.split_once('#')?;
                let (program, pc) = factory.split_once(':')?;
                Self::InlinedSubscription(hash64(ty)?, hash32(program)?, u32::try_from(hex(pc, None)?).ok()?)
            }
            "function" => {
                let (program, pc) = key.split_once(':')?;
                Self::Function(hash32(program)?, u32::try_from(hex(pc, None)?).ok()?)
            }
            "global" => {
                let (program, slot) = key.split_once('@')?;
                Self::Global(hash32(program)?, decimal(slot)?)
            }
            "hash" => Self::Hash(hash32(key)?),
            _ => return None,
        })
    }
}

#[derive(Debug, Default)]
pub struct SourceNames {
    names: HashMap<Key, String>,
    parameters: HashMap<Key, Vec<String>>,
}

impl SourceNames {
    pub fn load(&mut self, path: &Path) -> io::Result<()> {
        self.load_reader(path, BufReader::new(File::open(path)?))
    }

    pub fn builtin() -> Self {
        let mut names = Self::default();
        for (file, contents) in [
            ("source-names.tsv", include_bytes!("../../assets/names/source-names.tsv").as_slice()),
            ("inlined-rows.tsv", include_bytes!("../../assets/names/inlined-rows.tsv").as_slice()),
        ] {
            names.load_reader(Path::new(file), contents).expect("embedded name table");
        }
        names
    }

    fn load_reader(&mut self, path: &Path, reader: impl BufRead) -> io::Result<()> {
        for (index, line) in reader.split(b'\n').enumerate() {
            let line = line?;
            let text = std::str::from_utf8(&line).ok().map(|text| text.strip_suffix('\r').unwrap_or(text));
            match text {
                Some(text) if text.trim().is_empty() || text.trim_start().starts_with('#') => {}
                Some(text) if self.insert_row(text) => {}
                _ => eprintln!("{}:{}: skipped malformed or unknown source name row", path.display(), index + 1),
            }
        }
        Ok(())
    }

    pub(super) fn insert_row(&mut self, row: &str) -> bool {
        let mut columns = row.splitn(5, '\t');
        let (Some(kind), Some(key), Some(name), Some(_), Some(evidence)) =
            (columns.next(), columns.next(), columns.next(), columns.next(), columns.next())
        else {
            return false;
        };
        let Some(key) = Key::parse(kind, key) else { return false };
        if name.trim().is_empty() {
            return false;
        }
        self.names.insert(key, name.to_string());
        if matches!(key, Key::Function(..) | Key::Method(..)) {
            let suffix = evidence
                .rsplit_once("params: ")
                .filter(|(before, _)| before.is_empty() || before.ends_with(char::is_whitespace));
            let params = suffix.map(|(_, list)| list.trim().trim_end_matches('.').split(", ").collect::<Vec<_>>());
            if let Some(params) = params.filter(|params| {
                params.iter().all(|param| super::derived::sensible(param))
                    && params.iter().copied().collect::<HashSet<_>>().len() == params.len()
            }) {
                self.parameters.insert(key, params.into_iter().map(str::to_string).collect());
            } else {
                self.parameters.remove(&key);
            }
        }
        true
    }

    pub(super) fn get(&self, key: Key) -> Option<&str> {
        self.names.get(&key).map(String::as_str)
    }
}

/// Track matched rows separately for each program, including when converting in parallel.
pub struct Names<'a> {
    table: &'a SourceNames,
    used: RefCell<HashSet<Key>>,
}

impl<'a> Names<'a> {
    pub fn new(table: &'a SourceNames) -> Self {
        Self { table, used: RefCell::default() }
    }

    pub fn get(&self, key: Key) -> Option<&'a str> {
        let result = self.table.get(key)?;
        self.used.borrow_mut().insert(key);
        Some(result)
    }

    pub fn peek(&self, key: Key) -> Option<&'a str> {
        self.table.get(key)
    }

    pub fn member_rows(&self) -> impl Iterator<Item = (Key, &str)> {
        self.table.names.iter().filter_map(|(&key, value)| {
            matches!(key, Key::Field(..) | Key::Method(..)).then_some((key, value.as_str()))
        })
    }

    pub fn parameters(&self, key: Key) -> Option<&'a [String]> {
        self.table.parameters.get(&key).map(Vec::as_slice)
    }

    /// Choose a name only when the candidate rows agree, as with interface aliases.
    pub fn unique(&self, keys: impl IntoIterator<Item = Key>) -> Option<&'a str> {
        let mut matches = keys.into_iter().filter_map(|key| self.table.get(key).map(|name| (key, name)));
        let (key, name) = matches.next()?;
        if matches.all(|(_, other)| other == name) {
            return self.get(key);
        }
        None
    }

    pub fn used(&self) -> usize {
        self.used.borrow().len()
    }
}

pub fn quoted(text: &str) -> String {
    let mut literal = String::from("\"");
    for ch in text.chars() {
        match ch {
            '\\' => literal.push_str("\\\\"),
            '"' => literal.push_str("\\\""),
            '\n' => literal.push_str("\\n"),
            '\r' => literal.push_str("\\r"),
            '\t' => literal.push_str("\\t"),
            ch if ch.is_control() => literal.push_str(&format!("\\u{:04X}", u32::from(ch))),
            ch => literal.push(ch),
        }
    }
    literal.push('"');
    literal
}
