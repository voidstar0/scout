use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::sync::{LazyLock, OnceLock};
use std::{fs, io};

use crate::roles::TypeId;

use super::super::{
    listing::{Function, Width},
    model::Model,
    native_types,
    signatures::Hints,
};
use super::graph::{Graph, Key, RESULT};

/// The type database given with `--types`; empty when none was given.
static DATA: OnceLock<String> = OnceLock::new();

const HEADER: &str = "# source type database v1";

/// Reads the type database written by `sc-types`. Must run before the first source rendering;
/// only the first call has an effect.
pub fn load(path: &Path) -> io::Result<()> {
    let text = fs::read_to_string(path)?;
    if text.lines().next() != Some(HEADER) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("not a type database (expected `{HEADER}`)")));
    }
    let _ = DATA.set(text);
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct Entry<'a> {
    pub ty: &'a str,
    pub cells: usize,
    pub pointee: usize,
}

pub(super) struct Database<'a> {
    entries: HashMap<Key, Entry<'a>>,
}

impl<'a> Database<'a> {
    fn parse(data: &'a str) -> Self {
        let rows = data.lines().filter_map(|line| {
            let mut cols = line.split('\t');
            let key = Key::parse(&mut cols)?;
            let (ty, cells, pointee) = (cols.next()?, cols.next()?.parse().ok()?, cols.next()?.parse().ok()?);
            let valid = ty == "-" || hash(ty).is_some() || native_types::type_token(ty);
            (valid && cells <= 255 && pointee <= 32 && cols.next().is_none())
                .then_some((key, Entry { ty, cells, pointee }))
        });
        Self { entries: rows.collect() }
    }

    pub(super) fn get(&self, key: Key) -> Option<Entry<'a>> {
        self.entries.get(&key).copied()
    }

    pub(super) fn seed(&self, graph: &mut Graph, model: &Model) {
        let nodes: Vec<_> = graph.keys.iter().filter_map(|(key, node)| Some((*node, self.get(*key)?))).collect();
        for (node, entry) in nodes {
            if entry.ty == "-" || entry.pointee > 0 {
                continue;
            }
            if let Some(id) = type_id(model, entry.ty) {
                super::collect::hierarchy(graph, model, id);
            }
            graph.observed(node, entry.ty);
        }
    }
}

pub(super) fn hash(ty: &str) -> Option<(u64, bool)> {
    let (ty, array) = ty.strip_suffix("[]").map_or((ty, false), |base| (base, true));
    let digits = ty.strip_prefix('@')?;
    (digits.len() == 16).then(|| Some((u64::from_str_radix(digits, 16).ok()?, array))).flatten()
}

pub(super) fn type_id(model: &Model, ty: &str) -> Option<TypeId> {
    let (hash, array) = hash(ty)?;
    (!array).then(|| model.type_named(&format!("{hash:016X}"))).flatten()
}

pub(super) fn label(model: &Model, ty: &str) -> String {
    if let Some((hash, array)) = hash(ty) {
        let name = model.label_named(&format!("type_{hash:016X}"));
        return if array { format!("{name}[]") } else { name };
    }
    ty.to_string()
}

pub(super) fn cells_for_type(ty: &str) -> usize {
    if let Some((cells, _)) = native_types::BUILTIN.handles.get(ty) {
        return *cells;
    }
    if let Some(bytes) = ty.strip_prefix("Struct").and_then(|suffix| suffix.parse::<usize>().ok()) {
        return bytes.div_ceil(8);
    }
    match ty {
        "Handle16" => 2,
        "-" | "Value" | "Values" | "var" => 0,
        _ => 1,
    }
}

pub(super) static BUILTIN: LazyLock<Database<'static>> =
    LazyLock::new(|| Database::parse(DATA.get().map_or("", String::as_str)));

pub(crate) fn field(model: &Model, id: TypeId, offset: u64, observed: Option<&BTreeSet<Width>>) -> Option<String> {
    let hash = model.name_hash(id)?;
    let mut rows = [1, 2, 4, 8, 16].into_iter().filter_map(|width| {
        if observed.is_some_and(|widths| widths.iter().any(|w| super::collect::cell_width(*w) != width)) {
            return None;
        }
        BUILTIN.get(Key::Field(hash, offset, width)).filter(|row| row.ty != "-")
    });
    let row = rows.next()?;
    rows.next().is_none().then(|| label(model, row.ty))
}

pub(crate) fn global(model: &Model, slot: u32) -> Option<String> {
    let row = BUILTIN.get(Key::Global(model.program, slot))?;
    (row.ty != "-").then(|| label(model, row.ty))
}

pub(super) fn function_key(model: &Model, function: &Function, pos: usize) -> Key {
    Key::Function(model.program, function.pc, function.params.len(), pos)
}

pub(crate) fn signatures(model: &Model, functions: &[Function], hints: &mut Hints) {
    for (index, function) in functions.iter().enumerate() {
        for (i, param) in function.params.iter().enumerate() {
            if !matches!(param.ty.as_str(), "VmValue" | "VmValues") {
                continue;
            }
            let Some(entry) = BUILTIN.get(function_key(model, function, i)) else { continue };
            let key = (index, param.name.clone());
            if param.ty == "VmValue"
                && entry.pointee > 0
                && entry.pointee <= 8
                && (i != 0 || model.methods[index].class.is_none())
            {
                hints.by_ref.insert(key);
            } else if matches!((param.ty.as_str(), cells_for_type(entry.ty)), ("VmValue", 1) | ("VmValues", 2..=255)) {
                hints.parameters.entry(key).or_insert_with(|| label(model, entry.ty));
            }
        }
        if let Some(entry) = BUILTIN.get(function_key(model, function, RESULT)) {
            if cells_for_type(entry.ty) == entry.cells
                && matches!((function.ret.as_str(), entry.cells), ("VmValue", 1) | ("VmValues", 2..=255))
            {
                hints.result_types.entry(index).or_insert_with(|| label(model, entry.ty));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn skips_malformed_database_rows() {
        let db = Database::parse("f\t00000001\t000000\t2\t255\t@0000000000000010\t1\t0\nf\tbroken\n");
        assert_eq!(db.get(Key::Function(1, 0, 2, RESULT)).unwrap().ty, "@0000000000000010");
        assert_eq!(db.entries.len(), 1);
    }
}
