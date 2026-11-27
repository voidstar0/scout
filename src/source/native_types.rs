//! Semantic types from the executable-hash-indexed native research tables.

use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Parameter {
    pub ty: String,
    pub name: String,
    pub cells: usize,
    pub mode: Option<&'static str>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Signature {
    pub name: String,
    pub result: String,
    pub cells: usize,
    pub parameters: Vec<Parameter>,
}

#[derive(Default)]
pub(super) struct Catalog {
    signatures: HashMap<u64, Signature>,
    pub handles: HashMap<String, (usize, String)>,
}

pub(super) fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

pub(super) fn type_token(text: &str) -> bool {
    let text = text.strip_suffix("[]").unwrap_or(text);
    text.split('.').all(identifier)
}

fn widths(text: &str) -> Option<Vec<usize>> {
    if text.is_empty() {
        return Some(Vec::new());
    }
    text.split(',').map(|n| n.trim().parse::<usize>().ok().filter(|n| (1..=255).contains(n))).collect()
}

fn parse_signature(line: &str) -> Option<(u64, Signature)> {
    let columns: Vec<_> = line.split('\t').collect();
    let [hash, name, result, cells, params, param_cells, confidence, evidence] = columns.as_slice() else {
        return None;
    };
    let hash = super::names::hex(hash, Some(16))?;
    let cells = cells.parse::<usize>().ok()?;
    if hash == 0
        || !identifier(name)
        || !type_token(result)
        || cells > 255
        || (*result == "void") != (cells == 0)
        || confidence.is_empty()
        || evidence.is_empty()
    {
        return None;
    }
    let widths = widths(param_cells)?;
    let parameters: Vec<_> = params
        .split(';')
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .map(|arg| {
            let (mode, arg) = if let Some(arg) = arg.strip_prefix("ref ") {
                (Some("ref"), arg)
            } else if let Some(arg) = arg.strip_prefix("out ") {
                (Some("out"), arg)
            } else {
                (None, arg)
            };
            let (ty, name) = arg.rsplit_once(' ')?;
            (type_token(ty) && ty != "void" && identifier(name)).then(|| (ty, name, mode))
        })
        .collect::<Option<_>>()?;
    if widths.len() != parameters.len() {
        return None;
    }
    let parameters = parameters
        .into_iter()
        .zip(widths)
        .map(|((ty, name, mode), cells)| Parameter { ty: ty.into(), name: name.into(), cells, mode })
        .collect();
    Some((hash, Signature { name: (*name).into(), result: (*result).into(), cells, parameters }))
}

impl Catalog {
    fn parse(signatures: &str, handles: &str) -> Self {
        let mut catalog = Self::default();
        let mut conflicts = HashSet::new();
        for line in signatures.lines().map(|line| line.trim_end_matches('\r')) {
            if let Some((hash, row)) = parse_signature(line) {
                if catalog.signatures.insert(hash, row.clone()).is_some_and(|old| old != row) {
                    conflicts.insert(hash);
                }
            }
        }
        for hash in conflicts {
            catalog.signatures.remove(&hash);
        }
        let mut conflicts = HashSet::new();
        for line in handles.lines() {
            let columns: Vec<_> = line.split('\t').collect();
            let [name, cells, base, evidence] = columns.as_slice() else { continue };
            let Ok(cells) = cells.parse::<usize>() else { continue };
            if !(1..=255).contains(&cells)
                || !identifier(name)
                || evidence.is_empty()
                || !matches!(*base, "" | "-") && !identifier(base)
            {
                continue;
            }
            let entry = (cells, base.to_string());
            if catalog.handles.insert(name.to_string(), entry.clone()).is_some_and(|old| old != entry) {
                conflicts.insert(*name);
            }
        }
        for name in conflicts {
            catalog.handles.remove(name);
        }
        catalog
    }

    pub fn get(&self, hash: u64, returns: usize, cells: usize) -> Option<&Signature> {
        let row = self.signatures.get(&hash)?;
        (returns == row.cells
            && row.parameters.iter().map(|p| p.cells).sum::<usize>() == cells
            && row.parameters.iter().all(|p| {
                if p.mode.is_some() {
                    p.cells == 1
                } else {
                    self.handles.get(&p.ty).is_none_or(|(width, _)| *width == p.cells)
                }
            })
            && self.handles.get(&row.result).is_none_or(|(width, _)| *width == row.cells))
        .then_some(row)
    }
}

pub(super) static BUILTIN: LazyLock<Catalog> = LazyLock::new(|| {
    Catalog::parse(
        include_str!(concat!(env!("OUT_DIR"), "/native-signatures.tsv")),
        include_str!(concat!(env!("OUT_DIR"), "/handle-types.tsv")),
    )
});

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn validates_native_hash_and_cell_shape() {
        let table = Catalog::parse(
            "hash\tname\treturns\treturn_cells\tparams\tparam_cells\tconfidence\tevidence\n\
             0x0000000000000001\tGET_VEHICLE\tVehicle\t2\tHashString key;out int slot\t1,1\thigh\tcode\n\
             0x0000000000000002\tBAD\tVehicle\t2\tint key\t\thigh\tcode\n",
            "Vehicle\t2\tEntity\tcode\n",
        );
        assert_eq!(table.get(1, 2, 2).unwrap().parameters[1].mode, Some("out"));
        assert!(table.get(1, 1, 2).is_none());
        assert!(table.get(1, 2, 1).is_none());
        assert!(table.get(2, 2, 1).is_none());
    }
}
