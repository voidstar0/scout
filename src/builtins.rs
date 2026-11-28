//! Builtin VM types and builtin-method signatures recovered from the executable.
//!
//! Opcode `08A` (handler `03DE6E06`) pops the argument count stored at byte `+15` of a builtin
//! method record and pushes the count stored at `+14`, which the dispatcher `03DE2250` returns.
//! Those records live in runtime-initialized storage: the registration function `03DECAF0`
//! fills them through the method writer `0129D500` and creates the 102 type descriptors
//! (`0ABC3CB0`, stride `88`) through `03DF23D0`. An emulation of exactly
//! that code, in separate research tooling, produced `assets/builtin-table.tsv`.
//!
//! The table is used only when every guarded byte range of the supplied executable matches,
//! so another build leaves these sites unresolved instead of borrowing this build's counts.
use std::sync::LazyLock;

use crate::analysis::Signature;
use crate::program::TypeInfo;
use crate::rpf::pe::PeImage;
use crate::symbols::{Symbols, BUILTIN_TYPE_BASE};

const TABLE: &str = include_str!("../assets/builtin-table.tsv");

#[derive(Debug, Default)]
pub struct BuiltinTable {
    /// (rva, length, FNV-1a64) of every executable range the table was derived from.
    pub guards: Vec<(u32, usize, u64)>,
    /// (builtin index, descriptor) with the payload size computed by the layout pass.
    pub types: Vec<(u64, TypeInfo)>,
    /// (builtin index, parent builtin index) for every descriptor that names a parent.
    pub parents: Vec<(u64, u64)>,
    /// ((builtin index, method index), slots popped and pushed by opcode `08A`).
    pub methods: Vec<((u64, u64), Signature)>,
    /// ((builtin index, method index), .NET method name) for every method whose registered
    /// name hash equals the case-sensitive JOAAT of a verified method name (`assets/hashes/methods.tsv`).
    pub method_names: Vec<((u64, u64), &'static str)>,
}

static PARSED: LazyLock<BuiltinTable> = LazyLock::new(|| parse(TABLE).expect("valid builtin table asset"));

pub fn table() -> &'static BuiltinTable {
    &PARSED
}

fn parse(text: &str) -> Option<BuiltinTable> {
    let mut table = BuiltinTable::default();
    for line in text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        let columns: Vec<&str> = line.split('\t').collect();
        let hex = |i: usize| u64::from_str_radix(columns.get(i)?, 16).ok();
        let dec = |i: usize| columns.get(i)?.parse::<u64>().ok();
        match *columns.first()? {
            "guard" => table.guards.push((hex(1)? as u32, hex(2)? as usize, hex(3)?)),
            "type" => {
                let (hash64, hash32) = (hex(2)?, hex(3)? as u32);
                let name = crate::type_names::lookup(hash64, hash32)
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("type_{hash64:016X}"));
                table.types.push((dec(1)?, TypeInfo { name, size: dec(5)?, flags: hex(4)? }));
                if let Some(parent) = dec(6) {
                    table.parents.push((dec(1)?, parent));
                }
            }
            "method" => {
                table.methods.push(((dec(1)?, dec(2)?), Signature { arguments: dec(3)?, returns: dec(4)? }));
                if let Some(name) = hex(5).and_then(|hash| crate::names::method_name(hash as u32)) {
                    table.method_names.push(((dec(1)?, dec(2)?), name));
                }
            }
            _ => return None,
        }
    }
    Some(table)
}

/// Return count of a virtual call on builtin type `builtin` with `arguments` slots, when the
/// recovered method records decide it: a virtual slot of a builtin type can only reach a method
/// registered on that type or one of its ancestors, and the callee takes exactly the call's
/// argument count. If every such method (at least one) returns the same number of slots, that
/// is the call's return count. `methods` is the installed, executable-verified signature map.
pub fn hierarchy_returns(
    methods: &std::collections::HashMap<(u64, u64), Signature>,
    builtin: u64,
    arguments: u64,
) -> Option<u64> {
    let table = table();
    let mut chain = vec![builtin];
    while let Some(&(_, parent)) = table.parents.iter().find(|(index, _)| index == chain.last().unwrap()) {
        if chain.contains(&parent) {
            break;
        }
        chain.push(parent);
    }
    let mut returns = None;
    for (&(owner, method), signature) in methods {
        // Only records of the recovered table count: its method list for the chain is complete.
        if !chain.contains(&owner) || signature.arguments != arguments {
            continue;
        }
        if !table.methods.iter().any(|(key, known)| *key == (owner, method) && known == signature) {
            return None;
        }
        if returns.is_some_and(|known| known != signature.returns) {
            return None;
        }
        returns = Some(signature.returns);
    }
    returns
}

/// A build/version guard, not a cryptographic integrity check.
pub fn verified(pe: &PeImage) -> bool {
    let table = table();
    !table.guards.is_empty()
        && table.guards.iter().all(|&(rva, len, expected)| {
            pe.bytes(rva, len).is_ok_and(|bytes| crate::natives::fingerprint(bytes) == expected)
        })
}

/// Add the recovered descriptors and signatures; explicit metadata already present wins.
pub fn install(symbols: &mut Symbols) {
    let table = table();
    for (index, info) in &table.types {
        symbols.builtin_types.entry(BUILTIN_TYPE_BASE | index).or_insert_with(|| info.clone());
    }
    for (key, signature) in &table.methods {
        symbols.builtins.entry(*key).or_insert(*signature);
    }
    // A name is offered only for a method whose signature is the table's own.
    for (key, name) in &table.method_names {
        let signature = table.methods.iter().find(|(k, _)| k == key).map(|(_, s)| *s);
        if symbols.builtins.get(key).copied() == signature {
            symbols.builtin_method_names.insert(*key, name);
        }
    }
}

/// Install executable-verified Mod/Ref summaries for builtin value-type constructors whose
/// machine code writes only the 16-byte `this` payload without retaining the pointer.
pub fn install_modref(symbols: &mut Symbols, pe: &PeImage) {
    use std::sync::Arc;
    use crate::lower::modref::Use;
    use crate::native_modref::NativeModRef;

    // Builtin (21, 1): System.Guid..ctor(this, ulong, ulong) -> mov [rcx], rdx; mov [rcx+8], r8; ret.
    const GUID_CTOR_2U64_WRAPPER: &[u8] = &[
        0x48, 0x8b, 0x01, 0x4c, 0x8b, 0x40, 0x10, 0x48, 0x8b, 0x08, 0x48, 0x8b, 0x50, 0x08,
        0xe9, 0x2d, 0x30, 0x55, 0xfe,
    ];
    const GUID_CTOR_2U64_BODY: &[u8] = &[0x48, 0x89, 0x11, 0x4c, 0x89, 0x41, 0x08, 0xc3];
    if pe.bytes(0x0209_DFB0, GUID_CTOR_2U64_WRAPPER.len()).ok() == Some(GUID_CTOR_2U64_WRAPPER)
        && pe.bytes(0x005F_0FF0, GUID_CTOR_2U64_BODY.len()).ok() == Some(GUID_CTOR_2U64_BODY)
    {
        symbols.builtin_modref.insert(
            (21, 1),
            NativeModRef {
                arguments: 3,
                uses: Arc::new(vec![
                    Use::Bounded { lo: 0, hi: 16, reads: false, writes: true },
                    Use::Unbounded,
                    Use::Unbounded,
                ]),
            },
        );
    }

    // Builtin (21, 3): System.Guid..ctor(this, byte[]) -> vmovups xmm0, [rdx+0x28]; vmovups [rcx], xmm0; ret.
    const GUID_CTOR_BYTES: &[u8] = &[
        0x48, 0x8b, 0x01, 0x48, 0x8b, 0x08, 0x48, 0x8b, 0x50, 0x08, 0xe9, 0x01, 0x00, 0x00,
        0x00, 0xcc, 0xc5, 0xf8, 0x10, 0x42, 0x28, 0xc5, 0xf8, 0x11, 0x01, 0xc3,
    ];
    if pe.bytes(0x0161_B8F0, GUID_CTOR_BYTES.len()).ok() == Some(GUID_CTOR_BYTES) {
        symbols.builtin_modref.insert(
            (21, 3),
            NativeModRef {
                arguments: 2,
                uses: Arc::new(vec![Use::Bounded { lo: 0, hi: 16, reads: false, writes: true }, Use::Unbounded]),
            },
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn asset_parses_and_agrees_with_independently_researched_entries() {
        let table = table();
        assert_eq!(table.types.len(), 102);
        assert!(table.guards.len() > 100);
        let method = |key| table.methods.iter().find(|(k, _)| *k == key).map(|(_, s)| *s);
        // System.Guid equality/inequality (docs/event-records.md) and the two signatures the
        // decompiler carried before this table existed.
        assert_eq!(method((21, 4)), Some(Signature { arguments: 4, returns: 1 }));
        assert_eq!(method((21, 5)), Some(Signature { arguments: 4, returns: 1 }));
        assert_eq!(method((2, 0)), Some(Signature { arguments: 3, returns: 0 }));
        assert_eq!(method((5, 1)), Some(Signature { arguments: 1, returns: 1 }));
        // Records written with FF counts and never-written records are not in the table.
        assert_eq!(method((20, 21)), None);
        assert_eq!(method((100, 3)), None);
        // Comparer (32) derives from Object (0); its only three-argument method returns one slot,
        // while Object's one-argument methods disagree on their return count.
        let methods: std::collections::HashMap<_, _> = table.methods.iter().copied().collect();
        assert!(table.parents.contains(&(32, 0)));
        assert_eq!(hierarchy_returns(&methods, 32, 3), Some(1));
        assert_eq!(hierarchy_returns(&methods, 32, 1), None);
        assert_eq!(hierarchy_returns(&methods, 32, 9), None);
        let ty = |index| table.types.iter().find(|(i, _)| *i == index).map(|(_, t)| t.clone()).unwrap();
        assert_eq!((ty(0).name.as_str(), ty(0).size, ty(0).flags), ("System.Object", 0, 0x000C_2001));
        assert_eq!((ty(2).size, ty(2).flags), (48, 0x000C_2000));
        assert_eq!((ty(6).name.as_str(), ty(6).size, ty(6).flags), ("System.String", 0, 0x000D_2001));
        assert_eq!((ty(21).name.as_str(), ty(21).size, ty(21).flags), ("System.Guid", 16, 0x000D_2005));
    }

    #[test]
    fn method_names_are_hash_verified_dotnet_names() {
        let table = table();
        let name = |key| table.method_names.iter().find(|(k, _)| *k == key).map(|(_, n)| *n);
        assert_eq!(name((2, 0)), Some(".ctor"));
        assert_eq!(name((2, 2)), Some("Combine"));
        assert_eq!(name((21, 4)), Some("op_Equality"));
        assert_eq!(name((21, 5)), Some("op_Inequality"));
        assert_eq!(name((71, 25)), Some("CompareExchange"));
        // This record was unnamed before the supplied catalog.
        assert_eq!(name((71, 36)), Some("AwaitInternal"));
        assert_eq!(table.method_names.len(), 611);
        // Every builtin type in `builtin-table.tsv` now resolves to a verified .NET name.
        assert!(
            table.types.iter().all(|(_, info)| !info.name.starts_with("type_")),
            "expected all {} builtin types to resolve",
            table.types.len()
        );
        // The hash is case-sensitive: the engine's normalized JOAAT gives a different value.
        assert_ne!(crate::names::joaat(b"ToString"), crate::names::joaat_exact(b"ToString"));
        let mut symbols = Symbols::default();
        symbols.builtins.insert((21, 4), Signature { arguments: 9, returns: 9 });
        install(&mut symbols);
        assert_eq!(symbols.builtin_method_names.get(&(21, 4)), None);
        assert_eq!(symbols.builtin_method_names.get(&(21, 5)), Some(&"op_Inequality"));
    }

    #[test]
    fn install_keeps_existing_entries() {
        let mut symbols = Symbols::default();
        symbols.builtins.insert((21, 4), Signature { arguments: 9, returns: 9 });
        install(&mut symbols);
        assert_eq!(symbols.builtins[&(21, 4)], Signature { arguments: 9, returns: 9 });
        assert_eq!(symbols.builtins[&(71, 25)], Signature { arguments: 3, returns: 1 });
        assert_eq!(symbols.builtin_types[&(BUILTIN_TYPE_BASE | 11)].size, 4);
    }

    /// Runs only where the executable is available (`SC_TEST_EXE`).
    #[test]
    fn guards_match_the_researched_executable() {
        let Ok(exe) = std::env::var("SC_TEST_EXE") else {
            eprintln!("skipped: set SC_TEST_EXE");
            return;
        };
        let pe = PeImage::parse(std::fs::read(exe).unwrap()).unwrap();
        assert!(verified(&pe));
    }
}
