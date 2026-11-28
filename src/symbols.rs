//! Call and type metadata harvested from reference C# listings and dependency programs.

use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, LazyLock};

use regex::{Captures, Match, Regex};

use crate::analysis::{self, Signature};
use crate::error::{bail, Error, Result};
use crate::instruction::Instruction;
use crate::names::HashNames;
use crate::program::{Program, TypeInfo};

/// Imported programs by identifier, used to resolve types defined elsewhere.
pub type Dependencies = HashMap<u32, Arc<Program>>;

/// Base of the type index range reserved for runtime builtin types.
pub const BUILTIN_TYPE_BASE: u64 = 0x8000_0000;

/// Native wrappers whose `(rva, hash, description)` are known unconditionally.
pub const KNOWN_NATIVE_WRAPPERS: &[(u32, u64, &str)] = &[
    (0x044C_B870, 0x49FB_F18A_3B49_9F38, "unlock flag query"),
    (0x0450_B710, 0x7C34_F150_A9A3_E31E, "input action mapping"),
    (0x04BC_B110, 0xA160_7A44_6D5B_2865, "input action event lookup"),
];

/// Builtin method signatures known without inspecting the game executable.
const DEFAULT_BUILTINS: &[((u64, u64), Signature)] = &[
    ((2, 0), Signature { arguments: 3, returns: 0 }),
    ((5, 1), Signature { arguments: 1, returns: 1 }),
];

/// Core builtin runtime types `(builtin_offset, name, size, flags)`.
const CORE_BUILTIN_TYPES: &[(u64, &str, u64, u64)] = &[
    (0, "System.Object", 0, 0x000C_2001),
    (2, "System.Delegate", 48, 0x000C_2000),
    (6, "System.String", 0, 0x000D_2001),
];

/// Corrections for earlier over-specific proposed native names: `(hash, superseded_guess, replacement)`.
/// Custom user-supplied names other than `superseded_guess` are preserved.
const NATIVE_NAME_CORRECTIONS: &[(u64, &str, &str)] = &[
    (0xEB4F_CC8E_8A93_2C82, "GET_SCRIPT_NAMED_HANDLE_B", "?GET_SCRIPT_NAMED_VEHICLE"),
    // Executable evidence: returns an opaque full-width handle, not a proven 32-bit model index.
    (0xB8F4_1C8F_CC44_5A9F, "GET_MODEL_INDEX_FROM_HASH", "?LOOKUP_OPAQUE_HANDLE_BY_HASH"),
    // Output pointers receive position/orientation records, not object handles.
    (0x530F_84B8_F333_4ACC, "GET_SCRIPT_NAMED_HANDLE_IN_SECTION", "?TRY_GET_CONTEXT_PLACEMENT_BY_KEYS"),
];

/// Behavioral fallback labels for researched natives when no user-supplied name is present.
const INFERRED_NATIVE_NAMES: &[(u64, &str)] = &[
    (0x131B_B29D_FA1D_B33C, "?COPY_CONTEXT_ARRAY_BY_KEY"),
    (0xE9E2_F6F6_EAE7_0607, "?COPY_CONTEXT_ARRAY_BY_KEYS"),
    (0x17FA_81CF_6B91_7402, "?GET_REGISTRY_RECORD_KEY"),
    (0x05F2_3D92_E3E4_FE8D, "?TRY_GET_COMPOUND_REGISTRY_DATA"),
    (0x3952_69F1_9E3F_424E, "?APPLY_CONTROL_FLAG_UPDATE"),
    (0xD861_1357_9EC7_9365, "?SET_CONTROL_TARGET_RATIO"),
    (0x71D0_0491_649F_6893, "?ASSIGN_PED_BEHAVIOR_TASK"),
    (0x40BE_3B9C_E6EC_01B3, "?SET_PED_CONFIG_FLAG"),
    (0xF86A_1FE6_6088_6B8C, "?SET_PED_ATTRIBUTE_FLAG"),
    (0xCB59_7BC1_19FC_3BCE, "?ADD_ENTITY_TAG"),
    (0xA1F1_DEE0_AEDB_D5CF, "?SET_VEHICLE_BRAKE_VALUE"),
];

#[derive(Clone, Debug)]
pub struct Native {
    pub hash: u64,
    pub name: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VirtualKey {
    pub type_name: String,
    pub method: u64,
    pub arguments: u64,
}

pub struct Symbols {
    /// Native handler RVA -> native.
    pub natives: HashMap<u64, Native>,
    /// (program id, entry PC) -> signature.
    pub scripts: HashMap<(u64, u64), Signature>,
    /// (program id, type index) -> type.
    pub types: HashMap<(u64, u64), TypeInfo>,
    /// Virtual method -> returned slot count.
    pub virtuals: HashMap<VirtualKey, u64>,
    /// (builtin type, method) -> signature.
    pub builtins: HashMap<(u64, u64), Signature>,
    /// Additional builtin layouts authorized by exact executable evidence.
    pub builtin_types: HashMap<u64, TypeInfo>,
    /// (builtin type, method) -> hash-verified .NET method name, for table-installed methods.
    pub builtin_method_names: HashMap<(u64, u64), &'static str>,
    /// Names of 32-bit string hashes, shown beside matching constants.
    pub hash_names: HashNames,
    /// Native wrapper RVA → native hash, resolved from the executable.
    pub native_hashes: HashMap<u64, u64>,
    /// Native hash → proposed (unverified) name.
    pub native_names: HashMap<u64, String>,
    /// Type ownership and virtual contracts for linked programs.
    pub roles: crate::roles::RoleIndex,
    /// Reviewed virtual-call return counts for receiver types whose implementations linked
    /// metadata cannot supply (`assets/virtual-signatures.tsv`). Consulted last.
    pub proven_virtuals: crate::virtual_signatures::Table,
    /// Summaries of what script functions do through pointer arguments (`lower::modref`),
    /// computed on demand from the linked programs.
    pub modref: crate::lower::modref::Cache,
    /// Native wrapper RVA -> Mod/Ref summary of its pointer arguments, verified against the supplied
    /// executable (`native_modref`). Empty without the executable.
    pub native_modref: HashMap<u64, crate::native_modref::NativeModRef>,
    /// (builtin type, method) -> Mod/Ref summary of its pointer arguments, verified against the
    /// supplied executable (`builtins::install_modref`). Empty without the executable.
    pub builtin_modref: HashMap<(u64, u64), crate::native_modref::NativeModRef>,
}

impl Default for Symbols {
    fn default() -> Self {
        let natives = KNOWN_NATIVE_WRAPPERS
            .iter()
            .map(|&(rva, hash, name)| (u64::from(rva), Native { hash, name: name.to_string() }))
            .collect();
        let builtins = DEFAULT_BUILTINS.iter().copied().collect();
        Symbols {
            natives,
            scripts: HashMap::new(),
            types: HashMap::new(),
            virtuals: HashMap::new(),
            builtins,
            builtin_types: HashMap::new(),
            builtin_method_names: HashMap::new(),
            hash_names: HashNames::default(),
            native_hashes: HashMap::new(),
            native_names: HashMap::new(),
            roles: crate::roles::RoleIndex::default(),
            proven_virtuals: crate::virtual_signatures::Table::embedded(),
            modref: crate::lower::modref::Cache::default(),
            native_modref: HashMap::new(),
            builtin_modref: HashMap::new(),
        }
    }
}

macro_rules! pattern {
    ($name:ident, $re:expr) => {
        static $name: LazyLock<Regex> = LazyLock::new(|| Regex::new($re).expect("valid pattern"));
    };
}

pattern!(PROGRAM, r"(?i)\[VmProgram\(0x([0-9a-f]+)U?\)\]");
pattern!(TYPE, r#"(?i)new VmType\("([^"]+)", (\d+), (0x[0-9a-f]+|\d+)U, (0x[0-9a-f]+)U"#);
pattern!(SCRIPT, r"(?i)Vm\.Script\(0x([\da-f]+)U, 0x([\da-f]+), (\d+)([^)]+)?\)");
pattern!(VIRTUAL, r#"Vm\.Virtual\("([^"]+)", (\d+), (\d+)([^)]+)?\)"#);
pattern!(BUILTIN, r"Vm\.Builtin\((\d+), (\d+), (\d+)([^)]+)?\)");
pattern!(NATIVE_NAME, r"(?i)\b(Native\.[\w.]+)\([^\n]*// RVA: 0x([\da-f]+)");
pattern!(NATIVE, r"(?i)Vm\.Native\(0x([\da-f]+)UL, 0x([\da-f]+)U, (\d+)");

impl Symbols {
    /// Whether C# text carries the `[VmProgram(...)]` attribute a reference listing needs.
    pub fn is_listing(text: &str) -> bool {
        PROGRAM.is_match(text)
    }

    pub fn load_listing(&mut self, path: &Path) -> Result<()> {
        let text = std::fs::read_to_string(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
        self.add_listing(&text, path)
    }

    /// Harvest types, script/virtual/builtin signatures and native names from a C# listing.
    pub fn add_listing(&mut self, text: &str, path: &Path) -> Result<()> {
        let Some(tag) = PROGRAM.captures(text) else {
            bail!("No VmProgram attribute in {}", path.display());
        };
        let owner = hex(&tag[1])?;
        for m in TYPE.captures_iter(text) {
            let index = parse_int(&m[3])?;
            let info = TypeInfo { name: m[1].to_string(), size: decimal(&m[2])?, flags: parse_int(&m[4])? };
            self.types.insert((owner, index), info);
        }
        for m in SCRIPT.captures_iter(text) {
            let signature = Signature { arguments: call_arguments(&m), returns: decimal(&m[3])? };
            self.scripts.insert((hex(&m[1])?, hex(&m[2])?), signature);
        }
        for m in VIRTUAL.captures_iter(text) {
            let key =
                VirtualKey { type_name: m[1].to_string(), method: decimal(&m[2])?, arguments: call_arguments(&m) };
            self.virtuals.insert(key, decimal(&m[3])?);
        }
        for m in BUILTIN.captures_iter(text) {
            let signature = Signature { arguments: call_arguments(&m), returns: decimal(&m[3])? };
            self.builtins.insert((decimal(&m[1])?, decimal(&m[2])?), signature);
        }
        let mut names = HashMap::new();
        for m in NATIVE_NAME.captures_iter(text) {
            names.insert(hex(&m[2])?, m[1].to_string());
        }
        for m in NATIVE.captures_iter(text) {
            let address = hex(&m[2])?;
            let name = names.get(&address).cloned().unwrap_or_else(|| format!("Native._0x{}", m[1].to_uppercase()));
            self.natives.insert(address, Native { hash: hex(&m[1])?, name });
        }
        Ok(())
    }

    /// The hash and display name of the native whose wrapper is at `rva`: a reference listing's
    /// entry first, then a proposed name for the resolved hash (marked `?`, as it is unverified),
    /// then the `sub_<rva>` placeholder.
    pub fn native(&self, rva: u64) -> (u64, String) {
        if let Some(native) = self.natives.get(&rva) {
            return (native.hash, native.name.clone());
        }
        let hash = self.native_hashes.get(&rva).copied().unwrap_or(0);
        let supplied = self.native_names.get(&hash);
        if let Some(&(_, _, replacement)) = NATIVE_NAME_CORRECTIONS
            .iter()
            .find(|&&(h, old, _)| h == hash && supplied.is_none_or(|name| name == old))
        {
            return (hash, replacement.into());
        }
        let name = if let Some(name) = supplied.filter(|_| hash != 0) {
            format!("?{name}")
        } else if let Some(&(_, inferred)) = INFERRED_NATIVE_NAMES.iter().find(|&&(h, _)| h == hash) {
            inferred.into()
        } else {
            format!("sub_{rva:08X}")
        };
        (hash, name)
    }

    /// Load proposed native names: TSV rows of `0xHASH64<TAB>NAME`; `#` lines are comments.
    pub fn load_native_names(&mut self, path: &Path) -> Result<()> {
        let text = std::fs::read_to_string(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
        for (number, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty() && !l.starts_with('#')) {
            let mut columns = line.split('\t');
            let (Some(hash), Some(name)) = (columns.next(), columns.next()) else {
                bail!("{}:{}: expected `hash<TAB>name`", path.display(), number + 1);
            };
            let digits = hash.trim().trim_start_matches("0x").trim_start_matches("0X");
            let Ok(hash) = u64::from_str_radix(digits, 16) else {
                bail!("{}:{}: invalid native hash {hash:?}", path.display(), number + 1);
            };
            self.native_names.insert(hash, name.trim().to_string());
        }
        Ok(())
    }

    /// Record the signatures of every function in a dependency program.
    pub fn add_program(&mut self, program: &Program, instructions: &[Instruction]) {
        let starts = analysis::entry_points(program, instructions);
        let id = u64::from(program.identifier);
        let signatures = analysis::signatures(instructions, &starts);
        self.scripts.extend(signatures.into_iter().map(|(pc, signature)| ((id, u64::from(pc)), signature)));
        self.roles.imported_global_access.record(program, instructions, true);
        for ins in instructions {
            if crate::op::is_script_call(ins.opcode) || ins.opcode == crate::op::LOAD_FUNCTION {
                if let Some(provider) = program.import_provider(ins.u(0, 1)).filter(|&id| id != program.identifier) {
                    self.roles
                        .imported_functions
                        .insert(crate::roles::FunctionId { program: provider, pc: ins.u_from(1) as u32 });
                }
            }
        }
        if let Ok(metadata) = crate::roles::Metadata::parse(program) {
            self.roles.imported_functions.extend(
                metadata
                    .types
                    .iter()
                    .flat_map(|ty| &ty.methods)
                    .filter_map(|method| method.target)
                    .filter(|target| target.program != program.identifier),
            );
            self.roles.metadata.insert(program.identifier, metadata);
        }
    }

    /// Rebuild after a batch of add_program calls, avoiding quadratic per-program indexing.
    pub fn finalize_roles(&mut self) {
        let metadata = std::mem::take(&mut self.roles.metadata);
        let imported_global_access = std::mem::take(&mut self.roles.imported_global_access);
        let imported_functions = std::mem::take(&mut self.roles.imported_functions);
        self.roles = crate::roles::RoleIndex::new(metadata.into_values());
        self.roles.imported_global_access = imported_global_access;
        self.roles.imported_functions = imported_functions;
    }

    /// Resolve a type index as seen from `program`: builtins, local records, listing metadata, then
    /// the import that owns the index range.
    pub fn type_info(&self, program: &Program, index: u64, dependencies: &Dependencies) -> Option<TypeInfo> {
        if let Some(info) = self.builtin_types.get(&index) {
            return Some(info.clone());
        }
        if let Some(info) = builtin_type(index) {
            return Some(info);
        }
        if let Some(info) = program.type_info(index) {
            return Some(info);
        }
        if let Some(info) = self.types.get(&(u64::from(program.identifier), index)) {
            return Some(info.clone());
        }
        let (provider, local_index) = program.imported_type(index, dependencies)?;
        provider.type_info(local_index)
    }

    /// The 64-bit name hash of a script-defined type index as seen from `program`: a local
    /// record, or the record of the import that owns the index range. Builtin and unlinked
    /// types have none.
    pub fn type_name_hash(&self, program: &Program, index: u64, dependencies: &Dependencies) -> Option<u64> {
        if index >= BUILTIN_TYPE_BASE {
            return None;
        }
        if let Some(hash) = program.type_name_hash(index) {
            return Some(hash);
        }
        let (provider, local_index) = program.imported_type(index, dependencies)?;
        provider.type_name_hash(local_index)
    }
}

fn builtin_type(index: u64) -> Option<TypeInfo> {
    let offset = index.checked_sub(BUILTIN_TYPE_BASE)?;
    let &(_, name, size, flags) = CORE_BUILTIN_TYPES.iter().find(|&&(i, _, _, _)| i == offset)?;
    Some(TypeInfo { name: name.to_string(), size, flags })
}

/// Argument count of a call in a listing: one per comma in the trailing argument list.
fn call_arguments(m: &Captures<'_>) -> u64 {
    m.get(4).map_or(0, |args: Match<'_>| args.as_str().matches(',').count() as u64)
}

fn hex(text: &str) -> Result<u64> {
    u64::from_str_radix(text, 16).map_err(|e| Error::new(format!("invalid hex number {text:?}: {e}")))
}

fn decimal(text: &str) -> Result<u64> {
    text.parse().map_err(|e| Error::new(format!("invalid number {text:?}: {e}")))
}

/// Parse an integer literal with an optional `0x`, `0o` or `0b` prefix (like Python's `int(text, 0)`).
pub fn parse_int(text: &str) -> Result<u64> {
    let cleaned = text.trim().replace('_', "").to_ascii_lowercase();
    let (digits, radix) = match cleaned.get(..2) {
        Some("0x") => (&cleaned[2..], 16),
        Some("0o") => (&cleaned[2..], 8),
        Some("0b") => (&cleaned[2..], 2),
        _ if cleaned.len() > 1 && cleaned.starts_with('0') && cleaned.bytes().any(|b| b != b'0') => {
            bail!("invalid integer {text:?}: leading zeros are not allowed");
        }
        _ => (cleaned.as_str(), 10),
    };
    u64::from_str_radix(digits, radix).map_err(|e| Error::new(format!("invalid integer {text:?}: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_prefixed_integers() {
        assert_eq!(parse_int("0x1F").unwrap(), 31);
        assert_eq!(parse_int("42").unwrap(), 42);
        assert_eq!(parse_int("0").unwrap(), 0);
        assert!(parse_int("012").is_err());
    }

    #[test]
    fn researched_array_native_roles_require_exact_hashes_and_respect_supplied_names() {
        let mut symbols = Symbols::default();
        assert_eq!(symbols.native(0x4466b20).1, "sub_04466B20");
        symbols.native_hashes.insert(0x4466b20, 0x131B_B29D_FA1D_B33C);
        assert_eq!(symbols.native(0x4466b20).1, "?COPY_CONTEXT_ARRAY_BY_KEY");
        symbols.native_names.insert(0x131B_B29D_FA1D_B33C, "UserSuppliedName".into());
        assert_eq!(symbols.native(0x4466b20).1, "?UserSuppliedName");
    }

    #[test]
    fn placement_evidence_corrects_only_the_old_handle_guess() {
        let mut symbols = Symbols::default();
        let hash = 0x530F_84B8_F333_4ACC;
        assert_eq!(symbols.native(0x4467ac0).1, "sub_04467AC0");
        symbols.native_hashes.insert(0x4467ac0, hash);
        assert_eq!(symbols.native(0x4467ac0).1, "?TRY_GET_CONTEXT_PLACEMENT_BY_KEYS");
        symbols.native_names.insert(hash, "GET_SCRIPT_NAMED_HANDLE_IN_SECTION".into());
        assert_eq!(symbols.native(0x4467ac0).1, "?TRY_GET_CONTEXT_PLACEMENT_BY_KEYS");
        symbols.native_names.insert(hash, "CustomPlacement".into());
        assert_eq!(symbols.native(0x4467ac0).1, "?CustomPlacement");
    }

    #[test]
    fn researched_ped_names_require_identity_and_preserve_custom_names() {
        for (rva, hash, name) in [
            (0x044C_8C90, 0x71D0_0491_649F_6893, "ASSIGN_PED_BEHAVIOR_TASK"),
            (0x04BD_8670, 0x40BE_3B9C_E6EC_01B3, "SET_PED_CONFIG_FLAG"),
            (0x03CD_7A40, 0xF86A_1FE6_6088_6B8C, "SET_PED_ATTRIBUTE_FLAG"),
            (0x03C0_46A0, 0xCB59_7BC1_19FC_3BCE, "ADD_ENTITY_TAG"),
        ] {
            let mut symbols = Symbols::default();
            assert_eq!(symbols.native(rva).1, format!("sub_{rva:08X}"));
            symbols.native_hashes.insert(rva, hash);
            assert_eq!(symbols.native(rva).1, format!("?{name}"));
            symbols.native_names.insert(hash, "UserOperation".into());
            assert_eq!(symbols.native(rva).1, "?UserOperation");
        }
    }

    #[test]
    fn harvests_listing_metadata() {
        let text = r#"
            [VmProgram(0x1234ABCDU)]
            new VmType("Foo", 16, 3U, 0x00000001U)
            Vm.Script(0x0000BEEFU, 0x00012A, 1, stack_0, stack_1)
            Vm.Virtual("Foo", 4, 0, a)
            Vm.Builtin(7, 2, 1)
            Vm.Native(0x00000000DEADBEEFUL, 0x04000000U, 1, x); // Native.Thing.Do(x) // RVA: 0x04000000
        "#;
        let mut symbols = Symbols::default();
        symbols.add_listing(text, Path::new("sample.cs")).unwrap();
        assert_eq!(symbols.types[&(0x1234_ABCD, 3)].name, "Foo");
        assert_eq!(symbols.scripts[&(0xBEEF, 0x12A)], Signature { arguments: 2, returns: 1 });
        let key = VirtualKey { type_name: "Foo".into(), method: 4, arguments: 1 };
        assert_eq!(symbols.virtuals[&key], 0);
        assert_eq!(symbols.builtins[&(7, 2)], Signature { arguments: 0, returns: 1 });
        assert_eq!(symbols.natives[&0x0400_0000].hash, 0xDEAD_BEEF);
    }
}
