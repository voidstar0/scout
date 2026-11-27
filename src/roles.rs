//! Serialized type ownership, virtual dispatch contracts and evidence-backed function roles.
//!
//! A bytecode PC is only an address. Method identity comes from the type descriptor's vtable,
//! including its base type and interface slot adjustments. Semantic hints are explicitly inferred.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::analysis::{self, Signature};
use crate::error::{Error, Result};
use crate::instruction::Instruction;
use crate::op;
use crate::program::{read_u16, read_u32, read_u64, Program};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId {
    pub program: u32,
    pub index: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunctionId {
    pub program: u32,
    pub pc: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeRef {
    Script(TypeId),
    Builtin(u32),
    None,
    Unresolved(u32),
}

/// A serialized method handle is a PC, import-selector byte, and additional dispatch flags.
/// Flagged handles are retained but are not treated as ordinary calls without further evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MethodHandle {
    pub raw: u64,
    pub target: Option<FunctionId>,
    pub import: u8,
    pub flags: u32,
}

impl MethodHandle {
    pub fn is_abstract(self) -> bool {
        self.raw == u64::MAX
    }

    pub fn is_builtin(self) -> bool {
        self.import == 0xff && !self.is_abstract()
    }

    pub fn plain_target(self) -> Option<FunctionId> {
        (self.flags == 0).then_some(self.target).flatten()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterfaceMapping {
    pub interface: TypeRef,
    pub slot_offset: u32,
}

#[derive(Clone, Debug)]
pub struct TypeMetadata {
    pub id: TypeId,
    pub name_hash: u64,
    pub name_hash32: u32,
    pub parent: TypeRef,
    pub size: u16,
    pub flags: u32,
    pub methods: Vec<MethodHandle>,
    pub interfaces: Vec<InterfaceMapping>,
}

#[derive(Clone, Debug)]
pub struct Metadata {
    pub program: u32,
    pub main_pc: Option<u32>,
    pub types: Vec<TypeMetadata>,
}

impl Metadata {
    /// Decode optional higher-level metadata with checked reads. Invalid pointers fail this
    /// metadata pass rather than allowing bogus method names or signatures into the listing.
    pub fn parse(program: &Program) -> Result<Self> {
        let data = program.data();
        let main = read_u32(data, 0xbc)?;
        let main_pc = (main != u32::MAX && (main as usize) < program.code().len()).then_some(main);
        let mut types = Vec::with_capacity(program.type_count as usize);
        for index in 0..program.type_count {
            let at = program.type_offset + index as usize * 0x88;
            let method_count = read_u16(data, at + 0x7e)? as usize;
            let method_table = pointer(data, at + 0x58, method_count * 8)?;
            let mut methods = Vec::with_capacity(method_count);
            for slot in 0..method_count {
                let raw = read_u64(data, method_table + slot * 8)?;
                let import = (raw >> 32) as u8;
                let flags = (raw >> 40) as u32;
                let target = if raw == u64::MAX || import == 0xff {
                    None
                } else {
                    program
                        .import_provider(u64::from(import))
                        .map(|owner| FunctionId { program: owner, pc: raw as u32 })
                };
                methods.push(MethodHandle { raw, target, import, flags });
            }
            let interface_count = read_u16(data, at + 0x80)? as usize;
            let interface_table = pointer(data, at + 0x60, interface_count * 8)?;
            let mut interfaces = Vec::with_capacity(interface_count);
            for i in 0..interface_count {
                interfaces.push(InterfaceMapping {
                    interface: resolve_type(program, read_u32(data, interface_table + i * 8)?),
                    slot_offset: read_u32(data, interface_table + i * 8 + 4)?,
                });
            }
            types.push(TypeMetadata {
                id: TypeId { program: program.identifier, index },
                name_hash: read_u64(data, at + 0x10)?,
                name_hash32: read_u32(data, at + 0x18)?,
                parent: resolve_type(program, read_u32(data, at + 0x20)?),
                size: read_u16(data, at + 0x70)?,
                flags: read_u32(data, at + 0x6c)?,
                methods,
                interfaces,
            });
        }
        Ok(Self { program: program.identifier, main_pc, types })
    }

    /// Extra entry points supplied by metadata, restricted to actual decoded boundaries.
    pub fn entry_points(&self, instructions: &[Instruction]) -> BTreeSet<u32> {
        let boundaries: BTreeSet<_> = instructions.iter().map(|i| i.pc).collect();
        self.types
            .iter()
            .flat_map(|t| &t.methods)
            .filter_map(|m| m.plain_target())
            .filter(|f| f.program == self.program)
            .map(|f| f.pc)
            .chain(self.main_pc)
            .filter(|pc| boundaries.contains(pc))
            .collect()
    }
}

pub fn resolve_type(program: &Program, index: u32) -> TypeRef {
    if index == u32::MAX {
        TypeRef::None
    } else if index & 0x8000_0000 != 0 {
        TypeRef::Builtin(index & 0x7fff_ffff)
    } else if index < program.type_count {
        TypeRef::Script(TypeId { program: program.identifier, index })
    } else if let Some(import) = program.imports.iter().skip(1).find(|import| import.provides_type(u64::from(index))) {
        TypeRef::Script(TypeId { program: import.program_id, index: index - import.type_start })
    } else {
        TypeRef::Unresolved(index)
    }
}

fn pointer(data: &[u8], at: usize, bytes: usize) -> Result<usize> {
    let raw = read_u64(data, at)?;
    if raw == 0 && bytes == 0 {
        return Ok(0);
    }
    let offset = (raw & 0x0fff_ffff) as usize;
    if raw >> 28 != 5 || offset.checked_add(bytes).is_none_or(|end| end > data.len()) {
        return Err(Error::new(format!("Invalid metadata pointer {raw:#x} at +{at:#x}, span {bytes:#x}")));
    }
    Ok(offset)
}

#[derive(Clone, Debug)]
pub struct MethodOwner {
    pub owner: TypeId,
    pub slot: u32,
    pub handle: MethodHandle,
    /// The immediate base class's entry at the same slot, if that metadata is available.
    pub inherited: Option<MethodHandle>,
}

impl MethodOwner {
    pub fn is_override(&self) -> bool {
        self.inherited.is_some_and(|base| base.target != self.handle.target || base.raw == u64::MAX)
    }
}

#[derive(Clone, Debug, Default)]
pub struct FunctionRole {
    pub is_main: bool,
    pub export_hashes: Vec<u32>,
    pub owners: Vec<MethodOwner>,
    pub direct_callers: BTreeSet<u32>,
    pub handle_sites: BTreeSet<u32>,
}

#[derive(Clone, Copy, Debug)]
pub struct SemanticHint {
    /// Descriptive inference, never represented as an original recovered symbol.
    pub name: &'static str,
    pub parameter: Option<(u32, &'static str)>,
    pub evidence: &'static str,
}

impl SemanticHint {
    /// These local roles are only used after the exact researched body/version guard.
    pub fn local_names(&self) -> &'static [(&'static str, &'static str)] {
        match self.name {
            // locals[2]/[3] are only ever passed as ApplyVehiclePreset's factionKeyAddress.
            "ConfigureNamedVehicle" => &[
                ("livePair", "vehicle"),
                ("pair", "vehicleSnapshot"),
                ("local_2", "factionKeyCell"),
                ("local_3", "finalFactionKeyCell"),
            ],
            "ConfigureNamedPed" => &[("pair", "ped")],
            "InitializeCompoundFromRegistry" => &[
                ("local_0", "configurationFactory"),
                ("v_001504_2", "compoundConfig"),
                ("branchSelected", "useKind4Factory"),
            ],
            "OnAreaMembershipChanged" => &[
                ("local_1", "selectedAreaBit"),
                ("local_6", "updatedAreaMask"),
                ("local_7", "areaIdentifier"),
                ("v_000BB5_0", "areaKey"),
                ("v_000C1D_0", "currentAreaMask"),
                ("v_000CB1_0", "latchedAreaMask"),
            ],
            _ => &[],
        }
    }

    pub fn additional_parameters(&self) -> &'static [(u32, &'static str)] {
        match self.name {
            "ApplyVehiclePreset" => &[(0, "guidWord0"), (1, "guidWord1"), (3, "factionKeyAddress")],
            "GetPedBehaviorKey" | "GetPedTagKey" => &[(0, "compound")],
            "ConfigureNamedPed" | "ConfigureNamedVehicle" => &[(0, "compound"), (2, "selectionKey"), (3, "sectionKey")],
            _ => &[],
        }
    }
}

/// A researched private helper has no vtable contract. Bind its descriptive name to the
/// exact inspected body and executable native identity, so a reused PC does not inherit it.
pub fn researched_body_hint(
    program: u32,
    pc: u32,
    body: &[u8],
    native_hashes: &HashMap<u64, u64>,
) -> Option<SemanticHint> {
    if !matches!(program, 0x9571_600D | 0x36E7_F7BD) {
        return None;
    }
    // FNV-1a is a version guard for this descriptive research annotation, not a security check.
    let fingerprint =
        body.iter().fold(0xcbf29ce484222325u64, |hash, byte| (hash ^ u64::from(*byte)).wrapping_mul(0x100000001b3));
    if program == 0x36E7_F7BD {
        return (pc == 0x00726F && body.len() == 1688 && fingerprint == 0xED41_3B03_04C0_45C8
            && native_hashes.get(&0x03CD_A220) == Some(&0xAD59_F6F0_1770_B280)).then_some(SemanticHint {
                name: "ApplyVehiclePreset",
                parameter: Some((2, "presetMode")),
                evidence: "Inferred vehicle preset: mode-dependent native effects, faction-key reads in modes 1-4, and an effective-mode property write. Mode 5 does not read the faction key; subsequent preset calls remain effectful.",
            });
    }
    if pc == 0x001497
        && body.len() == 201
        && fingerprint == 0xD597_6A86_833E_2A06
        && native_hashes.get(&0x03C0_BA30) == Some(&0x05F2_3D92_E3E4_FE8D)
    {
        return Some(SemanticHint {
            name: "InitializeCompoundFromRegistry",
            parameter: Some((0, "setupContext")),
            evidence: "Inferred setup callback: a registry prefix selects a configuration factory, whose result is passed to shared compound setup and registration. Factory kind 4 and other authored names remain unknown.",
        });
    }
    let ped_mapping = match (pc, body.len(), fingerprint) {
        (0x000FBE, 373, 0xB87A_8673_F987_8883) => Some(("GetPedBehaviorKey", 0x044C_8C90, 0x71D0_0491_649F_6893)),
        (0x001133, 378, 0x85AF_3BAF_5EF3_0CDC) => Some(("GetPedTagKey", 0x03C0_46A0, 0xCB59_7BC1_19FC_3BCE)),
        _ => None,
    };
    if let Some((name, _, _)) = ped_mapping.filter(|(_, rva, hash)| native_hashes.get(rva) == Some(hash)) {
        return Some(SemanticHint {
            name,
            parameter: Some((1, "nameKey")),
            evidence: if name == "GetPedBehaviorKey" {
                "Inferred ped behavior lookup: maps a named-ped key to a hash-verified carwash behavior asset key, or zero. The consumer assigns a behavior task; the original helper name is unknown."
            } else {
                "Inferred ped tag lookup: maps a named-ped key to the additive entity-tag native's key, or a cleared default cell. Original helper and tag strings are unknown."
            },
        });
    }
    if pc == 0x000B9F
        && body.len() == 335
        && fingerprint == 0x53BA_5889_8BBB_5924
        && native_hashes.get(&0x03CD_A430) == Some(&0x889D_0264_BB24_9D8D)
        && native_hashes.get(&0x03CD_A220) == Some(&0xAD59_F6F0_1770_B280)
    {
        return Some(SemanticHint {
            name: "OnAreaMembershipChanged",
            parameter: Some((1, "membershipEvent")),
            evidence: "Inferred membership handler: a registry identifier selects an area bit; the event updates current and independently latched property masks on its captured GUID. Local roles are tied to this inspected body.",
        });
    }
    let named_resource = match (pc, body.len(), fingerprint) {
        (0x000E99, 293, 0xFEB7_53AD_6984_4B99) => Some(("ConfigureNamedVehicle", 0x0446_7B80, 0xEB4F_CC8E_8A93_2C82)),
        (0x001E62, 739, 0xD105_0F79_1084_985E) => Some(("ConfigureNamedPed", 0x0446_7430, 0x35AC_71F2_B30D_834B)),
        _ => None,
    };
    if let Some((name, _, _)) = named_resource.filter(|(_, rva, hash)| native_hashes.get(rva) == Some(hash)) {
        return Some(SemanticHint {
            name,
            parameter: Some((1, "nameKey")),
            evidence: if name == "ConfigureNamedVehicle" {
                "Inferred vehicle configuration: resolves a GUID by name key, then applies selection-dependent setup; this helper does not use sectionKey. Original helper name is unknown; native effects are retained."
            } else {
                "Inferred ped configuration: resolves a GUID by name key, then applies section- and selection-dependent behavior. Original helper name is unknown; repeated lookups and native effects are retained."
            },
        });
    }
    if pc == 0x0000A8
        && body.len() == 2807
        && fingerprint == 0x4860_2E7C_60F2_E1B9
        && native_hashes.get(&0x03CD_5FF0) == Some(&0x3952_69F1_9E3F_424E)
        && native_hashes.get(&0x03CD_6E50) == Some(&0xD861_1357_9EC7_9365)
    {
        return Some(SemanticHint {
            name: "ConfigureCarwashControlTargets",
            parameter: Some((0, "compound")),
            evidence: "Inferred control setup: compound configuration selects flag-mask updates and target ratios for hash-keyed opaque targets. Native normalization/layer behavior is retained; original helper and target type names are unknown.",
        });
    }
    if pc != 0x00182C
        || body.len() != 550
        || fingerprint != 0x5E1F_894B_4D63_8C03
        || native_hashes.get(&0x0446_7AC0) != Some(&0x530F_84B8_F333_4ACC)
    {
        return None;
    }
    Some(SemanticHint {
        name: "ResolveCarwashEntryPlacement",
        parameter: Some((0, "entryIdentifier")),
        evidence: "Inferred placement resolver: four entry identifiers select context placement keys; native failure returns a zero record, while unmatched identifiers use the imported default. Original helper name is unknown.",
    })
}

/// How the linked script types implement one declared virtual slot.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImplementationCensus {
    /// (arguments, returns) of bytecode implementations -> count, flagged handles included.
    pub signatures: BTreeMap<(u64, u64), usize>,
    /// Bytecode implementations reached through a handle with dispatch flags.
    pub flagged: usize,
    pub abstract_methods: usize,
    pub builtin: usize,
    /// Implementing types whose method table does not reach the slot.
    pub missing: usize,
    /// Bytecode implementations without a single-exit-size signature.
    pub unsigned: usize,
}

/// Bytecode evidence for slots whose access must stay visible in source reconstruction.
#[derive(Default)]
pub(crate) struct GlobalAccess {
    slots: HashMap<(u32, u32), (usize, usize)>,
    address_taken: HashSet<u32>,
}

impl GlobalAccess {
    pub(crate) fn record(&mut self, program: &Program, instructions: &[Instruction], imported: bool) {
        for ins in instructions {
            let (offset_width, bytes) = match ins.opcode {
                op @ (0x05a..=0x05e | 0x079..=0x07b | 0x1aa..=0x1ae | 0x1be..=0x1c0) => {
                    let (kind, width) = op::global_load(op).or_else(|| op::global_store(op)).expect("scalar global");
                    (
                        width,
                        match kind {
                            "i8" | "u8" => 1,
                            "i16" | "u16" => 2,
                            _ => 4,
                        },
                    )
                }
                0x05f | 0x060 | 0x07c => (1, 8),
                0x1af | 0x1b0 | 0x1c1 => (4, 8),
                0x061 => (1, 0),
                0x1b1 => (4, 0),
                0x07d => (1, ins.u(2, 1)),
                0x1c2 => (4, ins.u(5, 2)),
                0x1f5 | 0x1f6 => (4, 16),
                _ => continue,
            };
            let Some(provider) = program.import_provider(ins.u(0, 1)) else { continue };
            if (provider != program.identifier) != imported {
                continue;
            }
            if matches!(ins.opcode, 0x061 | 0x1b1) {
                self.address_taken.insert(provider);
            } else if bytes != 0 {
                let offset = ins.u(1, offset_width);
                let write = op::global_store(ins.opcode).is_some()
                    || matches!(ins.opcode, 0x060 | 0x07c | 0x07d | 0x1b0 | 0x1c1 | 0x1c2 | 0x1f6);
                for slot in offset / 8..=(offset + bytes - 1) / 8 {
                    let (reads, writes) = self.slots.entry((provider, slot as u32)).or_default();
                    *reads += usize::from(!write);
                    *writes += usize::from(write);
                }
            }
        }
    }

    pub(crate) fn counts(&self, program: u32, slot: u32) -> Option<(usize, usize)> {
        (!self.address_taken.contains(&program)).then(|| self.slots.get(&(program, slot)).copied().unwrap_or_default())
    }
}

/// Shared index: construct once for a batch, not once per function or virtual call.
#[derive(Default)]
pub struct RoleIndex {
    pub metadata: HashMap<u32, Metadata>,
    types: HashMap<TypeId, TypeMetadata>,
    implementations: HashMap<TypeId, BTreeSet<(TypeId, u32)>>,
    pub(crate) imported_global_access: GlobalAccess,
    pub(crate) imported_functions: HashSet<FunctionId>,
}

impl RoleIndex {
    pub fn new(metadata: impl IntoIterator<Item = Metadata>) -> Self {
        let metadata: HashMap<_, _> = metadata.into_iter().map(|m| (m.program, m)).collect();
        let types: HashMap<_, _> = metadata.values().flat_map(|m| m.types.iter()).map(|t| (t.id, t.clone())).collect();
        let mut implementations = HashMap::<_, BTreeSet<_>>::new();
        for ty in types.values() {
            implementations.entry(ty.id).or_default().insert((ty.id, 0));
            let mut mappings = BTreeMap::<TypeId, BTreeSet<u32>>::new();
            for mapping in &ty.interfaces {
                if let TypeRef::Script(interface) = mapping.interface {
                    mappings.entry(interface).or_default().insert(mapping.slot_offset);
                }
            }
            // Class inheritance preserves the base's slots even when the serialized adjustment
            // list omits that base. Inherited interface mappings also remain applicable unless
            // this receiver supplies its own mapping for that interface.
            let mut parent = ty.parent;
            let mut visited = BTreeSet::from([ty.id]);
            while let TypeRef::Script(id) = parent {
                if !visited.insert(id) {
                    break;
                }
                mappings.entry(id).or_default().insert(0);
                let Some(base) = types.get(&id) else {
                    break;
                };
                let mut inherited = BTreeMap::<TypeId, BTreeSet<u32>>::new();
                for mapping in &base.interfaces {
                    if let TypeRef::Script(interface) = mapping.interface {
                        inherited.entry(interface).or_default().insert(mapping.slot_offset);
                    }
                }
                for (interface, offsets) in inherited {
                    mappings.entry(interface).or_insert(offsets);
                }
                parent = base.parent;
            }
            for (interface, offsets) in mappings {
                for offset in offsets {
                    implementations.entry(interface).or_default().insert((ty.id, offset));
                }
            }
        }
        Self { metadata, types, implementations, ..Self::default() }
    }

    pub(crate) fn receiver_types(&self, declared: TypeId) -> impl Iterator<Item = TypeId> + '_ {
        self.implementations.get(&declared).into_iter().flatten().map(|(receiver, _)| *receiver)
    }

    pub fn type_metadata(&self, id: TypeId) -> Option<&TypeMetadata> {
        self.types.get(&id)
    }

    pub fn function_roles(&self, program: &Program, instructions: &[Instruction]) -> BTreeMap<u32, FunctionRole> {
        let mut result = BTreeMap::<u32, FunctionRole>::new();
        let boundaries: BTreeSet<_> = instructions.iter().map(|i| i.pc).collect();
        if let Some(meta) = self.metadata.get(&program.identifier) {
            if let Some(pc) = meta.main_pc.filter(|pc| boundaries.contains(pc)) {
                result.entry(pc).or_default().is_main = true;
            }
            for ty in &meta.types {
                let base = if let TypeRef::Script(id) = ty.parent { self.types.get(&id) } else { None };
                for (slot, &handle) in ty.methods.iter().enumerate() {
                    let Some(target) = handle.plain_target().filter(|f| f.program == program.identifier) else {
                        continue;
                    };
                    if !boundaries.contains(&target.pc) {
                        continue;
                    }
                    result.entry(target.pc).or_default().owners.push(MethodOwner {
                        owner: ty.id,
                        slot: slot as u32,
                        handle,
                        inherited: base.and_then(|base| base.methods.get(slot)).copied(),
                    });
                }
            }
        }
        for export in &program.exports {
            if boundaries.contains(&export.pc) {
                result.entry(export.pc).or_default().export_hashes.push(export.name);
            }
        }
        let mut starts = analysis::entry_points(program, instructions);
        starts.extend(result.keys().copied());
        let mut caller = instructions.first().map_or(0, |i| i.pc);
        for ins in instructions {
            if starts.contains(&ins.pc) {
                caller = ins.pc;
            }
            if op::is_script_call(ins.opcode) && ins.u(0, 1) == 0 {
                let target = ins.u_from(1) as u32;
                if boundaries.contains(&target) {
                    result.entry(target).or_default().direct_callers.insert(caller);
                }
            } else if ins.opcode == 0x7e && ins.u(0, 1) == 0 {
                let target = ins.u_from(1) as u32;
                if boundaries.contains(&target) {
                    result.entry(target).or_default().handle_sites.insert(ins.pc);
                }
            }
        }
        result
    }

    /// A signature is supplied only if every known nonabstract implementation resolves to an
    /// ordinary bytecode function and agrees. Unknown/generic/builtin targets block inference.
    /// This proves agreement within the linked metadata, not completeness of all runtime types.
    pub fn virtual_signature(
        &self,
        declared: TypeId,
        slot: u32,
        arguments: u64,
        signatures: &HashMap<(u64, u64), Signature>,
    ) -> Option<Signature> {
        self.types.get(&declared)?.methods.get(slot as usize)?;
        let implementations = self.implementations.get(&declared)?;
        let mut agreed = None;
        for &(actual, adjustment) in implementations {
            let ty = self.types.get(&actual)?;
            let method = *ty.methods.get(slot.checked_add(adjustment)? as usize)?;
            if method.is_abstract() {
                continue;
            }
            let function = method.plain_target()?;
            let signature = *signatures.get(&(u64::from(function.program), u64::from(function.pc)))?;
            if signature.arguments != arguments || agreed.is_some_and(|known| known != signature) {
                return None;
            }
            agreed = Some(signature);
        }
        agreed
    }

    /// Every linked type with this 64-bit name hash (one per declaring program).
    pub fn types_named(&self, name_hash: u64) -> Vec<TypeId> {
        let mut ids: Vec<_> = self.types.values().filter(|ty| ty.name_hash == name_hash).map(|ty| ty.id).collect();
        ids.sort();
        ids
    }

    /// Census of the script implementations of a declared slot, including flagged handles.
    /// It is evidence for cross-checking independently proven signatures; unlike
    /// `virtual_signature` it never resolves a call by itself.
    pub fn implementation_census(
        &self,
        declared: TypeId,
        slot: u32,
        signatures: &HashMap<(u64, u64), Signature>,
    ) -> ImplementationCensus {
        let mut census = ImplementationCensus::default();
        for &(actual, adjustment) in self.implementations.get(&declared).into_iter().flatten() {
            let Some(ty) = self.types.get(&actual) else { continue };
            match slot.checked_add(adjustment).and_then(|slot| ty.methods.get(slot as usize)) {
                None => census.missing += 1,
                Some(method) if method.is_abstract() => census.abstract_methods += 1,
                Some(method) if method.is_builtin() => census.builtin += 1,
                Some(method) => {
                    let signature = method
                        .target
                        .and_then(|function| signatures.get(&(u64::from(function.program), u64::from(function.pc))));
                    match signature {
                        None => census.unsigned += 1,
                        Some(signature) => {
                            *census.signatures.entry((signature.arguments, signature.returns)).or_default() += 1;
                            census.flagged += usize::from(method.flags != 0);
                        }
                    }
                }
            }
        }
        census
    }

    /// A semantic name supported by a known base class and its actual dispatcher, not by the PC.
    pub fn method_hint(&self, owner: TypeId, slot: u32) -> Option<SemanticHint> {
        let is_carwash = self.types.get(&owner)?.name_hash == 0x01B0_4268_E11C_B637;
        let mut current = owner;
        let mut visited = BTreeSet::new();
        while visited.insert(current) {
            let ty = self.types.get(&current)?;
            if ty.name_hash == 0xF1E2_6D10_D82C_EB48 && slot == 21 {
                return Some(SemanticHint {
                    name: "OnCompoundEvent",
                    parameter: Some((1, "eventKind")),
                    evidence: "Inferred: compound base slot 21 receives event codes 1..9 after state changes; code 4 triggers the carwash combat section.",
                });
            }
            if ty.name_hash == 0xF1E2_6D10_D82C_EB48 && slot == 37 {
                return Some(SemanticHint {
                    name: "CreateCompoundSettings",
                    parameter: None,
                    evidence: "Inferred settings factory: compound slot 37 returns a configuration object retained by the shared controller; original type and field names remain unknown.",
                });
            }
            if ty.name_hash == 0xF1E2_6D10_D82C_EB48 && slot == 51 {
                return Some(SemanticHint {
                    name: "RegisterCompoundComponents",
                    parameter: Some((1, "registrationConfig")),
                    evidence: "Inferred registration phase: shared compound construction calls slot 51 after creating dispatcher registries; implementations register participants and value factories using runtime-derived compound configuration.",
                });
            }
            if ty.name_hash == 0xF1E2_6D10_D82C_EB48 && slot == 39 {
                return Some(SemanticHint {
                    name: "CreateCompoundLoadConfig",
                    parameter: Some((1, "compoundConfig")),
                    evidence: "Inferred load configuration: compound slot 39 returns context/program keys, section keys, cleanup group and map-state/loot overrides consumed by the shared compound loader.",
                });
            }
            if ty.name_hash == 0xF1E2_6D10_D82C_EB48 && is_carwash {
                let (name, evidence) = match slot {
                    31 => ("OnAreaMembershipChanged", "Inferred area semantics: this carwash override maps event identifiers to bits in current and latched property masks."),
                    32 => ("GetCurrentAreaMask", "Inferred area semantics: returns carwash property 0x0BBE73D6, which its membership callback sets and clears."),
                    33 => ("GetLatchedAreaMask", "Inferred area semantics: returns carwash property 0xAC2E57B5, which its membership callback latches."),
                    34 => ("GetCurrentAreaPropertyKey", "Inferred property role: returns the exact key 0x0BBE73D6 used by the carwash current-mask getter."),
                    35 => ("GetLatchedAreaPropertyKey", "Inferred property role: returns the exact key 0xAC2E57B5 used by the carwash latched-mask getter."),
                    36 => ("CopyLatchedAreaMask", "Inferred area semantics: copies carwash property 0xAC2E57B5 from the source handle to the destination handle."),
                    41 => ("ConfigureNamedResource", "Inferred callback: a 24-byte named-resource record selects ped, vehicle, prop and other configuration paths. Registration does not establish an OnSpawn lifecycle contract."),
                    _ => return None,
                };
                return Some(SemanticHint {
                    name,
                    parameter: match slot {
                        31 => Some((1, "membershipEvent")),
                        41 => Some((1, "resourceEvent")),
                        _ => None,
                    },
                    evidence,
                });
            }
            let TypeRef::Script(parent) = ty.parent else {
                break;
            };
            current = parent;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_body_role_needs_exact_inspected_bytes_and_executable() {
        let Ok(scripts) = std::env::var("SC_TEST_SCRIPTS") else { return };
        let path = std::path::Path::new(&scripts)
            .join("pack_story000_story000_script.rpf/6f50e302767e8a04/3b13b8d46be6d6d0.t59");
        let Ok(data) = std::fs::read(path) else { return };
        let program = Program::parse(data).unwrap();
        let body = &program.code()[0x182C..0x1A52];
        let hashes = HashMap::from([(0x0446_7AC0, 0x530F_84B8_F333_4ACC)]);
        assert_eq!(
            researched_body_hint(program.identifier, 0x182C, body, &hashes).unwrap().name,
            "ResolveCarwashEntryPlacement"
        );
        assert!(researched_body_hint(program.identifier, 0x182C, body, &HashMap::new()).is_none());
        assert!(researched_body_hint(program.identifier ^ 1, 0x182C, body, &hashes).is_none());
        assert!(researched_body_hint(program.identifier, 0x182D, body, &hashes).is_none());
        assert!(researched_body_hint(program.identifier, 0x182C, &body[..549], &hashes).is_none());
        let mut changed = body.to_vec();
        changed[40] ^= 1;
        assert!(researched_body_hint(program.identifier, 0x182C, &changed, &hashes).is_none());
        let control = &program.code()[0xA8..0xB9F];
        let hashes = HashMap::from([(0x03CD_5FF0, 0x3952_69F1_9E3F_424E), (0x03CD_6E50, 0xD861_1357_9EC7_9365)]);
        assert_eq!(
            researched_body_hint(program.identifier, 0xA8, control, &hashes).unwrap().name,
            "ConfigureCarwashControlTargets"
        );
        assert!(researched_body_hint(program.identifier, 0xA9, control, &hashes).is_none());
        assert!(researched_body_hint(program.identifier, 0xA8, control, &HashMap::new()).is_none());
        let mut changed = control.to_vec();
        changed[40] ^= 1;
        assert!(researched_body_hint(program.identifier, 0xA8, &changed, &hashes).is_none());
        let membership = &program.code()[0xB9F..0xCEE];
        let hashes = HashMap::from([(0x03CD_A430, 0x889D_0264_BB24_9D8D), (0x03CD_A220, 0xAD59_F6F0_1770_B280)]);
        let hint = researched_body_hint(program.identifier, 0xB9F, membership, &hashes).unwrap();
        assert_eq!(hint.name, "OnAreaMembershipChanged");
        assert!(hint.local_names().contains(&("local_1", "selectedAreaBit")));
        assert!(researched_body_hint(program.identifier, 0xB9F, membership, &HashMap::new()).is_none());
        let mut changed = membership.to_vec();
        changed[40] ^= 1;
        assert!(researched_body_hint(program.identifier, 0xB9F, &changed, &hashes).is_none());
        for (pc, end, rva, hash, name) in [
            (0xE99, 0xFBE, 0x0446_7B80, 0xEB4F_CC8E_8A93_2C82, "ConfigureNamedVehicle"),
            (0x1E62, 0x2145, 0x0446_7430, 0x35AC_71F2_B30D_834B, "ConfigureNamedPed"),
        ] {
            let body = &program.code()[pc..end];
            let hashes = HashMap::from([(rva, hash)]);
            let hint = researched_body_hint(program.identifier, pc as u32, body, &hashes).unwrap();
            assert_eq!(hint.name, name);
            assert_eq!(hint.parameter, Some((1, "nameKey")));
            assert_eq!(hint.additional_parameters(), &[(0, "compound"), (2, "selectionKey"), (3, "sectionKey")]);
            assert!(researched_body_hint(program.identifier, pc as u32, body, &HashMap::new()).is_none());
            assert!(researched_body_hint(program.identifier, pc as u32 + 1, body, &hashes).is_none());
        }
        for (pc, end, rva, hash, name) in [
            (0xFBE, 0x1133, 0x044C_8C90, 0x71D0_0491_649F_6893, "GetPedBehaviorKey"),
            (0x1133, 0x12AD, 0x03C0_46A0, 0xCB59_7BC1_19FC_3BCE, "GetPedTagKey"),
        ] {
            let body = &program.code()[pc..end];
            let hashes = HashMap::from([(rva, hash)]);
            let hint = researched_body_hint(program.identifier, pc as u32, body, &hashes).unwrap();
            assert_eq!(hint.name, name);
            assert_eq!(hint.parameter, Some((1, "nameKey")));
            assert_eq!(hint.additional_parameters(), &[(0, "compound")]);
            assert!(researched_body_hint(program.identifier, pc as u32, body, &HashMap::new()).is_none());
            let mut changed = body.to_vec();
            changed[40] ^= 1;
            assert!(researched_body_hint(program.identifier, pc as u32, &changed, &hashes).is_none());
        }
    }

    #[test]
    fn vehicle_preset_name_requires_the_inspected_dependency_body() {
        let Ok(scripts) = std::env::var("SC_TEST_SCRIPTS") else { return };
        let path = std::path::Path::new(&scripts)
            .join("pack_story000_story000_script.rpf/6f50e302767e8a04/03a7bc8409368b54.t59");
        let Ok(data) = std::fs::read(path) else { return };
        let program = Program::parse(data).unwrap();
        let body = &program.code()[0x726F..0x7907];
        let hashes = HashMap::from([(0x03CD_A220, 0xAD59_F6F0_1770_B280)]);
        let hint = researched_body_hint(program.identifier, 0x726F, body, &hashes).unwrap();
        assert_eq!(hint.name, "ApplyVehiclePreset");
        assert_eq!(hint.parameter, Some((2, "presetMode")));
        assert!(researched_body_hint(program.identifier, 0x726F, body, &HashMap::new()).is_none());
        assert!(researched_body_hint(program.identifier ^ 1, 0x726F, body, &hashes).is_none());
        assert!(researched_body_hint(program.identifier, 0x7270, body, &hashes).is_none());
        assert!(researched_body_hint(program.identifier, 0x726F, &body[..1687], &hashes).is_none());
        let mut changed = body.to_vec();
        changed[40] ^= 1;
        assert!(researched_body_hint(program.identifier, 0x726F, &changed, &hashes).is_none());
    }

    fn method(program: u32, pc: u32) -> MethodHandle {
        MethodHandle { raw: u64::from(pc), target: Some(FunctionId { program, pc }), import: 0, flags: 0 }
    }
    fn ty(program: u32, index: u32, parent: TypeRef, methods: Vec<MethodHandle>) -> TypeMetadata {
        TypeMetadata {
            id: TypeId { program, index },
            name_hash: 0,
            name_hash32: 0,
            parent,
            size: 0,
            flags: 0,
            methods,
            interfaces: Vec::new(),
        }
    }
    fn abstract_method() -> MethodHandle {
        MethodHandle { raw: u64::MAX, target: None, import: 0xff, flags: 0xff_ffff }
    }

    #[test]
    fn parses_main_and_virtual_metadata_even_without_enter_opcodes() {
        let mut data = vec![0u8; 0x260];
        for (at, value) in [
            (0x10, 1u32),
            (0x18, 0x6f),
            (0x1c, 0xeadbce67),
            (0x20, 0x5936cab2),
            (0x28, 1),
            (0x30, 0x50000188),
            (0xbc, 2),
            (0xe8, 0x50000180),
            (0xf8, 4),
            (0x144, 1),
            (0x148, 0x50000220),
            (0x228, 1),
            (0x234, 1),
            (0x1a8, 0x80000000),
            (0x1e0, 0x50000240),
            (0x1e8, 0x50000250),
            (0x250, 0x80000000),
        ] {
            data[at..at + 4].copy_from_slice(&value.to_le_bytes());
        }
        data[0x206..0x208].copy_from_slice(&2u16.to_le_bytes());
        data[0x208..0x20a].copy_from_slice(&1u16.to_le_bytes());
        data[0x248..0x250].copy_from_slice(&u64::MAX.to_le_bytes());
        let program = Program::parse(data).unwrap();
        let instructions = program.instructions().unwrap();
        let metadata = Metadata::parse(&program).unwrap();
        assert_eq!(metadata.main_pc, Some(2));
        assert_eq!(metadata.types[0].parent, TypeRef::Builtin(0));
        assert_eq!(metadata.types[0].methods[0].plain_target(), Some(FunctionId { program: 1, pc: 0 }));
        assert!(metadata.types[0].methods[1].is_abstract());
        assert_eq!(metadata.entry_points(&instructions), BTreeSet::from([0, 2]));
        let index = RoleIndex::new([metadata]);
        let roles = index.function_roles(&program, &instructions);
        assert!(roles[&2].is_main);
        assert_eq!(roles[&0].owners[0].slot, 0);
    }

    #[test]
    fn disagreeing_concrete_implementations_block_signature_inference() {
        let declared = TypeId { program: 1, index: 0 };
        let base = ty(1, 0, TypeRef::None, vec![method(1, 10)]);
        let mut derived = ty(2, 0, TypeRef::Script(declared), vec![method(2, 20)]);
        derived.interfaces.push(InterfaceMapping { interface: TypeRef::Script(declared), slot_offset: 0 });
        let index = RoleIndex::new([
            Metadata { program: 1, main_pc: None, types: vec![base] },
            Metadata { program: 2, main_pc: None, types: vec![derived] },
        ]);
        let signatures = HashMap::from([
            ((1, 10), Signature { arguments: 2, returns: 1 }),
            ((2, 20), Signature { arguments: 2, returns: 0 }),
        ]);
        assert_eq!(index.virtual_signature(declared, 0, 2, &signatures), None);
    }

    #[test]
    fn metadata_rejects_invalid_pointer_spans() {
        let mut bytes = vec![0; 16];
        bytes[..8].copy_from_slice(&0x5000_0008u64.to_le_bytes());
        assert_eq!(pointer(&bytes, 0, 8).unwrap(), 8);
        assert!(pointer(&bytes, 0, 9).is_err());
        bytes[..8].copy_from_slice(&0x6000_0008u64.to_le_bytes());
        assert!(pointer(&bytes, 0, 0).is_err());
    }

    #[test]
    fn interface_adjustments_and_signature_disagreement_are_respected() {
        let declared = TypeId { program: 1, index: 0 };
        let base = ty(1, 0, TypeRef::None, vec![abstract_method()]);
        let mut derived = ty(2, 0, TypeRef::None, vec![method(2, 10), method(2, 20)]);
        derived.interfaces.push(InterfaceMapping { interface: TypeRef::Script(declared), slot_offset: 1 });
        let index = RoleIndex::new([
            Metadata { program: 1, main_pc: None, types: vec![base] },
            Metadata { program: 2, main_pc: None, types: vec![derived] },
        ]);
        let signatures = HashMap::from([((2, 20), Signature { arguments: 2, returns: 1 })]);
        assert_eq!(index.virtual_signature(declared, 0, 2, &signatures), Some(Signature { arguments: 2, returns: 1 }));
        assert_eq!(index.virtual_signature(declared, 0, 1, &signatures), None);
        assert_eq!(index.virtual_signature(declared, 1, 2, &signatures), None);
    }

    #[test]
    fn parent_only_descendants_participate_in_signature_consensus() {
        let declared = TypeId { program: 1, index: 0 };
        let middle_id = TypeId { program: 2, index: 0 };
        let base = ty(1, 0, TypeRef::None, vec![method(1, 10)]);
        let middle = ty(2, 0, TypeRef::Script(declared), vec![method(1, 10)]);
        let leaf = ty(3, 0, TypeRef::Script(middle_id), vec![method(3, 30)]);
        let index = RoleIndex::new([
            Metadata { program: 1, main_pc: None, types: vec![base] },
            Metadata { program: 2, main_pc: None, types: vec![middle] },
            Metadata { program: 3, main_pc: None, types: vec![leaf] },
        ]);
        let mut signatures = HashMap::from([
            ((1, 10), Signature { arguments: 2, returns: 1 }),
            ((3, 30), Signature { arguments: 2, returns: 0 }),
        ]);
        assert_eq!(index.virtual_signature(declared, 0, 2, &signatures), None);
        signatures.insert((3, 30), Signature { arguments: 2, returns: 1 });
        assert_eq!(index.virtual_signature(declared, 0, 2, &signatures), Some(Signature { arguments: 2, returns: 1 }));
    }

    #[test]
    fn flagged_handles_cannot_supply_a_plain_call_signature() {
        let mut target = method(1, 10);
        target.flags = 1;
        target.raw |= 1 << 40;
        let id = TypeId { program: 1, index: 0 };
        let index = RoleIndex::new([Metadata {
            program: 1,
            main_pc: None,
            types: vec![ty(1, 0, TypeRef::None, vec![target])],
        }]);
        let signatures = HashMap::from([((1, 10), Signature { arguments: 1, returns: 0 })]);
        assert_eq!(index.virtual_signature(id, 0, 1, &signatures), None);
    }

    #[test]
    fn carwash_property_hints_do_not_name_unrelated_compound_overrides() {
        let base_id = TypeId { program: 1, index: 572 };
        let mut base = ty(1, 572, TypeRef::None, Vec::new());
        base.name_hash = 0xF1E2_6D10_D82C_EB48;
        let mut carwash = ty(2, 0, TypeRef::Script(base_id), Vec::new());
        carwash.name_hash = 0x01B0_4268_E11C_B637;
        let sibling = ty(2, 1, TypeRef::Script(base_id), Vec::new());
        let mut unrelated = ty(2, 2, TypeRef::None, Vec::new());
        unrelated.name_hash = carwash.name_hash;
        let index = RoleIndex::new([
            Metadata { program: 1, main_pc: None, types: vec![base] },
            Metadata { program: 2, main_pc: None, types: vec![carwash, sibling, unrelated] },
        ]);
        assert_eq!(index.method_hint(TypeId { program: 2, index: 0 }, 32).unwrap().name, "GetCurrentAreaMask");
        assert!(index.method_hint(TypeId { program: 2, index: 1 }, 32).is_none());
        assert!(index.method_hint(TypeId { program: 2, index: 2 }, 32).is_none());
    }

    #[test]
    fn semantic_hint_follows_the_type_hierarchy_not_the_function_address() {
        let base_id = TypeId { program: 1, index: 572 };
        let mut base = ty(1, 572, TypeRef::None, Vec::new());
        base.name_hash = 0xF1E2_6D10_D82C_EB48;
        let child = ty(2, 0, TypeRef::Script(base_id), Vec::new());
        let index = RoleIndex::new([
            Metadata { program: 1, main_pc: None, types: vec![base] },
            Metadata { program: 2, main_pc: None, types: vec![child] },
        ]);
        assert_eq!(index.method_hint(TypeId { program: 2, index: 0 }, 21).unwrap().name, "OnCompoundEvent");
        assert_eq!(index.method_hint(TypeId { program: 2, index: 0 }, 37).unwrap().name, "CreateCompoundSettings");
        let registration = index.method_hint(TypeId { program: 2, index: 0 }, 51).unwrap();
        assert_eq!(registration.name, "RegisterCompoundComponents");
        assert_eq!(registration.parameter, Some((1, "registrationConfig")));
        assert!(index.method_hint(TypeId { program: 2, index: 0 }, 17).is_none());
    }
}
