//! Closed-world program metadata and relocations for the Wasm runtime.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::mem::{offset_of, size_of};

use beamc_core::abi::{
    SYM_ATOM_TABLE, SYM_ENTRY_MAIN, SYM_EXPORT_TABLE, SYM_LITERALS, SYM_ON_LOAD_TABLE,
    SYM_PCLN_TABLE, SYM_PRIM_TABLE, SYM_RECORD_TABLE, SYM_STACKMAP_TABLE, TERM_THE_NON_VALUE,
};
use beamc_core::abi_names::bif_family::{FAMILIES, TABLE_SYMBOL as BIF_FAMILIES_TABLE};
use beamc_core::abi_names::tables::{
    AtomTableEntry, BootArgEntry, BundleDesc, CodeExportEntry, EmbeddedAppEntry, EmbeddedFileEntry, IslandEntry,
    LiteralAreaHeader, LocalFunEntry, ModuleReflectionEntry, OnLoadEntry, PrimTableEntry,
    RecordTableEntry, RecordTableField, StaticNifEntry, TableHeader, BUNDLE_VERSION,
    CODE_EXPORT_FLAGS, CODE_EXPORT_LOCAL_FUNS, CODE_EXPORT_REFLECTION, CODE_OFFSET_TABLE,
    LITERAL_OFFSET_TABLE, ON_LOAD_DIGEST_LEN, ON_LOAD_MODULE_TABLE, ON_LOAD_OTP_BOOT_TABLE,
    PROGRAM_DESC_FLAG_BUNDLE, RECORD_DEFAULT_IMMEDIATE, RECORD_DEFAULT_RELRO,
    RECORD_DEFAULT_RODATA,
};
use beamc_core::abi_names::{
    PROGRAM_DESC_FLAG_BIF_FAMILIES, PROGRAM_DESC_MAGIC, PROGRAM_DESC_SYMBOL,
};
use beamc_core::beam::{etf, BeamModule};
use beamc_core::encode::{build_literals, serialize_prim, PRIM_OP_CORE_ONLY};
use beamc_core::lower_rt::LowProgram;
use beamc_core::ssa::{FuncId, LitNode, PrimOp};
use beamc_core::CompileError;
use beamc_wasm_abi::{RootDesc, RootTableHeader, SiteDesc, SiteTableHeader, SYM_XENTRY_TABLE};

use crate::obj::{Code, Data, DataBytes, Func, Object, ValType::I32};

const PURE_LITERALS: &str = "beamc_pure_literals";
const BUNDLE_SYMBOL: &str = "beamc_bundle";
const BUNDLE_DATA_SYMBOL: &str = "beamc_bundle_data";

/// Controls the tiers emitted into a compilation unit.
#[derive(Clone, Copy, Default)]
pub enum Tier {
    #[default]
    Direct,
    /// Exercise the recovery tier independently.
    CpsOnly,
    /// Force every nested call, including terminal leaves, to rewind.
    MinBudget,
}

/// Options common to command and reactor objects. An object without an entry
/// may be inspected, but it cannot boot a standalone program.
#[derive(Default)]
pub struct CompileOptions<'a> {
    pub entry: Option<(&'a str, &'a str, u16)>,
    pub command: bool,
    /// Emit safepoint instrumentation for the runtime's GC stress flag.
    pub stress_gc: bool,
    pub tier: Tier,
    pub bif_families: &'a [&'a str],
    pub bundle: Bundle<'a>,
    /// Present for OTP boot, keyed by the on-load modules' names.
    pub on_load_digests: Option<&'a [(&'a str, [u8; ON_LOAD_DIGEST_LEN])]>,
}

/// Applications, files and OTP boot arguments included in the executable.
#[derive(Default)]
pub struct Bundle<'a> {
    pub static_nifs: &'a [String],
    pub apps: &'a [String],
    pub files: &'a [(&'a str, &'a [u8])],
    pub boot_args: &'a [String],
    /// The atom of each module of an Island with the Island's number, sorted.
    pub islands: &'a [(u32, u32)],
}

/// Reflection captured before BEAM lifting discards the original chunks.
pub struct ModuleReflection {
    metadata: ReflectionMetadata,
    atoms: Vec<String>,
}

/// Original reflection metadata for a single BEAM module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReflectionMetadata {
    pub name: String,
    pub attributes: Vec<u8>,
    pub compile: Vec<u8>,
    pub md5: [u8; 16],
    /// Sorted by `(name, arity)`.
    pub functions: Vec<ReflectionFun>,
}

/// Original `FunT` metadata for one local function entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReflectionFun {
    pub name: String,
    pub arity: u32,
    pub num_free: u32,
    pub old_index: u32,
    pub new_index: u32,
    pub old_uniq: u32,
}

impl ModuleReflection {
    pub fn from_module(module: &mut BeamModule, original: &[u8]) -> Self {
        // The one place that takes the reflection chunks out of a module (extracted; see
        // `beamc_core::beam::take_reflection_chunks`).
        let (attributes, compile) = beamc_core::beam::take_reflection_chunks(module);
        let module: &BeamModule = module;
        let mut metadata = ReflectionMetadata {
            name: module.name.clone(),
            attributes,
            compile,
            md5: beamc_core::beam_md5::module_digest(original).unwrap_or_default(),
            functions: module
                .funs
                .iter()
                .enumerate()
                .map(|(index, function)| ReflectionFun {
                    name: module.atoms[function.fun_atom as usize].clone(),
                    arity: function.arity,
                    num_free: function.num_free,
                    old_index: index as u32,
                    new_index: function.index,
                    old_uniq: function.old_uniq,
                })
                .collect(),
        };
        metadata
            .functions
            .sort_unstable_by(|a, b| (&a.name, a.arity).cmp(&(&b.name, b.arity)));

        let mut atoms = Vec::new();
        for bytes in [&metadata.attributes, &metadata.compile] {
            if bytes.is_empty() {
                continue;
            }
            if let Ok(tree) = etf::decode_etf(bytes) {
                atoms.extend(tree.nodes.into_iter().filter_map(|node| match node {
                    etf::EtfNode::Atom(name) => Some(name),
                    _ => None,
                }));
            } else {
                atoms.extend(FAMILIES.iter().map(|family| String::from(family.module)));
            }
        }
        Self { metadata, atoms }
    }

    pub fn from_parts(metadata: ReflectionMetadata, atoms: Vec<String>) -> Self {
        Self { metadata, atoms }
    }

    pub fn metadata(&self) -> &ReflectionMetadata {
        &self.metadata
    }

    pub fn atoms(&self) -> &[String] {
        &self.atoms
    }

    pub(crate) fn split(modules: Vec<Self>) -> Vec<ReflectionMetadata> {
        modules.into_iter().map(|m| m.metadata).collect()
    }
}

/// Function IDs whose `(module, name, arity)` appears in any module's original `FunT` chunk.
pub(crate) fn reflected_fun_ids(program: &LowProgram, modules: &[ReflectionMetadata]) -> Vec<FuncId> {
    let mut mods: Vec<&ReflectionMetadata> =
        modules.iter().filter(|m| !m.functions.is_empty()).collect();
    mods.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    let mut out = Vec::new();
    for low in &program.functions {
        let func = &low.ssa;
        let module = &program.atom_table[func.mod_atom as usize];
        if let Ok(index) = mods.binary_search_by(|info| info.name.cmp(module)) {
            let name = &program.atom_table[func.fun_atom as usize];
            let key = (name.as_str(), u32::from(func.arity));
            let pos = mods[index]
                .functions
                .partition_point(|fun| (fun.name.as_str(), fun.arity) < key);
            if mods[index]
                .functions
                .get(pos)
                .is_some_and(|fun| (fun.name.as_str(), fun.arity) == key)
            {
                out.push(func.id);
            }
        }
    }
    out
}

fn error(message: &str) -> CompileError {
    CompileError::new("wasm metadata", message.into())
}

#[derive(Clone, Copy)]
enum Literal {
    Immediate(u64),
    Address { symbol: Data, offset: u32 },
}

pub(crate) struct Literals {
    values: Vec<Literal>,
    relocatable: Data,
}

impl Literals {
    pub(crate) fn new(object: &mut Object, literals: &[LitNode]) -> Result<Self, CompileError> {
        let area = build_literals(literals)?;
        let relocatable = object.reserve_data(SYM_LITERALS, false);
        let readonly = object.reserve_data(PURE_LITERALS, false);
        let mut reloc_data = DataBytes::default();
        reloc_data.bytes.resize(size_of::<LiteralAreaHeader>(), 0);
        let mut readonly_data = DataBytes::default();

        let starts: Vec<u32> = area
            .ptr_off
            .iter()
            .zip(&area.is_ptr)
            .filter_map(|(&offset, &is_ptr)| is_ptr.then_some(offset))
            .collect();
        let mut relocations = area.relocs.into_iter().peekable();
        let mut positions = BTreeMap::new();
        for (index, &offset) in starts.iter().enumerate() {
            let start = (offset / 8) as usize;
            let end = starts
                .get(index + 1)
                .map_or(area.words.len(), |next| (next / 8) as usize);
            let reloc_start = relocations
                .peek()
                .is_some_and(|&(word, _)| (word as usize) < end);
            let (symbol, data) = if reloc_start {
                (relocatable, &mut reloc_data)
            } else {
                (readonly, &mut readonly_data)
            };
            let base = data.bytes.len() as u32;
            positions.insert(offset, (symbol, base + offset % 8));
            for word in &area.words[start..end] {
                data.bytes.extend_from_slice(&word.to_le_bytes());
            }
            while let Some((word, target)) = relocations.next_if(|&(word, _)| (word as usize) < end)
            {
                let &(target_symbol, target_offset) = positions
                    .get(&target)
                    .expect("literal pool orders children before their parents");
                data.patch_pointer(
                    base + (word - start as u32) * 8,
                    target_symbol,
                    target_offset as i32,
                );
            }
        }
        let mut header = Vec::new();
        LiteralAreaHeader {
            ro_base: 0,
            ro_len: readonly_data.bytes.len() as u32,
            relro_len: reloc_data.bytes.len() as u32,
        }
        .write_to(&mut header);
        reloc_data.bytes[..header.len()].copy_from_slice(&header);
        if !readonly_data.bytes.is_empty() {
            reloc_data.patch_pointer(offset_of!(LiteralAreaHeader, ro_base) as u32, readonly, 0);
        }
        object.set_data(relocatable, 3, reloc_data);
        object.set_data(readonly, 3, readonly_data);

        let values = area
            .vals
            .into_iter()
            .zip(area.is_ptr)
            .zip(area.ptr_off)
            .map(|((value, is_ptr), offset)| {
                if is_ptr {
                    let (symbol, offset) = positions[&offset];
                    Literal::Address { symbol, offset }
                } else {
                    Literal::Immediate(value)
                }
            })
            .collect();
        Ok(Self {
            values,
            relocatable,
        })
    }

    pub(crate) fn emit(&self, code: &mut Code, id: u32) {
        match self.values[id as usize] {
            Literal::Immediate(value) => {
                code.byte(0x42);
                code.i64(value as i64);
            }
            Literal::Address { symbol, offset } => {
                code.address(symbol, offset as i32);
                code.byte(0xad); // i64.extend_i32_u
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct Prims {
    ids: BTreeMap<(u32, Vec<u8>), u32>,
    entries: Vec<PrimTableEntry>,
    payload: Vec<u8>,
}

impl Prims {
    pub(crate) fn intern(&mut self, op: &PrimOp) -> u32 {
        let mut bytes = Vec::new();
        let opcode = serialize_prim(op, &mut bytes);
        assert_ne!(
            opcode, PRIM_OP_CORE_ONLY,
            "missing inline implementation for {op:?}"
        );
        *self
            .ids
            .entry((opcode, bytes))
            .or_insert_with_key(|(_, bytes)| {
                let id = self.entries.len() as u32;
                self.entries.push(PrimTableEntry {
                    opcode,
                    payload_offset: self.payload.len() as u32,
                    payload_len: bytes.len() as u32,
                    reserved: 0,
                });
                self.payload.extend_from_slice(bytes);
                id
            })
    }

    fn emit(self, object: &mut Object) -> Data {
        let mut bytes = Vec::new();
        TableHeader {
            count: self.entries.len() as u32,
            extra: 0,
        }
        .write_to(&mut bytes);
        for row in self.entries {
            row.write_to(&mut bytes);
        }
        bytes.extend(self.payload);
        object.data(SYM_PRIM_TABLE, false, bytes)
    }
}

struct XEntries {
    table: Data,
    count: u32,
    xret: u32,
    by_function: Vec<u32>,
}

impl XEntries {
    fn new(object: &mut Object, entries: &[Option<Func>], xret: Func) -> Self {
        let mut contents = DataBytes::default();
        contents.bytes.extend_from_slice(&0u32.to_le_bytes());
        let mut next = 1;
        let mut by_function = Vec::with_capacity(entries.len());
        for entry in entries {
            let ordinal = if let Some(entry) = entry {
                contents.table_index(*entry);
                let ordinal = next;
                next += 1;
                ordinal
            } else {
                0
            };
            by_function.push(ordinal);
        }
        contents.table_index(xret);
        let table = object.reserve_data(SYM_XENTRY_TABLE, false);
        object.set_data(table, 3, contents);
        Self {
            table,
            count: next + 1,
            xret: next,
            by_function,
        }
    }

    fn ordinal(&self, id: FuncId) -> Option<u32> {
        let &ordinal = self.by_function.get(id.0 as usize)?;
        (ordinal != 0).then_some(ordinal)
    }
}

pub(crate) struct TableInputs<'a> {
    pub xentries: &'a [Option<Func>],
    pub xret: Func,
    pub sites: &'a [SiteDesc],
    pub roots: &'a [RootDesc],
    pub literals: &'a Literals,
    pub prims: Prims,
}

pub(crate) fn emit_tables(
    object: &mut Object,
    program: &LowProgram,
    modules: &[ReflectionMetadata],
    options: &CompileOptions<'_>,
    state: TableInputs<'_>,
) -> Result<(), CompileError> {
    let xentries = XEntries::new(object, state.xentries, state.xret);
    let atoms = object.data(SYM_ATOM_TABLE, false, atom_table(&program.atom_table));
    let exports = object.data(
        SYM_EXPORT_TABLE,
        false,
        export_table(program, modules, &xentries)?,
    );
    let records = object.data(
        SYM_RECORD_TABLE,
        false,
        record_table(program, state.literals)?,
    );
    let on_load = object.data(
        SYM_ON_LOAD_TABLE,
        false,
        on_load_table(program, &xentries, options.on_load_digests)?,
    );
    let site_table = object.data(SYM_STACKMAP_TABLE, false, site_table(program, state.sites));
    let root_table = object.data(SYM_PCLN_TABLE, false, root_table(state.roots));
    let prims = state.prims.emit(object);
    let families = bif_families(object, options.bif_families);
    let bundle = bundle(object, &options.bundle);

    let (entry, arity) = match options.entry {
        Some((module, function, arity)) => {
            if arity > 1 {
                return Err(error("the entry function must have arity 0 or 1 (argv)"));
            }
            let id = program
                .exports
                .iter()
                .find_map(|&(m, f, a, id)| {
                    (program.atom_table[m as usize] == module
                        && program.atom_table[f as usize] == function
                        && a == u32::from(arity))
                    .then_some(id)
                })
                .ok_or_else(|| {
                    error(&format!(
                        "entry {module}:{function}/{arity} is not exported"
                    ))
                })?;
            (
                xentries
                    .ordinal(id)
                    .ok_or_else(|| error("entry has no x-entry"))?,
                arity,
            )
        }
        None if options.command => return Err(error("WASI command requires an entry")),
        None => (0, 0),
    };

    let mut desc = DataBytes::default();
    let mut magic = PROGRAM_DESC_MAGIC | PROGRAM_DESC_FLAG_BIF_FAMILIES;
    if bundle.is_some() {
        magic |= PROGRAM_DESC_FLAG_BUNDLE;
    }
    desc.bytes.extend_from_slice(&magic.to_le_bytes());
    desc.bytes
        .extend_from_slice(&u64::from(xentries.count).to_le_bytes());
    for target in [
        xentries.table,
        atoms,
        exports,
        records,
        site_table,
        root_table,
        on_load,
        prims,
        state.literals.relocatable,
    ] {
        desc.pointer(target, 0);
    }
    for ordinal in [u64::from(xentries.xret), u64::from(entry), u64::from(arity)] {
        desc.bytes.extend_from_slice(&ordinal.to_le_bytes());
    }
    desc.pointer(families, 0);
    if let Some(bundle) = bundle {
        desc.pointer(bundle, 0);
    }
    let descriptor = object.reserve_data(PROGRAM_DESC_SYMBOL, true);
    object.set_data(descriptor, 3, desc);
    if options.command {
        command_main(object, descriptor);
    }
    Ok(())
}

fn command_main(object: &mut Object, descriptor: Data) {
    // wasi-libc's __main_void supplies argc and argv using the C main ABI.
    let main = object.global_function("__main_argc_argv", &[I32, I32], &[I32]);
    let entry = object.import(SYM_ENTRY_MAIN, &[I32, I32, I32], &[I32]);
    let mut code = Code::default();
    code.raw(&[0x20, 0, 0x20, 1]); // local.get argc, local.get argv
    code.address(descriptor, 0);
    code.return_call(entry);
    object.define(main, &[], code);
}

fn atom_table(atoms: &[String]) -> Vec<u8> {
    let mut bytes = Vec::new();
    TableHeader {
        count: atoms.len() as u32,
        extra: 0,
    }
    .write_to(&mut bytes);
    let mut offset = 0;
    for atom in atoms {
        let len = atom.len() as u32;
        AtomTableEntry { offset, len }.write_to(&mut bytes);
        offset += len;
    }
    for atom in atoms {
        bytes.extend_from_slice(atom.as_bytes());
    }
    bytes
}

fn export_table(
    program: &LowProgram,
    modules: &[ReflectionMetadata],
    xentries: &XEntries,
) -> Result<Vec<u8>, CompileError> {
    let mut rows = Vec::with_capacity(program.exports.len());
    for &(mod_atom, fun_atom, arity, id) in &program.exports {
        let xentry = xentries
            .ordinal(id)
            .ok_or_else(|| error("export missing x-entry"))?;
        rows.push(CodeExportEntry {
            mod_atom,
            fun_atom,
            arity,
            code: 0,
            cabi: 0,
            xentry,
        });
    }
    rows.sort_unstable_by_key(CodeExportEntry::key);
    if rows.windows(2).any(|r| r[0].key() == r[1].key()) {
        return Err(error("duplicate export"));
    }
    let mut bytes = Vec::new();
    TableHeader {
        count: rows.len() as u32,
        extra: CODE_OFFSET_TABLE,
    }
    .write_to(&mut bytes);
    for row in rows {
        row.write_to(&mut bytes);
    }
    if !modules.is_empty() {
        append_reflection(&mut bytes, program, modules, xentries)?;
    }
    Ok(bytes)
}

fn append_reflection(
    bytes: &mut Vec<u8>,
    program: &LowProgram,
    modules: &[ReflectionMetadata],
    xentries: &XEntries,
) -> Result<(), CompileError> {
    let metadata: BTreeMap<&str, &ReflectionMetadata> = modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let mut funs = Vec::new();
    for low in &program.functions {
        let function = &low.ssa;
        let Some(xentry) = xentries.ordinal(function.id) else {
            continue;
        };
        let module = &program.atom_table[function.mod_atom as usize];
        let Some(metadata) = metadata.get(module.as_str()) else {
            continue;
        };
        let name = &program.atom_table[function.fun_atom as usize];
        let key = (name, u32::from(function.arity));
        let index = metadata
            .functions
            .partition_point(|fun| (&fun.name, fun.arity) < key);
        for fun in metadata.functions[index..]
            .iter()
            .take_while(|fun| (&fun.name, fun.arity) == key)
        {
            funs.push(LocalFunEntry {
                xentry,
                num_free: fun.num_free,
                mod_atom: function.mod_atom,
                fun_atom: function.fun_atom,
                old_index: fun.old_index,
                new_index: fun.new_index,
                old_uniq: fun.old_uniq,
            });
        }
    }
    funs.sort_unstable_by_key(LocalFunEntry::key);
    if funs.windows(2).any(|pair| pair[0].key() == pair[1].key()) {
        return Err(error("ambiguous local fun metadata"));
    }

    bytes.resize(bytes.len().next_multiple_of(8), 0);
    let displacement = bytes.len() as u32;
    if displacement & CODE_EXPORT_FLAGS != 0 {
        return Err(error("reflection table is out of range"));
    }
    let mut flags = displacement | CODE_EXPORT_REFLECTION;
    if !funs.is_empty() {
        flags |= CODE_EXPORT_LOCAL_FUNS;
    }
    let extra = offset_of!(TableHeader, extra);
    bytes[extra..extra + 4].copy_from_slice(&flags.to_le_bytes());

    let mut entries = Vec::with_capacity(modules.len());
    let mut blob = Vec::new();
    for (mod_atom, name) in program.atom_table.iter().enumerate() {
        let Some(module) = metadata.get(name.as_str()) else {
            continue;
        };
        entries.push(ModuleReflectionEntry {
            mod_atom: mod_atom as u32,
            offset: blob.len() as u32,
            attributes_len: module.attributes.len() as u32,
            compile_len: module.compile.len() as u32,
            md5: module.md5,
        });
        blob.extend_from_slice(&module.attributes);
        blob.extend_from_slice(&module.compile);
    }
    TableHeader {
        count: entries.len() as u32,
        extra: blob.len() as u32,
    }
    .write_to(bytes);
    for entry in entries {
        entry.write_to(bytes);
    }
    bytes.extend(blob);
    if !funs.is_empty() {
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        TableHeader {
            count: funs.len() as u32,
            extra: 0,
        }
        .write_to(bytes);
        for fun in funs {
            fun.write_to(bytes);
        }
    }
    Ok(())
}

fn on_load_table(
    program: &LowProgram,
    xentries: &XEntries,
    digests: Option<&[(&str, [u8; ON_LOAD_DIGEST_LEN])]>,
) -> Result<Vec<u8>, CompileError> {
    let mut bytes = Vec::new();
    let digest_lookup = digests.map(|digests| digests.iter().copied().collect::<BTreeMap<_, _>>());
    let extra = if digests.is_some() {
        ON_LOAD_OTP_BOOT_TABLE
    } else {
        ON_LOAD_MODULE_TABLE
    };
    TableHeader {
        count: program.on_load.len() as u32,
        extra,
    }
    .write_to(&mut bytes);
    let mut digest_bytes = Vec::new();
    for &id in &program.on_load {
        let xentry = xentries
            .ordinal(id)
            .ok_or_else(|| error("on_load missing x-entry"))?;
        let mod_atom = program.functions[id.0 as usize].ssa.mod_atom;
        OnLoadEntry { mod_atom, xentry }.write_to(&mut bytes);
        if let Some(lookup) = &digest_lookup {
            let name = program.atom_table[mod_atom as usize].as_str();
            let digest = lookup
                .get(name)
                .ok_or_else(|| error(&format!("missing on_load digest for {name}")))?;
            digest_bytes.extend_from_slice(digest);
        }
    }
    bytes.extend(digest_bytes);
    Ok(bytes)
}

fn record_table(program: &LowProgram, literals: &Literals) -> Result<Vec<u8>, CompileError> {
    let mut bytes = Vec::new();
    TableHeader {
        count: program.records.len() as u32,
        extra: LITERAL_OFFSET_TABLE,
    }
    .write_to(&mut bytes);
    let mut first_field = 0;
    for record in &program.records {
        if record.field_atoms.len() != record.field_defaults.len() {
            return Err(error("malformed record definition"));
        }
        let field_count = record.field_atoms.len() as u32;
        RecordTableEntry {
            mod_atom: record.mod_atom,
            name_atom: record.name_atom,
            exported: u32::from(record.exported),
            field_count,
            first_field,
            reserved: 0,
        }
        .write_to(&mut bytes);
        first_field += field_count;
    }
    for record in &program.records {
        for (&atom, &default) in record.field_atoms.iter().zip(&record.field_defaults) {
            let (has_default, default) = match default {
                None => (0, TERM_THE_NON_VALUE),
                Some(node) => match literals.values.get(node as usize) {
                    Some(&Literal::Immediate(value)) => (RECORD_DEFAULT_IMMEDIATE, value),
                    Some(&Literal::Address { symbol, offset }) => {
                        let kind = if symbol == literals.relocatable {
                            RECORD_DEFAULT_RELRO
                        } else {
                            RECORD_DEFAULT_RODATA
                        };
                        (kind, u64::from(offset))
                    }
                    None => return Err(error("record default references an unknown literal")),
                },
            };
            RecordTableField {
                atom,
                has_default,
                default,
            }
            .write_to(&mut bytes);
        }
    }
    Ok(bytes)
}

fn site_table(program: &LowProgram, sites: &[SiteDesc]) -> Vec<u8> {
    let mut modules: Vec<u32> = program
        .functions
        .iter()
        .map(|low| low.ssa.mod_atom)
        .collect();
    modules.sort_unstable();
    modules.dedup();
    let mut bytes = Vec::new();
    let header = SiteTableHeader {
        site_count: sites.len() as u32,
        module_count: modules.len() as u32,
    };
    bytes.extend_from_slice(&header.site_count.to_le_bytes());
    bytes.extend_from_slice(&header.module_count.to_le_bytes());
    for site in sites {
        for word in [
            site.frame_bytes,
            site.flags.0,
            site.first_root,
            site.root_count,
            site.mod_atom,
            site.fun_atom,
            site.arity,
            site.line,
        ] {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
    }
    for module in modules {
        bytes.extend_from_slice(&module.to_le_bytes());
    }
    bytes
}

fn root_table(roots: &[RootDesc]) -> Vec<u8> {
    let mut bytes = Vec::new();
    let header = RootTableHeader {
        root_count: roots.len() as u32,
        reserved: 0,
    };
    bytes.extend_from_slice(&header.root_count.to_le_bytes());
    bytes.extend_from_slice(&header.reserved.to_le_bytes());
    for root in roots {
        bytes.extend_from_slice(&root.byte_offset.to_le_bytes());
        bytes.extend_from_slice(&root.kind.to_le_bytes());
    }
    bytes
}

fn bif_families(object: &mut Object, families: &[&str]) -> Data {
    let symbol = object.reserve_data(BIF_FAMILIES_TABLE, false);
    let mut data = DataBytes::default();
    data.bytes
        .extend_from_slice(&(families.len() as u64).to_le_bytes());
    for family in families {
        let target = object.import_data(family);
        data.pointer(target, 0);
    }
    object.set_data(symbol, 3, data);
    symbol
}

fn bundle(object: &mut Object, bundle: &Bundle<'_>) -> Option<Data> {
    if bundle.static_nifs.is_empty()
        && bundle.apps.is_empty()
        && bundle.files.is_empty()
        && bundle.boot_args.is_empty()
        && bundle.islands.is_empty()
    {
        return None;
    }
    let symbol = object.reserve_data(BUNDLE_SYMBOL, false);
    let data_symbol = object.reserve_data(BUNDLE_DATA_SYMBOL, false);
    let mut data = Vec::new();
    let mut block = DataBytes::default();
    BundleDesc {
        version: BUNDLE_VERSION,
        flags: 0,
        static_nifs: 0,
        static_nifs_len: bundle.static_nifs.len() as u64,
        apps: 0,
        apps_len: bundle.apps.len() as u64,
        files: 0,
        files_len: bundle.files.len() as u64,
        boot_args: 0,
        boot_args_len: bundle.boot_args.len() as u64,
        islands: 0,
        islands_len: bundle.islands.len() as u64,
    }
    .write_to(&mut block.bytes);
    let nifs_at = size_of::<BundleDesc>();
    let apps_at = nifs_at + bundle.static_nifs.len() * size_of::<StaticNifEntry>();
    let files_at = apps_at + bundle.apps.len() * size_of::<EmbeddedAppEntry>();
    let boot_at = files_at + bundle.files.len() * size_of::<EmbeddedFileEntry>();
    let islands_at = boot_at + bundle.boot_args.len() * size_of::<BootArgEntry>();
    for (field, start, count) in [
        (
            offset_of!(BundleDesc, static_nifs),
            nifs_at,
            bundle.static_nifs.len(),
        ),
        (offset_of!(BundleDesc, apps), apps_at, bundle.apps.len()),
        (offset_of!(BundleDesc, files), files_at, bundle.files.len()),
        (
            offset_of!(BundleDesc, boot_args),
            boot_at,
            bundle.boot_args.len(),
        ),
        (offset_of!(BundleDesc, islands), islands_at, bundle.islands.len()),
    ] {
        if count != 0 {
            block.patch_pointer(field as u32, symbol, start as i32);
        }
    }

    let mut push_pointer = |block: &mut DataBytes, offset: usize, bytes: &[u8]| {
        block.patch_pointer(offset as u32, data_symbol, data.len() as i32);
        data.extend_from_slice(bytes);
    };
    for name in bundle.static_nifs {
        let at = block.bytes.len();
        StaticNifEntry {
            name: 0,
            name_len: name.len() as u64,
            init: 0,
        }
        .write_to(&mut block.bytes);
        push_pointer(
            &mut block,
            at + offset_of!(StaticNifEntry, name),
            name.as_bytes(),
        );
        // C's ErlNifEntry *(void) returns a wasm32 pointer. Its address is a
        // table index in the low 32 bits of the shared 64-bit init slot.
        let init = object.import(&format!("{name}_nif_init"), &[], &[I32]);
        block.patch_table_index((at + offset_of!(StaticNifEntry, init)) as u32, init);
    }
    for app in bundle.apps {
        let at = block.bytes.len();
        EmbeddedAppEntry {
            name: 0,
            name_len: app.len() as u64,
        }
        .write_to(&mut block.bytes);
        push_pointer(
            &mut block,
            at + offset_of!(EmbeddedAppEntry, name),
            app.as_bytes(),
        );
    }
    for (path, bytes) in bundle.files {
        let at = block.bytes.len();
        EmbeddedFileEntry {
            path: 0,
            path_len: path.len() as u64,
            data: 0,
            data_len: bytes.len() as u64,
        }
        .write_to(&mut block.bytes);
        push_pointer(
            &mut block,
            at + offset_of!(EmbeddedFileEntry, path),
            path.as_bytes(),
        );
        push_pointer(&mut block, at + offset_of!(EmbeddedFileEntry, data), bytes);
    }
    for arg in bundle.boot_args {
        let at = block.bytes.len();
        BootArgEntry {
            arg: 0,
            arg_len: arg.len() as u64,
        }
        .write_to(&mut block.bytes);
        push_pointer(
            &mut block,
            at + offset_of!(BootArgEntry, arg),
            arg.as_bytes(),
        );
    }
    for &(mod_atom, island) in bundle.islands {
        IslandEntry { mod_atom, island }.write_to(&mut block.bytes);
    }
    object.set_data(symbol, 3, block);
    object.set_data(data_symbol, 3, DataBytes::from_bytes(data));
    Some(symbol)
}
