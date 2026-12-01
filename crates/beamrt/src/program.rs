//! Registration of a beamc-compiled program's static tables at startup.
//!
//! `beamc-driver` appends `beamc_program_desc` (see [`ProgramDesc`]) and a `main` that calls
//! `beamrt_entry_main(argc, argv, &beamc_program_desc)` to every standalone executable. The
//! tables are the ones `beamc_core::encode` documents (all little-endian):
//!
//! * `beamc_atom_table`: `u32 count, u32 0, count × {u32 off, u32 len}`, string blob — the
//!   program's atom ids, registered verbatim so atom immediates in machine code are valid.
//! * `beamc_export_table`: sorted `apply`/`spawn` targets with offsets from the code base.
//! * `beamc_stackmap_table` / `beamc_pcln_table` — per-pc GC roots and line info.
//! * `beamc_record_table`: native record definitions with default values.
//! * `beamc_on_load_table`: x-entries of `-on_load` functions (run before the entry).
//! * `beamc_prim_table`: `beamrt_prim` descriptors. `beamc_literals`: the literal area.

use crate::exports::CodeExports;
use crate::heap;
use crate::term::{Eterm, FunEntry};
use crate::{atom, gc, record};
use beamc_core::abi;
use beamc_core::abi_names::tables::{
    AtomTableEntry, CodeExportEntry, ExportTableEntry, LiteralAreaHeader, LocalFunEntry,
    ModuleReflectionEntry, OnLoadEntry, PclnFunction, PclnIndexHeader, PclnLine, PclnParent,
    PclnTableEntry, RecordTableEntry, RecordTableField, StackMapTableEntry, StackMapTableRoot,
    TableHeader, CODE_EXPORT_LOCAL_FUNS, CODE_EXPORT_REFLECTION, CODE_OFFSET_TABLE, COMPACT_PCLN,
    LITERAL_OFFSET_TABLE, ON_LOAD_DIGEST_LEN, ON_LOAD_MODULE_TABLE, ON_LOAD_OTP_BOOT_TABLE,
    RECORD_DEFAULT_RELRO, RECORD_DEFAULT_RODATA,
};
use core::mem::{offset_of, size_of};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};
use std::sync::RwLock;

pub use beamc_core::abi_names::PROGRAM_DESC_MAGIC;

/// Program descriptor emitted by `beamc_driver::append_entry_glue` (all addresses absolute).
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct ProgramDesc {
    pub magic: u64,
    pub text_len: u64,
    pub code_start: usize,
    pub atom_table: usize,
    pub export_table: usize,
    pub record_table: usize,
    pub stackmap_table: usize,
    pub pcln_table: usize,
    pub on_load_table: usize,
    pub prim_table: usize,
    pub literals: usize,
    pub xret: usize,
    pub entry: usize,
    /// 0: `mod:fun()`; 1: `mod:fun(Argv)` (argv strings as charlists).
    pub entry_arity: u64,
}

// The driver emits this descriptor as fourteen consecutive 64-bit words.
const _: () = {
    assert!(size_of::<ProgramDesc>() == 112);
    assert!(offset_of!(ProgramDesc, magic) == 0);
    assert!(offset_of!(ProgramDesc, text_len) == 8);
    assert!(offset_of!(ProgramDesc, code_start) == 16);
    assert!(offset_of!(ProgramDesc, atom_table) == 24);
    assert!(offset_of!(ProgramDesc, export_table) == 32);
    assert!(offset_of!(ProgramDesc, record_table) == 40);
    assert!(offset_of!(ProgramDesc, stackmap_table) == 48);
    assert!(offset_of!(ProgramDesc, pcln_table) == 56);
    assert!(offset_of!(ProgramDesc, on_load_table) == 64);
    assert!(offset_of!(ProgramDesc, prim_table) == 72);
    assert!(offset_of!(ProgramDesc, literals) == 80);
    assert!(offset_of!(ProgramDesc, xret) == 88);
    assert!(offset_of!(ProgramDesc, entry) == 96);
    assert!(offset_of!(ProgramDesc, entry_arity) == 104);

    assert!(size_of::<FunEntry>() == 40);
    assert!(offset_of!(FunEntry, code) == 0);
    assert!(offset_of!(FunEntry, module) == 8);
    assert!(offset_of!(FunEntry, name) == 16);
    assert!(offset_of!(FunEntry, arity) == 24);
    assert!(offset_of!(FunEntry, num_free) == 28);
    assert!(offset_of!(FunEntry, index) == 32);
    assert!(offset_of!(FunEntry, uniq) == 36);
};

/// A registered program (what the runtime needs after startup).
#[derive(Debug, Clone)]
pub struct Program {
    pub desc: ProgramDesc,
    pub on_load: Vec<OnLoad>,
    pub otp_boot: bool,
    modules: Cow<'static, [u32]>,
    code_exports: Option<CodeExports>,
    absolute_exports: &'static [ExportTableEntry],
    reflection: Option<ReflectionTable>,
}

#[derive(Debug, Clone, Copy)]
struct ReflectionTable {
    entries: &'static [ModuleReflectionEntry],
    data: &'static [u8],
    local_funs: &'static [LocalFunEntry],
}

pub(crate) struct ModuleReflection {
    pub attributes: &'static [u8],
    pub compile: &'static [u8],
    pub md5: &'static [u8; 16],
}

#[derive(Debug, Clone, Copy)]
pub struct OnLoad {
    pub module: Option<u32>,
    pub entry: usize,
    pub digest: Option<[u8; ON_LOAD_DIGEST_LEN]>,
}

static PROGRAM: RwLock<Option<Program>> = RwLock::new(None);
type RecordDeclaration = (&'static record::RecordDesc, Vec<Option<Eterm>>);
type Records = HashMap<(u64, u64), RecordDeclaration>;
static RECORD_DECLARATIONS: RwLock<Option<Records>> = RwLock::new(None);

unsafe fn rd32(p: usize) -> u32 {
    core::ptr::read_unaligned(p as *const u32)
}
unsafe fn rd64(p: usize) -> u64 {
    core::ptr::read_unaligned(p as *const u64)
}

/// Error from [`register`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterError(pub String);

// All executable table headers start at 8-byte boundaries. The wire records have
// only integer fields and the supported targets are little-endian.
unsafe fn table<T: 'static>(addr: usize) -> (&'static [T], usize, *const u8) {
    let header = &*(addr as *const TableHeader);
    let entries = (addr as *const TableHeader).add(1).cast::<T>();
    (
        core::slice::from_raw_parts(entries, header.count as usize),
        header.extra as usize,
        entries.add(header.count as usize).cast::<u8>(),
    )
}

unsafe fn atom_bytes<'a>(
    entries: &'a [AtomTableEntry],
    blob: *const u8,
) -> impl ExactSizeIterator<Item = &'a [u8]> + 'a {
    entries.iter().map(move |entry| {
        core::slice::from_raw_parts(blob.add(entry.offset as usize), entry.len as usize)
    })
}

/// Reads the atom names of `beamc_atom_table`.
///
/// # Safety
/// `t` must point to a well-formed atom table.
pub unsafe fn read_atoms(t: usize) -> Vec<String> {
    let n = rd32(t + offset_of!(TableHeader, count)) as usize;
    let entries = t + size_of::<TableHeader>();
    let blob = entries + size_of::<AtomTableEntry>() * n;
    (0..n)
        .map(|i| {
            let entry = entries + size_of::<AtomTableEntry>() * i;
            let off = rd32(entry + offset_of!(AtomTableEntry, offset)) as usize;
            let len = rd32(entry + offset_of!(AtomTableEntry, len)) as usize;
            let s = core::slice::from_raw_parts((blob + off) as *const u8, len);
            String::from_utf8_lossy(s).into_owned()
        })
        .collect()
}

/// Registers every table of a compiled program. Must run before any runtime-internal atom
/// is interned (it is the first thing `beamrt_entry_main` does).
///
/// # Safety
/// `d` must describe well-formed tables emitted by `beamc_core::encode` for this
/// executable. Their aligned, immutable storage must live for the rest of the process.
pub unsafe fn register(d: &ProgramDesc) -> Result<Program, RegisterError> {
    if d.magic != PROGRAM_DESC_MAGIC {
        return Err(RegisterError("bad beamc_program_desc magic".into()));
    }
    // 1. Atoms: program ids are global ids.
    let (atoms, _, strings) = table::<AtomTableEntry>(d.atom_table);
    // The encoder writes atom names from Rust Strings.
    let names = atom_bytes(atoms, strings).map(|bytes| core::str::from_utf8_unchecked(bytes));
    atom::register_static_program_atoms(names).map_err(RegisterError)?;

    // 2. Literal storage: both areas retain native terms for the life of the program.
    let record_header = &*(d.record_table as *const TableHeader);
    let split_literals = record_header.extra == LITERAL_OFFSET_TABLE;
    let literal_ro_base = if split_literals {
        let areas = &*(d.literals as *const LiteralAreaHeader);
        if areas.ro_len != 0 {
            heap::register_literal_area(areas.ro_base as usize, areas.ro_len as usize);
        }
        let header_size = size_of::<LiteralAreaHeader>();
        if areas.relro_len as usize > header_size {
            heap::register_literal_area(
                d.literals + header_size,
                areas.relro_len as usize - header_size,
            );
        }
        areas.ro_base
    } else {
        if d.record_table > d.literals {
            heap::register_literal_area(d.literals, d.record_table - d.literals);
        }
        0
    };
    // 3. Exports: borrow the sorted relative table, or index an older absolute table.
    let export_header = &*(d.export_table as *const TableHeader);
    let reflection = if export_header.extra & CODE_EXPORT_REFLECTION != 0 {
        let flags = CODE_EXPORT_REFLECTION | CODE_EXPORT_LOCAL_FUNS;
        let offset = (export_header.extra & !flags) as usize;
        let (entries, len, data) = table(d.export_table + offset);
        let local_funs = if export_header.extra & CODE_EXPORT_LOCAL_FUNS != 0 {
            let start = (data as usize + len).next_multiple_of(8);
            table::<LocalFunEntry>(start).0
        } else {
            &[][..]
        };
        Some(ReflectionTable {
            entries,
            data: core::slice::from_raw_parts(data, len),
            local_funs,
        })
    } else {
        None
    };
    let (code_exports, absolute_exports) = if export_header.extra == CODE_OFFSET_TABLE
        || reflection.is_some() {
        let (entries, _, _) = table::<CodeExportEntry>(d.export_table);
        let code = CodeExports {
            base: d.code_start,
            entries,
        };
        crate::exports::register_program_exports(code);
        (Some(code), &[][..])
    } else {
        let (entries, _, _) = table::<ExportTableEntry>(d.export_table);
        crate::exports::register_absolute_exports(entries);
        (None, entries)
    };
    // 4. Code module: stack maps, line info and the compact module inventory.
    let (stack_maps, root_count, root_data) = table::<StackMapTableEntry>(d.stackmap_table);
    let roots = core::slice::from_raw_parts(root_data.cast::<StackMapTableRoot>(), root_count);
    let header = &*(d.pcln_table as *const TableHeader);
    let (pcln, modules) = if header.extra & COMPACT_PCLN != 0 {
        let index = (d.pcln_table as *const TableHeader)
            .add(1)
            .cast::<PclnIndexHeader>();
        let lines =
            core::slice::from_raw_parts(index.add(1).cast::<PclnLine>(), header.count as usize);
        let functions = core::slice::from_raw_parts(
            lines.as_ptr().add(lines.len()).cast::<PclnFunction>(),
            (*index).function_count as usize,
        );
        let parents = core::slice::from_raw_parts(
            functions.as_ptr().add(functions.len()).cast::<PclnParent>(),
            (*index).parent_count as usize,
        );
        let modules = core::slice::from_raw_parts(
            parents.as_ptr().add(parents.len()).cast::<u32>(),
            (header.extra & !COMPACT_PCLN) as usize,
        );
        (
            gc::PclnTable::Compact {
                lines,
                functions,
                parents,
            },
            Cow::Borrowed(modules),
        )
    } else {
        let (rows, module_count, module_data) = table::<PclnTableEntry>(d.pcln_table);
        let modules = if module_count == 0 {
            // Older objects omit the module inventory.
            let unique: BTreeSet<_> = rows
                .iter()
                .map(|line| line.mod_atom)
                .chain(
                    absolute_exports
                        .iter()
                        .filter(|e| e.xentry != 0)
                        .map(|e| e.mod_atom),
                )
                .collect();
            Cow::Owned(unique.into_iter().collect())
        } else {
            Cow::Borrowed(core::slice::from_raw_parts(
                module_data.cast::<u32>(),
                module_count,
            ))
        };
        (gc::PclnTable::Flat(rows), modules)
    };
    gc::register_static_code_module(d.code_start, d.text_len as usize, stack_maps, roots, pcln);

    // 5. Native record definitions + defaults.
    let rt = d.record_table;
    let rn = record_header.count as usize;
    let entries = rt + size_of::<TableHeader>();
    let fields_base = entries + size_of::<RecordTableEntry>() * rn;
    let mut declarations = Records::new();
    for i in 0..rn {
        let e = entries + size_of::<RecordTableEntry>() * i;
        let m = rd32(e + offset_of!(RecordTableEntry, mod_atom));
        let name = rd32(e + offset_of!(RecordTableEntry, name_atom));
        let exported = rd32(e + offset_of!(RecordTableEntry, exported)) != 0;
        let nf = rd32(e + offset_of!(RecordTableEntry, field_count)) as usize;
        let first = rd32(e + offset_of!(RecordTableEntry, first_field)) as usize;
        let mut fields = Vec::with_capacity(nf);
        let mut defs = Vec::with_capacity(nf);
        for k in 0..nf {
            let f = fields_base + size_of::<RecordTableField>() * (first + k);
            fields.push(Eterm::from_atom(rd32(
                f + offset_of!(RecordTableField, atom),
            )));
            let kind = rd32(f + offset_of!(RecordTableField, has_default));
            let value = rd64(f + offset_of!(RecordTableField, default));
            let default = match kind {
                0 => None,
                RECORD_DEFAULT_RELRO if split_literals => Some(Eterm(d.literals as u64 + value)),
                RECORD_DEFAULT_RODATA if split_literals => Some(Eterm(literal_ro_base + value)),
                _ => Some(Eterm(value)),
            };
            defs.push(default);
        }
        let (me, ne) = (Eterm::from_atom(m), Eterm::from_atom(name));
        let id = record::register(me, ne, exported, &fields);
        let desc = record::desc(id).expect("record descriptor registered");
        declarations.insert((me.0, ne.0), (desc, defs));
    }
    *RECORD_DECLARATIONS
        .write()
        .unwrap_or_else(|e| e.into_inner()) = Some(declarations);
    // 6. Primitive descriptors, `beamc_xret`.
    crate::prim::set_prim_table(d.prim_table);
    crate::exports::set_xret(d.xret);
    // 7. on_load functions.
    let on = d.on_load_table;
    let on_load_format = (*(on as *const TableHeader)).extra;
    let otp_boot = on_load_format == ON_LOAD_OTP_BOOT_TABLE;
    let on_load = match on_load_format {
        ON_LOAD_MODULE_TABLE | ON_LOAD_OTP_BOOT_TABLE => {
            let (entries, _, extra) = table::<OnLoadEntry>(on);
            entries
                .iter()
                .enumerate()
                .map(|(i, row)| OnLoad {
                    module: Some(row.mod_atom),
                    entry: d.code_start + row.xentry as usize,
                    digest: otp_boot.then(|| {
                        *(extra.add(i * ON_LOAD_DIGEST_LEN) as *const [u8; ON_LOAD_DIGEST_LEN])
                    }),
                })
                .collect()
        }
        CODE_OFFSET_TABLE => {
            let (offsets, _, _) = table::<u32>(on);
            offsets
                .iter()
                .map(|&off| OnLoad {
                    module: None,
                    entry: d.code_start + off as usize,
                    digest: None,
                })
                .collect()
        }
        _ => {
            let (addresses, _, _) = table::<u64>(on);
            addresses
                .iter()
                .map(|&addr| OnLoad {
                    module: None,
                    entry: addr as usize,
                    digest: None,
                })
                .collect()
        }
    };
    let prog = Program {
        desc: *d,
        on_load,
        otp_boot,
        modules,
        code_exports,
        absolute_exports,
        reflection,
    };
    *PROGRAM.write().unwrap_or_else(|e| e.into_inner()) = Some(prog.clone());
    Ok(prog)
}

/// The definition and its defaults from the linked module. ETF and
/// records:create/4 can intern different shapes with the same qualified name.
pub(crate) fn record_declaration(module: Eterm, name: Eterm) -> Option<RecordDeclaration> {
    RECORD_DECLARATIONS
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()?
        .get(&(module.0, name.0))
        .cloned()
}

/// `(module, function)` atoms naming the code at `addr` for fun descriptors: the export
/// whose x-entry it is, else the module whose code contains it.
pub fn fun_owner(addr: usize) -> (Eterm, Eterm) {
    if let Some(p) = PROGRAM.read().unwrap_or_else(|e| e.into_inner()).as_ref() {
        let owner = p
            .code_exports
            .and_then(|code| code.owner(addr))
            .or_else(|| {
                p.absolute_exports
                    .iter()
                    .find(|e| e.xentry != 0 && e.xentry as usize == addr)
                    .map(|e| (e.mod_atom, e.fun_atom))
            });
        if let Some((module, function)) = owner {
            return (Eterm::from_atom(module), Eterm::from_atom(function));
        }
    }
    let frames = gc::symbolize(&[addr + 1]);
    match frames.first() {
        Some(f) => (Eterm::from_atom(f.module), crate::atom!("-fun-")),
        None => (Eterm::from_atom(abi::ATOM_UNDEFINED), crate::atom!("-fun-")),
    }
}

/// Look up the original identity of a closure by its exact x-entry.
pub(crate) fn local_fun(code: usize, nfree: u32) -> Option<&'static LocalFunEntry> {
    let guard = PROGRAM.read().unwrap_or_else(|e| e.into_inner());
    let program = guard.as_ref()?;
    let offset = u32::try_from(code.checked_sub(program.desc.code_start)?).ok()?;
    let rows = program.reflection?.local_funs;
    let index = rows
        .binary_search_by_key(&(offset, nfree), LocalFunEntry::key)
        .ok()?;
    rows.get(index)
}

/// Module atom of the compiled code at return address `pc` (e.g. `ctx.saved_pc` of the
/// caller of a BIF such as `erlang:load_nif/2`).
pub fn module_at(pc: usize) -> Option<Eterm> {
    gc::symbolize(&[pc])
        .last()
        .map(|f| Eterm::from_atom(f.module))
}

/// Whether module atom `m` names a module in the registered AOT program.
pub fn has_module(m: u32) -> bool {
    PROGRAM
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .is_some_and(|p| p.modules.binary_search(&m).is_ok())
}

/// Module atoms, including any modules with code and no public exports.
pub(crate) fn modules() -> Vec<u32> {
    PROGRAM
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .map_or_else(Vec::new, |program| program.modules.to_vec())
}

/// Borrow a linked module's immutable metadata without copying or decoding ETF.
pub(crate) fn module_reflection(module: u32) -> Option<ModuleReflection> {
    let table = PROGRAM
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()?
        .reflection?;
    let index = table
        .entries
        .binary_search_by_key(&module, |entry| entry.mod_atom)
        .ok()?;
    let entry = &table.entries[index];
    let start = entry.offset as usize;
    let compile = start + entry.attributes_len as usize;
    let end = compile + entry.compile_len as usize;
    Some(ModuleReflection {
        attributes: table.data.get(start..compile)?,
        compile: table.data.get(compile..end)?,
        md5: &entry.md5,
    })
}

pub(crate) fn module_exports(module: u32) -> Vec<(u32, u32)> {
    let guard = PROGRAM.read().unwrap_or_else(|e| e.into_inner());
    let Some(program) = guard.as_ref() else {
        return Vec::new();
    };
    if let Some(code) = program.code_exports {
        let first = code
            .entries
            .partition_point(|entry| entry.mod_atom < module);
        return code.entries[first..]
            .iter()
            .take_while(|entry| entry.mod_atom == module)
            .map(|entry| (entry.fun_atom, entry.arity))
            .collect();
    }
    program
        .absolute_exports
        .iter()
        .filter(|entry| entry.mod_atom == module)
        .map(|entry| (entry.fun_atom, entry.arity))
        .collect()
}

/// The registered program, if any.
pub fn current() -> Option<Program> {
    PROGRAM.read().unwrap_or_else(|e| e.into_inner()).clone()
}

// ------------------------------------------------------------------------------------------
// Closure (`FunEntry`) registry for ETF (`NEW_FUN_EXT`) encode / decode roundtrips
// ------------------------------------------------------------------------------------------

/// Lookup key matching ETF `NEW_FUN_EXT` metadata: `(module_atom, arity, num_free, index, uniq16)`.
type FunLookupKey = (u64, u32, u32, u32, [u8; 16]);

#[derive(Default)]
struct FunRegistry {
    by_key: HashMap<FunLookupKey, &'static FunEntry>,
    uniq_by_ptr: HashMap<usize, [u8; 16]>,
}

static FUN_REGISTRY: RwLock<Option<FunRegistry>> = RwLock::new(None);

/// Registers a live [`FunEntry`] for ETF decode lookup and returns its deterministic 16-byte
/// `NEW_FUN_EXT` `uniq` fingerprint.
///
/// Local compiled funs get a fingerprint bound to `(uniq, index, code)` so `binary_to_term`
/// recovers the exact compiled `FunEntry` (including its executable `code` pointer). Remote
/// funs previously decoded via [`resolve_fun_entry`] preserve their original wire `uniq`.
pub fn register_fun_entry(fe: &'static FunEntry) -> [u8; 16] {
    let ptr = fe as *const FunEntry as usize;
    {
        let g = FUN_REGISTRY.read().unwrap_or_else(|e| e.into_inner());
        if let Some(reg) = g.as_ref() {
            if let Some(&u) = reg.uniq_by_ptr.get(&ptr) {
                return u;
            }
        }
    }
    let mut uniq = [0u8; 16];
    uniq[0..4].copy_from_slice(&fe.uniq.to_be_bytes());
    uniq[4..8].copy_from_slice(&fe.index.to_be_bytes());
    uniq[8..16].copy_from_slice(&(fe.code as u64).to_be_bytes());
    let key: FunLookupKey = (fe.module, fe.arity, fe.num_free, fe.index, uniq);
    let mut g = FUN_REGISTRY.write().unwrap_or_else(|e| e.into_inner());
    let reg = g.get_or_insert_with(FunRegistry::default);
    reg.uniq_by_ptr.insert(ptr, uniq);
    reg.by_key.entry(key).or_insert(fe);
    uniq
}

/// Resolves ETF `NEW_FUN_EXT` metadata to a valid `&'static FunEntry`:
/// - Returns the exact local compiled `FunEntry` if one was registered with matching metadata.
/// - Otherwise interns a safe remote descriptor (`code = 0`, never an invalid pointer) so
///   `HDR_FUN` always satisfies the canonical runtime invariant `[0] = *const FunEntry`.
pub fn resolve_fun_entry(
    module: Eterm,
    arity: u32,
    num_free: u32,
    index: u32,
    old_uniq: u32,
    uniq: [u8; 16],
) -> &'static FunEntry {
    let key: FunLookupKey = (module.0, arity, num_free, index, uniq);
    {
        let g = FUN_REGISTRY.read().unwrap_or_else(|e| e.into_inner());
        if let Some(reg) = g.as_ref() {
            if let Some(&fe) = reg.by_key.get(&key) {
                return fe;
            }
        }
    }
    let mut g = FUN_REGISTRY.write().unwrap_or_else(|e| e.into_inner());
    let reg = g.get_or_insert_with(FunRegistry::default);
    if let Some(&fe) = reg.by_key.get(&key) {
        return fe;
    }
    let fe: &'static FunEntry = Box::leak(Box::new(FunEntry {
        code: 0,
        module: module.0,
        name: crate::atom!("-remote_fun-").0,
        arity,
        num_free,
        index,
        uniq: old_uniq,
    }));
    let ptr = fe as *const FunEntry as usize;
    reg.by_key.insert(key, fe);
    reg.uniq_by_ptr.insert(ptr, uniq);
    fe
}
