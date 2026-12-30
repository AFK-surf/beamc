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

use crate::abi_slot::{self, AbiUsize};
use crate::exports::{CodeExportRows, CodeExports};
use crate::term::{Eterm, FunEntry};
use crate::{atom, gc, record};
use beamc_core::abi_names::tables::{
    BootArgEntry, BundleDesc, EmbeddedAppEntry, EmbeddedFileEntry, IslandEntry, StaticNifEntry, BUNDLE_VERSION,
    PROGRAM_DESC_FLAG_BUNDLE, PROGRAM_DESC_FLAG_CERTIFIED,
};
use beamc_core::abi;
use beamc_core::abi_names::tables::{
    AtomTableEntry, CodeExportEntry, CompactExportEntry, CompactExportHeader, CompactExportModule,
    ExportTableEntry, LocalFunEntry, ModuleReflectionEntry, OnLoadEntry,
    RecordTableEntry, RecordTableField, TableHeader, CODE_EXPORT_COMPACT_ENTRIES,
    CODE_EXPORT_FLAGS, CODE_EXPORT_LOCAL_FUNS, CODE_EXPORT_PACKED_REFLECTION,
    CODE_EXPORT_REFLECTION, CODE_OFFSET_TABLE, COMPACT_EXPORT_DEFLATED_ENTRIES,
    ON_LOAD_DIGEST_LEN, ON_LOAD_MODULE_TABLE, ON_LOAD_OTP_BOOT_TABLE,
    PACKED_ATOMS, PACKED_ATOMS_DEFLATED_DIR, RECORD_DEFAULT_RELRO, RECORD_DEFAULT_RODATA,
};
#[cfg(not(target_arch = "wasm32"))]
use beamc_core::abi_names::tables::PclnTableEntry;
use core::mem::{offset_of, size_of};
use std::borrow::Cow;
use std::cell::OnceCell;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::sync::RwLock;

mod literals;
mod packed_atoms;
mod reflection;
#[cfg(target_arch = "wasm32")]
mod wasm;
#[cfg(target_arch = "wasm32")]
pub(crate) use wasm::{site_desc, site_roots, xentry_at, xentry_ordinal};
use reflection::{ReflectionBytes, ReflectionData};

pub use beamc_core::abi_names::PROGRAM_DESC_MAGIC;

/// Program descriptor emitted by the linker glue. On Wasm the code fields
/// use the table convention documented in [`beamc_wasm_abi::SYM_XENTRY_TABLE`].
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct ProgramDesc {
    pub magic: u64,
    pub text_len: u64,
    pub code_start: AbiUsize,
    pub atom_table: AbiUsize,
    pub export_table: AbiUsize,
    pub record_table: AbiUsize,
    pub stackmap_table: AbiUsize,
    pub pcln_table: AbiUsize,
    pub on_load_table: AbiUsize,
    pub prim_table: AbiUsize,
    pub literals: AbiUsize,
    pub xret: AbiUsize,
    pub entry: AbiUsize,
    /// 0: `mod:fun()`; 1: `mod:fun(Argv)` (argv strings as charlists).
    pub entry_arity: u64,
}

impl ProgramDesc {
    pub(crate) fn code_start(&self) -> usize { abi_slot::unpack(&self.code_start) }

    pub(crate) fn atom_table(&self) -> usize { abi_slot::unpack(&self.atom_table) }

    pub(crate) fn export_table(&self) -> usize { abi_slot::unpack(&self.export_table) }

    pub(crate) fn record_table(&self) -> usize { abi_slot::unpack(&self.record_table) }

    pub(crate) fn stackmap_table(&self) -> usize { abi_slot::unpack(&self.stackmap_table) }

    pub(crate) fn pcln_table(&self) -> usize { abi_slot::unpack(&self.pcln_table) }

    pub(crate) fn on_load_table(&self) -> usize { abi_slot::unpack(&self.on_load_table) }

    pub(crate) fn prim_table(&self) -> usize { abi_slot::unpack(&self.prim_table) }

    pub(crate) fn literals(&self) -> usize { abi_slot::unpack(&self.literals) }

    pub(crate) fn xret(&self) -> usize { abi_slot::unpack(&self.xret) }

    pub(crate) fn entry(&self) -> usize { abi_slot::unpack(&self.entry) }
}

/// Links the BIF families the descriptor lists and returns it with
/// [`PROGRAM_DESC_FLAG_BIF_FAMILIES`] cleared. A descriptor without the flag comes from a
/// `beamc` older than this runtime: it is rejected rather than run without the NIF and BIF families
/// its program may call (linking every family here instead would make every executable
/// keep them all, this function being on every executable's startup path).
///
/// # Safety
/// `d` must be a descriptor emitted by `beamc_driver::append_entry_glue`: with the flag, a
/// fifteenth word follows it, the address of a `beamc_bif_families` table (`u64` count,
/// then that many addresses of [`crate::bif::BifFamily`] statics); with
/// `PROGRAM_DESC_FLAG_BUNDLE`, a sixteenth is the address of the program's `BundleDesc`,
/// which is installed here too and the flag cleared.
pub unsafe fn link_bif_families(d: *const ProgramDesc) -> Result<ProgramDesc, RegisterError> {
    use beamc_core::abi_names::PROGRAM_DESC_FLAG_BIF_FAMILIES;
    let mut desc = *d;
    if desc.magic & PROGRAM_DESC_FLAG_BIF_FAMILIES == 0 {
        return Err(RegisterError(
            "beamc_program_desc has an incompatible runtime family table version: \
             recompile with the beamc for this runtime"
                .into(),
        ));
    }
    desc.magic &= !PROGRAM_DESC_FLAG_BIF_FAMILIES;
    let trailing = d.add(1).cast::<u64>();
    let table = *trailing as usize as *const u64;
    let count = *table as usize;
    let addresses = core::slice::from_raw_parts(table.add(1), count);
    // Before the families are linked and the BIF index is (re)built: the index of a
    // certified image is built gated (R-RT-BIF-GATE).
    if desc.magic & PROGRAM_DESC_FLAG_CERTIFIED != 0 {
        desc.magic &= !PROGRAM_DESC_FLAG_CERTIFIED;
        crate::certified::enable();
    }
    crate::bif::link_bif_families_iter(
        addresses.iter().map(|&address| &*(address as usize as *const crate::bif::BifFamily)),
    );
    if desc.magic & PROGRAM_DESC_FLAG_BUNDLE != 0 {
        desc.magic &= !PROGRAM_DESC_FLAG_BUNDLE;
        // The word after the family table's address.
        let bundle = *trailing.add(1) as usize as *const BundleDesc;
        install_bundle(&*bundle)?;
    }
    Ok(desc)
}

/// Makes known what the executable carries besides compiled code: its static NIF libraries
/// to `erlang:load_nif/2` (none is initialized here), its applications to the code server,
/// its read-only files to `prim_file`, its boot arguments to the entry and the modules of its
/// Islands to the resolver of names ([`island_of`]).
///
/// # Safety
/// `bundle` must be the `BundleDesc` `beamc_driver` emitted: its addresses point to that
/// many records and name bytes (UTF-8), all of which live as long as the program.
unsafe fn install_bundle(bundle: &'static BundleDesc) -> Result<(), RegisterError> {
    if bundle.version != BUNDLE_VERSION {
        return Err(RegisterError(format!(
            "beamc_bundle has version {}, this runtime reads version {BUNDLE_VERSION}: \
             recompile with the beamc for this runtime",
            bundle.version
        )));
    }
    unsafe fn records<T>(address: u64, len: u64) -> &'static [T] {
        if len == 0 {
            return &[];
        }
        core::slice::from_raw_parts(address as usize as *const T, len as usize)
    }
    unsafe fn name(address: u64, len: u64) -> &'static str {
        core::str::from_utf8_unchecked(records::<u8>(address, len))
    }
    let nifs: &[StaticNifEntry] = records(bundle.static_nifs, bundle.static_nifs_len);
    crate::nif::link_static_nifs(nifs.iter().map(|nif| {
        let init = core::mem::transmute::<usize, crate::nif::NifInitFn>(nif.init as usize);
        (name(nif.name, nif.name_len), init)
    }));
    let apps: &[EmbeddedAppEntry] = records(bundle.apps, bundle.apps_len);
    crate::code_reg::set_embedded_apps(apps.iter().map(|app| name(app.name, app.name_len)));
    let files: &[EmbeddedFileEntry] = records(bundle.files, bundle.files_len);
    crate::code_reg::set_embedded_files(files.iter().map(|file| {
        let data: &'static [u8] = records(file.data, file.data_len);
        (name(file.path, file.path_len), data)
    }));
    let boot_args: &[BootArgEntry] = records(bundle.boot_args, bundle.boot_args_len);
    crate::bif_apps::set_boot_args(boot_args.iter().map(|arg| name(arg.arg, arg.arg_len)));
    *ISLANDS.write().unwrap_or_else(|e| e.into_inner()) = records(bundle.islands, bundle.islands_len);
    Ok(())
}

/// The modules of the program that are an Island's.
static ISLANDS: RwLock<&[IslandEntry]> = RwLock::new(&[]);

/// The number of the Island module atom `module` is of; 0: it is the Mainland's.
pub(crate) fn island_of(module: u32) -> u32 {
    let islands = *ISLANDS.read().unwrap_or_else(|e| e.into_inner());
    islands.binary_search_by_key(&module, |row| row.mod_atom).map_or(0, |i| islands[i].island)
}

/// Whether the processes of the current scope run module atom `module`: the Mainland's modules are
/// everyone's, an Island's are for the scopes that were started for it.
pub(crate) fn is_callable(module: u32) -> bool {
    is_open(island_of(module))
}

/// The same for the modules of an Island, or of the Mainland (0).
#[inline]
pub(crate) fn is_open(island: u32) -> bool {
    island == 0 || island == crate::scope::current().runs
}

/// Marks modules as Islands' for a test.
#[cfg(test)]
pub(crate) fn mark_islands(marks: &[(Eterm, u32)]) {
    let mut islands: Vec<_> = marks.iter().map(|&(module, island)| IslandEntry { mod_atom: module.atom_id(), island }).collect();
    islands.sort_unstable_by_key(|row| row.mod_atom);
    *ISLANDS.write().unwrap_or_else(|e| e.into_inner()) = islands.leak();
}

// `link_bif_families` handles and clears each feature flag of the magic by name: a flag
// added to the mask must be handled there too, or its descriptor is refused as an
// unknown version.
const _: () = {
    use beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_MASK;
    use beamc_core::abi_names::PROGRAM_DESC_FLAG_BIF_FAMILIES;
    assert!(
        PROGRAM_DESC_FLAG_MASK
            == PROGRAM_DESC_FLAG_BIF_FAMILIES | PROGRAM_DESC_FLAG_BUNDLE | PROGRAM_DESC_FLAG_CERTIFIED
    );
};

// The driver emits this descriptor as fourteen consecutive 64-bit words, followed by the
// `beamc_bif_families` address and, with `PROGRAM_DESC_FLAG_BUNDLE`, the `BundleDesc`
// address (see `link_bif_families`).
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
    assert!(size_of::<AbiUsize>() == 8);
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
    data: ReflectionData,
    local_funs: &'static [LocalFunEntry],
}

pub(crate) struct ModuleReflection {
    entry: &'static ModuleReflectionEntry,
    source: ReflectionData,
    etf: OnceCell<Option<ReflectionBytes>>,
}

impl ModuleReflection {
    pub(crate) fn md5(&self) -> &'static [u8; 16] {
        &self.entry.md5
    }

    pub(crate) fn attributes(&self) -> Option<&[u8]> {
        self.etf()?.get(..self.entry.attributes_len as usize)
    }

    pub(crate) fn compile(&self) -> Option<&[u8]> {
        self.etf()?.get(self.entry.attributes_len as usize..)
    }

    fn etf(&self) -> Option<&[u8]> {
        self.etf.get_or_init(|| crate::account::allocations::shared(|| {
            let start = self.entry.offset as usize;
            let length = self.entry.attributes_len as usize + self.entry.compile_len as usize;
            self.source.range(start..start.checked_add(length)?)
        })).as_ref().map(ReflectionBytes::as_slice)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct OnLoad {
    pub module: Option<u32>,
    pub entry: usize,
    pub digest: Option<[u8; ON_LOAD_DIGEST_LEN]>,
}

static PROGRAM: RwLock<Option<Program>> = RwLock::new(None);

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
    if matches!(
        rd32(t + offset_of!(TableHeader, extra)),
        PACKED_ATOMS | PACKED_ATOMS_DEFLATED_DIR
    ) {
        let packed = packed_atoms::PackedAtoms::from_raw(t, usize::MAX).expect("well-formed atom table");
        return packed.names().map(str::to_owned).collect();
    }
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

/// The descriptor's export pointer and reflection displacement bound these read-only rows.
unsafe fn compact_export_rows(addr: usize, table: &TableHeader) -> Option<CodeExportRows> {
    let count = table.count as usize;
    let offset = (table.extra & !CODE_EXPORT_FLAGS) as usize;
    let header_len = size_of::<TableHeader>() + size_of::<CompactExportHeader>();
    if offset < header_len || count == 0 {
        return None;
    }
    let header = &*((addr + size_of::<TableHeader>()) as *const CompactExportHeader);
    let module_count = header.module_count as usize;
    let deflated = header.reserved == COMPACT_EXPORT_DEFLATED_ENTRIES;
    if (!deflated && header.reserved != 0) || module_count == 0 || module_count > count {
        return None;
    }
    let entries_at =
        header_len.checked_add(module_count.checked_mul(size_of::<CompactExportModule>())?)?;
    if entries_at > offset {
        return None;
    }
    let modules = core::slice::from_raw_parts(
        (addr + header_len) as *const CompactExportModule,
        module_count,
    );
    if modules[0].first != 0
        || modules[module_count - 1].first >= table.count
        || modules
            .windows(2)
            .any(|pair| pair[0].mod_atom >= pair[1].mod_atom || pair[0].first >= pair[1].first)
    {
        return None;
    }
    if deflated {
        let compressed = core::slice::from_raw_parts((addr + entries_at) as *const u8, offset - entries_at);
        let lb = crate::lazy_blocks::LazyBlocks::from_prefixed(compressed)?;
        return Some(CodeExportRows::CompactPacked {
            modules,
            entries: Box::leak(Box::new(lb)),
            total_entries: count,
        });
    }
    let end = entries_at.checked_add(count.checked_mul(size_of::<CompactExportEntry>())?)?;
    if end > offset {
        return None;
    }
    let entries =
        core::slice::from_raw_parts((addr + entries_at) as *const CompactExportEntry, count);
    Some(CodeExportRows::Compact { modules, entries })
}

/// Registers every table of a compiled program. Must run before any runtime-internal atom
/// is interned (it is the first thing `beamrt_entry_main` does).
///
/// # Safety
/// `d` must describe well-formed tables emitted by `beamc_core::encode` for this
/// executable. The aligned sections must live for the rest of the process. Any packed
/// literal destination must be writable and unused until this function publishes it.
pub unsafe fn register(d: &ProgramDesc) -> Result<Program, RegisterError> {
    // The table forms a descriptor version selects: one definition, shared with the
    // compiler's object check (`beamc_core::abi_names::desc_mode`).
    let Some(mode) = beamc_core::abi_names::desc_mode::desc_mode(d.magic) else {
        return Err(RegisterError("bad beamc_program_desc magic".into()));
    };
    let compact_metadata = mode.compact_metadata;
    let packed_startup = mode.packed_startup;
    #[cfg(not(target_arch = "wasm32"))]
    let native_code = read_native_code(d, &mode)?;
    #[cfg(target_arch = "wasm32")]
    let modules = Cow::Borrowed(wasm::register(d)?);
    // 1. Atoms: program ids are global ids.
    let atom_extra = rd32(d.atom_table() + offset_of!(TableHeader, extra));
    if packed_startup && (atom_extra == PACKED_ATOMS || atom_extra == PACKED_ATOMS_DEFLATED_DIR) {
        packed_atoms::register(d)?;
    } else {
        let (atoms, _, strings) = table::<AtomTableEntry>(d.atom_table());
        // The encoder writes atom names from Rust Strings.
        let names = atom_bytes(atoms, strings).map(|bytes| core::str::from_utf8_unchecked(bytes));
        atom::register_static_program_atoms(names).map_err(RegisterError)?;
    }

    // 2. Publish native literal storage before any compiled entry point can run.
    let record_header = &*(d.record_table() as *const TableHeader);
    let literals = literals::register(d, record_header.extra, compact_metadata)?;
    // 3. Exports: borrow the sorted relative table, or index an older absolute table.
    let export_header = &*(d.export_table() as *const TableHeader);
    let compact_exports = export_header.extra & CODE_EXPORT_COMPACT_ENTRIES != 0;
    let reflected_exports = export_header.extra & CODE_EXPORT_REFLECTION != 0;
    let compact_rows = if compact_exports {
        if !compact_metadata || !reflected_exports {
            return Err(RegisterError(
                "compact exports require a compact metadata descriptor".into(),
            ));
        }
        Some(
            compact_export_rows(d.export_table(), export_header)
                .ok_or_else(|| RegisterError("invalid compact export directory".into()))?,
        )
    } else {
        None
    };
    let reflection = if reflected_exports {
        let packed = export_header.extra & CODE_EXPORT_PACKED_REFLECTION != 0;
        if packed && !packed_startup {
            return Err(RegisterError("packed reflection requires a packed startup descriptor".into()));
        }
        let offset = (export_header.extra & !CODE_EXPORT_FLAGS) as usize;
        let (entries, len, data) = table(d.export_table() + offset);
        let local_funs = if export_header.extra & CODE_EXPORT_LOCAL_FUNS != 0 {
            let start = (data as usize + len).next_multiple_of(8);
            table::<LocalFunEntry>(start).0
        } else {
            &[][..]
        };
        let bytes = core::slice::from_raw_parts(data, len);
        let data = if packed {
            ReflectionData::packed(bytes)
                .ok_or_else(|| RegisterError("invalid packed reflection directory".into()))?
        } else {
            ReflectionData::Flat(bytes)
        };
        Some(ReflectionTable { entries, data, local_funs })
    } else {
        None
    };
    let (code_exports, absolute_exports) = if export_header.extra == CODE_OFFSET_TABLE
        || reflection.is_some()
    {
        let rows = compact_rows
            .unwrap_or_else(|| CodeExportRows::Legacy(table::<CodeExportEntry>(d.export_table()).0));
        let code = CodeExports {
            #[cfg(not(target_arch = "wasm32"))]
            base: d.code_start(),
            rows,
        };
        crate::exports::register_program_exports(code);
        (Some(code), &[][..])
    } else {
        let (entries, _, _) = table::<ExportTableEntry>(d.export_table());
        crate::exports::register_absolute_exports(entries);
        (None, entries)
    };
    // 4. Native code module: stack maps, line info and the module inventory.
    #[cfg(not(target_arch = "wasm32"))]
    let modules = native_code.register(d, absolute_exports)?;
    // 5. Native record definitions + defaults.
    let rt = d.record_table();
    let rn = record_header.count as usize;
    let entries = rt + size_of::<TableHeader>();
    let fields_base = entries + size_of::<RecordTableEntry>() * rn;
    let mut declarations = Vec::with_capacity(rn);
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
                RECORD_DEFAULT_RELRO if literals.relative => Some(Eterm(literals.storage + value)),
                RECORD_DEFAULT_RODATA if literals.relative => Some(Eterm(literals.readonly + value)),
                _ => Some(Eterm(value)),
            };
            defs.push(default);
        }
        declarations.push(record::Decl {
            module: Eterm::from_atom(m),
            name: Eterm::from_atom(name),
            exported,
            island: island_of(m),
            fields,
            defaults: defs,
        });
    }
    record::set_declarations(declarations);
    // 6. Primitive descriptors, `beamc_xret`.
    crate::prim::set_prim_table(d.prim_table());
    #[cfg(not(target_arch = "wasm32"))]
    let desc = *d;
    #[cfg(target_arch = "wasm32")]
    let desc = ProgramDesc {
        xret: abi_slot::pack(wasm::resolve_ordinal(d.xret() as u64)?),
        entry: abi_slot::pack(wasm::resolve_ordinal(d.entry() as u64)?),
        ..*d
    };
    crate::exports::set_xret(desc.xret());
    // 7. on_load functions.
    let on = d.on_load_table();
    let on_load_format = (*(on as *const TableHeader)).extra;
    let otp_boot = on_load_format == ON_LOAD_OTP_BOOT_TABLE;
    let on_load = match on_load_format {
        ON_LOAD_MODULE_TABLE | ON_LOAD_OTP_BOOT_TABLE => {
            let (entries, _, extra) = table::<OnLoadEntry>(on);
            entries
                .iter()
                .enumerate()
                .map(|(i, row)| {
                    Ok(OnLoad {
                        module: Some(row.mod_atom),
                        entry: relative_xentry(d, row.xentry)?,
                        digest: otp_boot.then(|| {
                            *(extra.add(i * ON_LOAD_DIGEST_LEN) as *const [u8; ON_LOAD_DIGEST_LEN])
                        }),
                    })
                })
                .collect::<Result<_, RegisterError>>()?
        }
        CODE_OFFSET_TABLE => {
            let (offsets, _, _) = table::<u32>(on);
            offsets
                .iter()
                .map(|&off| {
                    Ok(OnLoad {
                        module: None,
                        entry: relative_xentry(d, off)?,
                        digest: None,
                    })
                })
                .collect::<Result<_, RegisterError>>()?
        }
        _ => {
            let (addresses, _, _) = table::<u64>(on);
            addresses
                .iter()
                .map(|&addr| {
                    #[cfg(not(target_arch = "wasm32"))]
                    let entry = addr as usize;
                    #[cfg(target_arch = "wasm32")]
                    let entry = wasm::resolve_ordinal(addr)?;
                    Ok(OnLoad { module: None, entry, digest: None })
                })
                .collect::<Result<_, RegisterError>>()?
        }
    };
    let prog = Program {
        desc,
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

#[cfg(not(target_arch = "wasm32"))]
fn relative_xentry(d: &ProgramDesc, offset: u32) -> Result<usize, RegisterError> {
    Ok(d.code_start() + offset as usize)
}

#[cfg(target_arch = "wasm32")]
fn relative_xentry(_: &ProgramDesc, ordinal: u32) -> Result<usize, RegisterError> {
    wasm::resolve_ordinal(u64::from(ordinal))
}

#[cfg(not(target_arch = "wasm32"))]
struct NativeCode {
    stack_maps: crate::stackmap::StaticStackMaps,
    pcln_header: *const TableHeader,
    pcln_form: beamc_core::abi_names::desc_mode::PclnForm,
}

#[cfg(not(target_arch = "wasm32"))]
unsafe fn read_native_code(
    d: &ProgramDesc,
    mode: &beamc_core::abi_names::desc_mode::DescMode,
) -> Result<NativeCode, RegisterError> {
    use beamc_core::abi_names::desc_mode::{packed_stack_maps, pcln_form};
    let pcln_header = d.pcln_table() as *const TableHeader;
    let Some(form) = pcln_form(mode, (*pcln_header).extra) else {
        return Err(RegisterError("line table does not match the program descriptor version".into()));
    };
    let stackmap_header = d.stackmap_table() as *const TableHeader;
    let packed_stack_maps = packed_stack_maps(d.magic, mode, (*stackmap_header).extra);
    let stack_maps = crate::stackmap::StaticStackMaps::from_raw(
        stackmap_header,
        packed_stack_maps,
        mode.compact_stack_maps,
    )
    .ok_or_else(|| {
        RegisterError("stack map table does not match the program descriptor version".into())
    })?;
    Ok(NativeCode { stack_maps, pcln_header, pcln_form: form })
}

#[cfg(not(target_arch = "wasm32"))]
impl NativeCode {
    unsafe fn register(
        self,
        d: &ProgramDesc,
        absolute_exports: &[ExportTableEntry],
    ) -> Result<Cow<'static, [u32]>, RegisterError> {
        use beamc_core::abi_names::desc_mode::PclnForm;
        let Self { stack_maps, pcln_header, pcln_form } = self;
        let (pcln, modules) = if let PclnForm::Packed { delta } = pcln_form {
            let (lines, modules) = crate::pcln::read_packed(pcln_header, delta)
                .map_err(|error| RegisterError(error.into()))?;
            (gc::PclnTable::Packed(Box::new(lines)), Cow::Borrowed(modules))
        } else if let PclnForm::Compact { paged } = pcln_form {
            let (pcln, modules) = crate::pcln::read_compact(pcln_header, paged)
                .map_err(|error| RegisterError(error.into()))?;
            (pcln, Cow::Borrowed(modules))
        } else {
            let (rows, module_count, module_data) = table::<PclnTableEntry>(d.pcln_table());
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
        gc::register_static_code_module(d.code_start(), d.text_len as usize, stack_maps, pcln);

        Ok(modules)
    }
}


/// `(module, function)` atoms naming the code at `addr` for fun descriptors: the export
/// whose x-entry it is, else the module whose code contains it.
pub fn fun_owner(addr: usize) -> (Eterm, Eterm) {
    if let Some(p) = PROGRAM.read().unwrap_or_else(|e| e.into_inner()).as_ref() {
        #[cfg(not(target_arch = "wasm32"))]
        let export_key = Some(addr as u64);
        #[cfg(target_arch = "wasm32")]
        let export_key = xentry_ordinal(addr).map(u64::from);
        let owner = p
            .code_exports
            .and_then(|code| code.owner(addr))
            .or_else(|| {
                p.absolute_exports
                    .iter()
                    .find(|e| e.xentry != 0 && Some(e.xentry) == export_key)
                    .map(|e| (e.mod_atom, e.fun_atom))
            });
        #[cfg(target_arch = "wasm32")]
        let owner = owner.or_else(|| {
            let ordinal = xentry_ordinal(addr)?;
            let rows = p.reflection?.local_funs;
            let index = rows.binary_search_by_key(&ordinal, |entry| entry.key().0).ok()?;
            let entry = &rows[index];
            Some((entry.mod_atom, entry.fun_atom))
        });
        if let Some((module, function)) = owner {
            return (Eterm::from_atom(module), Eterm::from_atom(function));
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    let module = gc::symbolize(&[addr + 1])
        .first()
        .map_or(abi::ATOM_UNDEFINED, |f| f.module);
    #[cfg(target_arch = "wasm32")]
    let module = abi::ATOM_UNDEFINED;
    (Eterm::from_atom(module), crate::atom!("-fun-"))
}

/// Look up the original identity of a closure by its exact x-entry.
pub(crate) fn local_fun(code: usize, nfree: u32) -> Option<&'static LocalFunEntry> {
    let guard = PROGRAM.read().unwrap_or_else(|e| e.into_inner());
    let program = guard.as_ref()?;
    #[cfg(not(target_arch = "wasm32"))]
    let offset = u32::try_from(code.checked_sub(program.desc.code_start())?).ok()?;
    #[cfg(target_arch = "wasm32")]
    let offset = xentry_ordinal(code)?;
    let rows = program.reflection?.local_funs;
    let index = rows
        .binary_search_by_key(&(offset, nfree), LocalFunEntry::key)
        .ok()?;
    rows.get(index)
}

/// Module atom of the compiled code at return address `pc` (e.g. `ctx.saved_pc` of the
/// caller of a BIF such as `erlang:load_nif/2`).
pub fn module_at(pc: usize) -> Option<Eterm> {
    gc::module_at(pc).map(Eterm::from_atom)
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

/// A program of one module, for a test: its attributes are `[{vsn, [1]}]`.
#[cfg(test)]
pub(crate) fn install_module(module: u32) {
    install_module_with_funs(module, &[]);
}

/// [`install_module`], with rows in its table of local funs. The code starts at address 0.
#[cfg(test)]
pub(crate) fn install_module_with_funs(module: u32, local_funs: &'static [LocalFunEntry]) {
    const ATTRIBUTES: &[u8] = &[131, 108, 0, 0, 0, 1, 104, 2, 119, 3, b'v', b's', b'n', 107, 0, 1, 1, 106];
    let entry = ModuleReflectionEntry {
        mod_atom: module,
        offset: 0,
        attributes_len: ATTRIBUTES.len() as u32,
        compile_len: 0,
        md5: [5; 16],
    };
    let reflection = ReflectionTable {
        entries: Vec::leak(vec![entry]),
        data: ReflectionData::Flat(ATTRIBUTES),
        local_funs,
    };
    // SAFETY: numbers, all of which may be 0; nothing here reads what they would point to.
    let desc = unsafe { std::mem::zeroed() };
    *PROGRAM.write().unwrap_or_else(|e| e.into_inner()) = Some(Program {
        desc,
        on_load: Vec::new(),
        otp_boot: false,
        modules: Cow::Owned(vec![module]),
        code_exports: None,
        absolute_exports: &[],
        reflection: Some(reflection),
    });
}

/// Open a module's metadata. ETF bytes are decoded on demand for this query.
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
    Some(ModuleReflection {
        entry: &table.entries[index],
        source: table.data,
        etf: OnceCell::new(),
    })
}

/// The names `module` (by name) owns among those calls resolve BIF first
/// (`beamc_core::ssa::bifs::resolves_to_bif`): the rows of its two tables, `BIFS` and
/// `DIRECT_FAST_BIFS`, whose module is `module`.
pub(crate) fn bif_names_of(module: &str) -> Vec<(&'static str, u8)> {
    let mut out = Vec::new();
    for &(m, f, a) in beamc_core::ssa::bifs::BIFS {
        if m == module {
            out.push((f, a));
        }
    }
    for entry in beamc_core::ssa::bifs::DIRECT_FAST_BIFS.iter() {
        if entry.module == module {
            out.push((entry.function, entry.arity));
        }
    }
    out
}

/// The exports of `module` as `module_info(exports)` lists them, in export-table order
/// (`(fun_atom, arity)` ascending): its export-table rows and the names it owns that calls resolve
/// BIF first (`bif_names_of`).
///
/// The compiler does not put such a name in the export table (`ssa::program::visible_exports`:
/// calls resolve it BIF first, the module's stub is never a call target), but OTP still lists it
/// among the module's exports. Every one of these names is exported by its module in OTP 29.1.2,
/// so OTP's own modules list exactly the rows they had before. This assumes a program module named
/// after an OTP module (`erlang`, `maps`, `binary`, ...) is OTP's: a replacement that does not
/// export one of these names would still list it here. A name whose function atom does not exist
/// (`atom::lookup` finds none) is not listed: the module never defined a function of that name.
pub(crate) fn module_exports(module: u32) -> Vec<(u32, u32)> {
    let (mut rows, in_program) = {
        let guard = PROGRAM.read().unwrap_or_else(|e| e.into_inner());
        let Some(program) = guard.as_ref() else {
            return Vec::new();
        };
        let rows = match program.code_exports {
            Some(code) => code.module_exports(module),
            None => program
                .absolute_exports
                .iter()
                .filter(|entry| entry.mod_atom == module)
                .map(|entry| (entry.fun_atom, entry.arity))
                .collect(),
        };
        (rows, program.modules.binary_search(&module).is_ok())
    };
    if !in_program {
        return rows;
    }
    if let Some(name) = crate::atom::name(module) {
        for (f, a) in bif_names_of(name) {
            if let Some(fun) = crate::atom::lookup(f) {
                rows.push((fun, u32::from(a)));
            }
        }
        rows.sort_unstable();
        rows.dedup();
    }
    rows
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
    uniq[8..16].copy_from_slice(&(fe.code() as u64).to_be_bytes());
    let key: FunLookupKey = (fe.module, fe.arity, fe.num_free, fe.index, uniq);
    let mut g = FUN_REGISTRY.write().unwrap_or_else(|e| e.into_inner());
    let reg = g.get_or_insert_with(FunRegistry::default);
    reg.uniq_by_ptr.insert(ptr, uniq);
    reg.by_key.entry(key).or_insert(fe);
    uniq
}

/// Returns the 16-byte `uniq` fingerprint for `fe` (exact wire `uniq` for remote funs
/// interned via [`resolve_fun_entry`], or the deterministic `(uniq, index, code)` fingerprint
/// for local compiled funs without mutating the registry).
pub fn fun_entry_uniq16(fe: &FunEntry) -> [u8; 16] {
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
    uniq[8..16].copy_from_slice(&(fe.code() as u64).to_be_bytes());
    uniq
}

/// The `uniq` to write a fun of `fe` out with. Its last half may be where the code is, which is
/// nobody's business but the program's own; what another scope writes is never read back as a fun.
pub(crate) fn written_uniq(fe: &'static FunEntry) -> [u8; 16] {
    if crate::scope::current().sees_addresses() {
        return register_fun_entry(fe);
    }
    let mut uniq = fun_entry_uniq16(fe);
    uniq[8..].fill(0);
    uniq
}

/// Resolves ETF `NEW_FUN_EXT` metadata to a valid `&'static FunEntry`:
/// - Returns the exact local compiled `FunEntry` if one was registered with matching metadata.
/// - Otherwise interns a safe remote descriptor (`code = 0`, never an invalid pointer) so
///   `HDR_FUN` always satisfies the canonical runtime invariant `[0] = *const FunEntry`. In a
///   certified image the instance ends instead (`certified::gate_local_fun`).
pub fn resolve_fun_entry(
    module: Eterm,
    arity: u32,
    num_free: u32,
    index: u32,
    old_uniq: u32,
    uniq: [u8; 16],
) -> &'static FunEntry {
    // A fun of a module the scope does not run is one this program does not have.
    let (index, uniq) = if module.is_atom() && !is_callable(module.atom_id()) { (u32::MAX, [0; 16]) } else { (index, uniq) };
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
    // Ends a certified instance: its program has written out no fun with this metadata in this run.
    crate::certified::gate_local_fun(module, crate::atom!("-remote_fun-"), arity);
    let fe: &'static FunEntry = Box::leak(Box::new(FunEntry {
        code: abi_slot::pack(0),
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

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn inflate_reflection_for_test(input: &[u8], len: usize) -> Option<Vec<u8>> {
    reflection::decode(input, len)
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn inflate_literals_for_test(input: &[u8]) -> Option<Vec<u8>> {
    literals::inflate_all(input)
}

#[doc(hidden)]
pub struct CompactExportsTestResult {
    pub lookups: Vec<Option<usize>>,
    pub owners: Vec<Option<(u32, u32)>>,
    pub mod_exports: Vec<Vec<(u32, u32)>>,
}

#[cfg(not(target_arch = "wasm32"))]
#[doc(hidden)]
pub unsafe fn decode_compact_exports_for_test(
    addr: usize,
    base: usize,
    queries: &[(u32, u32, u32)],
    owner_addrs: &[usize],
    modules: &[u32],
) -> Option<CompactExportsTestResult> {
    let header = &*(addr as *const TableHeader);
    let rows = compact_export_rows(addr, header)?;
    let exports = CodeExports { base, rows };
    let lookups = queries.iter().map(|&k| exports.lookup(k)).collect();
    let owners = owner_addrs.iter().map(|&a| exports.owner(a)).collect();
    let mod_exports = modules.iter().map(|&m| exports.module_exports(m)).collect();
    Some(CompactExportsTestResult {
        lookups,
        owners,
        mod_exports,
    })
}

#[cfg(not(target_arch = "wasm32"))]
#[doc(hidden)]
pub unsafe fn decode_stackmaps_for_test(
    table: *const TableHeader,
    pcs: &[u32],
) -> Option<Vec<Option<usize>>> {
    let maps = crate::stackmap::StaticStackMaps::from_raw(table, true, true)?;
    Some(pcs.iter().map(|&pc| maps.index(pc)).collect())
}

/// `(is_v2_scaled, frame_size, roots)` where each root is `(loc_kind, root_kind, reg_or_slot)`.
pub type DecodedStackMapRoots = (bool, u16, Vec<(u8, u8, i16)>);

/// Decodes `(is_v2_scaled, frame_size, roots)` for `pc` from a compact stack-map table
/// using the production [`crate::gc::decode_static_frame_roots`] (`StackMapFrame::roots`)
/// decoder.
///
/// # Safety
/// `table` must point to a complete, aligned compact stack-map table emitted by `beamc`
/// whose backing storage remains valid for `'static` (e.g. a linked image or leaked test
/// buffer).
#[cfg(not(target_arch = "wasm32"))]
pub unsafe fn decode_stackmap_roots_for_test(
    table: *const TableHeader,
    pc: u32,
) -> Option<DecodedStackMapRoots> {
    let maps = crate::stackmap::StaticStackMaps::from_raw(table, true, true)?;
    let idx = maps.index(pc)?;
    let frame = maps.frame(idx, pc)?;
    let is_v2 = matches!(frame.roots, crate::stackmap::StaticRoots::ScaledV2(_));
    let frame_size = frame.frame_size;
    let roots = crate::gc::decode_static_frame_roots(frame);
    Some((is_v2, frame_size, roots))
}

#[cfg(test)]
mod bif_names_tests {
    use super::bif_names_of;
    use beamc_core::ssa::bifs::resolves_to_bif;

    #[test]
    fn bif_names_of_lists_the_wrapper_overrides() {
        let maps = bif_names_of("maps");
        for name in [("get", 3), ("new", 0), ("size", 1), ("to_list", 1)] {
            assert!(maps.contains(&name), "maps:{}/{} missing", name.0, name.1);
        }
        let binary = bif_names_of("binary");
        for arity in 1..=3 {
            assert!(binary.contains(&("bin_to_list", arity)), "binary:bin_to_list/{arity} missing");
        }
        let erlang = bif_names_of("erlang");
        assert!(erlang.contains(&("get_module_info", 1)));
        assert!(erlang.contains(&("get_module_info", 2)));
        assert!(erlang.contains(&("atom_to_binary", 1)));
    }

    #[test]
    fn bif_names_of_is_resolves_to_bif() {
        for module in ["erlang", "maps", "binary", "lists", "math", "ets"] {
            for (f, a) in bif_names_of(module) {
                assert!(resolves_to_bif(module, f, u32::from(a)), "{module}:{f}/{a}");
            }
        }
        assert!(!resolves_to_bif("maps", "fold", 3));
    }
}
