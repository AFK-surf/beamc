//! Registration of a beamc-compiled program's static tables at startup.
//!
//! `beamc-driver` appends `beamc_program_desc` (see [`ProgramDesc`]) and a `main` that calls
//! `beamrt_entry_main(argc, argv, &beamc_program_desc)` to every standalone executable. The
//! tables are the ones `beamc_core::encode` documents (all little-endian):
//!
//! * `beamc_atom_table`: `u32 count, u32 0, count × {u32 off, u32 len}`, string blob — the
//!   program's atom ids, registered verbatim so atom immediates in machine code are valid.
//! * `beamc_export_table`: `u32 count, u32 0, count × {u32 mod, u32 fun, u32 arity,
//!   u32 flags, u64 code, u64 cabi, u64 xentry}` — `apply`/`spawn` targets.
//! * `beamc_stackmap_table` / `beamc_pcln_table` — per-pc GC roots and line info.
//! * `beamc_record_table`: native record definitions with default values.
//! * `beamc_on_load_table`: x-entries of `-on_load` functions (run before the entry).
//! * `beamc_prim_table`: `beamrt_prim` descriptors. `beamc_literals`: the literal area.

use crate::heap;
use crate::term::{Eterm, FunEntry};
use crate::{atom, gc, record};
use beamc_core::abi::{self, GcLocKind, GcRootKind, PclnEntry, StackMapEntry, StackMapRoot};
use std::collections::HashMap;
use std::sync::RwLock;

/// `beamc_program_desc` magic (`beamc_driver::PROGRAM_DESC_MAGIC`).
pub const PROGRAM_DESC_MAGIC: u64 = 0x0100_0063_6d61_6562;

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

/// A registered program (what the runtime needs after startup).
#[derive(Debug, Clone)]
pub struct Program {
    pub desc: ProgramDesc,
    pub on_load: Vec<usize>,
    modules: Vec<u32>,
    /// `(module atom, function atom, arity, xentry)` of every export.
    pub exports: Vec<(u32, u32, u32, usize)>,
}

static PROGRAM: RwLock<Option<Program>> = RwLock::new(None);
type Defaults = HashMap<(u64, u64), Vec<Option<Eterm>>>;
static RECORD_DEFAULTS: RwLock<Option<Defaults>> = RwLock::new(None);

unsafe fn rd32(p: usize) -> u32 {
    core::ptr::read_unaligned(p as *const u32)
}
unsafe fn rd16(p: usize) -> u16 {
    core::ptr::read_unaligned(p as *const u16)
}
unsafe fn rd64(p: usize) -> u64 {
    core::ptr::read_unaligned(p as *const u64)
}

/// Error from [`register`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterError(pub String);

/// Reads the atom names of `beamc_atom_table`.
///
/// # Safety
/// `t` must point to a well-formed atom table.
pub unsafe fn read_atoms(t: usize) -> Vec<String> {
    let n = rd32(t) as usize;
    let blob = t + 8 + 8 * n;
    (0..n)
        .map(|i| {
            let off = rd32(t + 8 + 8 * i) as usize;
            let len = rd32(t + 12 + 8 * i) as usize;
            let s = core::slice::from_raw_parts((blob + off) as *const u8, len);
            String::from_utf8_lossy(s).into_owned()
        })
        .collect()
}

/// Registers every table of a compiled program. Must run before any runtime-internal atom
/// is interned (it is the first thing `beamrt_entry_main` does).
///
/// # Safety
/// `d` must describe tables emitted by `beamc_core::encode` for this executable.
pub unsafe fn register(d: &ProgramDesc) -> Result<Program, RegisterError> {
    if d.magic != PROGRAM_DESC_MAGIC {
        return Err(RegisterError("bad beamc_program_desc magic".into()));
    }
    // 1. Atoms: program ids are global ids.
    let names = read_atoms(d.atom_table);
    let refs: Vec<&str> = names.iter().map(|s| s.as_str()).collect();
    atom::register_program_atoms(0, &refs)
        .map_err(|e| RegisterError(format!("atom id mismatch: {e:?}")))?;
    // 2. Literal area: [beamc_literals, beamc_record_table) never moves and is never copied.
    if d.record_table > d.literals {
        heap::register_literal_area(d.literals, d.record_table - d.literals);
    }
    // 3. Exports.
    let mut exports = Vec::new();
    let n = rd32(d.export_table) as usize;
    for i in 0..n {
        let e = d.export_table + 8 + 40 * i;
        let (m, f, a) = (rd32(e), rd32(e + 4), rd32(e + 8));
        let xentry = rd64(e + 32) as usize;
        if xentry != 0 {
            crate::exports::register_export(Eterm::from_atom(m), Eterm::from_atom(f), a, xentry);
            exports.push((m, f, a, xentry));
        }
    }
    // 4. Code module: stack maps + pcln.
    let mut stack_maps = Vec::new();
    let sm = d.stackmap_table;
    let count = rd32(sm) as usize;
    let roots_base = sm + 8 + 16 * count;
    for i in 0..count {
        let e = sm + 8 + 16 * i;
        let nroots = rd16(e + 6) as usize;
        let first = rd32(e + 8) as usize;
        let roots = (0..nroots)
            .map(|r| {
                let rt = roots_base + 4 * (first + r);
                let loc = *(rt as *const u8);
                let kind = *((rt + 1) as *const u8);
                StackMapRoot {
                    loc_kind: if loc == 0 {
                        GcLocKind::PhysReg
                    } else {
                        GcLocKind::StackSlot
                    },
                    root_kind: match kind {
                        1 => GcRootKind::RawHeapPtr,
                        2 => GcRootKind::BinaryMatchBase,
                        _ => GcRootKind::TaggedTerm,
                    },
                    reg_or_slot: rd16(rt + 2) as i16,
                }
            })
            .collect();
        stack_maps.push(StackMapEntry {
            pc_offset: rd32(e),
            frame_size: rd16(e + 4),
            roots,
        });
    }
    let pt = d.pcln_table;
    let pcount = rd32(pt) as usize;
    let mut pcln: Vec<PclnEntry> = (0..pcount)
        .map(|i| {
            let e = pt + 8 + 24 * i;
            PclnEntry {
                pc_offset: rd32(e),
                mod_atom: rd32(e + 4),
                fun_atom: rd32(e + 8),
                arity: rd16(e + 12),
                line: rd32(e + 16),
                inline_parent: rd32(e + 20) as i32,
            }
        })
        .collect();
    let mut modules: Vec<_> = pcln
        .iter()
        .map(|line| line.mod_atom)
        .chain(exports.iter().map(|(module, _, _, _)| *module))
        .collect();
    modules.sort_unstable();
    modules.dedup();
    pcln.sort_by_key(|e| e.pc_offset);
    let name = pcln
        .first()
        .map(|e| Eterm::from_atom(e.mod_atom))
        .unwrap_or(Eterm::from_atom(abi::ATOM_UNDEFINED));
    gc::register_code_module(gc::CodeModule {
        name,
        base: d.code_start,
        len: d.text_len as usize,
        stack_maps,
        pcln,
    });
    // 5. Native record definitions + defaults.
    let rt = d.record_table;
    let rn = rd32(rt) as usize;
    let fields_base = rt + 8 + 24 * rn;
    let mut defaults: Defaults = HashMap::new();
    for i in 0..rn {
        let e = rt + 8 + 24 * i;
        let (m, name, exported) = (rd32(e), rd32(e + 4), rd32(e + 8) != 0);
        let nf = rd32(e + 12) as usize;
        let first = rd32(e + 16) as usize;
        let mut fields = Vec::with_capacity(nf);
        let mut defs = Vec::with_capacity(nf);
        for k in 0..nf {
            let f = fields_base + 16 * (first + k);
            fields.push(Eterm::from_atom(rd32(f)));
            let has = rd32(f + 4) != 0;
            defs.push(has.then(|| Eterm(rd64(f + 8))));
        }
        let (me, ne) = (Eterm::from_atom(m), Eterm::from_atom(name));
        record::register(me, ne, exported, &fields);
        defaults.insert((me.0, ne.0), defs);
    }
    *RECORD_DEFAULTS.write().unwrap_or_else(|e| e.into_inner()) = Some(defaults);
    // 6. Primitive descriptors, `beamc_xret`.
    crate::prim::set_prim_table(d.prim_table);
    crate::exports::set_xret(d.xret);
    // 7. on_load functions.
    let on = d.on_load_table;
    let on_load = (0..rd32(on) as usize)
        .map(|i| rd64(on + 8 + 8 * i) as usize)
        .collect();
    let prog = Program {
        desc: *d,
        on_load,
        modules,
        exports,
    };
    *PROGRAM.write().unwrap_or_else(|e| e.into_inner()) = Some(prog.clone());
    Ok(prog)
}

/// Default values (definition order) of native record `module:name`, if the program
/// declared it.
pub fn record_defaults(module: Eterm, name: Eterm) -> Option<Vec<Option<Eterm>>> {
    RECORD_DEFAULTS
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
        if let Some(e) = p.exports.iter().find(|e| e.3 == addr) {
            return (Eterm::from_atom(e.0), Eterm::from_atom(e.1));
        }
    }
    let frames = gc::symbolize(&[addr + 1]);
    match frames.first() {
        Some(f) => (Eterm::from_atom(f.module), crate::atom!("-fun-")),
        None => (Eterm::from_atom(abi::ATOM_UNDEFINED), crate::atom!("-fun-")),
    }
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
        .map_or_else(Vec::new, |program| program.modules.clone())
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
