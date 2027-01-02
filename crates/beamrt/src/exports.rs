//! C-ABI runtime helpers called by beamc-compiled BEAM code (`beamc_core::abi::SYM_*`),
//! the export table used by `apply`, the spawn BIFs, the program registration and
//! `beamrt_entry_main`.
//!
//! # Calling convention (single source of truth: `beamc_core::mach` / `encode` output)
//! * Compiled code (`MachOp::CallRt`) enters a shared thunk on the process stack. It
//!   saves the pinned state and the compiled return address (`StackMap` pc), switches to
//!   the scheduler OS stack, calls the helper and restores the pinned state on return.
//! * Every helper also keeps working when called from Rust-native code on the process stack
//!   (runtime tests): the dual-mode thunks (`asm_ctx`) record the walk anchor themselves then.
//! * Exceptions propagate by return value: a failing helper sets `ctx.exc_class`/
//!   `exc_reason` (and captures the raw stack trace) and returns THE_NON_VALUE (term
//!   helpers), 0 (resolvers / `beamrt_prim`) or nothing (`beamrt_raise`); the compiled code
//!   then branches to its handler or returns THE_NON_VALUE to its caller.
//! * Boxed function ABI (exports, closures, spawn entries) = beamc x-entries: BEAM-ABI code
//!   (pinned `ctx`/`reds`/`heap_top` registers) taking its arguments from `x_regs[0..arity]`
//!   (closures: free variables follow in `x_regs[arity..]`). Resolvers return the x-entry to
//!   call (or `beamc_xret` after running a BIF/NIF whose result is in `x_regs[0]`).
//! * Helpers that may suspend the process (yield, receive wait, trapping BIFs) return
//!   [`BLOCK`] from their Rust body; the process is suspended and the helper re-invoked with
//!   the same arguments when it is scheduled again (`asm_ctx::beamrt_t2_suspend`).

use crate::asm_ctx::BLOCK;
use crate::bif::{self, Exc};
use crate::binary::{BsMatchState, BsSegment};
use crate::heap::{self, OwnedTerm};
use crate::process::{from_ctx, Process, ProcessCtx, Y_HIBERNATE, Y_WAIT, Y_YIELD};
use crate::scheduler::{self, SpawnOpts};
use crate::term::{self, Eterm, FunEntry};
use crate::{atom, gc, map, record};
use beamc_core::abi;
use beamc_core::abi_names::tables::{
    CodeExportEntry, CompactExportEntry, CompactExportModule, ExportTableEntry,
};
use beamc_core::ssa::bifs::{choose_target, CallResolution};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};

const NON_VALUE: u64 = abi::TERM_THE_NON_VALUE;

/// Where the stack trace of an exception recorded by [`record_exception`] comes from.
pub(crate) enum ExcTrace {
    /// Capture the raw trace of the compiled frames now (`exc_trace` = `[]`).
    Capture,
    /// A materialized stacktrace term (`exc_trace` = it; the raw trace is cleared).
    Built(Eterm),
    /// `p.raw_trace` already holds the raw trace (`exc_trace` = `[]`).
    Raw,
}

/// The only place that records a new exception in `ctx.exc_class` / `exc_reason` /
/// `exc_trace` (clearing to `EXC_NONE` aside). Compiled code reads `exc_class` as one of
/// `EXC_NONE..=EXC_EXIT`; the runtime-internal classes (`bif::EXC_TRAP`, `EXC_WAIT`,
/// `EXC_HIBERNATE`, `EXC_FALLBACK`, `EXC_ENTER`, `EXC_KILL`) must be dispatched before they get here,
/// so one reaching it is a runtime bug and stops the program (fail-stop).
#[inline]
pub(crate) fn record_exception(p: &mut Process, class: u64, reason: Eterm, trace: ExcTrace) {
    assert!(
        class <= abi::EXC_EXIT,
        "internal exception class {class:#x} reached compiled code"
    );
    p.ctx.exc_class = class;
    p.ctx.exc_reason = reason.0;
    match trace {
        ExcTrace::Capture => {
            p.ctx.exc_trace = Eterm::NIL.0;
            gc::record_exception_trace(p);
        }
        ExcTrace::Built(t) => {
            p.ctx.exc_trace = t.0;
            p.raw_trace.clear();
        }
        ExcTrace::Raw => p.ctx.exc_trace = Eterm::NIL.0,
    }
}

/// Records exception `e` (and the raw stack trace of the compiled frames) in the context.
#[inline]
pub(crate) fn fail(p: &mut Process, e: Exc) -> u64 {
    record_exception(p, e.class, e.reason, ExcTrace::Capture);
    NON_VALUE
}

#[inline]
fn ret(p: &mut Process, r: Result<Eterm, Exc>) -> u64 {
    match r {
        Ok(t) => t.0,
        Err(e) => fail(p, e),
    }
}

// ------------------------------------------------------------------------------------------
// Export table
// ------------------------------------------------------------------------------------------

type ExportKey = (u32, u32, u32);

#[derive(Clone, Copy, Debug)]
pub(crate) enum CodeExportRows {
    Legacy(&'static [CodeExportEntry]),
    Compact {
        modules: &'static [CompactExportModule],
        entries: &'static [CompactExportEntry],
    },
    CompactPacked {
        modules: &'static [CompactExportModule],
        entries: &'static crate::lazy_blocks::LazyBlocks,
        total_entries: usize,
    },
}

const COMPACT_EXPORT_BLOCK_ENTRIES: usize =
    beamc_core::abi_names::tables::COMPACT_EXPORT_BLOCK_BYTES / core::mem::size_of::<CompactExportEntry>();

#[inline]
fn compact_entry_at(block: &[u8], idx_in_block: usize) -> Option<CompactExportEntry> {
    let off = idx_in_block * 8;
    let packed_key = u32::from_le_bytes(*block.get(off..off + 4)?.first_chunk()?);
    let xentry = u32::from_le_bytes(*block.get(off + 4..off + 8)?.first_chunk()?);
    Some(CompactExportEntry { packed_key, xentry })
}

fn compact_module_range(
    module: u32,
    modules: &[CompactExportModule],
    total: usize,
) -> Option<(usize, usize)> {
    let index = modules
        .binary_search_by_key(&module, |row| row.mod_atom)
        .ok()?;
    let first = modules[index].first as usize;
    let end = modules
        .get(index + 1)
        .map_or(total, |row| row.first as usize);
    (first <= end && end <= total).then_some((first, end))
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct CodeExports {
    #[cfg(not(target_arch = "wasm32"))]
    pub base: usize,
    pub rows: CodeExportRows,
}

fn compact_module_rows(
    module: u32,
    modules: &[CompactExportModule],
    entries: &'static [CompactExportEntry],
) -> Option<&'static [CompactExportEntry]> {
    let index = modules
        .binary_search_by_key(&module, |row| row.mod_atom)
        .ok()?;
    let first = modules[index].first as usize;
    let end = modules
        .get(index + 1)
        .map_or(entries.len(), |row| row.first as usize);
    entries.get(first..end)
}

impl CodeExports {
    pub(crate) fn lookup(self, key: ExportKey) -> Option<usize> {
        let off = match self.rows {
            CodeExportRows::Legacy(entries) => {
                let i = entries
                    .binary_search_by_key(&key, CodeExportEntry::key)
                    .ok()?;
                entries[i].xentry
            }
            CodeExportRows::Compact { modules, entries } => {
                let packed = CompactExportEntry::pack_key(key.1, key.2)?;
                let rows = compact_module_rows(key.0, modules, entries)?;
                let i = rows
                    .binary_search_by_key(&packed, |row| row.packed_key)
                    .ok()?;
                rows[i].xentry
            }
            CodeExportRows::CompactPacked {
                modules,
                entries,
                total_entries,
            } => {
                let packed = CompactExportEntry::pack_key(key.1, key.2)?;
                let (mut lo, mut hi) = compact_module_range(key.0, modules, total_entries)?;
                let mut found = None;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let b = mid / COMPACT_EXPORT_BLOCK_ENTRIES;
                    let i = mid % COMPACT_EXPORT_BLOCK_ENTRIES;
                    let row = compact_entry_at(entries.block(b)?, i)?;
                    match row.packed_key.cmp(&packed) {
                        core::cmp::Ordering::Less => lo = mid + 1,
                        core::cmp::Ordering::Greater => hi = mid,
                        core::cmp::Ordering::Equal => {
                            found = Some(row.xentry);
                            break;
                        }
                    }
                }
                found?
            }
        };
        #[cfg(not(target_arch = "wasm32"))]
        {
            (off != 0).then_some(self.base + off as usize)
        }
        #[cfg(target_arch = "wasm32")]
        {
            crate::program::xentry_at(off)
        }
    }

    pub fn owner(self, addr: usize) -> Option<(u32, u32)> {
        #[cfg(not(target_arch = "wasm32"))]
        let off = u32::try_from(addr.checked_sub(self.base)?).ok()?;
        #[cfg(target_arch = "wasm32")]
        let off = crate::program::xentry_ordinal(addr)?;
        if off == 0 {
            return None;
        }
        match self.rows {
            CodeExportRows::Legacy(entries) => entries
                .iter()
                .find(|e| e.xentry == off)
                .map(|e| (e.mod_atom, e.fun_atom)),
            CodeExportRows::Compact { modules, entries } => {
                let index = entries.iter().position(|e| e.xentry == off)?;
                let index_in_modules = modules.partition_point(|m| m.first as usize <= index);
                let module = &modules[index_in_modules.checked_sub(1)?];
                Some((module.mod_atom, entries[index].key().0))
            }
            CodeExportRows::CompactPacked {
                modules,
                entries,
                total_entries,
            } => {
                for b in 0..entries.len() {
                    let blk = entries.block(b)?;
                    let n = blk.len() / 8;
                    for i in 0..n {
                        let row = compact_entry_at(blk, i)?;
                        if row.xentry == off {
                            let index = b * COMPACT_EXPORT_BLOCK_ENTRIES + i;
                            if index >= total_entries {
                                return None;
                            }
                            let index_in_modules =
                                modules.partition_point(|m| m.first as usize <= index);
                            let module = &modules[index_in_modules.checked_sub(1)?];
                            return Some((module.mod_atom, row.key().0));
                        }
                    }
                }
                None
            }
        }
    }

    pub(crate) fn module_exports(self, module: u32) -> Vec<(u32, u32)> {
        match self.rows {
            CodeExportRows::Legacy(entries) => {
                let first = entries.partition_point(|entry| entry.mod_atom < module);
                entries[first..]
                    .iter()
                    .take_while(|entry| entry.mod_atom == module)
                    .map(|entry| (entry.fun_atom, entry.arity))
                    .collect()
            }
            CodeExportRows::Compact { modules, entries } => {
                compact_module_rows(module, modules, entries)
                    .unwrap_or_default()
                    .iter()
                    .map(CompactExportEntry::key)
                    .collect()
            }
            CodeExportRows::CompactPacked {
                modules,
                entries,
                total_entries,
            } => {
                let Some((first, end)) = compact_module_range(module, modules, total_entries) else {
                    return Vec::new();
                };
                let mut out = Vec::with_capacity(end - first);
                let mut idx = first;
                while idx < end {
                    let b = idx / COMPACT_EXPORT_BLOCK_ENTRIES;
                    let Some(blk) = entries.block(b) else { break };
                    let start_in_b = idx % COMPACT_EXPORT_BLOCK_ENTRIES;
                    let end_in_b = (end - b * COMPACT_EXPORT_BLOCK_ENTRIES).min(blk.len() / 8);
                    for i in start_in_b..end_in_b {
                        if let Some(row) = compact_entry_at(blk, i) {
                            out.push(row.key());
                        }
                    }
                    idx = (b + 1) * COMPACT_EXPORT_BLOCK_ENTRIES;
                }
                out
            }
        }
    }
}

#[derive(Clone)]
struct Exports {
    code: Option<CodeExports>,
    dynamic: Option<Arc<HashMap<ExportKey, usize>>>,
}

impl Exports {
    fn lookup(&self, key: ExportKey) -> Option<usize> {
        self.dynamic
            .as_ref()
            .and_then(|table| table.get(&key).copied())
            .or_else(|| self.code?.lookup(key))
    }
}

pub(crate) static EXPORT_GENERATION: crate::pad::CachePadded<AtomicU64> =
    crate::pad::CachePadded::new(AtomicU64::new(1));

/// Drops every cached call resolution (the BIF registry gained entries).
pub(crate) fn invalidate_call_cache() {
    EXPORT_GENERATION.fetch_add(1, Ordering::Release);
}

const EXPORT_CACHE_SIZE: usize = 2048;

#[derive(Clone, Copy)]
struct CachedExport {
    generation: u64,
    key: ExportKey,
    target_kind: u8,
    with_bifs: bool,
    target_addr: usize,
}

const _: () = assert!(core::mem::size_of::<CachedExport>() == 32);

impl CachedExport {
    const EMPTY: Self = Self {
        generation: 0,
        key: (0, 0, 0),
        target_kind: 0,
        with_bifs: false,
        target_addr: 0,
    };

    #[inline]
    fn from_parts(generation: u64, key: ExportKey, target: CallResolution, with_bifs: bool) -> Self {
        let (target_kind, target_addr) = match target {
            CallResolution::Missing => (0, 0),
            CallResolution::Export(code) => (1, code),
            CallResolution::Bif(idx) => (2, idx),
        };
        Self {
            generation,
            key,
            target_kind,
            with_bifs,
            target_addr,
        }
    }

    #[inline]
    fn resolution(self) -> CallResolution {
        match self.target_kind {
            1 => CallResolution::Export(self.target_addr),
            2 => CallResolution::Bif(self.target_addr),
            _ => CallResolution::Missing,
        }
    }
}

/// Lazily heap-allocated per-thread direct-mapped export cache.
/// Non-Erlang threads (dirty-IO, dirty-CPU, IO pollers, main) keep a null pointer (8 B in `.tbss`)
/// instead of eagerly faulting in a multi-page static TLS array at `pthread_create`.
struct LazyExportCache(Cell<*mut CachedExport>);

impl LazyExportCache {
    const fn new() -> Self {
        Self(Cell::new(core::ptr::null_mut()))
    }

    #[inline]
    fn table(&self) -> &[Cell<CachedExport>; EXPORT_CACHE_SIZE] {
        let mut ptr = self.0.get();
        if ptr.is_null() {
            ptr = crate::account::allocations::shared(Self::alloc_table);
            self.0.set(ptr);
        }
        // SAFETY: `ptr` points to a leaked `Box<[CachedExport; EXPORT_CACHE_SIZE]>` owned by
        // this thread-local for the thread's lifetime (`Drop` frees it on thread exit), and
        // `Cell<CachedExport>` is `#[repr(transparent)]` over `CachedExport`.
        unsafe { &*(ptr as *const [Cell<CachedExport>; EXPORT_CACHE_SIZE]) }
    }

    #[cold]
    #[inline(never)]
    fn alloc_table() -> *mut CachedExport {
        let boxed: Box<[CachedExport; EXPORT_CACHE_SIZE]> =
            vec![CachedExport::EMPTY; EXPORT_CACHE_SIZE]
                .into_boxed_slice()
                .try_into()
                .ok()
                .expect("export cache size");
        Box::into_raw(boxed).cast()
    }
}

impl Drop for LazyExportCache {
    fn drop(&mut self) {
        let ptr = self.0.replace(core::ptr::null_mut());
        if !ptr.is_null() {
            // SAFETY: allocated by `Box::into_raw` in `alloc_table`.
            unsafe {
                drop(Box::from_raw(ptr as *mut [CachedExport; EXPORT_CACHE_SIZE]));
            }
        }
    }
}

thread_local! {
    static EXPORT_CACHE: LazyExportCache = const { LazyExportCache::new() };
    static EXPORT_SNAPSHOT: RefCell<Option<(u64, Exports)>> = const { RefCell::new(None) };
}

#[inline]
fn export_cache_index(key: ExportKey) -> usize {
    let hash = key.0.wrapping_mul(0x9E37_79B9) ^ key.1.wrapping_mul(0x85EB_CA6B) ^ key.2;
    (hash ^ (hash >> 16)) as usize & (EXPORT_CACHE_SIZE - 1)
}

#[cold]
fn snapshot_export(key: ExportKey, generation: u64) -> (u64, Option<usize>) {
    EXPORT_SNAPSHOT
        .try_with(|cache| {
            let mut cache = cache.borrow_mut();
            if let Some((version, tables)) = &*cache {
                if *version == generation {
                    return (*version, tables.lookup(key));
                }
            }
            let tables = EXPORTS.read().unwrap_or_else(|e| e.into_inner());
            // Read the version while holding the same lock as the tables.
            let version = EXPORT_GENERATION.load(Ordering::Relaxed);
            let code = tables.lookup(key);
            *cache = Some((version, tables.clone()));
            (version, code)
        })
        .unwrap_or_else(|_| {
            let tables = EXPORTS.read().unwrap_or_else(|e| e.into_inner());
            (
                EXPORT_GENERATION.load(Ordering::Relaxed),
                tables.lookup(key),
            )
        })
}

static EXPORTS: RwLock<Exports> = RwLock::new(Exports {
    code: None,
    dynamic: None,
});

pub(crate) fn register_program_exports(code: CodeExports) {
    let mut exports = EXPORTS.write().unwrap_or_else(|e| e.into_inner());
    if let Some(dynamic) = &mut exports.dynamic {
        // Preserve registration order: the installed program takes precedence over
        // earlier registrations. Subsequent explicit registrations can override it.
        Arc::make_mut(dynamic).retain(|&key, _| code.lookup(key).is_none());
    }
    exports.code = Some(code);
    EXPORT_GENERATION.fetch_add(1, Ordering::Release);
}

pub(crate) fn register_absolute_exports(entries: &[ExportTableEntry]) {
    let mut exports = EXPORTS.write().unwrap_or_else(|e| e.into_inner());
    let index = Arc::make_mut(exports.dynamic.get_or_insert_with(Default::default));
    index.reserve(entries.len());
    for e in entries.iter().filter(|e| e.xentry != 0) {
        #[cfg(not(target_arch = "wasm32"))]
        let address = Some(e.xentry as usize);
        #[cfg(target_arch = "wasm32")]
        let address = u32::try_from(e.xentry).ok().and_then(crate::program::xentry_at);
        if let Some(address) = address {
            index.insert((e.mod_atom, e.fun_atom, e.arity), address);
        }
    }
    EXPORT_GENERATION.fetch_add(1, Ordering::Release);
}

/// Registers a compiled export (boxed entry point) for `apply`/`spawn`.
pub fn register_export(m: Eterm, f: Eterm, arity: u32, code: usize) {
    let mut exports = EXPORTS.write().unwrap_or_else(|e| e.into_inner());
    Arc::make_mut(exports.dynamic.get_or_insert_with(Default::default))
        .insert((m.atom_id(), f.atom_id(), arity), code);
    EXPORT_GENERATION.fetch_add(1, Ordering::Release);
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) mod fast_mfa {
    use super::{
        lookup_target, lookup_target_miss, CallResolution, Eterm, ExportKey, EXPORT_GENERATION,
    };
    use beamc_core::abi;
    use std::sync::atomic::{AtomicBool, Ordering};

    pub(crate) const ATOM_BITS: u32 = crate::atom::MAX_ATOMS.trailing_zeros() + abi::IMMED2_SHIFT;
    pub(crate) const HASH: u64 = 0x9E37_79B9_7F4A_7C15;
    const SLOTS: usize = 512;
    pub(crate) const BIF_BIT: u32 = 63;
    const BIF: u64 = 1 << BIF_BIT;
    pub(crate) const NIF_BIT: u32 = 62;
    const NIF: u64 = 1 << NIF_BIT;
    pub(crate) const INDEX_SHIFT: u32 = u64::BITS - SLOTS.trailing_zeros();
    const _: () = {
        assert!(crate::atom::MAX_ATOMS.is_power_of_two());
        assert!(SLOTS.is_power_of_two());
        assert!(2 * ATOM_BITS + abi::CTX_X_MAX_ARGS.next_power_of_two().trailing_zeros() <= NIF_BIT);
        assert!(core::mem::size_of::<Entry>().is_power_of_two());
        assert!(core::mem::offset_of!(crate::pad::CachePadded<std::sync::atomic::AtomicU64>, 0) == 0);
    };

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub(crate) struct Entry {
        pub(crate) key: u64,
        pub(crate) xentry: crate::abi_slot::AbiUsize, // BIF registry index when the key is tagged.
    }

    impl Entry {
        const EMPTY: Self = Self { key: 0, xentry: crate::abi_slot::pack(0) };
    }

    /// Owned by a normal scheduler. Only its currently executing process can
    /// read or refill it. The generation covers every entry in the cache.
    #[repr(C)]
    pub(crate) struct Cache {
        pub(crate) generation: u64,
        pub(crate) entries: [Entry; SLOTS],
    }

    static READY: AtomicBool = AtomicBool::new(false);

    /// Cache entries only after the boot-time on-load gates have been installed.
    pub(crate) fn enable() {
        READY.store(true, Ordering::Release);
    }

    impl Cache {
        pub(crate) const fn new() -> Self {
            Self {
                generation: 0,
                entries: [Entry::EMPTY; SLOTS],
            }
        }

        /// Records a permanently published NIF export. Callers must check
        /// `on_load::is_available(m)` first: `on_load::State::Loaded` is strictly
        /// monotonic (once a module's `blocked` bit is cleared, it never reverts),
        /// so cached NIF entries remain valid for every process thereafter.
        pub(super) fn insert_nif(&mut self, m: Eterm, f: Eterm, arity: u64, nif_ptr: usize) {
            if (m.0 | f.0) >> ATOM_BITS != 0 || !READY.load(Ordering::Acquire) {
                return;
            }
            // Read the generation first: a pattern set after it bumps the generation and
            // drops this entry, one set before it is seen by `is_traced`.
            let generation = EXPORT_GENERATION.load(Ordering::Acquire);
            if crate::trace::calls::is_traced(m.atom_id(), f.atom_id(), arity as u32) {
                return;
            }
            let packed = m.0 | (f.0 << ATOM_BITS) | (arity << (2 * ATOM_BITS));
            let index = (packed.wrapping_mul(HASH) >> INDEX_SHIFT) as usize;
            if self.generation != generation {
                self.entries.fill(Entry::EMPTY);
                self.generation = generation;
            }
            self.entries[index] = Entry {
                key: packed | NIF,
                xentry: crate::abi_slot::pack(nif_ptr),
            };
        }

        pub(super) fn resolve(
            &mut self,
            m: Eterm,
            f: Eterm,
            arity: u64,
            key: ExportKey,
        ) -> CallResolution {
            if (m.0 | f.0) >> ATOM_BITS != 0 || !READY.load(Ordering::Acquire) {
                return lookup_target::<true>(key).1;
            }

            let generation = EXPORT_GENERATION.load(Ordering::Acquire);
            let packed = m.0 | (f.0 << ATOM_BITS) | (arity << (2 * ATOM_BITS));
            let index = (packed.wrapping_mul(HASH) >> INDEX_SHIFT) as usize;
            let entry = self.entries[index];
            if self.generation == generation {
                if entry.key == packed {
                    return CallResolution::Export(crate::abi_slot::unpack(&entry.xentry));
                }
                if entry.key == (packed | BIF) {
                    return CallResolution::Bif(crate::abi_slot::unpack(&entry.xentry));
                }
            }

            let (generation, target) = lookup_target_miss::<true>(key, generation);
            // A traced call must reach the resolver each time.
            if crate::trace::calls::is_traced(key.0, key.1, key.2) {
                return target;
            }
            let entry = match target {
                // `beamrt_apply_mfa_thunk` runs what it finds here without `bif::gate_by_name`.
                CallResolution::Bif(index) if cacheable_bif(m, f) && crate::bif::runs_by_name(index, m, f) => Entry {
                    key: packed | BIF,
                    xentry: crate::abi_slot::pack(index),
                },
                CallResolution::Export(xentry)
                    if xentry != 0
                        && m != crate::atom!("erlang")
                        && m != crate::atom!("init")
                        && m != crate::atom!("code")
                        && crate::on_load::is_available(m) =>
                {
                    Entry { key: packed, xentry: crate::abi_slot::pack(xentry) }
                }
                _ => return target,
            };
            if generation == EXPORT_GENERATION.load(Ordering::Acquire) {
                if self.generation != generation {
                    self.entries.fill(Entry::EMPTY);
                    self.generation = generation;
                }
                self.entries[index] = entry;
            }
            target
        }
    }

    fn cacheable_bif(m: Eterm, f: Eterm) -> bool {
        // These wrappers can be superseded by the boot lifecycle. In
        // particular, code:ensure_loaded can pick a target from its argument.
        m != crate::atom!("init")
            && m != crate::atom!("code")
            && (m != crate::atom!("erlang")
                || f != crate::atom!("apply"))
    }
}

pub fn lookup_export(m: Eterm, f: Eterm, arity: u32) -> Option<usize> {
    if !m.is_atom() || !f.is_atom() {
        return None;
    }
    lookup_export_key((m.atom_id(), f.atom_id(), arity))
}

fn lookup_export_key(key: ExportKey) -> Option<usize> {
    match lookup_target::<false>(key).1 {
        CallResolution::Export(code) => Some(code),
        _ => None,
    }
}

fn lookup_target<const WITH_BIFS: bool>(key: ExportKey) -> (u64, CallResolution) {
    let generation = EXPORT_GENERATION.load(Ordering::Acquire);
    EXPORT_CACHE
        .try_with(|cache| {
            let slot = &cache.table()[export_cache_index(key)];
            let entry = slot.get();
            if entry.generation == generation
                && entry.key == key
                && entry.with_bifs == WITH_BIFS
            {
                return (generation, entry.resolution());
            }
            let (generation, target) = lookup_target_miss::<WITH_BIFS>(key, generation);
            // The thread goes from scope to scope with this cache, so it has the names only that
            // mean the same in each.
            if crate::program::island_of(key.0) == 0 {
                slot.set(CachedExport::from_parts(generation, key, target, WITH_BIFS));
            }
            (generation, target)
        })
        .unwrap_or_else(|_| lookup_target_miss::<WITH_BIFS>(key, generation))
}

#[cold]
fn lookup_target_miss<const WITH_BIFS: bool>(
    key: ExportKey,
    generation: u64,
) -> (u64, CallResolution) {
    // The compiler resolves a call BIF first exactly for `bif_first` names (OTP modules such as
    // lists export stubs for their BIFs). Any other registered builtin implements a function OTP
    // defines in Erlang: the program's export goes first, as a static call does, and the builtin
    // stands in only when the program has no such export.
    let bif = if WITH_BIFS {
        bif::lookup_atoms(key.0, key.1, key.2 as usize)
    } else {
        None
    };
    if bif.is_some() && bif_first_key(key) {
        return (generation, choose_target(bif, true, None));
    }
    let (generation, code) = snapshot_export(key, generation);
    let code = code.filter(|_| crate::program::is_callable(key.0));
    (generation, choose_target(bif, false, code))
}

/// `beamc_core::ssa::bifs::bif_first` on the names of an export key (the resolver's miss path).
fn bif_first_key(key: ExportKey) -> bool {
    match (atom::name(key.0), atom::name(key.1)) {
        (Some(m), Some(f)) => beamc_core::ssa::bifs::bif_first(m, f, key.2),
        _ => false,
    }
}

#[no_mangle]
pub extern "C" fn beamrt_register_export(m: u64, f: u64, arity: u32, code: usize) {
    register_export(Eterm(m), Eterm(f), arity, code);
}

/// Registers the program's atom table (`names[i]` gets id `first_id + i`). Returns 0 on success.
///
/// # Safety
/// `names` must point to `n` NUL-terminated strings.
#[no_mangle]
pub unsafe extern "C" fn beamrt_register_atoms(
    names: *const *const core::ffi::c_char,
    n: usize,
    first_id: u32,
) -> i32 {
    let v: Vec<String> = (0..n)
        .map(|i| {
            core::ffi::CStr::from_ptr(*names.add(i))
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    let r: Vec<&str> = v.iter().map(|s| s.as_str()).collect();
    match atom::register_program_atoms(first_id, &r) {
        Ok(()) => 0,
        Err(_) => -1,
    }
}

/// BIF table index for `{M, F, Arity}` or -1.
#[no_mangle]
pub extern "C" fn beamrt_bif_lookup(m: u64, f: u64, arity: u32) -> i64 {
    bif::lookup(Eterm(m), Eterm(f), arity as usize)
        .map(|i| i as i64)
        .unwrap_or(-1)
}

// ------------------------------------------------------------------------------------------
// Scheduling: yield, GC, stack, exceptions
// ------------------------------------------------------------------------------------------

/// `beamrt_yield(ctx)`: ends the time slice (reductions exhausted). Compiled code reloads
/// `reds_left`/`heap_top` from `ctx` afterwards.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_yield(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        "mov rax, [rdi + {lo}]",
        "cmp rsp, rax",
        "jb 2f",
        "mov rax, [rdi + {hi}]",
        "cmp rsp, rax",
        "jae 2f",
        // Process stack (Rust-native / direct caller): spill canonical CSRs to
        // `Process::cs_regs`, switch out, and reload them on resume so any GC
        // forwarding updates applied while suspended are observed.
        "mov rax, [rsp]",
        "mov [rdi + {spc}], rax",
        "lea rax, [rsp + 8]",
        "mov [rdi + {ssp}], rax",
        "mov [rdi + {cs}], rbx",
        "mov [rdi + {cs} + 8], rbp",
        "mov [rdi + {cs} + 16], r12",
        "mov qword ptr [rdi + {reason}], {y}",
        "mov rbx, rdi",
        "sub rsp, 8",
        crate::asm_ctx::call_out!(),
        "add rsp, 8",
        "mov rbp, [rbx + {cs} + 8]",
        "mov r12, [rbx + {cs} + 16]",
        "mov rbx, [rbx + {cs}]",
        "ret",
        // OS stack (beamc code): suspend; resumption "returns" to `saved_pc`.
        "2:",
        "mov qword ptr [rdi + {reason}], {y}",
        "mov qword ptr [rdi + {rf}], 0",
        "jmp {suspend}",
        lo = const crate::process::OFF_STACK_LO,
        hi = const crate::process::OFF_STACK_HI,
        spc = const abi::CTX_OFF_SAVED_PC,
        ssp = const abi::CTX_OFF_SAVED_SP,
        cs = const crate::process::OFF_CS_REGS,
        reason = const crate::process::OFF_YIELD_REASON,
        rf = const crate::process::OFF_RESUME_FN,
        y = const Y_YIELD,
        suspend = sym crate::asm_ctx::beamrt_t2_suspend,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_yield(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        "ldr x9, [x0, #{lo}]",
        "mov x10, sp",
        "cmp x10, x9",
        "b.lo 2f",
        "ldr x9, [x0, #{hi}]",
        "cmp x10, x9",
        "b.hs 2f",
        "str x30, [x0, #{spc}]",
        "mov x9, sp",
        "str x9, [x0, #{ssp}]",
        "add x9, x0, #{cs}",
        "stp x19, x20, [x9, #0]",
        "stp x21, x22, [x9, #16]",
        "stp x23, x24, [x9, #32]",
        "str x25, [x9, #48]",
        "mov x9, #{y}",
        "str x9, [x0, #{reason}]",
        "stp x29, x30, [sp, #-16]!",
        "mov x29, sp",
        "mov x19, x0",
        crate::asm_ctx::call_out!(),
        "add x9, x19, #{cs}",
        "ldp x20, x21, [x9, #8]",
        "ldp x22, x23, [x9, #24]",
        "ldp x24, x25, [x9, #40]",
        "ldr x19, [x9, #0]",
        "ldp x29, x30, [sp], #16",
        "ret",
        "2:",
        "mov x9, #{y}",
        "str x9, [x0, #{reason}]",
        "str xzr, [x0, #{rf}]",
        "b {suspend}",
        lo = const crate::process::OFF_STACK_LO,
        hi = const crate::process::OFF_STACK_HI,
        spc = const abi::CTX_OFF_SAVED_PC,
        ssp = const abi::CTX_OFF_SAVED_SP,
        cs = const crate::process::OFF_CS_REGS,
        reason = const crate::process::OFF_YIELD_REASON,
        rf = const crate::process::OFF_RESUME_FN,
        y = const Y_YIELD,
        suspend = sym crate::asm_ctx::beamrt_t2_suspend,
    )
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub unsafe extern "C" fn beamrt_yield(ctx: *mut ProcessCtx) -> u64 {
    crate::wasm::check_block(ctx, || {
        let p = unsafe { from_ctx(ctx) };
        if p.pending_exit.is_some() {
            return scheduler::exit_helper(p);
        }
        p.set_resume_fn(0);
        p.wasm.resume_resolver = false;
        p.wasm.resume_helper = 0;
        p.yield_reason = Y_YIELD;
        BLOCK
    })
}

extern "C" fn gc_alloc_impl(ctx: *mut ProcessCtx, need: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let need = need as usize;
    // beamc keeps every live value in StackMap'd frame slots at a heap check; the x registers
    // only hold stale call arguments, which must not be resurrected as roots.
    p.live_x = 0;
    p.ctx.x_regs = [Eterm::NIL.0; abi::CTX_X_REG_COUNT];
    #[cfg(target_arch = "wasm32")]
    let stress = crate::wasm::stress_gc();
    #[cfg(not(target_arch = "wasm32"))]
    let stress = false;
    if stress || p.heap_free() < need || p.gc_wanted() || p.heap.minor_since_major >= p.heap.fullsweep_after {
        gc::collect(p, need, false);
        if p.pending_exit.is_some() {
            return scheduler::exit_helper(p);
        }
        if p.heap_free() < need {
            // The caller bump-allocates `need` words next: never let it write past the block.
            // The collector sizes its spaces so that this cannot happen (it ends the instance
            // when it cannot get them): a runtime bug, not memory running out.
            crate::fatal::collection_short(p.heap_free(), need);
        }
    }
    p.live_x = abi::CTX_X_REG_COUNT;
    p.ctx.heap_top() as u64
}
crate::gc_thunk!(
    /// `beamrt_gc_alloc(ctx, need_words)`: guarantees `heap_top + need_words <= heap_limit`
    /// (running a per-process GC driven by the caller's stack maps if needed). The caller
    /// bump-allocates itself after reloading `heap_top`; the current `heap_top` is returned.
    beamrt_gc_alloc, beamrt_gc_alloc_legacy => gc_alloc_impl; (ctx: *mut ProcessCtx, need: u64)
);

/// Hard per-process stack ceiling kept above `stack_lo` and at least 4 KiB above
/// `STACK_LOW_WATER`, so provably leaf / tail-only functions with
/// `frame <= LEAF_MAX_FRAME_NO_GROW` can omit prologue `GrowStack` checks without ever
/// reaching `STACK_LOW_WATER` or the guard page.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) const STACK_GUARD: usize = crate::asm_ctx::STACK_LOW_WATER + 4096;
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(
    STACK_GUARD
        >= crate::asm_ctx::STACK_LOW_WATER
            + (beamc_core::abi_names::native_thunk::LEAF_MAX_FRAME_NO_GROW as usize)
            + 1024
);

/// `R-RT-STACK-LIMIT`: the runtime keeps `stack_limit >= stack_lo + STACK_GUARD`. Below the
/// limit a certified leaf may use its frame (`mach_verify::cert::STACK_GUARD`, no stack probe),
/// the entry return address and one runtime-call return address; below those sits `ctx.x_extra`
/// (`CTX_X_EXTRA_COUNT` words at `stack_lo`). The four add up to the runtime guard exactly.
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(
    beamc_core::mach_verify::cert::STACK_GUARD as usize + 8 + 8 + abi::CTX_X_EXTRA_COUNT * 8 == STACK_GUARD
);

#[cfg(not(target_arch = "wasm32"))]
extern "C" fn grow_stack_impl(ctx: *mut ProcessCtx, need: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let limit = p.ctx.stack_limit() as usize;
    let min_limit = p.stack_lo().saturating_add(STACK_GUARD);
    let avail = limit.saturating_sub(min_limit) & !15;
    let need_aligned = usize::try_from(need)
        .ok()
        .and_then(|n| n.checked_next_multiple_of(16));
    let Some(need_aligned) = need_aligned.filter(|&n| n <= avail) else {
        return stack_exhausted(p, Caller::Compiled);
    };
    let used = (p.stack_hi() & !15).saturating_sub(limit);
    // Double the committed window while room remains, clamping to `avail` so `used > reserve/2`
    // can still commit the upper half of the virtual stack reservation instead of faulting early.
    // Where the scope has no room for that, it is by the frame only.
    let doubled = if used <= crate::scope::room() { used.checked_next_multiple_of(16).unwrap_or(avail) } else { 0 };
    let grow = need_aligned.max(doubled).min(avail);
    // Compiled code goes on with the reductions it has, whatever the account says afterwards.
    if !crate::scope::has_room(grow) {
        return stack_exhausted(p, Caller::Compiled);
    }
    let new_limit = limit - grow;
    lower_stack_limit(p, new_limit);
    new_limit as u64
}

/// Gives the process the stack down to `limit`, charged to the account of its scope.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn lower_stack_limit(p: &mut Process, limit: usize) {
    let before = p.stack_pages();
    p.ctx.set_stack_limit(limit as *mut u64);
    crate::account::other((p.stack_pages() - before) as i64);
}

/// Who asked for stack that the reservation cannot give.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Caller {
    /// Compiled code (`beamrt_grow_stack` from a `GrowStack` prologue), which does not check the
    /// result: it would run off the reservation.
    Compiled,
    /// Rust entering compiled code (`call_xentry`), which checks for `NON_VALUE`.
    Rust,
}

/// Whether the exhausted reservation ends the process (`system_limit`) rather than returning 0
/// with `system_limit` pending: always for compiled code, whatever process runs it (the portable
/// service, a Rust-native process, runs compiled code through `call_xentry` too); from Rust, for a
/// compiled process (spawned or boot), whose Rust entry has nothing to return to.
#[cfg(not(target_arch = "wasm32"))]
fn exhaustion_ends_process(p: &Process, caller: Caller) -> bool {
    // No scheduler OS stack means nothing to exit to. For `Caller::Compiled` that happens only in
    // unit tests calling `grow_stack_impl` directly: the grow thunk switches to `sched_os_sp`
    // before it enters Rust, so production compiled code always has one.
    !p.ctx.sched_os_sp().is_null() && (caller == Caller::Compiled || !p.is_rust_native())
}

/// The process's stack reservation cannot give what it needs. Returns 0 with `system_limit`
/// pending, or, where [`exhaustion_ends_process`], ends the process with `system_limit`
/// instead of letting it run off its reservation (R-GROW).
#[cfg(not(target_arch = "wasm32"))]
fn stack_exhausted(p: &mut Process, caller: Caller) -> u64 {
    if exhaustion_ends_process(p, caller) {
        p.pending_exit = crate::process::PendingExit::Some(OwnedTerm::immediate(Eterm::from_atom(
            abi::ATOM_SYSTEM_LIMIT,
        )));
        return scheduler::exit_helper(p);
    }
    fail(p, Exc::system_limit());
    0
}

/// Bytes [`beamrt_call_xentry`](crate::asm_ctx::beamrt_call_xentry) puts below its caller's
/// stack pointer before the entry's first instruction: its return address, its saved
/// registers, and the return address of its call to the entry (x86-64); its register save
/// area (AArch64, where calls push nothing).
#[cfg(target_arch = "x86_64")]
const XENTRY_FRAME: usize = 8 + 56 + 8;
#[cfg(target_arch = "aarch64")]
const XENTRY_FRAME: usize = 160;

/// The one way the runtime enters compiled code from Rust: calls the x-entry `entry` of the
/// process `ctx` from Rust on its stack, as
/// [`beamrt_call_xentry`](crate::asm_ctx::beamrt_call_xentry), and the entry starts
/// - with no exit pending: the signals that reached the process are taken first, and a
///   process with an exit pending (`exit(Pid, kill)` while the Rust adapter ran) ends here as
///   at any other point where it takes its signals ([`scheduler::exit_helper`]) and runs no
///   compiled code. A scheduler slice of a compiled process starts with no exit pending
///   (`prepare_slice`), but a Rust-native process (the portable service) calls compiled code
///   in the middle of its slice;
/// - with `stack_limit <= sp`. The initial limit is a fixed distance below the top of the
///   stack, and the Rust frames that run before the first entry (the trampoline, the entry
///   adapter) are not bounded by it. Compiled code would lower the limit with
///   `beamrt_grow_stack` at its first prologue check anyway; this does it before the call.
///   When the reservation cannot give that much, the process ends as `beamrt_grow_stack`
///   ends it ([`stack_exhausted`]).
///
/// Its callers: spawned processes (`apply_entry`), the boot process (`boot_entry`) and the
/// portable service (`stdio::user_entry`).
///
/// # Safety
/// `ctx` is the running process's context and `entry` an x-entry of the loaded program.
#[cfg(not(target_arch = "wasm32"))]
#[inline(never)]
pub unsafe fn call_xentry(ctx: *mut ProcessCtx, entry: usize) -> u64 {
    if let Some(result) = prepare_xentry(ctx) {
        return result;
    }
    unsafe { crate::asm_ctx::beamrt_call_xentry(ctx, entry) }
}

// End every frame which could access TLS before entering compiled code.
#[cfg(not(target_arch = "wasm32"))]
#[inline(never)]
fn prepare_xentry(ctx: *mut ProcessCtx) -> Option<u64> {
    let p = unsafe { from_ctx(ctx) };
    #[cfg(test)]
    assert!(!p.in_bif, "a builtin entered compiled code");
    scheduler::fetch_signals(p);
    if p.pending_exit.is_some() {
        return Some(scheduler::exit_helper(p));
    }
    // The adapter calls compiled code from the frame above this one.
    let sp = crate::asm_ctx::current_sp();
    if sp >= p.stack_lo() && sp < p.stack_hi() {
        let floor = sp.saturating_sub(XENTRY_FRAME) & !15;
        if p.ctx.stack_limit() as usize > floor {
            if floor < p.stack_lo().saturating_add(STACK_GUARD) {
                stack_exhausted(p, Caller::Rust);
                return Some(NON_VALUE);
            }
            lower_stack_limit(p, floor);
        }
        debug_assert!(p.ctx.stack_limit() as usize <= floor);
    }
    None
}

// Only boot and stdio can suspend in Rust after an x-entry returns. Its
// last compiled anchor is then stale. Spawned processes exit immediately.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn discard_entry(p: &mut Process) {
    if !crate::certified::enabled() {
        p.ctx.set_saved_sp(0);
        p.ctx.set_saved_pc(0);
        p.return_marks = None;
    }
}

#[cfg(not(target_arch = "wasm32"))]
crate::os_thunk!(
    /// `beamrt_grow_stack(ctx, need_bytes) -> new stack_limit` (O(1): the reservation is
    /// committed lazily). When the reservation is exhausted it does not return: the process ends
    /// with `system_limit` (R-GROW, [`exhaustion_ends_process`]).
    beamrt_grow_stack => grow_stack_impl; (ctx: *mut ProcessCtx, need: u64)
);

extern "C" fn raise_impl(ctx: *mut ProcessCtx, class: u64, reason: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    if class != abi::EXC_NONE {
        record_exception(p, class, Eterm(reason), ExcTrace::Capture);
    } else if Eterm(p.ctx.exc_trace).is_nil() && p.raw_trace.is_empty() {
        gc::record_exception_trace(p);
    }
    NON_VALUE
}
crate::gc_thunk!(
    /// `beamrt_raise(ctx, class, reason)`: records the exception (class 0 keeps the pending
    /// one) and its raw stack trace, and returns THE_NON_VALUE; the compiled caller then
    /// propagates it by returning THE_NON_VALUE (or branches to its local handler).
    beamrt_raise, beamrt_raise_legacy => raise_impl; (ctx: *mut ProcessCtx, class: u64, reason: u64)
);

/// Builds the exit reason of a process whose entry returned with an uncaught exception
/// (`ctx.exc_class != 0`): `Reason` for `exit`, `{Reason, Stack}` for `error`,
/// `{{nocatch, Reason}, Stack}` for `throw`.
pub fn uncaught_exit_reason(p: &mut Process) -> OwnedTerm {
    if Eterm(p.ctx.exc_trace).is_tuple() {
        materialize_trace(p);
    }
    let r = Eterm(p.ctx.exc_reason);
    let pcs = std::mem::take(&mut p.raw_trace);
    // An already materialized trace (e.g. `undef`'s leading `{M, F, Args, []}` frame) wins.
    let built = Eterm(p.ctx.exc_trace);
    let built = (built.is_list() && !built.is_nil()).then_some(built);
    let exit = match p.ctx.exc_class {
        abi::EXC_EXIT => OwnedTerm::copy_of(r),
        abi::EXC_THROW => OwnedTerm::build(|f| {
            let v = heap::copy_term(r, f);
            let st = match built {
                Some(t) => heap::copy_term(t, f),
                None => gc::build_stacktrace(f, &pcs),
            };
            let nc = heap::make_tuple(f, &[crate::atom!("nocatch"), v]);
            heap::make_tuple(f, &[nc, st])
        }),
        _ => OwnedTerm::build(|f| {
            let v = heap::copy_term(r, f);
            let st = match built {
                Some(t) => heap::copy_term(t, f),
                None => gc::build_stacktrace(f, &pcs),
            };
            heap::make_tuple(f, &[v, st])
        }),
    };
    p.raw_trace = pcs;
    exit
}

extern "C" fn build_stacktrace_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    materialize_trace(p).0
}
crate::os_thunk!(
    /// Materializes the lazy stacktrace of the last exception (unfolding inlined frames).
    beamrt_build_stacktrace => build_stacktrace_impl; (ctx: *mut ProcessCtx)
);

// ------------------------------------------------------------------------------------------
// Arithmetic / comparison
// ------------------------------------------------------------------------------------------

macro_rules! arith_helper {
    ($sym:ident, $imp:ident, $f:path, $doc:literal) => {
        extern "C" fn $imp(ctx: *mut ProcessCtx, a: u64, b: u64) -> u64 {
            let p = unsafe { from_ctx(ctx) };
            let r = $f(p, Eterm(a), Eterm(b));
            ret(p, r)
        }
        crate::os_thunk!(#[doc = $doc] $sym => $imp; (ctx: *mut ProcessCtx, a: u64, b: u64));
    };
}
arith_helper!(
    beamrt_bif_add,
    add_impl,
    bif::add,
    "`A + B` (slow path: bignums, floats, overflow)."
);
arith_helper!(beamrt_bif_sub, sub_impl, bif::sub, "`A - B`.");
macro_rules! trapping_arith_helper {
    ($sym:ident, $legacy:ident, $imp:ident, $operation:ident) => {
        extern "C" fn $imp(ctx: *mut ProcessCtx, a: u64, b: u64) -> u64 {
            let p = unsafe { from_ctx(ctx) };
            let result = crate::bignum::arithmetic(p, Eterm(a), Eterm(b), crate::bignum::Operation::$operation);
            if result.is_err_and(|error| error.is_trap()) {
                p.yield_reason = Y_YIELD;
                return BLOCK;
            }
            ret(p, result)
        }
        crate::blocking_thunk!($sym, $legacy => $imp; (ctx: *mut ProcessCtx, a: u64, b: u64));
    };
}

trapping_arith_helper!(beamrt_bif_mul, beamrt_bif_mul_legacy, mul_impl, Mul);
trapping_arith_helper!(beamrt_bif_int_div, beamrt_bif_int_div_legacy, div_impl, Div);
trapping_arith_helper!(beamrt_bif_rem, beamrt_bif_rem_legacy, rem_impl, Rem);
arith_helper!(beamrt_bif_fdiv, fdiv_impl, bif::fdiv, "`A / B`.");

/// Cross-crate contract (`beamc-core::encode::function_meta::rt_sym_needs_stack_map`):
/// `beamrt_bif_cmp` / `cmp_impl` must NEVER allocate on the process heap, trigger GC,
/// raise an exception, or yield/suspend. `beamc-core` relies on this invariant to omit
/// a dedicated `StackMap`/`Pcln` entry for `beamrt_bif_cmp` callsites. If reduction
/// preemption or heap allocation is ever added here, update `rt_sym_needs_stack_map`
/// in `crates/beamc-core` in the same change.
pub(crate) extern "C" fn cmp_impl(_ctx: *mut ProcessCtx, a: u64, b: u64, exact: u64) -> u64 {
    if exact != 0 {
        return (!crate::term::eq_exact(Eterm(a), Eterm(b))) as u64;
    }
    crate::term::cmp(Eterm(a), Eterm(b)) as i64 as u64
}
crate::os_thunk!(
    /// `beamrt_bif_cmp(ctx, A, B, Exact)`: `Exact == 0` → total term order with `==` number
    /// semantics (-1, 0, 1); `Exact != 0` → 0 iff `A =:= B` (else 1).
    /// See `cmp_impl` for the `rt_sym_needs_stack_map` no-GC / no-alloc / no-yield contract.
    beamrt_bif_cmp => cmp_impl; (ctx: *mut ProcessCtx, a: u64, b: u64, exact: u64)
);

extern "C" fn eq_exact_impl(_ctx: *mut ProcessCtx, a: u64, b: u64) -> u64 {
    crate::term::eq_exact(Eterm(a), Eterm(b)) as u64
}
crate::os_thunk!(
    /// `A =:= B` for boxed terms: returns 1 or 0.
    beamrt_bif_eq_exact => eq_exact_impl; (ctx: *mut ProcessCtx, a: u64, b: u64)
);

// ------------------------------------------------------------------------------------------
// Generic BIF calls (with traps)
// ------------------------------------------------------------------------------------------

extern "C" fn call_bif_impl(ctx: *mut ProcessCtx, idx: u64, args: *const u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let entry = bif::registered().get(idx as usize);
    let n = entry.map(|b| b.arity as usize).unwrap_or(0);
    let argv: Vec<Eterm> = (0..n).map(|i| Eterm(unsafe { *args.add(i) })).collect();
    match bif::call(p, idx as usize, &argv) {
        Ok(t) => t.0,
        Err(e) => match entry {
            Some(entry) => bif_failure_with(p, e, entry, &argv),
            None => fail(p, e),
        },
    }
}

pub(crate) fn bif_failure_with(
    p: &mut Process,
    e: Exc,
    entry: &bif::BifEntry,
    argv: &[Eterm],
) -> u64 {
    match e.class {
        bif::EXC_TRAP => p.yield_reason = Y_YIELD,
        bif::EXC_WAIT => p.yield_reason = Y_WAIT,
        bif::EXC_HIBERNATE => p.yield_reason = Y_HIBERNATE,
        #[cfg(target_arch = "wasm32")]
        bif::EXC_KILL => return scheduler::exit_helper(p),
        bif::EXC_FALLBACK => {
            debug_assert!(false, "EXC_FALLBACK must be handled in run_bif_xregs");
            let m = Eterm::from_atom(crate::atom::intern(entry.module));
            let f = Eterm::from_atom(crate::atom::intern(entry.name));
            return undef(p, m, f, argv.len() as u64);
        }
        _ => {
            let r = fail(p, e);
            attach_bif_stacktrace(p, entry, argv, e);
            return r;
        }
    }
    BLOCK
}

/// The options of `erlang:error/3`, as OTP 29.1.2 reads them (`error_3`, `erts/emulator/beam/bif.c`):
/// the last `{error_info, Map}`, and none at all if the list is improper or has any other element.
fn error_info_from_options(options: Eterm) -> Option<Eterm> {
    options.proper_list_len()?;
    let key = crate::atom!("error_info");
    let mut info = None;
    for item in options.list_iter() {
        match item.is_tuple().then(|| item.tuple_elems()) {
            Some(&[k, map]) if k == key && map.is_map() => info = Some(map),
            _ => return None,
        }
    }
    info
}

/// Whether an error raised by `entry` gets the BIF's own frame `{M, F, Args, Info}` on top
/// of its stack trace, as every failing BIF does in OTP 29 (`save_stacktrace`,
/// `erts/emulator/beam/beam_common.c`) except `error/1,2,3`, `exit/1` and `throw/1`, whose
/// trace is the caller's. `raise/3` with a valid class re-raises with the caller's trace too.
fn bif_frame_on_error(entry: &bif::BifEntry, argv: &[Eterm]) -> bool {
    if entry.module != "erlang" {
        return true;
    }
    match (entry.name, entry.arity) {
        ("error", 1..=3) | ("exit", 1) | ("throw", 1) => false,
        ("raise", 3) => ![abi::ATOM_ERROR, abi::ATOM_EXIT, abi::ATOM_THROW]
            .iter()
            .any(|&class| argv.first() == Some(&Eterm::from_atom(class))),
        _ => true,
    }
}

/// The module whose `format_error/2` explains a BIF's errors, which OTP 29 names in the BIF
/// frame's `error_info` (`save_stacktrace`, `erts/emulator/beam/beam_common.c`); `None` for
/// the other modules, whose BIF frames carry no `error_info`.
fn bif_error_module(module: &str) -> Option<Eterm> {
    match module {
        "atomics" | "counters" | "erlang" | "erts_internal" | "persistent_term" => {
            Some(crate::atom!("erl_erts_errors"))
        }
        "code" | "os" => Some(crate::atom!("erl_kernel_errors")),
        "binary" | "ets" | "lists" | "maps" | "math" | "re" | "unicode" => {
            Some(crate::atom!("erl_stdlib_errors"))
        }
        _ => None,
    }
}

fn attach_bif_stacktrace(p: &mut Process, entry: &bif::BifEntry, argv: &[Eterm], e: Exc) {
    // `erlang:error/2` and `erlang:error/3` annotate the caller's top frame with
    // the explicit `Args` list (only when it is a proper list) and optional
    // `{error_info, Map}` location entry.
    if entry.module == "erlang"
        && entry.name == "error"
        && (entry.arity == 2 || entry.arity == 3)
        && argv.len() >= 2
    {
        let pcs = std::mem::take(&mut p.raw_trace);
        let built = gc::build_stacktrace(p, &pcs);
        if built.is_cons() {
            let top = built.head();
            let tail = built.tail();
            if top.is_tuple() {
                if let &[tm, tf, tarity, tloc] = top.tuple_elems() {
                    let new_arity = if argv[1].proper_list_len().is_some() {
                        argv[1]
                    } else {
                        tarity
                    };
                    let new_loc = if entry.arity == 3 && argv.len() >= 3 {
                        if let Some(info_map) = error_info_from_options(argv[2]) {
                            let mut loc: Vec<_> = tloc.list_iter().collect();
                            loc.push(heap::make_tuple(p, &[crate::atom!("error_info"), info_map]));
                            heap::make_list(p, &loc)
                        } else {
                            tloc
                        }
                    } else {
                        tloc
                    };
                    let new_top = heap::make_tuple(p, &[tm, tf, new_arity, new_loc]);
                    p.ctx.exc_trace = heap::make_cons(p, new_top, tail).0;
                }
            }
        }
        p.raw_trace = pcs;
        return;
    }
    if e.class != abi::EXC_ERROR || !bif_frame_on_error(entry, argv) {
        return;
    }
    let err_mod = bif_error_module(entry.module);
    let depth = crate::bif_apps::backtrace_depth();
    if depth == 0 {
        p.raw_trace.clear();
        p.ctx.exc_trace = Eterm::NIL.0;
        return;
    }
    let cause = match entry.module {
        "re" => crate::re::error_cause(entry.name, argv),
        _ => None,
    };
    let pcs = std::mem::take(&mut p.raw_trace);
    let m = crate::atom::atom(entry.module);
    let f = crate::atom::atom(entry.name);
    let args_list = heap::make_list(p, argv);
    // `[{error_info, #{module => M}}]` for a module whose errors OTP formats, else `[]`.
    let extra = match err_mod {
        Some(err_mod) => {
            let info_map = match cause {
                Some(c) => map::from_pairs(
                    p,
                    &[
                        (crate::atom!("cause"), crate::atom::atom(c)),
                        (crate::atom!("module"), err_mod),
                    ],
                ),
                None => map::from_pairs(p, &[(crate::atom!("module"), err_mod)]),
            };
            let info_pair = heap::make_tuple(p, &[crate::atom!("error_info"), info_map]);
            heap::make_list(p, &[info_pair])
        }
        None => Eterm::NIL,
    };
    // The frame alone: the rest stays raw until the stack trace is used, as for any other
    // exception (`try ... catch error:badarg -> ...` in a loop never builds it).
    p.ctx.exc_trace = heap::make_tuple(p, &[m, f, args_list, extra]).0;
    p.raw_trace = pcs;
}

/// The pending exception's stack trace as a term, built now if it is still raw. `exc_trace`
/// is `[]` (all raw), a list (built), or a failing BIF's frame `{M, F, Args, Info}` waiting
/// on top of the raw trace (`attach_bif_stacktrace`).
pub(crate) fn materialize_trace(p: &mut Process) -> Eterm {
    let t = Eterm(p.ctx.exc_trace);
    if t.is_list() && !t.is_nil() {
        return t;
    }
    let pcs = p.raw_trace.clone();
    let st = if t.is_tuple() {
        let depth = crate::bif_apps::backtrace_depth();
        let rest = gc::build_stacktrace_limited(p, &pcs, depth.saturating_sub(1));
        heap::make_cons(p, t, rest)
    } else {
        gc::build_stacktrace(p, &pcs)
    };
    p.ctx.exc_trace = st.0;
    st
}
crate::blocking_thunk!(
    /// `beamrt_call_bif(ctx, bif_index, args) -> result`; long BIFs trap (the process yields
    /// and the BIF continues in the next time slice).
    beamrt_call_bif, beamrt_call_bif_legacy => call_bif_impl; (ctx: *mut ProcessCtx, idx: u64, args: *const u64)
);

// ------------------------------------------------------------------------------------------
// apply / funs (resolver protocol)
// ------------------------------------------------------------------------------------------

/// `beamc_xret` of the registered program (falls back to the runtime's own copy).
/// Read by every resolver call that runs a BIF: kept off lines that other globals write.
static XRET: crate::pad::CachePadded<AtomicUsize> =
    crate::pad::CachePadded::new(AtomicUsize::new(0));

/// Address of the BEAM-ABI "return `x_regs[0]`" stub resolvers hand out after running a
/// BIF or NIF themselves.
pub fn xret_addr() -> usize {
    let entry = XRET.load(Ordering::Relaxed);
    #[cfg(not(target_arch = "wasm32"))]
    if entry == 0 {
        return crate::asm_ctx::beamrt_xret as *const () as usize;
    }
    entry
}

/// Registers the compiled program's `beamc_xret`.
pub fn set_xret(addr: usize) {
    XRET.store(addr, Ordering::Relaxed);
}

/// Raises `error:undef` for a call of `M:F/Arity` whose arguments are in `x_regs`. As in
/// OTP, the stacktrace starts with the missing function itself, `{M, F, Args, []}`.
fn undef(p: &mut Process, m: Eterm, f: Eterm, arity: u64) -> u64 {
    fail(p, Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)));
    let args = call_args(p, arity);
    let frame = heap::make_tuple(p, &[m, f, args, Eterm::NIL]);
    push_call_frame(p, frame)
}

/// Raises `error:badarg` for a call `M:F(Args)` (arguments in `x_regs`) whose `M` or `F` is
/// not an atom. As in OTP, the stacktrace starts with
/// `{erlang, apply, [M, F, Args], [{error_info, #{module => erl_erts_errors}}]}`.
fn bad_apply(p: &mut Process, m: Eterm, f: Eterm, arity: u64) -> u64 {
    fail(p, Exc::badarg());
    let args = call_args(p, arity);
    let apply_args = heap::make_list(p, &[m, f, args]);
    let info_map = map::from_pairs(p, &[(crate::atom!("module"), crate::atom!("erl_erts_errors"))]);
    let info_pair = heap::make_tuple(p, &[crate::atom!("error_info"), info_map]);
    let extra = heap::make_list(p, &[info_pair]);
    let frame =
        heap::make_tuple(p, &[crate::atom!("erlang"), crate::atom!("apply"), apply_args, extra]);
    push_call_frame(p, frame)
}

/// The argument list `x[0..arity]` of a failed call. Past the argument bank
/// (`arity > CTX_X_MAX_ARGS`) the frame carries the integer `arity` instead, for `undef`
/// and `badarg` alike.
fn call_args(p: &mut Process, arity: u64) -> Eterm {
    let n = arity.min(abi::CTX_X_MAX_ARGS as u64) as usize;
    if arity > n as u64 {
        return Eterm::small(arity as i64);
    }
    let args: Vec<Eterm> = (0..n).map(|i| p.x(i)).collect();
    heap::make_list(p, &args)
}

/// Puts `frame` on top of the raw stacktrace `fail` just recorded; returns 0.
fn push_call_frame(p: &mut Process, frame: Eterm) -> u64 {
    // `fail` left `exc_trace` empty, so nothing above is a root yet; build the rest.
    let pcs = std::mem::take(&mut p.raw_trace);
    let rest = gc::build_stacktrace(p, &pcs);
    let st = heap::make_cons(p, frame, rest);
    p.ctx.exc_trace = st.0;
    p.raw_trace = pcs;
    0
}

/// Runs BIF `idx` on `x_regs[0..arity]`: result into `x_regs[0]` and `beamc_xret` returned.
pub(crate) fn run_bif_xregs(p: &mut Process, idx: usize, arity: usize) -> u64 {
    // Arguments on the OS stack (no per-call allocation) for the common arities.
    let one;
    let mut small = [core::mem::MaybeUninit::uninit(); abi::CTX_X_REG_COUNT];
    let heap_argv: Vec<Eterm>;
    let argv: &[Eterm] = if arity == 1 {
        one = [p.x(0)];
        &one
    } else if arity <= small.len() {
        for (d, x) in small[..arity].iter_mut().zip(&p.ctx.x_regs[..arity]) {
            d.write(Eterm(*x));
        }
        // Every element in the borrowed prefix was written above.
        unsafe { core::slice::from_raw_parts(small.as_ptr().cast(), arity) }
    } else {
        heap_argv = (0..arity).map(|i| p.x(i)).collect();
        &heap_argv
    };
    p.live_x = arity;
    let r = bif::call(p, idx, argv);
    p.live_x = abi::CTX_X_REG_COUNT;
    match r {
        Ok(t) => {
            p.set_x(0, t);
            xret_addr() as u64
        }
        Err(e) if e.class == bif::EXC_ENTER => e.reason.0,
        Err(e) if e.is_fallback() => {
            let entry = &bif::registered()[idx];
            let m_id = crate::atom::intern(entry.module);
            let f_id = crate::atom::intern(entry.name);
            let m = Eterm::from_atom(m_id);
            let f = Eterm::from_atom(f_id);
            let key = (m_id, f_id, entry.arity as u32);
            if crate::on_load::is_available(m) {
                if let Some(code) = lookup_export_key(key) {
                    return code as u64;
                }
            }
            undef(p, m, f, arity as u64)
        }
        Err(e) => {
            let entry = &bif::registered()[idx];
            if bif_failure_with(p, e, entry, argv) == BLOCK {
                BLOCK
            } else {
                0
            }
        }
    }
}

/// Slow path for the Wasm inline BIFs. Integer division and shifts may trap.
#[cfg(target_arch = "wasm32")]
extern "C" fn wasm_inline_bif_impl(
    ctx: *mut ProcessCtx,
    module: u64,
    name: u64,
    arity: u64,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let module = Eterm(module);
    let name = Eterm(name);
    let Some(index) = bif::lookup(module, name, arity as usize) else {
        undef(p, module, name, arity);
        return NON_VALUE;
    };
    let status = run_bif_xregs(p, index, arity as usize);
    match status {
        0 => NON_VALUE,
        BLOCK => BLOCK,
        entry if entry == xret_addr() as u64 => p.x(0).0,
        _ => unreachable!("inline BIF returned a compiled entry"),
    }
}

#[cfg(target_arch = "wasm32")]
crate::blocking_thunk!(
    beamrt_wasm_inline_bif, beamrt_wasm_inline_bif_legacy => wasm_inline_bif_impl;
    (ctx: *mut ProcessCtx, module: u64, name: u64, arity: u64)
);

/// Resolves `{M, F, Arity}` (arguments in `x_regs`) to an x-entry, or runs a NIF/BIF and
/// returns `beamc_xret`; 0 with a pending exception on failure.
pub(crate) extern "C" fn resolve_mfa_impl(ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64) -> u64 {
    resolve_mfa(ctx, m, f, arity, false)
}

/// [`resolve_mfa_impl`] for compiled code's dynamic `M:F(Args)` (`beamrt_apply_mfa_thunk`,
/// `RowSem.applyMfa .terms`): in a certified image it ends the instance at a builtin that only an
/// argument row admits, whatever the arguments, and at one named by an atom outside the linked atom
/// table (`bif::gate_by_name`). The proof of a dynamic tail call
/// lets the builtin and the signals fetched after it change places, which `process_flag(trap_exit, true)`
/// does not allow.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn resolve_mfa_by_name(ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64) -> u64 {
    resolve_mfa(ctx, m, f, arity, true)
}

fn resolve_mfa(ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64, by_name: bool) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let live_x = p.apply_resume.map_or(arity, |(_, _, a)| a);
    #[cfg(target_arch = "wasm32")]
    let stress = crate::wasm::stress_gc();
    #[cfg(not(target_arch = "wasm32"))]
    let stress = false;
    if (stress || p.gc_wanted()) && live_x < abi::CTX_X_MAX_ARGS as u64 {
        // `M` and `F` arrive as C arguments, outside every GC root (beamc maps only the
        // values live after the call), and the `badarg` of a non-atom one puts them into
        // its stacktrace frame: raise it before anything moves them. (A pending `nif_call`
        // re-entry also returns here; `resolve_call` resumes it first and skipping this
        // collection is harmless, since `collect_at_call` declines during a NIF call anyway.)
        if p.apply_resume.is_none() && !(Eterm(m).is_atom() && Eterm(f).is_atom()) {
            return resolve_call(p, CallTarget::Mfa(Eterm(m), Eterm(f)), arity, by_name);
        }
        // Entered from compiled code at a call safepoint: collect what runtime calls left
        // in the overflow fragment (see `gc::collect_at_call` for when it declines).
        // When resuming an `apply/2,3`-unwrapped blocking BIF, scan all `live_x` unwrapped
        // argument registers rather than the original `apply` arity.
        gc::collect_at_call(p, live_x as usize);
        if p.pending_exit.is_some() {
            return scheduler::exit_helper(p);
        }
    }
    resolve_call(p, CallTarget::Mfa(Eterm(m), Eterm(f)), arity, by_name)
}

enum CallTarget {
    Mfa(Eterm, Eterm),
    Fun(Eterm),
}

/// Resolve dynamic calls, including chains of apply/2 and apply/3. Each apply
/// replaces the current target without growing the scheduler's OS stack.
/// `by_name`: see [`resolve_mfa_by_name`]; it holds for the target an apply is replaced with, too.
fn resolve_call(p: &mut Process, mut target: CallTarget, mut arity: u64, by_name: bool) -> u64 {
    if p.nif_call.is_some() {
        return crate::nif_bridge::resume_nif_xregs(p);
    }
    // A resumed call was traced when it was first resolved.
    let mut resumed = false;
    if let Some((m, f, a)) = p.apply_resume.take() {
        target = CallTarget::Mfa(m, f);
        arity = a;
        resumed = true;
    }
    loop {
        let (m, f) = match target {
            CallTarget::Mfa(m, f) => (m, f),
            CallTarget::Fun(fun) => {
                if !fun.is_fun() {
                    let reason = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADFUN), fun]);
                    fail(p, Exc::error(reason));
                    return 0;
                }
                if fun.subtag() != abi::HDR_EXPORT {
                    return resolve_local_fun(p, fun, arity);
                }
                if fun.word_term(2).small_value() as u64 != arity {
                    return badarity(p, fun, arity);
                }
                (fun.word_term(0), fun.word_term(1))
            }
        };
        if !m.is_atom() || !f.is_atom() {
            return bad_apply(p, m, f, arity);
        }
        if arity >= abi::CTX_X_MAX_ARGS as u64 {
            return undef(p, m, f, arity);
        }
        if crate::trace::calls::active()
            && !resumed
            && p.shared().trace.flags() & crate::trace::procs::CALL != 0
        {
            let args: Vec<Eterm> = (0..arity as usize).map(|i| p.x(i)).collect();
            crate::trace::calls::on_call(p, m, f, &args);
        }
        // A seeded schedule may run other processes before the target, once per call.
        #[cfg(target_arch = "wasm32")]
        if !resumed && crate::wasm::schedule::preempt(p) {
            p.apply_resume = Some((m, f, arity));
            return BLOCK;
        }
        resumed = false;
        let key = (m.atom_id(), f.atom_id(), arity as u32);
        if let Some(nif) = crate::nif::lookup_export_in(p.nif_modules(), key.0, key.1, key.2) {
            if crate::on_load::can_call_nif(m, p.pid()) {
                #[cfg(not(target_arch = "wasm32"))]
                if crate::on_load::is_available(m) {
                    if let Some(cache) = unsafe { p.fast_mfa_cache().as_mut() } {
                        cache.insert_nif(m, f, arity, Arc::as_ptr(nif) as usize);
                    }
                }
                return crate::nif_bridge::call_nif_xregs_ref(p, nif, arity as usize);
            }
        }
        // The preloaded erlang module contains apply wrappers that re-enter the
        // emulator. Resolve those calls here before consulting its exports.
        if is_apply(m, f, arity) {
            if by_name {
                crate::certified::gate_unlinked_apply(m, f, arity);
            }
            // One bounded argument walk per reduction. Stop *before* opening the
            // next layer: the MFA is immediate and every argument is still in X,
            // exactly the same roots as for a suspended dynamic BIF.
            // ApplyUnwrapRow treats unwrapping as part of the call. A
            // certified dispatch thunk cannot suspend between these layers.
            if !crate::certified::enabled() {
                if p.ctx.reds_left <= 0 {
                    p.apply_resume = Some((m, f, arity));
                    p.yield_reason = Y_YIELD;
                    return BLOCK;
                }
                p.ctx.reds_left -= 1;
            }
            let (call, args) = if arity == 3 {
                (CallTarget::Mfa(p.x(0), p.x(1)), p.x(2))
            } else {
                (CallTarget::Fun(p.x(0)), p.x(1))
            };
            // As OTP 29.1.2 (`beam_common.c` `apply`, `apply_fun`): `M` / `F` first (`badarg`),
            // then the list is walked into at most `MAX_REG - 1` x registers (`system_limit` at
            // the 1024th cell, before the tail is seen), then an improper tail is `badarg`, and a
            // list longer than any function's arity (`MAX_ARG`, 255) finds no function.
            let mut n = 0usize;
            let mut tail = args;
            while tail.is_cons() && n < APPLY_MAX_REGS {
                n += 1;
                tail = tail.tail();
            }
            // `apply/3` checks `M` and `F` before it walks the list (OTP: `badarg` first).
            let bad_mfa = match &call {
                CallTarget::Mfa(m, f) => !m.is_atom() || !f.is_atom(),
                CallTarget::Fun(_) => false,
            };
            if bad_mfa && (n >= abi::CTX_X_MAX_ARGS || !tail.is_nil()) {
                fail(p, Exc::badarg());
                return 0;
            }
            // The 1024th cell does not fit, whatever the tail (OTP stops walking there).
            if n >= APPLY_MAX_REGS {
                fail(p, Exc::system_limit());
                return 0;
            }
            if !tail.is_nil() {
                fail(p, Exc::badarg());
                return 0;
            }
            if n >= abi::CTX_X_MAX_ARGS {
                return apply_past_max_arity(p, call, args);
            }
            for (i, arg) in args.list_iter().enumerate() {
                p.set_x(i, arg);
            }
            target = call;
            arity = n as u64;
            continue;
        }
        if crate::on_load::enabled() {
            // `code:ensure_loaded/1` of a module still behind its `on_load` hook also goes to
            // the Erlang definition. A certified image has no `on_load` hook
            // (`certified::gate_on_load_hooks`), so there every module is available and this
            // branch, like `resolve_unloaded_export` below, is never taken.
            let ensure_loaded = m == crate::atom!("code")
                && f == crate::atom!("ensure_loaded")
                && arity == 1
                && !crate::on_load::is_available(p.x(0));
            if ensure_loaded || boot_export_first(m, f, arity) {
                if let Some(code) = lookup_export_key(key) {
                    return code as u64;
                }
            }
        }
        // SAFETY: The normal scheduler publishes its cache only
        // while this process is executing on its thread.
        #[cfg(not(target_arch = "wasm32"))]
        let resolution = match unsafe { p.fast_mfa_cache().as_mut() } {
            Some(cache) => cache.resolve(m, f, arity, key),
            None => lookup_target::<true>(key).1,
        };
        #[cfg(target_arch = "wasm32")]
        let resolution = lookup_target::<true>(key).1;
        return match resolution {
            CallResolution::Bif(idx) => {
                if by_name {
                    bif::gate_by_name(idx, m, f);
                }
                let res = run_bif_xregs(p, idx, arity as usize);
                if res == BLOCK && p.yield_reason != Y_HIBERNATE {
                    p.apply_resume = Some((m, f, arity));
                }
                res
            }
            CallResolution::Export(code) => {
                if crate::on_load::is_available(m) {
                    code as u64
                } else {
                    resolve_unloaded_export(p, m, f, arity)
                }
            }
            CallResolution::Missing => undef(p, m, f, arity),
        };
    }
}

/// `m:f/arity` is in [`BOOT_EXPORT_FIRST`](beamc_core::abi_names::BOOT_EXPORT_FIRST): during the
/// OTP boot `resolve_call` runs the program's export of it before the BIF index.
fn boot_export_first(m: Eterm, f: Eterm, arity: u64) -> bool {
    if m != crate::atom!("init") && m != crate::atom!("code") {
        return false;
    }
    let (Some(module), Some(function)) =
        (crate::atom::name(m.atom_id()), crate::atom::name(f.atom_id()))
    else {
        return false;
    };
    beamc_core::abi_names::BOOT_EXPORT_FIRST
        .iter()
        .any(|&(bm, bf, ba)| bm == module && bf == function && u64::from(ba) == arity)
}

/// A call to an export whose module is not available yet (`on_load` pending): it goes to the
/// process's error handler (`process_flag(error_handler, M)`), as in ERTS. A call to a
/// function that does not exist at all is `undef` without consulting the handler: no code
/// is loaded at run time, so the handler could not supply it.
#[cold]
fn resolve_unloaded_export(p: &mut Process, m: Eterm, f: Eterm, arity: u64) -> u64 {
    let handler = lookup_export(p.error_handler, crate::atom!("undefined_function"), 3);
    let Some(handler) = handler else {
        return undef(p, m, f, arity);
    };
    let args: Vec<_> = (0..arity as usize).map(|index| p.x(index)).collect();
    let args = heap::make_list(p, &args);
    p.set_x(0, m);
    p.set_x(1, f);
    p.set_x(2, args);
    handler as u64
}

/// OTP's `MAX_REG`: `apply` copies its argument list into at most `MAX_REG - 1` x registers and
/// raises `system_limit` past that (`erts/emulator/beam/beam_common.c` `apply`, `apply_fun`).
const APPLY_MAX_REGS: usize = 1024;

/// `apply` of an argument list longer than any function's arity (`CTX_X_MAX_ARGS`, OTP's
/// `MAX_ARG` + 1) but within `APPLY_MAX_REGS`: the arguments do not fit the x registers, so the
/// call is answered here (`M` and `F` already checked to be atoms). `apply(M, F, Args)` finds no
/// function: `undef`, the stacktrace starting with `{M, F, Args, []}` as OTP. A fun
/// has no such arity: `{badarity, {Fun, Args}}`, `{badfun, Fun}` for a non-fun. (OTP 29.1.2
/// compares a fun's arity in 8 bits there, D3, which is not copied: `docs/OTP29_CONFORMANCE.md`.)
fn apply_past_max_arity(p: &mut Process, call: CallTarget, args: Eterm) -> u64 {
    match call {
        CallTarget::Mfa(m, f) => {
            fail(p, Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)));
            let frame = heap::make_tuple(p, &[m, f, args, Eterm::NIL]);
            push_call_frame(p, frame)
        }
        CallTarget::Fun(fun) => {
            if !fun.is_fun() {
                let reason = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADFUN), fun]);
                fail(p, Exc::error(reason));
                return 0;
            }
            let inner = heap::make_tuple(p, &[fun, args]);
            let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADARITY), inner]);
            fail(p, Exc::error(r));
            0
        }
    }
}

pub(crate) fn is_apply(m: Eterm, f: Eterm, arity: u64) -> bool {
    m == crate::atom!("erlang") && f == crate::atom!("apply") && (arity == 2 || arity == 3)
}
crate::blocking_thunk!(
    /// `beamrt_apply_mfa(ctx, M, F, Arity) -> entry`: resolver for remote calls, `apply` and
    /// BIF calls (arguments in `x_regs`). Returns the x-entry to call with the BEAM ABI;
    /// BIFs and NIFs are executed here and `beamc_xret` is returned (result in `x_regs[0]`);
    /// 0 = exception pending (`undef`, BIF/NIF error).
    beamrt_apply_mfa, beamrt_apply_mfa_legacy => resolve_mfa_impl; (ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64); resolver
);

/// Resolves a fun applied to `arity` args (in `x_regs`) to an x-entry; loads free vars. An export fun
/// runs what the dynamic call of its name does ([`resolve_mfa_by_name`]).
pub(crate) extern "C" fn resolve_fun_impl(ctx: *mut ProcessCtx, fun: u64, arity: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    resolve_call(p, CallTarget::Fun(Eterm(fun)), arity, true)
}

fn resolve_local_fun(p: &mut Process, fun: Eterm, arity: u64) -> u64 {
    let fe = unsafe { &*(fun.word(0) as *const FunEntry) };
    if fe.arity as u64 != arity {
        return badarity(p, fun, arity);
    }
    // A lambda this image does not have, from the ETF decoder (`heap::make_unknown_fun`,
    // `code = 0`): no code to enter. Returning `0` without an
    // exception would make the caller re-raise whatever exception was recorded before. As OTP
    // 29's `error_handler:undefined_lambda/3` (kernel/src/error_handler.erl:118-128): the module
    // present, the fun is still missing and `apply/2` raises `{badfun, Fun}`; the module absent
    // (no code loading here), `crash/2` raises `error:undef` with the frame `{Fun, Args, []}`.
    // "Present" is `code:module_loaded/1`'s answer (`code_reg::is_available`: the image's modules
    // past `on_load`, and the runtime's native modules). A module of the image still behind its
    // `on_load` hook is answered `undef` without asking the process's `error_handler` (OTP waits
    // for the hook there): a deliberate simplification for that window.
    let code = fe.code();
    if code == 0 {
        if crate::code_reg::is_available(Eterm(term::fun_view(fun).0.entry().module)) {
            let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADFUN), fun]);
            fail(p, Exc::error(r));
            return 0;
        }
        fail(p, Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)));
        let args = call_args(p, arity);
        let frame = heap::make_tuple(p, &[fun, args, Eterm::NIL]);
        return push_call_frame(p, frame);
    }
    let nfree = fun.arity() - 1;
    if arity as usize + nfree > abi::CTX_X_MAX_ARGS {
        fail(p, Exc::system_limit());
        return 0;
    }
    for i in 0..nfree {
        p.set_x(arity as usize + i, Eterm(fun.word(1 + i)));
    }
    code as u64
}
fn badarity(p: &mut Process, fun: Eterm, arity: u64) -> u64 {
    let args: Vec<Eterm> = (0..arity as usize).map(|i| p.x(i)).collect();
    let l = heap::make_list(p, &args);
    let inner = heap::make_tuple(p, &[fun, l]);
    let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADARITY), inner]);
    fail(p, Exc::error(r));
    0
}
crate::blocking_thunk!(
    /// `beamrt_apply_fun(ctx, Fun, Arity) -> entry`: resolver for fun calls (closures load
    /// their free variables into `x_regs[Arity..]`); 0 on `badfun`/`badarity`.
    beamrt_apply_fun, beamrt_apply_fun_legacy => resolve_fun_impl; (ctx: *mut ProcessCtx, fun: u64, arity: u64); resolver
);

type FunKey = (usize, u32, u32);
pub(crate) static FUN_ENTRIES: Mutex<Option<HashMap<FunKey, &'static FunEntry>>> = Mutex::new(None);

const FUN_CACHE_SIZE: usize = 512;
thread_local! {
    static FUN_CACHE: [Cell<Option<&'static FunEntry>>; FUN_CACHE_SIZE] =
        const { [const { Cell::new(None) }; FUN_CACHE_SIZE] };
}

/// Interned closure descriptor for x-entry `code` (`arity` user arguments, `nfree` free vars).
pub(crate) const PUB_FUN_CACHE_SIZE: usize = 2048;

/// Lock-free global direct-mapped cache of leaked `&'static FunEntry` pointers,
/// read directly by `beamrt_make_fun_thunk` on the process stack.
pub(crate) static PUB_FUN_CACHE: [AtomicUsize; PUB_FUN_CACHE_SIZE] =
    [const { AtomicUsize::new(0) }; PUB_FUN_CACHE_SIZE];

#[inline]
pub(crate) const fn pub_fun_cache_index(code: usize, arity: u32, nfree: u32) -> usize {
    ((code >> 3) ^ (code >> 14) ^ ((arity as usize) << 5) ^ (nfree as usize))
        & (PUB_FUN_CACHE_SIZE - 1)
}

pub fn fun_entry(code: usize, arity: u32, nfree: u32) -> &'static FunEntry {
    let hash = (code >> 3) ^ (code >> 16) ^ (arity as usize).wrapping_mul(0x9E37) ^ nfree as usize;
    let entry = FUN_CACHE
        .try_with(|cache| {
            let slot = &cache[hash & (FUN_CACHE_SIZE - 1)];
            if let Some(entry) = slot.get() {
                if entry.code() == code && entry.arity == arity && entry.num_free == nfree {
                    return entry;
                }
            }
            // Interned descriptors are immutable and never unloaded.
            let entry = intern_fun_entry(code, arity, nfree);
            slot.set(Some(entry));
            entry
        })
        .unwrap_or_else(|_| intern_fun_entry(code, arity, nfree));
    PUB_FUN_CACHE[pub_fun_cache_index(code, arity, nfree)]
        .store(entry as *const FunEntry as usize, Ordering::Release);
    entry
}

#[cold]
fn intern_fun_entry(code: usize, arity: u32, nfree: u32) -> &'static FunEntry {
    crate::account::allocations::shared(|| -> &'static FunEntry {
        let mut g = FUN_ENTRIES.lock().unwrap_or_else(|e| e.into_inner());
        let m = g.get_or_insert_with(HashMap::new);
        m.entry((code, arity, nfree)).or_insert_with(|| {
            let (module, name, index, uniq) = match crate::program::local_fun(code, nfree) {
                Some(fun) => (
                    Eterm::from_atom(fun.mod_atom),
                    Eterm::from_atom(fun.fun_atom),
                    fun.new_index,
                    fun.old_uniq,
                ),
                None => {
                    let (module, name) = crate::program::fun_owner(code);
                    // Ends a certified instance: its program has no such fun.
                    crate::certified::gate_local_fun(module, name, arity);
                    (module, name, 0, 0)
                }
            };
            Box::leak(Box::new(FunEntry {
                code: crate::abi_slot::pack(code),
                module: module.0,
                name: name.0,
                arity,
                num_free: nfree,
                index,
                uniq,
            }))
        })
    })
}

pub(crate) extern "C" fn make_fun_impl(
    ctx: *mut ProcessCtx,
    xentry: u64,
    arity: u64,
    nfree: u64,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let nfree = (nfree as usize).min(abi::CTX_X_MAX_ARGS);
    let fe = fun_entry(xentry as usize, arity as u32, nfree as u32);
    heap::make_fun_from_x(p, fe, nfree).0
}
crate::os_thunk!(
    /// `beamrt_make_fun(ctx, xentry, user_arity, nfree) -> Fun`: closure over the free
    /// variables in `x_regs[0..nfree]` whose code is the x-entry `xentry`.
    beamrt_make_fun => make_fun_impl; (ctx: *mut ProcessCtx, xentry: u64, arity: u64, nfree: u64)
);

// `ctx.x_extra` lives in the bottom of the stack reservation, which the stack never reaches
// (`R-RT-STACK-LIMIT` at `STACK_GUARD`: the guard covers it exactly).

extern "C" fn ensure_x_extra_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    p.x_extra().as_mut_ptr() as u64
}
crate::os_thunk!(
    /// `beamrt_ensure_x_extra(ctx) -> u64` (F2): address of the process's overflow x
    /// registers `x[16..256]`. Allocates and publishes the bank on first use on Wasm.
    beamrt_ensure_x_extra => ensure_x_extra_impl; (ctx: *mut ProcessCtx)
);

// ------------------------------------------------------------------------------------------
// Messaging
// ------------------------------------------------------------------------------------------

extern "C" fn send_impl(ctx: *mut ProcessCtx, dest: u64, msg: u64, _move_unique: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    // Resumes here with the same arguments. No collection runs meanwhile: `collect_at_suspend`
    // defers it while a helper's continuation is pending.
    #[cfg(target_arch = "wasm32")]
    if crate::wasm::schedule::preempt(p) {
        return BLOCK;
    }
    p.ctx.reds_left -= 1;
    match scheduler::send(Some(p), Eterm(dest), Eterm(msg), false) {
        Ok(()) => msg,
        Err(_) => fail(p, Exc::badarg()),
    }
}
#[cfg(not(target_arch = "wasm32"))]
crate::os_thunk!(
    /// `beamrt_send(ctx, Dest, Msg, MoveUnique) -> Msg` (or THE_NON_VALUE with `badarg`).
    /// `MoveUnique` is the compiler's hint that `Msg` is not used afterwards (copy anyway).
    beamrt_send => send_impl; (ctx: *mut ProcessCtx, dest: u64, msg: u64, move_unique: u64)
);
#[cfg(target_arch = "wasm32")]
crate::blocking_thunk!(
    /// As on native targets. A seeded schedule may suspend the sender before it sends.
    beamrt_send, beamrt_send_legacy => send_impl; (ctx: *mut ProcessCtx, dest: u64, msg: u64, move_unique: u64)
);

pub(crate) extern "C" fn recv_peek_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    // Priority messages are visible immediately; ordinary ones when the scan reaches the end.
    if p.shared()
        .prio_hint
        .load(std::sync::atomic::Ordering::Relaxed)
        != 0
    {
        scheduler::fetch_signals(p);
        if p.pending_exit.is_some() {
            return scheduler::exit_helper(p);
        }
    }
    if let Some(m) = p.mbox.peek() {
        return m.0;
    }
    recv_peek_after_signals(p)
}

#[cold]
fn recv_peek_after_signals(p: &mut Process) -> u64 {
    scheduler::fetch_signals(p);
    if p.pending_exit.is_some() {
        return scheduler::exit_helper(p);
    }
    p.mbox.peek().map(|t| t.0).unwrap_or(NON_VALUE)
}
crate::os_thunk!(
    /// `loop_rec`: next unexamined message (priority sub-queue first) or THE_NON_VALUE.
    beamrt_recv_peek => recv_peek_impl; (ctx: *mut ProcessCtx)
);

pub(crate) extern "C" fn recv_next_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    p.mbox.advance();
    0
}
crate::os_thunk!(
    /// `loop_rec_end`: marks the peeked message as examined.
    beamrt_recv_next => recv_next_impl; (ctx: *mut ProcessCtx)
);

extern "C" fn recv_remove_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    scheduler::recv_remove(p).0
}
crate::os_thunk!(
    /// `remove_message`: consumes the peeked message, returns it, resets the scan.
    beamrt_recv_remove => recv_remove_impl; (ctx: *mut ProcessCtx)
);

/// Receive timeout term → milliseconds (-1 = infinity). A term `PrimOp::CheckTimeout` refuses waits for ever,
/// as in the SSA's `RecvWait` (`FullSsa.waitValue`); compiled code raises before it waits on one.
fn timeout_ms(t: Eterm) -> i64 {
    if t.0 == NON_VALUE || t == crate::atom!("infinity") {
        return -1;
    }
    match t.as_small() {
        Some(v) if (0..=0xFFFF_FFFF).contains(&v) => v,
        _ => -1,
    }
}

extern "C" fn recv_wait_impl(ctx: *mut ProcessCtx, timeout: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    match scheduler::recv_wait_body(p, timeout_ms(Eterm(timeout))) {
        BLOCK => BLOCK,
        1 => 0,
        _ => 1,
    }
}
crate::blocking_thunk!(
    /// `beamrt_recv_wait(ctx, Timeout)`: suspends until a new message arrives (returns 0) or until
    /// `Timeout` (a small number of milliseconds, `infinity`, or THE_NON_VALUE for none) expires
    /// (returns 1, scan reset: take the `after` branch).
    beamrt_recv_wait, beamrt_recv_wait_legacy => recv_wait_impl; (ctx: *mut ProcessCtx, timeout: u64)
);

extern "C" fn marker_reserve_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    scheduler::fetch_signals(p);
    if p.pending_exit.is_some() {
        return scheduler::exit_helper(p);
    }
    Eterm::small(p.mbox.marker_reserve() as i64).0
}
crate::os_thunk!(
    /// `recv_marker_reserve` -> marker (small integer).
    beamrt_recv_marker_reserve => marker_reserve_impl; (ctx: *mut ProcessCtx)
);
extern "C" fn marker_bind_impl(ctx: *mut ProcessCtx, marker: u64, r: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let r = Eterm(r);
    if r.is_local_ref() && Eterm(marker).is_small() {
        p.mbox
            .marker_bind(Eterm(marker).small_value() as u64, r.word(0));
    }
    0
}
crate::os_thunk!(
    /// `recv_marker_bind(Marker, Ref)`.
    beamrt_recv_marker_bind => marker_bind_impl; (ctx: *mut ProcessCtx, marker: u64, r: u64)
);
extern "C" fn marker_use_impl(ctx: *mut ProcessCtx, r: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let r = Eterm(r);
    (r.is_local_ref() && p.mbox.marker_use(r.word(0))) as u64
}
crate::os_thunk!(
    /// `recv_marker_use(Ref)`: start the scan after the marker (O(1)).
    beamrt_recv_marker_use => marker_use_impl; (ctx: *mut ProcessCtx, r: u64)
);
extern "C" fn marker_clear_impl(ctx: *mut ProcessCtx, r: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let r = Eterm(r);
    if r.is_local_ref() {
        p.mbox.marker_clear(r.word(0));
    }
    0
}
crate::os_thunk!(
    /// `recv_marker_clear(Ref)`.
    beamrt_recv_marker_clear => marker_clear_impl; (ctx: *mut ProcessCtx, r: u64)
);

// ------------------------------------------------------------------------------------------
// Maps, records, binaries
// ------------------------------------------------------------------------------------------

extern "C" fn map_get_impl(ctx: *mut ProcessCtx, m: u64, k: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let m = Eterm(m);
    if !m.is_map() {
        let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADMAP), m]);
        return fail(p, Exc::error(r));
    }
    p.ctx.exc_class = abi::EXC_NONE;
    map::get(m, Eterm(k)).map(|v| v.0).unwrap_or(NON_VALUE)
}
crate::os_thunk!(
    /// `#{K := V}` lookup: value, or THE_NON_VALUE with `exc_class == 0` when the key is
    /// missing (match failure) / `{badmap, M}` pending when `M` is not a map.
    beamrt_map_get => map_get_impl; (ctx: *mut ProcessCtx, m: u64, k: u64)
);

extern "C" fn map_put_impl(ctx: *mut ProcessCtx, m: u64, k: u64, v: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let m = Eterm(m);
    if !m.is_map() {
        let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADMAP), m]);
        return fail(p, Exc::error(r));
    }
    map::put(p, m, Eterm(k), Eterm(v)).0
}
crate::os_thunk!(
    /// `M#{K => V}`.
    beamrt_map_put => map_put_impl; (ctx: *mut ProcessCtx, m: u64, k: u64, v: u64)
);

extern "C" fn record_get_impl(ctx: *mut ProcessCtx, r: u64, field: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let rec = Eterm(r);
    match record::get(rec, Eterm(field)) {
        Ok(v) => v.0,
        Err(record::RecordError::BadRecord) => {
            let e = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADRECORD), rec]);
            fail(p, Exc::error(e))
        }
        Err(record::RecordError::BadField(f)) => {
            let mn = heap::make_tuple(p, &[record::module(rec), record::name(rec)]);
            let inner = heap::make_tuple(p, &[mn, f]);
            let e = heap::make_tuple(p, &[crate::atom!("badfield"), inner]);
            fail(p, Exc::error(e))
        }
    }
}
crate::os_thunk!(
    /// `Rec#Name.Field` for native records.
    beamrt_record_get => record_get_impl; (ctx: *mut ProcessCtx, r: u64, field: u64)
);

extern "C" fn record_put_impl(ctx: *mut ProcessCtx, r: u64, field: u64, v: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let rec = Eterm(r);
    match record::update(p, rec, &[(Eterm(field), Eterm(v))]) {
        Ok(t) => t.0,
        Err(record::RecordError::BadRecord) => {
            let e = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADRECORD), rec]);
            fail(p, Exc::error(e))
        }
        Err(record::RecordError::BadField(f)) => {
            let e = heap::make_tuple(p, &[crate::atom!("badfield"), f]);
            fail(p, Exc::error(e))
        }
    }
}
crate::os_thunk!(
    /// `Rec#Name{Field = V}` for native records (copy with one field replaced).
    beamrt_record_put => record_put_impl; (ctx: *mut ProcessCtx, r: u64, field: u64, v: u64)
);

extern "C" fn record_make_impl(ctx: *mut ProcessCtx, desc_id: u64, values: *const u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let Some(d) = record::declaration_at(desc_id as usize) else {
        return fail(p, Exc::badarg());
    };
    let vals: Vec<Eterm> = (0..d.fields.len())
        .map(|i| Eterm(unsafe { *values.add(i) }))
        .collect();
    record::make_declared(p, d, &vals).0
}
crate::os_thunk!(
    /// `#Name{...}` construction from a program record declaration's table index (values in
    /// definition order).
    beamrt_record_make => record_make_impl; (ctx: *mut ProcessCtx, desc_id: u64, values: *const u64)
);

extern "C" fn bs_create_impl(ctx: *mut ProcessCtx, segs: *const BsSegment, n: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let s = unsafe { core::slice::from_raw_parts(segs, n as usize) };
    match crate::binary::bs_create(p, s) {
        Ok(t) => t.0,
        Err(crate::binary::BsError::SystemLimit) => fail(p, Exc::system_limit()),
        Err(crate::binary::BsError::BadArg) => fail(p, Exc::badarg()),
    }
}
crate::os_thunk!(
    /// `bs_create_bin` from an array of segments.
    beamrt_bs_create => bs_create_impl; (ctx: *mut ProcessCtx, segs: *const BsSegment, n: u64)
);

extern "C" fn bs_start_match_impl(_ctx: *mut ProcessCtx, ms: *mut BsMatchState, bin: u64) -> u64 {
    match BsMatchState::start(Eterm(bin)) {
        Some(s) => {
            unsafe { *ms = s };
            Eterm::TRUE.0
        }
        None => Eterm::FALSE.0,
    }
}
crate::os_thunk!(
    /// `bs_start_match`: initializes a match state (`true`) or fails (`false`).
    beamrt_bs_start_match => bs_start_match_impl; (ctx: *mut ProcessCtx, ms: *mut BsMatchState, bin: u64)
);

extern "C" fn bs_match_impl(
    ctx: *mut ProcessCtx,
    ms: *mut BsMatchState,
    op: u32,
    size: u64,
    flags: u32,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let st = unsafe { &mut *ms };
    // Compiled code passes BEAM `field_flags` (`beamc_core::ssa::BS_FLAG_*`), like the generic
    // primitives: translate them (little-endian unaligned gets were read big-endian before).
    crate::binary::bs_match(p, st, op, size, crate::prim::rt_flags(flags))
        .map(|t| t.0)
        .unwrap_or(NON_VALUE)
}
crate::os_thunk!(
    /// `bs_match` step (`BSM_*` op) -> extracted term or THE_NON_VALUE on match failure.
    beamrt_bs_match => bs_match_impl; (ctx: *mut ProcessCtx, ms: *mut BsMatchState, op: u32, size: u64, flags: u32)
);

// ------------------------------------------------------------------------------------------
// Spawn BIFs and the program entry point
// ------------------------------------------------------------------------------------------

/// Prepares the root call of a spawned process. Arguments are staged in the
/// x registers before handing the target to the platform resolver.
#[inline(never)]
fn prepare_apply_entry(p: &mut Process) -> (CallTarget, u64) {
    let what = p.x(0);
    if what.is_fun() {
        return (CallTarget::Fun(what), 0);
    }
    let e = what.tuple_elems();
    let (module, function, args) = (e[0], e[1], e[2]);
    let n = args
        .proper_list_len()
        .unwrap_or(0)
        .min(abi::CTX_X_MAX_ARGS - 1);
    for (i, arg) in args.list_iter().enumerate().take(n) {
        p.set_x(i, arg);
    }
    (CallTarget::Mfa(module, function), n as u64)
}

/// Entry of processes spawned through `spawn(Fun)` / `spawn(M, F, Args)`.
#[cfg(not(target_arch = "wasm32"))]
extern "C" fn apply_entry(ctx: *mut ProcessCtx) -> u64 {
    // A terminal step: there is no Rust continuation to drive. Keep the
    // tail call so a spawn enters directly from the process trampoline.
    match resolve_apply_entry(ctx) {
        0 | BLOCK => NON_VALUE,
        code => unsafe { call_xentry(ctx, code as usize) },
    }
}

fn resolve_apply_entry(ctx: *mut ProcessCtx) -> u64 {
    let (target, arity) = prepare_apply_entry(unsafe { from_ctx(ctx) });
    unsafe {
        match target {
            CallTarget::Fun(fun) => beamrt_apply_fun_legacy(ctx, fun.0, arity),
            CallTarget::Mfa(module, function) => beamrt_apply_mfa_legacy(ctx, module.0, function.0, arity),
        }
    }
}

#[cfg(target_arch = "wasm32")]
extern "C" fn apply_entry(ctx: *mut ProcessCtx, sp: u32) -> i32 {
    unsafe { crate::wasm::resolve_entry(ctx, sp, resolve_apply_entry(ctx)) }
}

/// OTP hibernate/0 parks the process while keeping its continuation and stack.
pub(crate) fn hibernate_wait(p: &mut Process, _: &[Eterm]) -> Result<Eterm, Exc> {
    scheduler::fetch_signals(p);
    if !p.mbox.is_empty() || p.pending_exit.is_some() {
        return Ok(Eterm::OK);
    }
    p.hibernating = true;
    Err(Exc {
        class: bif::EXC_WAIT,
        reason: Eterm::NIL,
    })
}

pub(crate) fn hibernate(p: &mut Process, args: &[Eterm]) -> Result<Eterm, Exc> {
    let [m, f, args] = args else {
        return Err(Exc::badarg());
    };
    if !m.is_atom() || !f.is_atom() {
        return Err(Exc::badarg());
    }
    let arity = args.proper_list_len().ok_or_else(Exc::badarg)?;
    if arity >= abi::CTX_X_MAX_ARGS {
        return Err(Exc::system_limit());
    }
    if p.is_rust_native() {
        return Err(Exc::badarg());
    }
    let call = heap::make_tuple(p, &[*m, *f, *args]);
    p.set_x(0, call);
    p.entry = crate::process::Entry::Compiled(apply_entry as *const () as usize);
    p.apply_resume = None;
    Err(Exc::hibernate())
}

/// Virtual stack reservation of processes running compiled code (lazily committed, so only
/// the depth actually reached costs memory): deep body recursion such as `lists:map/2` over
/// a few hundred thousand elements must not overflow.
#[cfg(not(target_os = "openbsd"))]
pub const COMPILED_STACK_RESERVE: usize = 64 << 20;
/// OpenBSD accounts the full writable mapping against RLIMIT_DATA.
#[cfg(target_os = "openbsd")]
pub const COMPILED_STACK_RESERVE: usize = crate::asm_ctx::STACK_RESERVE_DEFAULT;

/// OTP's largest `+P` (`ERTS_MAX_PROCESSES`, `1 bsl 27`): `erlang:system_info(process_limit)`
/// is never above it.
const OTP_MAX_PROCESSES: usize = 1 << 27;

/// The most processes this instance can hold, which `erlang:system_info(process_limit)`
/// reports: every process running compiled code has its own [`COMPILED_STACK_RESERVE`] of
/// address space, and once the stacks fill the address space they are reserved in
/// (`sys::memory::stack_address_space`) the next spawn ends the instance as on memory
/// exhaustion (`docs/OTP29_CONFORMANCE.md`, "Per-process stack reservation"). An upper bound:
/// heaps and the init process's larger stack share that space, and on a kernel with fewer
/// address bits than the default the real limit is lower. It is reported, not checked: a spawn
/// from Erlang code reaches the limit when its stack cannot be reserved, and then raises
/// `system_limit` and the instance runs on (`scheduler::spawn_stack`). On Wasm a stack is a chain of chunks in linear memory, not a reservation,
/// so the stack size bounds nothing there; the value is OTP's largest, not a bound the target
/// reaches (linear memory, at most 4 GiB, ends the instance much sooner).
pub fn process_limit() -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    {
        (crate::sys::memory::stack_address_space() / COMPILED_STACK_RESERVE).min(OTP_MAX_PROCESSES)
    }
    #[cfg(target_arch = "wasm32")]
    {
        OTP_MAX_PROCESSES
    }
}

/// Reservation of the init process of a standalone executable.
#[cfg(not(target_os = "openbsd"))]
pub const INIT_STACK_RESERVE: usize = 1 << 30;
/// Allow a deeper bootstrap stack while keeping it within the OpenBSD data limit.
#[cfg(target_os = "openbsd")]
pub const INIT_STACK_RESERVE: usize = 64 << 20;

pub(crate) fn spawn_target(p: &mut Process, args: &[Eterm], opts: &mut SpawnOpts) -> Result<Eterm, Exc> {
    opts.stack_reserve = opts.stack_reserve.max(COMPILED_STACK_RESERVE);
    if let [fun] = args {
        if fun_arity_of(*fun) != Some(0) {
            return Err(Exc::badarg());
        }
        opts.initial_call = Some((crate::atom!("erlang"), crate::atom!("apply"), 2));
        return Ok(*fun);
    }
    let [module, function, list] = *args else {
        return Err(Exc::badarg());
    };
    if !module.is_atom() || !function.is_atom() {
        return Err(Exc::badarg());
    }
    let arity = list.proper_list_len().ok_or_else(Exc::badarg)?;
    opts.initial_call = Some((
        module,
        function,
        u32::try_from(arity).map_err(|_| Exc::system_limit())?,
    ));
    Ok(heap::make_tuple(p, args))
}

/// Where a process begins that calls what [`spawn_target`] gave.
pub(crate) fn spawned_entry() -> crate::process::Entry {
    crate::process::Entry::Compiled(apply_entry as *const () as usize)
}

/// Spawns `{Module, Function, Args}` for a spawn request of a process of another node; see
/// [`scheduler::spawn_compiled_remote`].
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn spawn_remote(
    mfa: Eterm,
    mut opts: SpawnOpts,
    leader: Eterm,
    setup: impl FnOnce(&mut Process),
) -> Option<Eterm> {
    let [module, function, args] = *mfa.tuple_elems() else {
        unreachable!("a spawn request names {{Module, Function, Args}}");
    };
    let arity = args.proper_list_len().expect("spawn request arguments are a list");
    opts.stack_reserve = opts.stack_reserve.max(COMPILED_STACK_RESERVE);
    opts.initial_call = Some((module, function, arity as u32));
    let entry = apply_entry as *const () as usize;
    scheduler::spawn_compiled_remote(entry, &[mfa], opts, leader, setup)
}

/// Entry for `spawn*(Node, ...)` when `Node /= node()` and distribution cannot reach it:
/// exits immediately with `noconnection`, delivering link/monitor signals like OTP.
#[cfg(not(target_arch = "wasm32"))]
extern "C" fn exit_noconnection_entry(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    fail(p, Exc::exit(crate::atom!("noconnection")));
    NON_VALUE
}

#[cfg(target_arch = "wasm32")]
extern "C" fn exit_noconnection_entry(ctx: *mut ProcessCtx, sp: u32) -> i32 {
    let p = unsafe { from_ctx(ctx) };
    fail(p, Exc::exit(crate::atom!("noconnection")));
    unsafe { crate::wasm::continue_term(ctx, sp, NON_VALUE) }
}

fn spawn_common(
    p: &mut Process,
    args: &[Eterm],
    mut opts: SpawnOpts,
) -> Result<scheduler::Spawned, Exc> {
    let local_node = crate::term::local_node();
    let (node, target_args) = match args.len() {
        1 | 3 => (local_node, args),
        2 | 4 => {
            if !args[0].is_atom() {
                return Err(Exc::badarg());
            }
            (args[0], &args[1..])
        }
        _ => return Err(Exc::badarg()),
    };
    let target = spawn_target(p, target_args, &mut opts)?;
    // At the process limit (its stack cannot be reserved) the spawn raises `system_limit` and
    // the instance runs on, as OTP's (`scheduler::spawn_stack`).
    if node != local_node {
        return scheduler::try_spawn_compiled(
            exit_noconnection_entry as *const () as usize,
            &[],
            opts,
            Some(p),
        )
        .ok_or_else(Exc::system_limit);
    }
    scheduler::try_spawn_compiled(apply_entry as *const () as usize, &[target], opts, Some(p))
        .ok_or_else(Exc::system_limit)
}

fn fun_arity_of(f: Eterm) -> Option<u32> {
    if !f.is_fun() {
        return None;
    }
    if f.subtag() == abi::HDR_EXPORT {
        return Some(f.word_term(2).small_value() as u32);
    }
    Some(unsafe { (*(f.word(0) as *const FunEntry)).arity })
}

pub fn b_spawn(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    Ok(spawn_common(p, a, SpawnOpts::default())?.pid)
}
pub fn b_spawn_link(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    Ok(spawn_common(
        p,
        a,
        SpawnOpts {
            link: true,
            ..Default::default()
        },
    )?
    .pid)
}
pub fn b_spawn_monitor(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    let s = spawn_common(
        p,
        a,
        SpawnOpts {
            monitor: true,
            ..Default::default()
        },
    )?;
    Ok(heap::make_tuple(
        p,
        &[s.pid, s.monitor.unwrap_or(Eterm::NIL)],
    ))
}
pub(crate) fn spawn_option(opts: &mut SpawnOpts, term: Eterm) -> Result<bool, Exc> {
    let atom = crate::atom::atom;
    if term == atom("link") {
        opts.link = true;
        return Ok(true);
    }
    if term == atom("monitor") {
        opts.monitor = true;
        opts.monitor_alias = None;
        opts.monitor_tag = None;
        opts.monitor_priority = false;
        return Ok(true);
    }
    if !term.is_tuple() {
        return Ok(false);
    }
    let [key, value] = *term.tuple_elems() else {
        return Ok(false);
    };
    match crate::atom::name(key.atom_id()).filter(|_| key.is_atom()) {
        Some("monitor") => {
            let (alias, tag, priority) = crate::bif_apps::parse_monitor_options(value)?;
            opts.monitor = true;
            opts.monitor_alias = alias;
            opts.monitor_tag = tag;
            opts.monitor_priority = priority;
        }
        Some("message_queue_data") => {
            opts.message_queue_data =
                crate::mailbox::MessageQueueData::from_atom(value).ok_or_else(Exc::badarg)?;
        }
        Some("priority") => {
            opts.priority = crate::process::Priority::from_atom(value).ok_or_else(Exc::badarg)?
        }
        Some("min_heap_size") => {
            // OTP rounds the requested size up to the next size of its heap ladder.
            let words = bif::as_usize(value)?;
            opts.min_heap = crate::process::min_heap_floor(words).ok_or_else(Exc::badarg)?;
            if !crate::scope::has_room_for::<Eterm>(opts.min_heap) {
                return Err(Exc::system_limit());
            }
        }
        Some("min_bin_vheap_size") => {
            let words = bif::as_usize(value)?;
            opts.min_bin_vheap_size = Some(crate::process::binary_heap_floor(words))
        }
        Some("max_heap_size") => {
            opts.max_heap_raw = Some(crate::max_heap::MaxHeap::parse_opt(value)?.raw())
        }
        Some("fullsweep_after") => {
            opts.fullsweep_after = Some(
                value
                    .as_small()
                    .and_then(|count| u32::try_from(count).ok())
                    .ok_or_else(Exc::badarg)?,
            )
        }
        Some("async_dist") => opts.async_dist = bif::bool_arg(value)?,
        // Checked as in OTP (0: any scheduler), then dropped: beamrt binds no process to one.
        Some("scheduler") => {
            let n = bif::as_usize(value)?;
            if n > scheduler::runtime().schedulers.len() {
                return Err(Exc::badarg());
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

pub fn b_spawn_opt(p: &mut Process, args: &[Eterm]) -> Result<Eterm, Exc> {
    let (target, options) = args.split_at(args.len() - 1);
    options[0].proper_list_len().ok_or_else(Exc::badarg)?;
    let mut opts = SpawnOpts::default();
    for option in options[0].list_iter() {
        if !spawn_option(&mut opts, option)? {
            return Err(Exc::badarg());
        }
    }
    if let Some(max_heap_raw) = opts.max_heap_raw {
        let max_heap = crate::max_heap::MaxHeap::from_raw(max_heap_raw);
        if max_heap.size() != 0 && max_heap.size() < opts.min_heap {
            return Err(Exc::badarg());
        }
    }
    let spawned = spawn_common(p, target, opts)?;
    Ok(match spawned.monitor {
        Some(reference) => heap::make_tuple(p, &[spawned.pid, reference]),
        None => spawned.pid,
    })
}

fn parse_spawn_request_opts(
    opts_term: Eterm,
    opts: &mut SpawnOpts,
) -> Option<(Eterm, bool, bool, bool)> {
    opts_term.proper_list_len()?;
    let mut tag = crate::atom!("spawn_reply");
    let (mut on_success, mut on_error) = (true, true);
    let mut badopt = false;
    let atom = crate::atom::atom;
    for option in opts_term.list_iter() {
        if option.is_tuple() {
            if let &[key, value] = option.tuple_elems() {
                if key == atom("reply_tag") {
                    tag = value;
                    continue;
                }
                if key == atom("reply") {
                    match crate::atom::name(value.atom_id()).filter(|_| value.is_atom()) {
                        Some("yes") => (on_success, on_error) = (true, true),
                        Some("no") => (on_success, on_error) = (false, false),
                        Some("error_only") => (on_success, on_error) = (false, true),
                        Some("success_only") => (on_success, on_error) = (true, false),
                        _ => badopt = true,
                    }
                    continue;
                }
            }
        }
        badopt |= !matches!(spawn_option(opts, option), Ok(true));
    }
    if let Some(max_heap_raw) = opts.max_heap_raw {
        let max_heap = crate::max_heap::MaxHeap::from_raw(max_heap_raw);
        if max_heap.size() != 0 && max_heap.size() < opts.min_heap {
            badopt = true;
        }
    }
    Some((tag, on_success, on_error, badopt))
}

pub(crate) fn spawn_request(p: &mut Process, args: &[Eterm]) -> Result<Eterm, Exc> {
    let mut opts = SpawnOpts::default();
    let target = match spawn_target(p, &args[..3], &mut opts) {
        Ok(target) => target,
        Err(error) => return Ok(error.reason),
    };
    let atom = crate::atom::atom;
    let Some((tag, on_success, on_error, badopt)) = parse_spawn_request_opts(args[3], &mut opts)
    else {
        return Ok(atom("badopt"));
    };
    if badopt {
        let reference = heap::make_ref(p, scheduler::new_ref_id(), 0);
        if on_error {
            scheduler::send_spawn_reply(p, tag, reference, Err(atom("badopt")));
        }
        return Ok(reference);
    }
    Ok(scheduler::spawn_compiled_request(
        apply_entry as *const () as usize,
        target,
        opts,
        p,
        on_success.then_some(tag),
        on_error.then_some(tag),
    ))
}

/// Public `erlang:spawn_request/1..5` BIFs reusing `spawn_target` + `spawn_compiled_request`.
pub(crate) fn erlang_spawn_request(p: &mut Process, args: &[Eterm]) -> Result<Eterm, Exc> {
    let local_node = crate::term::local_node();
    let (node, target_args, opts_term) = match args.len() {
        1 => (local_node, &args[..1], Eterm::NIL),
        2 => {
            if args[0].is_atom() {
                (args[0], &args[1..2], Eterm::NIL)
            } else {
                (local_node, &args[..1], args[1])
            }
        }
        3 => {
            if args[1].is_fun() {
                (args[0], &args[1..2], args[2])
            } else {
                (local_node, &args[..3], Eterm::NIL)
            }
        }
        4 => {
            if args[2].is_atom() {
                (args[0], &args[1..4], Eterm::NIL)
            } else {
                (local_node, &args[..3], args[3])
            }
        }
        5 => (args[0], &args[1..4], args[4]),
        _ => return Err(Exc::badarg()),
    };
    if !node.is_atom() {
        return Err(Exc::badarg());
    }
    let mut opts = SpawnOpts::default();
    let target = spawn_target(p, target_args, &mut opts)?;
    let Some((tag, on_success, on_error, badopt)) = parse_spawn_request_opts(opts_term, &mut opts)
    else {
        return Err(Exc::badarg());
    };
    if badopt {
        let reference = heap::make_ref(p, scheduler::new_ref_id(), 0);
        if on_error {
            scheduler::send_spawn_reply(p, tag, reference, Err(crate::atom!("badopt")));
        }
        return Ok(reference);
    }
    if node != local_node {
        let mfa = match target_args {
            [fun] => {
                let apply_args = heap::make_list(p, &[*fun, Eterm::NIL]);
                heap::make_tuple(
                    p,
                    &[crate::atom!("erlang"), crate::atom!("apply"), apply_args],
                )
            }
            [m, f, a] => heap::make_tuple(p, &[*m, *f, *a]),
            _ => return Err(Exc::badarg()),
        };
        if p.scope.reaches_nodes() {
            if let Ok(res) = crate::dist::control::spawn_request(
                p,
                &[node, mfa, opts_term, crate::atom!("spawn_request")],
            ) {
                if res.is_ref() {
                    return Ok(res);
                }
            }
        }
        let reference = heap::make_ref(p, scheduler::new_ref_id(), 0);
        if on_error {
            scheduler::send_spawn_reply(p, tag, reference, Err(crate::atom!("noconnection")));
        }
        return Ok(reference);
    }
    Ok(scheduler::spawn_compiled_request(
        apply_entry as *const () as usize,
        target,
        opts,
        p,
        on_success.then_some(tag),
        on_error.then_some(tag),
    ))
}

pub(crate) fn spawn_request_abandon(p: &mut Process, args: &[Eterm]) -> Result<Eterm, Exc> {
    if !args[0].is_ref() {
        return Err(Exc::badarg());
    }
    // Local requests complete before the caller receives their reference; a request to
    // another node is pending until its reply.
    if args[0].is_local_ref()
        && p.scope.reaches_nodes()
        && crate::dist::control::abandon_spawn(p.pid(), args[0].word(0))
    {
        scheduler::forget_spawn_monitor(p, args[0].word(0));
        return Ok(Eterm::TRUE);
    }
    Ok(Eterm::FALSE)
}

pub(crate) fn spawn_system_process(p: &mut Process, args: &[Eterm]) -> Result<Eterm, Exc> {
    let options = SpawnOpts {
        system: true,
        ..SpawnOpts::default()
    };
    Ok(spawn_common(p, args, options)?.pid)
}
pub fn b_function_exported(_p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    if !a[0].is_atom() || !a[1].is_atom() {
        return Err(Exc::badarg());
    }
    let n = a[2].as_small().ok_or_else(Exc::badarg)?;
    let Ok(arity) = u32::try_from(n) else {
        return Ok(Eterm::FALSE);
    };
    Ok(Eterm::from_bool(export_exists(a[0], a[1], arity)))
}

/// `m:f/arity` is an exported function of a loaded module, or a builtin.
pub(crate) fn export_exists(m: Eterm, f: Eterm, arity: u32) -> bool {
    (lookup_export(m, f, arity).is_some() && crate::on_load::is_available(m))
        || bif::lookup(m, f, arity as usize).is_some()
}

/// Advances boot when a root call completes. A native driver calls the next
/// x-entry immediately. A stackless driver can retain this state across slices.
#[doc(hidden)]
pub struct Boot {
    program: crate::program::Program,
    /// The next step of `erl_init`'s start for a program that does not boot OTP.
    erl_init_step: usize,
    on_load: usize,
    /// The module whose on-load function is running.
    on_load_module: Option<Eterm>,
    main_called: bool,
}

pub(crate) enum BootAction {
    Call(usize),
    Return(u64),
}

impl Boot {
    pub(crate) fn new(program: crate::program::Program) -> Self {
        Self {
            program,
            erl_init_step: 0,
            on_load: 0,
            on_load_module: None,
            main_called: false,
        }
    }

    /// The init process's next step. A program booted by OTP (entry `init:boot/1`) starts
    /// as ERTS's first process does: `erl_init:start(init, BootArgs)`, compiled from OTP's
    /// `erl_init`, which loads ERTS's static NIF libraries through the preloaded modules'
    /// `on_load/0` functions and then calls `init:boot(BootArgs)` itself. Any other program
    /// has no `erl_init` and runs the same steps of it for the modules it links (see
    /// [`ERL_INIT_ON_LOADS`]), then its compiler-linked on-load functions, then its entry.
    pub(crate) fn advance(&mut self, p: &mut Process, mut result: u64) -> BootAction {
        FIRST_PROCESS.store(p.id, std::sync::atomic::Ordering::Relaxed);
        if let Some(module) = self.on_load_module.take() {
            if !on_load_succeeded(p, result) {
                return on_load_failed(p, module, result);
            }
            result = Eterm::OK.0;
        }
        if result == NON_VALUE || self.main_called {
            return BootAction::Return(result);
        }
        let prog = &self.program;
        if prog.otp_boot {
            spawn_erts_system_processes(p);
            let erl_init = crate::atom!("erl_init");
            let start = crate::atom!("start");
            let Some(entry) = lookup_export(erl_init, start, 2) else {
                // The driver refuses an OTP boot without `erl_init`; a program still
                // without it cannot boot, as ERTS cannot.
                fail(p, Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)));
                return BootAction::Return(NON_VALUE);
            };
            // `erl_init:start(Mod, BootArgs)`: `Mod` is the boot module, `init` (ERTS's
            // default `+i`); the boot arguments are binaries.
            let args = boot_args(p, true);
            p.set_x(0, crate::atom!("init"));
            p.set_x(1, args);
            self.main_called = true;
            return BootAction::Call(entry);
        }
        while let Some(&module) = ERL_INIT_ON_LOADS.get(self.erl_init_step) {
            self.erl_init_step += 1;
            // In OTP every one of these modules is preloaded; here a module the program
            // does not link has no library to load.
            if !crate::atom::lookup(module).is_some_and(crate::program::has_module) {
                continue;
            }
            let module = Eterm::from_atom(crate::atom::intern(module));
            let Some(entry) = lookup_export(module, crate::atom!("on_load"), 0) else {
                // The tree shaker keeps a linked module's exported `on_load/0`; a module
                // without one is not OTP 29's and cannot load its library.
                fail(p, Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)));
                return BootAction::Return(NON_VALUE);
            };
            return BootAction::Call(entry);
        }
        if let Some(hook) = prog.on_load.get(self.on_load) {
            self.on_load += 1;
            self.on_load_module =
                Some(hook.module.map_or(crate::atom!("undefined"), Eterm::from_atom));
            return BootAction::Call(hook.entry);
        }
        if prog.desc.entry_arity == 1 {
            let argv = boot_args(p, false);
            p.set_x(0, argv);
        }
        self.main_called = true;
        BootAction::Call(prog.desc.entry())
    }
}

/// An on-load function that did not return `ok` ends the program before its entry runs, as
/// a module loaded at boot does in OTP: `init:run_on_load_handler/2` (OTP 29.1.2
/// `lib/erts-17.1.1/src/init.erl`) runs it in a process, takes that process's exit reason
/// as the result, and anything but `ok` exits with `{on_load_function_failed, Module,
/// Result}`, which is fatal during start-up. No later on-load function runs. The result of
/// a raised exception is what that process's exit reason would be: `Reason` for `exit`,
/// `{Reason, Stack}` for `error`, `{{nocatch, Value}, Stack}` for `throw`.
fn on_load_failed(p: &mut Process, module: Eterm, result: u64) -> BootAction {
    let reason = if result == NON_VALUE {
        let reason = uncaught_exit_reason(p);
        // As for any process ended by an uncaught `error` or `throw` (`after_switch_out`).
        if p.ctx.exc_class != abi::EXC_EXIT {
            crate::system_logger::process_error(p, reason.term);
        }
        clear_exception(p);
        reason
    } else {
        OwnedTerm::copy_of(Eterm(result))
    };
    p.exit_reason = Some(OwnedTerm::build(|f| {
        let result = heap::copy_term(reason.term, f);
        heap::make_tuple(f, &[crate::atom!("on_load_function_failed"), module, result])
    }));
    BootAction::Return(Eterm::OK.0)
}

/// OTP compares the exit reason of the process that ran the on-load function with `ok`
/// (`Keep = OnLoadRes =:= ok`): returning `ok` and `exit(ok)` both keep the module.
fn on_load_succeeded(p: &mut Process, result: u64) -> bool {
    if result != NON_VALUE {
        return result == Eterm::OK.0;
    }
    if p.ctx.exc_class == abi::EXC_EXIT && p.ctx.exc_reason == Eterm::OK.0 {
        clear_exception(p);
        return true;
    }
    false
}

fn clear_exception(p: &mut Process) {
    p.ctx.exc_class = abi::EXC_NONE;
    p.ctx.exc_reason = Eterm::NIL.0;
    p.ctx.exc_trace = Eterm::NIL.0;
    p.raw_trace.clear();
}

/// For a program that does not boot OTP and so has no `erl_init`: the `on_load/0` calls of
/// `erl_init:start/2` ([`beamc_core::abi_names::ERL_INIT_ON_LOADS`]), in its order. Each runs
/// when the program links the module and loads ERTS's static NIF library of that name.
/// `erl_init` calls the network pair only when `prim_socket` is loaded, which in ERTS
/// means socket support; here a linked `prim_net` without `prim_socket` is a program
/// whose tree shaking dropped `prim_socket` (`net:gethostname/0` alone, say), and its
/// `prim_net:on_load/0` still runs, as it did before this table.
use beamc_core::abi_names::ERL_INIT_ON_LOADS;

/// The system processes ERTS starts before its first process runs, of those beamrt has:
/// `erts_code_purger:start/0`, when the program links it. (ERTS also starts
/// `erts_literal_area_collector`, `erts_dirty_process_signal_handler` and
/// `erts_trace_cleaner`, whose work beamrt does without them.)
fn spawn_erts_system_processes(p: &mut Process) {
    let module = crate::atom!("erts_code_purger");
    let start = crate::atom!("start");
    if lookup_export(module, start, 0).is_some() {
        let mfa = heap::make_tuple(p, &[module, start, Eterm::NIL]);
        scheduler::spawn_compiled(
            apply_entry as *const () as usize,
            &[mfa],
            SpawnOpts { system: true, ..Default::default() },
            Some(p),
        );
    }
}

/// The command line after the program name: binaries for OTP's boot, else strings.
fn boot_args(p: &mut Process, binaries: bool) -> Eterm {
    let args = PLAIN_ARGS.lock().unwrap_or_else(|e| e.into_inner()).clone();
    let items: Vec<Eterm> = if binaries {
        args.iter().map(|s| heap::make_binary(p, s.as_bytes())).collect()
    } else {
        args.iter().map(|s| heap::make_charlist(p, s)).collect()
    };
    heap::make_list(p, &items)
}

/// Init process of a standalone executable. Runs on-load hooks, the entry
/// function, and returns its result to the native process trampoline.
#[cfg(not(target_arch = "wasm32"))]
extern "C" fn boot_entry(ctx: *mut ProcessCtx) -> u64 {
    let Some(program) = crate::program::current() else {
        return NON_VALUE;
    };
    let mut boot = Boot::new(program);
    use crate::asm_ctx::{drive, Step};
    let step = |result: Option<u64>| {
        if result.is_some() { discard_entry(unsafe { from_ctx(ctx) }); }
        match boot.advance(unsafe { from_ctx(ctx) }, result.unwrap_or(Eterm::OK.0)) {
            BootAction::Call(entry) => Step::Call(entry),
            BootAction::Return(result) => Step::Done(result),
        }
    };
    unsafe { drive(ctx, Some(call_xentry), step) }
}

/// The process that runs the program's entry. OTP runs a program's entry (`erl -s`, `-run`) in
/// `init`'s boot process, which traps exits; this one does not (a linked process that fails ends the
/// program), but as there it is told that a port ended (`scheduler::handle_exit`): CLBG's `regexredux`
/// reads its input port until `{'EXIT', Port, normal}`.
pub(crate) fn is_first_process(p: &Process) -> bool {
    p.id == FIRST_PROCESS.load(std::sync::atomic::Ordering::Relaxed)
}

/// The id of the process [`Boot`] runs in.
pub(crate) static FIRST_PROCESS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(u64::MAX);

/// Program entry called by the `main` that `beamc-driver` links into every standalone
/// executable: registers the compiled program (atoms first, so program atom ids are
/// global ids), starts the schedulers, runs the entry function `mod:fun/0` in the first
/// process and returns the exit status (0 = `normal` exit; otherwise the exit reason is
/// printed and 1 returned).
///
/// # Safety
/// `argv` must hold `argc` C strings; `desc` must be the program's `beamc_program_desc`.
pub(crate) unsafe fn initialize_program(
    argc: i32,
    argv: *const *const core::ffi::c_char,
    desc: *const crate::program::ProgramDesc,
) -> Result<crate::program::Program, i32> {
    // From here on a panic of the runtime ends the instance (`fatal::panicked`).
    crate::fatal::install_panic_hook();
    let prog = match crate::program::link_bif_families(desc)
        .and_then(|desc| crate::program::register(&desc))
    {
        Ok(prog) => prog,
        Err(e) => {
            eprintln!("beamrt: cannot register the compiled program: {}", e.0);
            return Err(2);
        }
    };
    #[cfg(target_arch = "wasm32")]
    if prog.desc.entry() == 0 || prog.desc.xret() == 0 {
        let _ = crate::sys::fd::write_fd_all(2, b"beamrt: missing Wasm entry or xret\n");
        return Err(2);
    }
    crate::certified::gate_on_load_hooks(&prog.on_load);
    if prog.otp_boot {
        if let Err(error) = crate::on_load::initialize(&prog.on_load) {
            eprintln!("beamrt: cannot initialize the OTP boot lifecycle: {error}");
            return Err(2);
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    fast_mfa::enable();
    #[cfg(not(target_os = "openbsd"))]
    crate::code_reg::init();
    #[cfg(target_os = "openbsd")]
    {
        let argv0 = if argc > 0 && !argv.is_null() && !(*argv).is_null() {
            // SAFETY: the C entry point requires argc valid C strings.
            Some(unsafe { core::ffi::CStr::from_ptr(*argv) })
        } else {
            None
        };
        crate::code_reg::init(argv0);
    }
    let args: Vec<String> = (1..argc.max(0) as usize)
        .map(|i| {
            core::ffi::CStr::from_ptr(*argv.add(i))
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    // OTP's init gets from the `erl` launcher what it cannot boot without.
    let args = if prog.otp_boot {
        crate::bif_apps::default_otp_boot_args(args)
    } else {
        args
    };
    *PLAIN_ARGS.lock().unwrap_or_else(|e| e.into_inner()) = args;
    scheduler::runtime();
    // Before any program code runs (see `stdio`).
    crate::stdio::start_standard_error();
    crate::nif_bridge::install_hooks();
    #[cfg(not(target_arch = "wasm32"))]
    if prog.otp_boot {
        if let Err(error) = crate::os_signals::install_otp_defaults() {
            eprintln!("beamrt: cannot initialize OTP OS signal handling: {error}");
            return Err(2);
        }
    }
    Ok(prog)
}

#[cfg(not(target_arch = "wasm32"))]
#[no_mangle]
pub unsafe extern "C" fn beamrt_entry_main(
    argc: i32,
    argv: *const *const core::ffi::c_char,
    desc: *const crate::program::ProgramDesc,
) -> i32 {
    if let Err(code) = initialize_program(argc, argv, desc) {
        return code;
    }
    let reason = scheduler::spawn_compiled_and_wait(
        boot_entry as *const () as usize,
        &[],
        SpawnOpts {
            stack_reserve: INIT_STACK_RESERVE,
            ..Default::default()
        },
    );
    if reason.term == Eterm::NORMAL {
        // Like `erl -noshell -run M F`: keep running while other processes work (G5).
        scheduler::wait_user_processes();
        use std::io::Write;
        let _ = std::io::stdout().flush();
        0
    } else {
        eprintln!("beamrt: init process exited: {}", reason.term);
        1
    }
}

/// Command-line arguments after the program name (`init:get_plain_arguments/0`).
pub static PLAIN_ARGS: Mutex<Vec<String>> = Mutex::new(Vec::new());

#[cfg(test)]
mod resolve_call_tests {
    use super::*;

    /// `beamc_core::abi_names::OVERRIDE_SHADOWED`'s criterion, checked here so that a new entry (or a
    /// new `Exc::fallback()`) fails: every entry is BIF first to the resolver (`bif_first`), has a
    /// registered builtin, is not a boot export-first name, and no builtin outside
    /// `net/prim_inet.rs` builds a fallback error (`run_bif_xregs`'s only path to the export).
    #[test]
    fn override_shadowed_never_fall_back() {
        let a = crate::atom::atom;
        for &(m, f, arity) in beamc_core::abi_names::OVERRIDE_SHADOWED.iter() {
            assert!(beamc_core::ssa::bifs::bif_first(m, f, arity), "{m}:{f}/{arity}");
            assert!(bif::lookup(a(m), a(f), arity as usize).is_some(), "{m}:{f}/{arity}");
            assert!(!boot_export_first(a(m), a(f), u64::from(arity)), "{m}:{f}/{arity}");
            assert!(m != "prim_inet", "{m}:{f}/{arity}");
        }
        let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut stack = vec![src.clone()];
        let mut builders: Vec<String> = Vec::new();
        // Built at run time so that this file's own needle is not a match.
        let needle = ["Exc::", "fallback()"].concat();
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    stack.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    let text = std::fs::read_to_string(&path).unwrap();
                    let builds = text.lines().any(|line| {
                        let code = line.trim_start();
                        !code.starts_with("//") && code.contains(needle.as_str())
                    });
                    if builds {
                        builders.push(path.strip_prefix(&src).unwrap().to_string_lossy().replace('\\', "/"));
                    }
                }
            }
        }
        builders.sort();
        assert_eq!(builders, vec!["net/prim_inet.rs".to_string()]);
    }
    use crate::process::Entry;

    fn test_proc() -> Process {
        Process::new(
            1,
            Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    /// `R-RT-BIFTABLE` both ways: the resolver takes a registered builtin ahead of the program's
    /// export exactly for the `bif_first` names, so a dynamic call (`apply`, `spawn`,
    /// `fun M:F/A`) reaches what a static call of the same MFA reaches: the builtin for a
    /// `bif_first` name (the compiler's `Callee::Bif` / `Callee::Apply`), the export otherwise
    /// (`Callee::Direct`). With no export, every registered builtin is still reachable.
    #[test]
    fn registered_builtins_go_first_exactly_when_bif_first() {
        bif::link_all_bif_families();
        let export = 0x1000;
        let (mut first, mut fallback) = (0, 0);
        for entry in bif::registered() {
            let key = (
                atom::atom(entry.module).atom_id(),
                atom::atom(entry.name).atom_id(),
                u32::from(entry.arity),
            );
            let idx = bif::lookup_atoms(key.0, key.1, key.2 as usize).unwrap();
            let predicate = beamc_core::ssa::bifs::bif_first(entry.module, entry.name, key.2);
            assert_eq!(bif_first_key(key), predicate);
            let name = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
            match choose_target(Some(idx), bif_first_key(key), Some(export)) {
                CallResolution::Bif(i) => {
                    assert!(predicate && i == idx, "{name} goes to the builtin ahead of the export");
                    first += 1;
                }
                CallResolution::Export(code) => {
                    assert!(!predicate && code == export, "{name} skips its builtin");
                    fallback += 1;
                }
                CallResolution::Missing => panic!("{name} is missing"),
            }
            assert!(
                matches!(choose_target(Some(idx), bif_first_key(key), None), CallResolution::Bif(i) if i == idx),
                "{name} without an export"
            );
        }
        assert!(first > 0 && fallback > 0);
    }

    /// The resolver's miss path with the program's export registered: a builtin that is not
    /// `bif_first` (`erts_debug:alloc_blocks_size/1`, defined in Erlang by OTP) yields to the
    /// export, a `bif_first` one (`prim_tty:isatty/1`, a closed-world override) does not. No test
    /// calls either name through the resolver, so the dummy exports are never entered.
    #[test]
    fn resolver_miss_path_orders_builtin_and_export_by_bif_first() {
        bif::link_all_bif_families();
        for (module, name, arity, first) in [
            ("erts_debug", "alloc_blocks_size", 1, false),
            ("prim_tty", "isatty", 1, true),
        ] {
            assert_eq!(beamc_core::ssa::bifs::bif_first(module, name, arity), first);
            let (m, f) = (atom::atom(module), atom::atom(name));
            let key = (m.atom_id(), f.atom_id(), arity);
            let idx = bif::lookup_atoms(key.0, key.1, arity as usize).expect("registered");
            let export = 0x2000 + arity as usize;
            register_export(m, f, arity, export);
            let generation = EXPORT_GENERATION.load(Ordering::Acquire);
            match lookup_target_miss::<true>(key, generation).1 {
                CallResolution::Bif(i) => assert!(first && i == idx, "{module}:{name}/{arity}"),
                CallResolution::Export(code) => {
                    assert!(!first && code == export, "{module}:{name}/{arity}")
                }
                CallResolution::Missing => panic!("{module}:{name}/{arity} missing"),
            }
        }
    }

    #[test]
    fn spawn_heap_floors_do_not_wrap_at_the_address_width() {
        let mut p = test_proc();
        let mut opts = SpawnOpts::default();
        let value = Eterm::small((1 << 32) + 1);
        for flag in [crate::atom!("min_heap_size"), crate::atom!("min_bin_vheap_size")] {
            let opt = heap::make_tuple(&mut p, &[flag, value]);
            let result = spawn_option(&mut opts, opt);
            if usize::BITS == 32 {
                assert!(result.is_err());
            } else {
                assert!(result.unwrap());
                let actual = if flag == crate::atom!("min_heap_size") {
                    opts.min_heap
                } else {
                    opts.min_bin_vheap_size.unwrap()
                };
                assert!(actual as u64 > (1u64 << 32));
            }
        }
        assert!(crate::process::min_heap_floor(usize::MAX).is_none());
    }

    #[test]
    fn spawn_opt_min_heap_size_rounds_up_to_the_heap_ladder_like_otp() {
        let mut p = test_proc();
        let mut opts = SpawnOpts::default();
        let opt = heap::make_tuple(&mut p, &[crate::atom::atom("min_heap_size"), Eterm::small(10_000)]);
        assert!(spawn_option(&mut opts, opt).unwrap());
        assert_eq!(opts.min_heap, crate::process::next_heap_size(10_000));
        assert!(opts.min_heap > 10_000, "gproc's t_server_opts relies on H1 > H");
        let neg = heap::make_tuple(&mut p, &[crate::atom::atom("min_heap_size"), Eterm::small(-1)]);
        assert!(spawn_option(&mut opts, neg).is_err());
    }

    #[test]
    fn spawn_opt_parses_min_bin_vheap_size_and_max_heap_size_and_enforces_bounds() {
        let mut p = test_proc();
        let mut opts = SpawnOpts::default();
        let bin_opt = heap::make_tuple(
            &mut p,
            &[crate::atom::atom("min_bin_vheap_size"), Eterm::small(8192)],
        );
        assert!(spawn_option(&mut opts, bin_opt).unwrap());
        assert_eq!(
            opts.min_bin_vheap_size,
            Some(crate::process::binary_heap_floor(8192))
        );

        let max_opt = heap::make_tuple(
            &mut p,
            &[crate::atom::atom("max_heap_size"), Eterm::small(50_000)],
        );
        assert!(spawn_option(&mut opts, max_opt).unwrap());
        assert_eq!(
            crate::max_heap::MaxHeap::from_raw(opts.max_heap_raw.unwrap()).size(),
            50_000
        );

        // `parse_spawn_request_opts` rejects `max_heap_size < min_heap_size`.
        let t1 = heap::make_tuple(&mut p, &[crate::atom::atom("min_heap_size"), Eterm::small(10_000)]);
        let t2 = heap::make_tuple(&mut p, &[crate::atom::atom("max_heap_size"), Eterm::small(5_000)]);
        let bad_list = heap::make_list(&mut p, &[t1, t2]);
        let mut bad_opts = SpawnOpts::default();
        let (_, _, _, badopt) = parse_spawn_request_opts(bad_list, &mut bad_opts).unwrap();
        assert!(badopt, "max_heap_size < min_heap_size must be rejected");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn compact_exports_preserve_order_disabled_entries_and_owners() {
        static MODULES: [CompactExportModule; 2] = [
            CompactExportModule {
                mod_atom: 10,
                first: 0,
            },
            CompactExportModule {
                mod_atom: 30,
                first: 3,
            },
        ];
        static ROWS: [CompactExportEntry; 4] = [
            CompactExportEntry {
                packed_key: (11 << 8) | 1,
                xentry: 4,
            },
            CompactExportEntry {
                packed_key: (11 << 8) | 2,
                xentry: 8,
            },
            CompactExportEntry {
                packed_key: (15 << 8) | 3,
                xentry: 0,
            },
            CompactExportEntry {
                packed_key: (11 << 8) | 1,
                xentry: 4,
            },
        ];
        let code = CodeExports {
            base: 100,
            rows: CodeExportRows::Compact {
                modules: &MODULES,
                entries: &ROWS,
            },
        };
        assert_eq!(code.lookup((10, 11, 2)), Some(108));
        assert_eq!(code.lookup((30, 11, 1)), Some(104));
        assert_eq!(code.lookup((10, 15, 3)), None);
        assert_eq!(code.lookup((20, 11, 1)), None);
        assert_eq!(code.lookup((10, 11, 257)), None);
        assert_eq!(code.lookup((10, 0x0100_000b, 1)), None);
        assert_eq!(code.owner(104), Some((10, 11)));
        assert_eq!(code.owner(100), None);
        assert_eq!(code.module_exports(10), vec![(11, 1), (11, 2), (15, 3)]);
        assert_eq!(code.module_exports(30), vec![(11, 1)]);
        assert!(code.module_exports(1).is_empty());
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn export_cache_observes_concurrent_registrations_and_cached_misses() {
        let m = crate::atom!("export_cache_registration_test");
        let f = crate::atom!("entry");
        std::thread::scope(|scope| {
            let (request, updates) = std::sync::mpsc::channel();
            let (published, readers) = std::sync::mpsc::channel();
            let writer = scope.spawn(move || {
                for code in [0x1000, 0, 0x2000] {
                    updates.recv().expect("reader primed cached result");
                    register_export(m, f, 4, code);
                    published.send(code).expect("live reader");
                }
            });
            let mut previous = None;
            for _ in 0..3 {
                assert_eq!(lookup_export(m, f, 4), previous);
                assert_eq!(lookup_export(m, f, 4), previous);
                request.send(()).expect("live writer");
                let code = readers.recv().expect("published registration");
                assert_eq!(lookup_export(m, f, 4), Some(code));
                previous = Some(code);
            }
            writer.join().expect("writer completed");
        });
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn fun_cache_preserves_interning_across_threads_and_keys() {
        let same = fun_entry(0x45670, 2, 3);
        assert!(std::ptr::eq(same, fun_entry(0x45670, 2, 3)));
        assert!(!std::ptr::eq(same, fun_entry(0x45670, 2, 4)));
        assert!(!std::ptr::eq(same, fun_entry(0x45670, 1, 3)));
        let other = std::thread::spawn(|| fun_entry(0x45670, 2, 3))
            .join()
            .expect("interned descriptor");
        assert!(std::ptr::eq(same, other));
    }

    /// A certified image without the OTP boot mark (`on_load::enabled()` false, `--certified`
    /// without the OTP boot entry): a call of a `BOOT_EXPORT_FIRST` name the program exports reaches
    /// the name's builtin, not the export, and the certified gate ends the instance there
    /// (R-RT-BIF-GATE, exit 78) before the builtin runs. The linkage reads these names as no
    /// builtins (`BifFirstExactN`'s boot clause); this fail-stop is what stands behind it when
    /// there is no boot mark (`META-DRIVER-OTP-BOOT-MARK`, V5 12-20).
    #[test]
    fn a_boot_export_first_name_without_the_boot_mark_ends_a_certified_instance() {
        let test = "exports::resolve_call_tests::a_boot_export_first_name_without_the_boot_mark_ends_a_certified_instance";
        if std::env::var_os("BEAMRT_GATE_CHILD").is_some() {
            bif::link_all_bif_families();
            crate::certified::enable();
            assert!(!crate::on_load::enabled());
            let (m, f) = (atom::atom("init"), atom::atom("get_argument"));
            register_export(m, f, 1, 0x2001);
            let mut p = test_proc();
            p.set_x(0, atom::atom("root"));
            let entry = resolve_call(&mut p, CallTarget::Mfa(m, f), 1, false);
            panic!("init:get_argument/1 resolved to {entry:#x} in a certified instance");
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env("BEAMRT_GATE_CHILD", "1")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(crate::fatal::EXIT_GATED), "{stderr}");
        assert!(
            stderr.contains("beamrt: fail-stop: certified image: builtin init:get_argument/1 is not admitted\n"),
            "{stderr}"
        );
    }

    #[test]
    fn resolve_call_badfun_returns_zero_with_badfun_exception() {
        let mut p = test_proc();
        let non_fun = Eterm::small(15);
        p.set_x(0, Eterm::small(2));
        let entry = resolve_call(&mut p, CallTarget::Fun(non_fun), 1, false);
        assert_eq!(entry, 0, "resolve_call must return 0 on badfun, never NON_VALUE");
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        let reason = Eterm(p.ctx.exc_reason);
        assert!(reason.is_tuple() && reason.arity() == 2);
        assert_eq!(reason.tuple_elems()[0], Eterm::from_atom(abi::ATOM_BADFUN));
        assert_eq!(reason.tuple_elems()[1], non_fun);
    }

    #[test]
    fn resolve_call_remote_fun_of_an_absent_module_raises_undef() {
        let mut p = test_proc();
        let m = crate::atom!("l1_remote_fun_mod");
        let unknown = crate::program::resolve_fun_entry(m, 1, 0, 7, 3, [0x5a; 16]).expect_err("an unknown lambda");
        let fun = heap::make_unknown_fun(&mut p, unknown, &[]);
        p.set_x(0, Eterm::small(1));
        // a stale exception that must not leak out as this call's
        p.ctx.exc_class = abi::EXC_THROW;
        p.ctx.exc_reason = Eterm::small(99).0;
        let entry = resolve_call(&mut p, CallTarget::Fun(fun), 1, false);
        assert_eq!(entry, 0);
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(Eterm(p.ctx.exc_reason), Eterm::from_atom(abi::ATOM_UNDEF));
        // OTP `crash/2`'s frame `{Fun, Args, []}` heads the trace
        let trace = Eterm(p.ctx.exc_trace);
        assert!(trace.is_list(), "trace {trace:?}");
        let frame = trace.list_iter().next().expect("a frame");
        assert!(frame.is_tuple() && frame.arity() == 3);
        let fs = frame.tuple_elems();
        assert_eq!(fs[0], fun);
        assert_eq!(fs[1].list_iter().collect::<Vec<_>>(), vec![Eterm::small(1)]);
        assert_eq!(fs[2], Eterm::NIL);
    }

    #[test]
    fn nested_apply_and_yield_resume_once_per_slice() {
        let mut p = test_proc();
        let m = crate::atom!("erlang");
        let f = crate::atom!("apply");
        let mut args = heap::make_list(&mut p, &[m, crate::atom!("yield"), Eterm::NIL]);
        for _ in 0..2 {
            args = heap::make_list(&mut p, &[m, f, args]);
        }
        p.set_x(0, m);
        p.set_x(1, f);
        p.set_x(2, args);
        for remaining in (0..4).rev() {
            p.ctx.reds_left = 1;
            assert_eq!(resolve_call(&mut p, CallTarget::Mfa(m, f), 3, false), BLOCK);
            // The last slice also enters the yield BIF (one more reduction).
            assert_eq!(p.ctx.reds_left, -i64::from(remaining == 0));
            assert_eq!(p.yield_reason, Y_YIELD);
            let target = if remaining == 0 { (m, crate::atom!("yield"), 0) } else { (m, f, 3) };
            assert_eq!(p.apply_resume, Some(target));
        }
        p.ctx.reds_left = 5;
        assert_ne!(resolve_call(&mut p, CallTarget::Mfa(m, f), 3, false), BLOCK);
        assert_eq!(p.x(0), Eterm::TRUE);
        assert_eq!(p.apply_resume, None);
        assert!(p.trap.is_none());
    }

    #[test]
    fn resolve_call_apply_badarg_returns_zero_with_badarg_exception() {
        let mut p = test_proc();
        p.set_x(0, Eterm::small(15));
        p.set_x(1, Eterm::small(42));
        let entry = resolve_call(
            &mut p,
            CallTarget::Mfa(crate::atom!("erlang"), crate::atom!("apply")),
            2,
            false,
        );
        assert_eq!(entry, 0, "resolve_call must return 0 on apply/2 non-list args");
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(Eterm(p.ctx.exc_reason), Eterm::from_atom(abi::ATOM_BADARG));

        let improper = heap::make_cons(&mut p, Eterm::small(1), Eterm::small(2));
        p.ctx.exc_class = abi::EXC_NONE;
        p.set_x(0, crate::atom!("erlang"));
        p.set_x(1, crate::atom!("+"));
        p.set_x(2, improper);
        let entry3 = resolve_call(
            &mut p,
            CallTarget::Mfa(crate::atom!("erlang"), crate::atom!("apply")),
            3,
            false,
        );
        assert_eq!(entry3, 0, "resolve_call must return 0 on apply/3 improper list");
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(Eterm(p.ctx.exc_reason), Eterm::from_atom(abi::ATOM_BADARG));
    }

    /// `R-RT-STACK-LIMIT`: after a stack growth and after a collection the stack limit stays at
    /// least `STACK_GUARD` (20480 bytes) above `stack_lo`.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn stack_limit_keeps_the_guard_after_grow_and_gc() {
        let mut p = test_proc();
        let reserve = 64 * 1024;
        p.set_stack_lo(0x1000_0000);
        p.set_stack_hi(p.stack_lo() + reserve);
        p.ctx.set_stack_limit((p.stack_hi() - 8 * 1024) as *mut u64);
        assert_ne!(grow_stack_impl(&mut p.ctx, 4096), 0);
        assert!(p.ctx.stack_limit() as usize - p.stack_lo() >= STACK_GUARD);
        // Grow until the window is exhausted: every successful growth keeps the guard.
        while grow_stack_impl(&mut p.ctx, 4096) != 0 {
            assert!(p.ctx.stack_limit() as usize - p.stack_lo() >= STACK_GUARD);
        }
        assert!(p.ctx.stack_limit() as usize - p.stack_lo() >= STACK_GUARD);
        p.ctx.exc_class = abi::EXC_NONE;
        let before = p.ctx.stack_limit();
        crate::gc::collect(&mut p, 0, true);
        crate::gc::collect(&mut p, 0, false);
        assert_eq!(p.ctx.stack_limit(), before);
        assert!(p.ctx.stack_limit() as usize - p.stack_lo() >= STACK_GUARD);
    }

    /// R-GROW: compiled code that hits an exhausted reservation ends its process whatever the
    /// process is, the portable service (Rust-native, running compiled code through
    /// `call_xentry`) included; only a Rust caller of a Rust-native process gets 0 back.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn exhausted_stack_ends_the_process_for_compiled_callers() {
        let mut p = test_proc();
        assert!(p.is_rust_native());
        assert!(!exhaustion_ends_process(&p, Caller::Compiled), "no scheduler stack: nothing to exit to");
        let mut sched = [0u8; 16];
        p.ctx.sched_os_sp = crate::abi_slot::pack(sched.as_mut_ptr());
        assert!(exhaustion_ends_process(&p, Caller::Compiled));
        assert!(!exhaustion_ends_process(&p, Caller::Rust));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn grow_stack_clamps_to_available_reservation_past_halfway() {
        let mut p = test_proc();
        let reserve = 64 * 1024;
        p.set_stack_lo(0x1000_0000);
        p.set_stack_hi(p.stack_lo() + reserve);
        // Simulate already using > 50% of the virtual stack reservation (40 KiB of 64 KiB).
        let used = 40 * 1024;
        p.ctx.set_stack_limit((p.stack_hi() - used) as *mut u64);
        let expected_min = p.stack_lo() + STACK_GUARD;

        // Doubling `used` (40 KiB) would overshoot `stack_lo + STACK_GUARD`, so `grow_stack_impl`
        // must clamp to the remaining available window instead of failing with `system_limit`.
        let new_limit = grow_stack_impl(&mut p.ctx, 256);
        assert_eq!(new_limit as usize, expected_min);
        assert_eq!(p.ctx.stack_limit() as usize, expected_min);
        assert_eq!(p.ctx.exc_class, abi::EXC_NONE);

        // Once the window is exhausted, requesting any more bytes must fail with `system_limit`.
        let fail_limit = grow_stack_impl(&mut p.ctx, 16);
        assert_eq!(fail_limit, 0);
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(
            Eterm(p.ctx.exc_reason),
            Eterm::from_atom(abi::ATOM_SYSTEM_LIMIT)
        );

        // Extreme `need` near `u64::MAX` must not panic or wrap in alignment rounding.
        p.ctx.set_stack_limit((p.stack_hi() - used) as *mut u64);
        p.ctx.exc_class = abi::EXC_NONE;
        let overflow_limit = grow_stack_impl(&mut p.ctx, u64::MAX);
        assert_eq!(overflow_limit, 0);
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(
            Eterm(p.ctx.exc_reason),
            Eterm::from_atom(abi::ATOM_SYSTEM_LIMIT)
        );
    }

    #[test]
    fn boot_export_first_is_exactly_the_shared_list() {
        let a = crate::atom::atom;
        for &(m, f, arity) in beamc_core::abi_names::BOOT_EXPORT_FIRST {
            assert!(boot_export_first(a(m), a(f), u64::from(arity)), "{m}:{f}/{arity}");
        }
        assert!(!boot_export_first(a("init"), a("get_argument"), 0));
        assert!(!boot_export_first(a("code"), a("ensure_loaded"), 1));
        assert!(!boot_export_first(a("erlang"), a("get_mode"), 0));
        assert!(!boot_export_first(a("init"), a("stop"), 0));
    }

    #[test]
    fn maps_bif_failure_attaches_top_frame_and_error_info() {
        let mut p = test_proc();
        let idx = bif::lookup(crate::atom!("maps"), crate::atom!("find"), 2).unwrap();
        let entry = &bif::registered()[idx];
        let argv = [crate::atom!("k"), crate::atom!("not_a_map")];
        let err = bif::call(&mut p, idx, &argv).unwrap_err();
        let res = bif_failure_with(&mut p, err, entry, &argv);
        assert_eq!(res, NON_VALUE);
        let trace = materialize_trace(&mut p);
        assert!(trace.is_cons());
        let top = trace.head();
        assert!(top.is_tuple());
        let &[m, f, args, extra] = top.tuple_elems() else {
            panic!("expected 4-tuple stack frame");
        };
        assert_eq!(m, crate::atom!("maps"));
        assert_eq!(f, crate::atom!("find"));
        assert_eq!(args.proper_list_len(), Some(2));
        assert!(extra.is_cons());
        let info_pair = extra.head();
        let &[tag, info_map] = info_pair.tuple_elems() else {
            panic!("expected {{error_info, Map}}");
        };
        assert_eq!(tag, crate::atom!("error_info"));
        assert_eq!(
            map::get(info_map, crate::atom!("module")),
            Some(crate::atom!("erl_stdlib_errors"))
        );
    }

    /// A failing BIF gets its own frame, as in OTP's `save_stacktrace`; `error/1`, `throw/1`
    /// and `raise/3` with a valid class keep the caller's trace. The frame waits on top of
    /// the raw trace until the stack trace is read.
    #[test]
    fn every_failing_bif_attaches_its_frame_but_error_throw_and_raise_do_not() {
        let mut p = test_proc();
        let top_frame = |p: &mut Process, m: Eterm, f: Eterm, argv: &[Eterm]| {
            let idx = bif::lookup(m, f, argv.len()).unwrap();
            let entry = &bif::registered()[idx];
            p.ctx.exc_trace = Eterm::NIL.0;
            let err = bif::call(p, idx, argv).unwrap_err();
            assert_eq!(bif_failure_with(p, err, entry, argv), NON_VALUE);
            let pending = Eterm(p.ctx.exc_trace);
            assert!(pending.is_nil() || pending.is_tuple(), "nothing is built before it is read");
            let trace = materialize_trace(p);
            trace.is_cons().then(|| trace.head())
        };
        let member = top_frame(
            &mut p,
            crate::atom!("lists"),
            crate::atom!("member"),
            &[crate::atom!("a"), crate::atom!("b")],
        )
        .expect("lists:member/2 frame");
        let &[m, f, args, extra] = member.tuple_elems() else {
            panic!("expected 4-tuple stack frame");
        };
        assert_eq!((m, f), (crate::atom!("lists"), crate::atom!("member")));
        assert_eq!(args.proper_list_len(), Some(2));
        let &[_, info_map] = extra.head().tuple_elems() else {
            panic!("expected {{error_info, Map}}");
        };
        assert_eq!(
            map::get(info_map, crate::atom!("module")),
            Some(crate::atom!("erl_stdlib_errors"))
        );
        for (f, argv) in [
            ("error", vec![crate::atom!("boom")]),
            ("throw", vec![crate::atom!("ball")]),
            ("raise", vec![Eterm::from_atom(abi::ATOM_ERROR), crate::atom!("boom"), Eterm::NIL]),
        ] {
            let frame = top_frame(&mut p, crate::atom!("erlang"), crate::atom::atom(f), &argv);
            assert_eq!(frame, None, "erlang:{f}/{} must keep the caller's trace", argv.len());
        }
    }

    #[test]
    fn memory_bif_failure_attaches_erl_erts_errors_and_error2_rejects_improper_args() {
        let mut p = test_proc();
        let mem_idx = bif::lookup(crate::atom!("erlang"), crate::atom!("memory"), 1).unwrap();
        let mem_entry = &bif::registered()[mem_idx];
        let mem_argv = [crate::atom!("bogus")];
        let err = bif::call(&mut p, mem_idx, &mem_argv).unwrap_err();
        assert_eq!(bif_failure_with(&mut p, err, mem_entry, &mem_argv), NON_VALUE);
        let top = materialize_trace(&mut p).head();
        let &[m, f, args, extra] = top.tuple_elems() else {
            panic!("expected 4-tuple stack frame");
        };
        assert_eq!(m, crate::atom!("erlang"));
        assert_eq!(f, crate::atom!("memory"));
        assert_eq!(args.proper_list_len(), Some(1));
        let &[tag, info_map] = extra.head().tuple_elems() else {
            panic!("expected {{error_info, Map}}");
        };
        assert_eq!(tag, crate::atom!("error_info"));
        assert_eq!(
            map::get(info_map, crate::atom!("module")),
            Some(crate::atom!("erl_erts_errors"))
        );

        // `erlang:error/2` with an improper list `[a | b]` must not corrupt frame arity.
        let improper = heap::make_cons(&mut p, crate::atom!("a"), crate::atom!("b"));
        assert_eq!(improper.proper_list_len(), None);
        let err2_idx = bif::lookup(crate::atom!("erlang"), crate::atom!("error"), 2).unwrap();
        let err2_entry = &bif::registered()[err2_idx];
        let err2_argv = [Eterm::BADARG, improper];
        let err2 = bif::call(&mut p, err2_idx, &err2_argv).unwrap_err();
        assert_eq!(bif_failure_with(&mut p, err2, err2_entry, &err2_argv), NON_VALUE);
        assert_eq!(Eterm(p.ctx.exc_trace), Eterm::NIL);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn resolve_mfa_reentry_gc_scans_unwrapped_apply_resume_x_regs() {
        use beamc_core::abi::StackMapEntry;
        use std::sync::Once;

        const FAKE_PC_BASE: usize = 0x5555_1234_0000;
        static REG_MAP: Once = Once::new();
        REG_MAP.call_once(|| {
            gc::register_code_module(gc::CodeModule {
                name: crate::atom::atom("apply_resume_gc_test_mod"),
                base: FAKE_PC_BASE,
                len: 64,
                stack_maps: vec![StackMapEntry {
                    pc_offset: 0,
                    frame_size: 16,
                    roots: vec![],
                }],
                pcln: vec![],
            });
        });

        let mut p = test_proc();
        let fake_stack = [0u64; 8];
        let lo = fake_stack.as_ptr() as usize;
        let hi = lo + core::mem::size_of_val(&fake_stack);
        p.set_stack_lo(lo);
        p.set_stack_hi(hi);
        p.ctx.set_saved_sp(hi - 16);
        p.ctx.set_saved_pc(FAKE_PC_BASE);

        // Simulate re-entering `resolve_mfa_impl(ctx, erlang, apply, 2)` after `apply/2`
        // unwrapped a 3-argument target into `x_regs[0..3]` and blocked: `x_regs[2]` holds
        // a young-heap map beyond original `arity = 2` that must be relocated by `collect_at_call`.
        let k = crate::atom::atom("gc_key");
        let existing_k = crate::atom::atom("existing_k");
        let v = heap::make_tuple(&mut p, &[Eterm::small(10), Eterm::small(20), Eterm::small(30)]);
        let m0 = map::from_pairs(&mut p, &[(existing_k, Eterm::small(77))]);
        let orig_x1 = v.0;
        let orig_x2 = m0.0;
        p.set_x(0, k);
        p.set_x(1, v);
        p.set_x(2, m0);
        // Trigger `gc_wanted()` via a large refc binary allocation.
        let _big = heap::make_binary(&mut p, &vec![0u8; 400_000]);
        assert!(p.gc_wanted());
        let gcs_before = p.heap.gc_count;
        p.apply_resume = Some((crate::atom::atom("maps"), crate::atom::atom("put"), 3));

        let ctx = p.ctx_ptr();
        let entry = resolve_mfa_impl(
            ctx,
            crate::atom!("erlang").0,
            crate::atom!("apply").0,
            2,
        );
        assert_eq!(entry as usize, xret_addr());
        assert_eq!(p.apply_resume, None);
        assert_eq!(
            p.heap.gc_count,
            gcs_before + 1,
            "resolve_mfa_impl must have actually executed collect_at_call"
        );
        assert_ne!(
            p.x(1).0,
            orig_x1,
            "x_regs[1] must be relocated into fresh young heap by GC"
        );
        assert_ne!(
            p.x(2).0,
            orig_x2,
            "x_regs[2] (above apply arity 2) must be scanned and relocated by GC"
        );
        // Result in `x_regs[0]` is `#{existing_k => 77, gc_key => {10, 20, 30}}`.
        let got_new = map::get(p.x(0), k).expect("gc_key in resulting map");
        assert_eq!(format!("{got_new}"), "{10,20,30}");
        let got_old = map::get(p.x(0), existing_k).expect("existing_k preserved from x_regs[2]");
        assert_eq!(got_old, Eterm::small(77));
    }

    /// `apply(M, F, Args)` passes `M` and `F` to the resolver as C arguments, outside every
    /// GC root. When either is a boxed non-atom and the heap asks for a collection, the
    /// resolver must raise `badarg` without collecting first: the
    /// `{erlang, apply, [M, F, Args], _}` frame it builds would otherwise hold from-space
    /// pointers.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn resolve_mfa_non_atom_operands_survive_gc_wanted() {
        use beamc_core::abi::StackMapEntry;
        use std::sync::Once;

        const FAKE_PC_BASE: usize = 0x5555_4321_0000;
        static REG_MAP: Once = Once::new();
        REG_MAP.call_once(|| {
            gc::register_code_module(gc::CodeModule {
                name: crate::atom::atom("apply_operand_gc_test_mod"),
                base: FAKE_PC_BASE,
                len: 64,
                stack_maps: vec![StackMapEntry {
                    pc_offset: 0,
                    frame_size: 16,
                    roots: vec![],
                }],
                pcln: vec![],
            });
        });

        for module_is_boxed in [true, false] {
            let mut p = test_proc();
            let fake_stack = [0u64; 8];
            let lo = fake_stack.as_ptr() as usize;
            let hi = lo + core::mem::size_of_val(&fake_stack);
            p.set_stack_lo(lo);
            p.set_stack_hi(hi);
            p.ctx.set_saved_sp(hi - 16);
            p.ctx.set_saved_pc(FAKE_PC_BASE);

            let boxed =
                heap::make_tuple(&mut p, &[Eterm::small(1), Eterm::small(2), Eterm::small(3)]);
            let (m, f) = if module_is_boxed {
                (boxed, crate::atom!("f"))
            } else {
                (crate::atom!("m"), boxed)
            };
            p.set_x(0, Eterm::small(7));
            let _big = heap::make_binary(&mut p, &vec![0u8; 400_000]);
            assert!(p.gc_wanted());

            let ctx = p.ctx_ptr();
            assert_eq!(resolve_mfa_impl(ctx, m.0, f.0, 1), 0);
            assert_eq!(Eterm(p.ctx.exc_reason), Eterm::from_atom(abi::ATOM_BADARG));
            let trace = Eterm(p.ctx.exc_trace);
            assert!(trace.is_cons());
            let frame = trace.head().tuple_elems();
            assert_eq!(frame[..2], [crate::atom!("erlang"), crate::atom!("apply")]);
            let call: Vec<Eterm> = frame[2].list_iter().collect();
            let got = call[if module_is_boxed { 0 } else { 1 }];
            let addr = got.boxed_ptr() as usize;
            let live = p.heap.young.contains(addr)
                || p.heap.old.as_ref().is_some_and(|b| b.contains(addr))
                || p.heap.overflow.contains(addr);
            assert!(live, "badarg frame holds a pointer outside the live heap: {addr:#x}");
            assert_eq!(format!("{got}"), "{1,2,3}");
            assert_eq!(format!("{}", call[2]), "[7]");
        }
    }

    #[test]
    fn run_bif_xregs_preserves_exc_wait_without_triggering_fallback() {
        let guard = crate::scheduler::TestProcGuard::register(990_501);
        let p = unsafe { guard.cell.proc_mut() };
        let idx = bif::lookup(crate::atom!("erlang"), crate::atom!("hibernate"), 0)
            .expect("erlang:hibernate/0 registered");
        let entry = run_bif_xregs(p, idx, 0);
        assert_eq!(entry, BLOCK);
        assert_eq!(p.yield_reason, Y_WAIT);
        assert!(p.hibernating);
        assert_eq!(p.ctx.exc_class, abi::EXC_NONE);
    }
}

/// Probe for R-RT-BifCmp's determinism clause (`Runtime.termCmpWord`, `RowSem.termCmp`): the
/// word `cmp_impl` returns is canonical (−1 / 0 / 1 for the order, 0 / 1 when exact) and the same
/// on repeated calls with the same memory and words, also after new atoms are created in between
/// (the atom table only grows; an existing atom's name never changes). Covers atoms, smalls,
/// floats (NaN included), tuples, lists, `[]`, bignums, heap and refc binaries, maps and local
/// closures; not program atoms (`cmp_program_atoms`), exported funs, refs, pids, nor atoms created
/// by another thread. `closures_are_equal_exactly_as_in_the_model` also compares the answer on two
/// local closures with the model's.
#[cfg(test)]
mod bif_cmp_determinism_tests {
    use super::*;
    use crate::process::Entry;

    fn terms(p: &mut Process) -> Vec<Eterm> {
        let a = crate::atom::atom("k2_cmp_probe_alpha");
        let b = crate::atom::atom("k2_cmp_probe_beta");
        let f = crate::heap::make_float(p, 1.5);
        let nan_bits = crate::heap::make_float(p, f64::NAN);
        let t1 = crate::heap::make_tuple(p, &[a, Eterm::small(1)]);
        let t2 = crate::heap::make_tuple(p, &[b, f]);
        let l = crate::heap::make_list(p, &[a, b, t1]);
        let big = crate::heap::make_bignum(p, false, &[0, 1]);
        let nbig = crate::heap::make_bignum(p, true, &[5, 0, 1]);
        let heap_bin = crate::heap::make_binary(p, b"abc");
        let ref_bin = crate::heap::make_binary(p, &[7u8; 200]);
        let map = crate::map::from_pairs(p, &[(a, Eterm::small(1)), (b, t1)]);
        let fun0 = crate::heap::make_fun(p, descriptor(a, 0, 0), &[]);
        let fun2 = crate::heap::make_fun(p, descriptor(a, 1, 2), &[t1, f]);
        vec![
            a, b, Eterm::small(-3), Eterm::small(7), f, nan_bits, t1, t2, l, Eterm::NIL, big, nbig,
            heap_bin, ref_bin, map, fun0, fun2,
        ]
    }

    /// The descriptor of the local fun `index` of `module`, as `intern_fun_entry` leaks one: one per
    /// function, so two closures of a function share it.
    fn descriptor(module: Eterm, index: u32, num_free: u32) -> &'static FunEntry {
        Box::leak(Box::new(FunEntry {
            code: crate::abi_slot::pack(0x1000 + 0x100 * index as usize),
            module: module.0,
            name: crate::atom::atom("-k2_cmp_probe/0-fun-").0,
            arity: 1,
            num_free,
            index,
            uniq: 0,
        }))
    }

    /// `=:=` on two local closures is the model's `FullVal.exactEq`: the same `FunRef.local` (module,
    /// index, user arity) over lists of captures that are equal exactly, so of one length. A certified
    /// image that makes closures can compare two of them (`MakeFun` and `BifCmp` are both admitted on the cut route). On two that differ `==` has no
    /// answer in the model (`compareTerm` is `none`), so only its form and its repetition are checked.
    #[test]
    fn closures_are_equal_exactly_as_in_the_model() {
        let mut p = Process::new(
            1,
            Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let m = crate::atom::atom("k2_cmp_probe_alpha");
        let other = crate::atom::atom("k2_cmp_probe_beta");
        let (none, one, two) = (descriptor(m, 0, 0), descriptor(m, 1, 1), descriptor(m, 2, 2));
        let (one_next, one_other) = (descriptor(m, 3, 1), descriptor(other, 1, 1));
        // Each closure has a class: the model holds two of them equal exactly when their classes are.
        let mut funs: Vec<(u32, Eterm)> = Vec::new();
        for _ in 0..2 {
            // Built anew each time, captures too: equal terms, no shared word.
            let t = crate::heap::make_tuple(&mut p, &[m, Eterm::small(1)]);
            let t2 = crate::heap::make_tuple(&mut p, &[m, Eterm::small(2)]);
            let f = crate::heap::make_float(&mut p, 1.0);
            let inner = crate::heap::make_fun(&mut p, one, &[t]);
            funs.push((0, crate::heap::make_fun(&mut p, none, &[])));
            funs.push((1, inner));
            funs.push((2, crate::heap::make_fun(&mut p, one, &[t2])));
            funs.push((3, crate::heap::make_fun(&mut p, one, &[Eterm::small(1)])));
            funs.push((4, crate::heap::make_fun(&mut p, one, &[f])));
            funs.push((5, crate::heap::make_fun(&mut p, one_next, &[t])));
            funs.push((6, crate::heap::make_fun(&mut p, one_other, &[t])));
            funs.push((7, crate::heap::make_fun(&mut p, two, &[t, t2])));
            funs.push((8, crate::heap::make_fun(&mut p, two, &[t2, t])));
            funs.push((9, crate::heap::make_fun(&mut p, one, &[inner])));
        }
        let ctx = core::ptr::null_mut();
        for &(i, a) in &funs {
            for &(j, b) in &funs {
                assert_eq!(cmp_impl(ctx, a.0, b.0, 1), (i != j) as u64, "=:= of {i} and {j}");
                let order = cmp_impl(ctx, a.0, b.0, 0);
                assert!([u64::MAX, 0, 1].contains(&order), "== of {i} and {j}: {order:#x}");
                assert_eq!(cmp_impl(ctx, a.0, b.0, 0), order, "== of {i} and {j}, again");
                if i == j {
                    assert_eq!(order, 0, "== of {i} and {j}");
                }
            }
        }
    }

    #[test]
    fn cmp_is_canonical_and_deterministic_across_new_atoms() {
        let mut p = Process::new(
            1,
            Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let ts = terms(&mut p);
        let ctx = core::ptr::null_mut();
        let mut first = Vec::new();
        for &a in &ts {
            for &b in &ts {
                for exact in [0u64, 1] {
                    let r = cmp_impl(ctx, a.0, b.0, exact);
                    if exact == 0 {
                        assert!([u64::MAX, 0, 1].contains(&r), "{a:?} {b:?}: {r:#x}");
                    } else {
                        assert!(r == 0 || r == 1, "{a:?} {b:?}: {r:#x}");
                    }
                    assert_eq!(cmp_impl(ctx, a.0, b.0, exact), r, "repeat {a:?} {b:?}");
                    first.push(r);
                }
            }
        }
        for i in 0..64 {
            crate::atom::atom(&format!("k2_cmp_probe_new_{i}"));
        }
        let mut again = Vec::new();
        for &a in &ts {
            for &b in &ts {
                for exact in [0u64, 1] {
                    again.push(cmp_impl(ctx, a.0, b.0, exact));
                }
            }
        }
        assert_eq!(first, again, "results changed after new atoms were created");
    }
}

#[cfg(test)]
mod record_exception_tests {
    use super::*;
    use crate::process::Entry;

    fn test_proc() -> Process {
        Process::new(
            1,
            Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    fn fail_with(class: u64) {
        let mut p = test_proc();
        fail(&mut p, Exc { class, reason: Eterm::from_atom(abi::ATOM_BADARG) });
    }

    #[test]
    fn records_the_classes_compiled_code_reads() {
        let mut p = test_proc();
        let reason = Eterm::from_atom(abi::ATOM_BADARG);
        for class in abi::EXC_NONE..=abi::EXC_EXIT {
            assert_eq!(fail(&mut p, Exc { class, reason }), NON_VALUE);
            assert_eq!((p.ctx.exc_class, p.ctx.exc_reason), (class, reason.0));
            assert!(Eterm(p.ctx.exc_trace).is_nil());
        }
    }

    #[test]
    #[should_panic(expected = "internal exception class 0x7f reached compiled code")]
    fn trap_is_fail_stop() {
        fail_with(bif::EXC_TRAP);
    }

    #[test]
    #[should_panic(expected = "internal exception class 0x7d reached compiled code")]
    fn wait_is_fail_stop() {
        fail_with(bif::EXC_WAIT);
    }

    #[test]
    #[should_panic(expected = "internal exception class 0x7e reached compiled code")]
    fn hibernate_is_fail_stop() {
        fail_with(bif::EXC_HIBERNATE);
    }

    #[test]
    #[should_panic(expected = "internal exception class 0x7c reached compiled code")]
    fn fallback_is_fail_stop() {
        fail_with(bif::EXC_FALLBACK);
    }
}

/// `R-RT-RESTART-SP`: where a restart (`hibernate/3`) resumes compiled code. The process
/// resumes on a fresh synthetic frame of the same stack and reaches the x-entry through the
/// boot path (`asm_ctx::init_stack` → `beamrt_process_trampoline` → Rust entry →
/// `call_xentry` → `beamrt_call_xentry`). The SP at the entry's op 0 is not a constant (the
/// Rust frames in between are rustc's), but it satisfies `MachEv.Init`'s inequalities.
#[cfg(all(test, not(target_arch = "wasm32")))]
mod restart_sp_tests {
    use super::*;
    use crate::process::{Entry, ST_WAITING};
    use std::time::{Duration, Instant};

    /// SP, stack_limit and return address seen by the probe, the stack bounds before the
    /// restart, and the stack bounds after it.
    static SEEN: [AtomicUsize; 7] = [const { AtomicUsize::new(0) }; 7];

    const X1: i32 = abi::CTX_OFF_X_REGS + 8;
    const X2: i32 = abi::CTX_OFF_X_REGS + 16;
    const X3: i32 = abi::CTX_OFF_X_REGS + 24;

    /// An x-entry that records its SP, `ctx.stack_limit` and return address in `x_regs[1..4]`
    /// and returns `x_regs[0]`.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    extern "C" fn probe() {
        core::arch::naked_asm!(
            "mov [r15 + {x1}], rsp",
            "mov rax, [r15 + {lim}]",
            "mov [r15 + {x2}], rax",
            "mov rax, [rsp]",
            "mov [r15 + {x3}], rax",
            "mov rax, [r15 + {x0}]",
            "ret",
            x0 = const abi::CTX_OFF_X_REGS,
            x1 = const X1,
            x2 = const X2,
            x3 = const X3,
            lim = const abi::CTX_OFF_STACK_LIMIT,
        )
    }

    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    extern "C" fn probe() {
        core::arch::naked_asm!(
            "mov x9, sp",
            "str x9, [x28, #{x1}]",
            "ldr x9, [x28, #{lim}]",
            "str x9, [x28, #{x2}]",
            "str x30, [x28, #{x3}]",
            "ldr x0, [x28, #{x0}]",
            "ret",
            x0 = const abi::CTX_OFF_X_REGS,
            x1 = const X1,
            x2 = const X2,
            x3 = const X3,
            lim = const abi::CTX_OFF_STACK_LIMIT,
        )
    }

    extern "C" fn enter(ctx: *mut ProcessCtx) -> u64 {
        let p = unsafe { from_ctx(ctx) };
        SEEN[3].store(p.stack_lo(), Ordering::Release);
        SEEN[4].store(p.stack_hi(), Ordering::Release);
        p.return_marks = Some(Box::default());
        let name = crate::atom!("restart_sp");
        let _ = hibernate(p, &[name, name, Eterm::NIL]);
        // `apply_entry` with the resolution replaced by the probe.
        p.entry = Entry::Compiled(resume as *const () as usize);
        p.yield_reason = Y_HIBERNATE;
        unsafe { crate::asm_ctx::discard(ctx) }
    }

    extern "C" fn resume(ctx: *mut ProcessCtx) -> u64 {
        assert!(unsafe { from_ctx(ctx) }.return_marks.is_none());
        use crate::asm_ctx::{drive, Step};
        unsafe { drive(ctx, Some(call_xentry), |result| result.map_or(Step::Call(probe as *const () as usize), Step::Done)) };
        let p = unsafe { from_ctx(ctx) };
        for (seen, x) in SEEN.iter().zip(&mut p.ctx.x_regs[1..4]) {
            seen.store(*x as usize, Ordering::Release);
            *x = Eterm::NIL.0;
        }
        SEEN[5].store(p.stack_lo(), Ordering::Release);
        SEEN[6].store(p.stack_hi(), Ordering::Release);
        Eterm::NORMAL.0
    }

    #[test]
    fn restart_enters_like_boot() {
        let pid = scheduler::spawn_compiled(
            enter as *const () as usize,
            &[],
            SpawnOpts::default(),
            None,
        )
        .pid;
        let process = scheduler::lookup(pid.pid_id()).unwrap();
        let deadline = Instant::now() + Duration::from_secs(10);
        while process.sh.state.load(Ordering::Acquire) != ST_WAITING {
            assert!(Instant::now() < deadline, "the process did not hibernate");
            std::thread::sleep(Duration::from_millis(1));
        }
        scheduler::send_external(pid, |_| Eterm::TRUE);
        while SEEN[6].load(Ordering::Acquire) == 0 {
            assert!(Instant::now() < deadline, "the process did not restart");
            std::thread::sleep(Duration::from_millis(1));
        }
        let [sp, limit, ra, lo, hi, lo2, hi2] = SEEN.each_ref().map(|s| s.load(Ordering::Acquire));
        let ra_push = if cfg!(target_arch = "x86_64") { 8 } else { 0 };
        // The same stack (`MachEv.RowSat`: `stackTop`, `stackLo` unchanged).
        assert_eq!((lo, hi), (lo2, hi2));
        // `MachEv.Init`: SP inside the stack, entry-aligned, below the boot frames.
        assert!(lo + abi::CTX_X_EXTRA_COUNT * 8 <= sp, "sp {sp:#x} lo {lo:#x}");
        assert!(sp + ra_push <= hi, "sp {sp:#x} hi {hi:#x}");
        assert_eq!((sp + ra_push) % 16, 0, "sp {sp:#x}");
        // `stack_lo + STACK_GUARD ≤ stack_limit ≤ SP` (R-STACK, R-RT-STACK-LIMIT).
        assert!(lo + STACK_GUARD <= limit, "limit {limit:#x} lo {lo:#x}");
        assert!(limit <= sp, "limit {limit:#x} sp {sp:#x}");
        // The return address is `beamrt_call_xentry`'s call: the boot return (`entryRet`).
        let base = crate::asm_ctx::beamrt_call_xentry as *const () as usize;
        assert!(ra > base && ra < base + 64, "ra {ra:#x} base {base:#x}");
    }
}

#[cfg(test)]
mod timeout_tests {
    use super::*;

    /// The durations of `RowSem.recvWait`: `timeoutValue` where the source accepts the term, else for ever.
    #[test]
    fn a_wait_has_the_sources_duration_or_none() {
        let max = 0xFFFF_FFFF;
        for v in [0, 1, 300, max] {
            assert_eq!(timeout_ms(Eterm::small(v)), v);
        }
        for t in [
            Eterm::small(-1),
            Eterm::small(max + 1),
            crate::atom!("infinity"),
            crate::atom!("ok"),
            Eterm(NON_VALUE),
        ] {
            assert_eq!(timeout_ms(t), -1);
        }
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod pending_exit_tests {
    use super::*;
    use crate::process::{PendingExit, Y_EXIT};

    fn run_helper_exits_with_killed(
        pid_id: u64,
        prio_hint: usize,
        entry: extern "C" fn(*mut ProcessCtx) -> u64,
    ) {
        thread_local! {
            static ENTRY: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
        }
        #[unsafe(naked)]
        unsafe extern "C" fn trampoline() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "mov rdi, r15",
                "call {run}",
                "ud2",
                run = sym run_entry,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "mov x0, x28",
                "bl {run}",
                "brk #0",
                run = sym run_entry,
            );
        }
        extern "C" fn run_entry(ctx: *mut ProcessCtx) {
            let f: extern "C" fn(*mut ProcessCtx) -> u64 = unsafe {
                core::mem::transmute(ENTRY.with(|e| e.get()))
            };
            let _ = f(ctx);
            panic!("helper returned to compiled code with pending_exit set");
        }

        let g = scheduler::TestProcGuard::register(pid_id);
        let p = unsafe { g.cell.proc_mut() };
        p.mbox.push(OwnedTerm::immediate(Eterm::small(77)), false);
        p.shared()
            .prio_hint
            .store(prio_hint, std::sync::atomic::Ordering::Release);
        p.pending_exit = PendingExit::Some(OwnedTerm::immediate(Eterm::KILLED));
        ENTRY.with(|e| e.set(entry as *const () as usize));

        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let ctx_ptr = p.ctx_ptr();
        p.switch_sp = unsafe {
            crate::asm_ctx::init_stack(&stack, ctx_ptr, trampoline as *const () as usize)
        };
        unsafe { crate::asm_ctx::beamrt_ctx_switch_in(ctx_ptr) };

        assert_eq!(p.yield_reason, Y_EXIT);
        assert!(p.pending_exit.is_none());
        assert_eq!(p.exit_reason.as_ref().map(|r| r.term), Some(Eterm::KILLED));
        crate::asm_ctx::free_stack(stack);
    }

    #[test]
    fn recv_peek_impl_exits_immediately_after_prio_hint_fetch() {
        run_helper_exits_with_killed(990_401, 1, recv_peek_impl);
    }

    #[test]
    fn marker_reserve_impl_exits_immediately_after_fetch() {
        run_helper_exits_with_killed(990_402, 0, marker_reserve_impl);
    }
}
