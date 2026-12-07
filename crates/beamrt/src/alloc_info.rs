//! `erlang:system_info({allocator, A})`: beamrt's own memory, reported in the shape of
//! ERTS's alloc_util statistics (recon_alloc and observer read it).
//!
//! beamrt has no alloc_util. What each allocator reports, from counters kept here:
//! - `eheap_alloc`: process heaps and message fragments (every `heap::Block`; not the
//!   `ProcCell`s or the process stacks, so `erlang:memory(processes)` leaves those out too). Blocks are
//!   the live `Block`s; carriers are the `BlockAllocation`s behind them, which include the
//!   blocks parked in the per-thread and shared block pools. Mapped allocations
//!   (128 KiB and above) are `mseg_alloc` carriers, the others `sys_alloc` carriers.
//! - `binary_alloc`: refc binaries (header and payload); one carrier per binary.
//! - `ets_alloc`: ETS table memory; `sl_alloc`: atoms and persistent terms, sized as
//!   `erlang:memory/0` sizes them; `literal_alloc`: the literal areas of the executable
//!   (part of `erlang:memory(code)`, as in ERTS).
//!   One carrier each, the size of their blocks.
//! - `temp_alloc`, `std_alloc`, `ll_alloc`, `fix_alloc`, `driver_alloc`: nothing is
//!   allocated through them here, so they report zero; `test_alloc` is disabled (`false`).
//!
//! All allocators have one instance (0). Maximum values are the largest seen by a query
//! since the runtime started (both "last max" and "max" fields); ERTS tracks them on every
//! allocation, which beamrt does not.

use crate::pad::{stripe, CachePadded, StripedCounter, STRIPES};
use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::sync::Mutex;

/// One thread stripe of a [`Usage`]: all of a call's updates hit this one line.
struct UsageStripe {
    bytes: AtomicI64,
    calls: AtomicU64,
    frees: AtomicU64,
}

/// Counters of one kind of allocation, striped per thread. The live count is
/// `calls - frees`.
struct Usage {
    stripes: [CachePadded<UsageStripe>; STRIPES],
}

/// Sums of a [`Usage`].
#[derive(Clone, Copy)]
struct Totals {
    count: u64,
    bytes: u64,
    calls: u64,
    frees: u64,
}

impl Usage {
    const fn new() -> Self {
        Self {
            stripes: [const {
                CachePadded::new(UsageStripe {
                    bytes: AtomicI64::new(0),
                    calls: AtomicU64::new(0),
                    frees: AtomicU64::new(0),
                })
            }; STRIPES],
        }
    }

    #[inline]
    fn add(&self, bytes: i64) {
        let s = &self.stripes[stripe()];
        s.bytes.fetch_add(bytes, Ordering::Relaxed);
        s.calls.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    fn sub(&self, bytes: i64) {
        let s = &self.stripes[stripe()];
        s.bytes.fetch_sub(bytes, Ordering::Relaxed);
        s.frees.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    fn resize(&self, delta: i64) {
        self.stripes[stripe()].bytes.fetch_add(delta, Ordering::Relaxed);
    }

    fn totals(&self) -> Totals {
        let (mut bytes, mut calls, mut frees) = (0i64, 0u64, 0u64);
        for s in &self.stripes {
            bytes += s.bytes.load(Ordering::Relaxed);
            calls += s.calls.load(Ordering::Relaxed);
            frees += s.frees.load(Ordering::Relaxed);
        }
        Totals {
            count: calls.saturating_sub(frees),
            bytes: bytes.max(0) as u64,
            calls,
            frees,
        }
    }
}

static EHEAP_BLOCKS: Usage = Usage::new();
static SYS_CARRIERS: Usage = Usage::new();
static MSEG_CARRIERS: Usage = Usage::new();
static BINARIES: Usage = Usage::new();
/// Mapped block requests, and those a block pool served without a new mapping.
static MSEG_REQUESTS: StripedCounter = StripedCounter::new();
static MSEG_POOL_HITS: StripedCounter = StripedCounter::new();

/// A `heap::Block` of `bytes` came into use.
#[inline]
pub(crate) fn block_new(bytes: usize) {
    EHEAP_BLOCKS.add(bytes as i64);
}

/// A `heap::Block` of `bytes` was released.
#[inline]
pub(crate) fn block_drop(bytes: usize) {
    EHEAP_BLOCKS.sub(bytes as i64);
}

/// A live block or carrier changed size by `delta` bytes (a mapping shrunk in place).
#[inline]
pub(crate) fn block_resized(delta: i64, mapped: bool) {
    EHEAP_BLOCKS.resize(delta);
    carriers(mapped).resize(delta);
}

fn carriers(mapped: bool) -> &'static Usage {
    if mapped {
        &MSEG_CARRIERS
    } else {
        &SYS_CARRIERS
    }
}

/// A `BlockAllocation` of `bytes` was made (`mapped`: with `mmap`).
#[inline]
pub(crate) fn carrier_new(bytes: usize, mapped: bool) {
    carriers(mapped).add(bytes as i64);
}

/// A `BlockAllocation` of `bytes` was returned to the OS or the allocator.
#[inline]
pub(crate) fn carrier_drop(bytes: usize, mapped: bool) {
    carriers(mapped).sub(bytes as i64);
}

/// A request for a mapped block; `pooled` when a pool served it.
#[inline]
pub(crate) fn mseg_request(pooled: bool) {
    MSEG_REQUESTS.add(1);
    if pooled {
        MSEG_POOL_HITS.add(1);
    }
}

/// A refc binary of `bytes` (header included) was created.
#[inline]
pub(crate) fn binary_new(bytes: usize) {
    BINARIES.add(bytes as i64);
}

/// A refc binary of `bytes` was freed.
#[inline]
pub(crate) fn binary_drop(bytes: usize) {
    BINARIES.sub(bytes as i64);
}

/// A refc binary's payload grew by `delta` bytes.
#[inline]
pub(crate) fn binary_resized(delta: i64) {
    BINARIES.resize(delta);
}

fn load(c: &StripedCounter) -> u64 {
    c.load(Ordering::Relaxed)
}

/// Current values of one allocator, with the maxima seen so far.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub(crate) struct Figures {
    pub blocks: u64,
    pub blocks_size: u64,
    pub carriers: u64,
    pub carriers_size: u64,
    /// Of the carriers: how many and how large came from `mmap` (`mseg_alloc_carriers`).
    pub mseg_carriers: u64,
    pub mseg_carriers_size: u64,
    pub calls: u64,
    pub frees: u64,
    /// Carriers created with `mmap` / the C allocator (call counts).
    pub mseg_calls: u64,
    pub sys_calls: u64,
}

/// The largest values seen by a query, per allocator name.
static MAXIMA: Mutex<Vec<(&'static str, Figures)>> = Mutex::new(Vec::new());

fn max_of(a: Figures, b: Figures) -> Figures {
    Figures {
        blocks: a.blocks.max(b.blocks),
        blocks_size: a.blocks_size.max(b.blocks_size),
        carriers: a.carriers.max(b.carriers),
        carriers_size: a.carriers_size.max(b.carriers_size),
        mseg_carriers: a.mseg_carriers.max(b.mseg_carriers),
        mseg_carriers_size: a.mseg_carriers_size.max(b.mseg_carriers_size),
        calls: a.calls.max(b.calls),
        frees: a.frees.max(b.frees),
        mseg_calls: a.mseg_calls.max(b.mseg_calls),
        sys_calls: a.sys_calls.max(b.sys_calls),
    }
}

/// Records `current` for `alloc` and returns the maxima including it.
fn observe(alloc: &'static str, current: Figures) -> Figures {
    let mut maxima = MAXIMA.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, max)) = maxima.iter_mut().find(|(name, _)| *name == alloc) {
        *max = max_of(*max, current);
        return *max;
    }
    maxima.push((alloc, current));
    current
}

/// Blocks that are also their own carrier: `count` blocks of `bytes` in total.
fn flat(count: u64, bytes: u64) -> Figures {
    Figures {
        blocks: count,
        blocks_size: bytes,
        carriers: count,
        carriers_size: bytes,
        ..Figures::default()
    }
}

/// The current figures of `alloc` and their maxima; `None` for an allocator that is not
/// enabled. `other` gives the sizes counted elsewhere: `(ets, sl, literal)` bytes.
pub(crate) fn figures(alloc: &'static str, other: (u64, u64, u64)) -> Option<(Figures, Figures)> {
    let (ets, sl, literal) = other;
    let current = match alloc {
        "eheap_alloc" => {
            let (blocks, sys, mseg) = (EHEAP_BLOCKS.totals(), SYS_CARRIERS.totals(), MSEG_CARRIERS.totals());
            Figures {
                blocks: blocks.count,
                blocks_size: blocks.bytes,
                carriers: sys.count + mseg.count,
                carriers_size: sys.bytes + mseg.bytes,
                mseg_carriers: mseg.count,
                mseg_carriers_size: mseg.bytes,
                calls: blocks.calls,
                frees: blocks.frees,
                mseg_calls: mseg.calls,
                sys_calls: sys.calls,
            }
        }
        "binary_alloc" => {
            let binaries = BINARIES.totals();
            Figures {
                calls: binaries.calls,
                frees: binaries.frees,
                ..flat(binaries.count, binaries.bytes)
            }
        }
        "ets_alloc" => flat(u64::from(ets > 0), ets),
        "sl_alloc" => flat(u64::from(sl > 0), sl),
        "literal_alloc" => flat(u64::from(literal > 0), literal),
        "temp_alloc" | "std_alloc" | "ll_alloc" | "fix_alloc" | "driver_alloc" => Figures::default(),
        _ => return None,
    };
    Some((current, observe(alloc, current)))
}

/// `mseg_alloc`: mapped carriers, and how many mapped block requests a pool served.
pub(crate) struct Mseg {
    pub segments: u64,
    pub segments_size: u64,
    pub max_segments: u64,
    pub max_segments_size: u64,
    pub requests: u64,
    pub cache_hits: u64,
    pub creates: u64,
    pub destroys: u64,
}

pub(crate) fn mseg() -> Mseg {
    let mapped = MSEG_CARRIERS.totals();
    let current = Figures {
        carriers: mapped.count,
        carriers_size: mapped.bytes,
        ..Figures::default()
    };
    let max = observe("mseg_alloc", current);
    Mseg {
        segments: current.carriers,
        segments_size: current.carriers_size,
        max_segments: max.carriers,
        max_segments_size: max.carriers_size,
        requests: load(&MSEG_REQUESTS),
        cache_hits: load(&MSEG_POOL_HITS),
        creates: mapped.calls,
        destroys: mapped.frees,
    }
}

/// Bytes of refc binaries now alive (`erlang:memory(binary)`).
pub(crate) fn binary_bytes() -> u64 {
    BINARIES.totals().bytes
}

/// Bytes of process heaps and fragments now in use (`erlang:memory(processes_used)`),
/// and of their carriers (`erlang:memory(processes)`).
pub(crate) fn eheap_bytes() -> (u64, u64) {
    let carriers = SYS_CARRIERS.totals().bytes + MSEG_CARRIERS.totals().bytes;
    (EHEAP_BLOCKS.totals().bytes, carriers)
}

// ---- `erlang:system_info({allocator, A})` terms ----

use crate::atom::atom;
use crate::heap;
use crate::process::Process;
use crate::Eterm;

/// What `erlang:system_info(alloc_util_allocators)` lists (OTP's names).
pub(crate) const ALLOC_UTIL_ALLOCATORS: &[&str] = &[
    "temp_alloc",
    "sl_alloc",
    "std_alloc",
    "ll_alloc",
    "eheap_alloc",
    "ets_alloc",
    "fix_alloc",
    "literal_alloc",
    "binary_alloc",
    "driver_alloc",
    "test_alloc",
];

fn int(p: &mut Process, v: u64) -> Eterm {
    heap::make_int_i128(p, i128::from(v))
}

fn tuple(p: &mut Process, items: &[Eterm]) -> Eterm {
    heap::make_tuple(p, items)
}

/// `{Name, Current, LastMax, Max}`.
fn quad(p: &mut Process, name: &str, current: u64, max: u64) -> Eterm {
    let (c, m) = (int(p, current), int(p, max));
    tuple(p, &[atom(name), c, m, m])
}

fn pair(p: &mut Process, name: &str, value: u64) -> Eterm {
    let v = int(p, value);
    tuple(p, &[atom(name), v])
}

/// `{Name, Giga, Ones}` call counters.
fn calls(p: &mut Process, name: &str, n: u64) -> Eterm {
    let (giga, ones) = (int(p, n / 1_000_000_000), int(p, n % 1_000_000_000));
    tuple(p, &[atom(name), giga, ones])
}

fn container(p: &mut Process, name: &str, current: Figures, max: Figures, blocks: Eterm) -> Eterm {
    let items = [
        tuple(p, &[atom("blocks"), blocks]),
        quad(p, "carriers", current.carriers, max.carriers),
        pair(p, "mseg_alloc_carriers", current.mseg_carriers),
        pair(p, "sys_alloc_carriers", current.carriers - current.mseg_carriers.min(current.carriers)),
        quad(p, "carriers_size", current.carriers_size, max.carriers_size),
        pair(p, "mseg_alloc_carriers_size", current.mseg_carriers_size),
        pair(
            p,
            "sys_alloc_carriers_size",
            current.carriers_size - current.mseg_carriers_size.min(current.carriers_size),
        ),
    ];
    let list = heap::make_list(p, &items);
    tuple(p, &[atom(name), list])
}

/// The `[{instance, 0, Props}]` of an alloc_util allocator, or `false` when disabled.
fn alloc_util(p: &mut Process, name: &'static str, other: (u64, u64, u64)) -> Eterm {
    let Some((current, max)) = figures(name, other) else {
        return Eterm::FALSE;
    };
    let blocks = if current.blocks == 0 && max.blocks == 0 {
        Eterm::NIL
    } else {
        let count = quad(p, "count", current.blocks, max.blocks);
        let size = quad(p, "size", current.blocks_size, max.blocks_size);
        let stats = heap::make_list(p, &[count, size]);
        let entry = tuple(p, &[atom(name), stats]);
        heap::make_list(p, &[entry])
    };
    let mbcs = container(p, "mbcs", current, max, blocks);
    let none = Figures::default();
    let sbcs = container(p, "sbcs", none, none, Eterm::NIL);
    let prefix = name.strip_suffix("_alloc").unwrap_or(name);
    let call_items = [
        calls(p, &format!("{prefix}_alloc"), current.calls),
        calls(p, &format!("{prefix}_free"), current.frees),
        calls(p, &format!("{prefix}_realloc"), 0),
        calls(p, "mseg_alloc", current.mseg_calls),
        calls(p, "mseg_dealloc", 0),
        calls(p, "mseg_realloc", 0),
        calls(p, "sys_alloc", current.sys_calls),
        calls(p, "sys_free", 0),
        calls(p, "sys_realloc", 0),
    ];
    let call_list = heap::make_list(p, &call_items);
    let v1 = heap::make_charlist(p, "0.9");
    let v2 = heap::make_charlist(p, "3.0");
    let versions = tuple(p, &[atom("versions"), v1, v2]);
    let enabled = tuple(p, &[atom("e"), Eterm::TRUE]);
    let options_list = heap::make_list(p, &[enabled]);
    let options = tuple(p, &[atom("options"), options_list]);
    let calls_t = tuple(p, &[atom("calls"), call_list]);
    let props = heap::make_list(p, &[versions, options, mbcs, sbcs, calls_t]);
    let instance = tuple(p, &[atom("instance"), Eterm::small(0), props]);
    heap::make_list(p, &[instance])
}

fn mseg_alloc(p: &mut Process) -> Eterm {
    let m = mseg();
    let status_items = [
        pair(p, "cache_hits", m.cache_hits),
        quad(p, "segments", m.segments, m.max_segments),
        pair(p, "segments_watermark", m.max_segments),
        quad(p, "segments_size", m.segments_size, m.max_segments_size),
    ];
    let status = heap::make_list(p, &status_items);
    let call_items = [
        calls(p, "mseg_alloc", m.requests),
        calls(p, "mseg_dealloc", m.destroys),
        calls(p, "mseg_realloc", 0),
        calls(p, "mseg_create_resize", 0),
        calls(p, "mseg_create", m.creates),
        calls(p, "mseg_destroy", m.destroys),
        calls(p, "mseg_recreate", 0),
        calls(p, "mseg_clear_cache", 0),
        calls(p, "mseg_check_cache", 0),
    ];
    let call_list = heap::make_list(p, &call_items);
    let name = heap::make_charlist(p, "all memory");
    let kind_items = [
        tuple(p, &[atom("name"), name]),
        tuple(p, &[atom("status"), status]),
        tuple(p, &[atom("calls"), call_list]),
    ];
    let kind_list = heap::make_list(p, &kind_items);
    let version = heap::make_charlist(p, "0.9");
    let props_items = [
        tuple(p, &[atom("version"), version]),
        tuple(p, &[atom("options"), Eterm::NIL]),
        tuple(p, &[atom("memkind"), kind_list]),
    ];
    let props = heap::make_list(p, &props_items);
    let instance = tuple(p, &[atom("instance"), Eterm::small(0), props]);
    heap::make_list(p, &[instance])
}

/// `erlang:system_info({allocator, A})`; `None` (badarg) for an unknown allocator.
/// `other` is `(ets, sl, literal)` bytes, as for [`figures`].
pub(crate) fn info(p: &mut Process, alloc: Eterm, other: (u64, u64, u64)) -> Option<Eterm> {
    if !alloc.is_atom() {
        return None;
    }
    let name = crate::atom::name(alloc.atom_id())?;
    if let Some(&name) = ALLOC_UTIL_ALLOCATORS.iter().find(|n| **n == name) {
        return Some(alloc_util(p, name, other));
    }
    match name {
        "mseg_alloc" => Some(mseg_alloc(p)),
        // beamrt allocates through the C library's malloc.
        "sys_alloc" => {
            let e = tuple(p, &[atom("e"), Eterm::TRUE]);
            let m = tuple(p, &[atom("m"), atom("libc")]);
            Some(heap::make_list(p, &[e, m]))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::Usage;

    #[test]
    fn an_allocation_and_its_free_restore_the_counts() {
        let usage = Usage::new();
        let before = usage.totals();
        usage.add(4096);
        usage.add(64);
        usage.resize(64);
        let during = usage.totals();
        assert_eq!((during.count, during.bytes), (before.count + 2, before.bytes + 4224));
        usage.sub(128);
        usage.sub(4096);
        let after = usage.totals();
        assert_eq!((after.count, after.bytes), (before.count, before.bytes));
        assert_eq!((after.calls, after.frees), (before.calls + 2, before.frees + 2));
    }
}
