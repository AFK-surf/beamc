//! Carriers for off-heap binary payloads of at least one page: memory the runtime maps itself
//! and gives back to the OS as soon as no payload uses it, whatever thread allocated or frees
//! it (OTP's `binary_alloc` carriers, `erts/emulator/beam/erl_alloc_util.c`).
//!
//! With the C allocator, a payload freed on any thread goes back to the arena of the thread
//! that allocated it, and the free space in the middle of an arena stays in the process; with
//! one arena per thread, what an idle process keeps grows with its thread count.
//!
//! Two placements, by payload size (bytes rounded up to whole pages):
//!
//! * At least [`SINGLE_BLOCK_THRESHOLD`] (OTP `sbct`): a mapping of its own, unmapped when the
//!   payload is freed (a single-block carrier).
//! * Below it: a run of consecutive pages in a shared [`CARRIER_BYTES`] carrier (OTP `smbcs`,
//!   its smallest multiblock carrier), placed first fit (lowest carrier, lowest page). A carrier
//!   that holds no run is unmapped, except one kept empty for the next allocation
//!   ([`SPARE_CARRIERS`]), so that a live size moving across a carrier boundary does not map
//!   and unmap at every step.
//!
//! These three are the only tuning constants ([`MAX_PAGES`] is derived from the smallest page);
//! payloads below one page are not placed here.
//!
//! # Invariants
//!
//! 1. Mapped for runs: exactly the carriers that hold at least one live run, plus at most
//!    [`SPARE_CARRIERS`] empty ones. This does not depend on how many threads allocate or free.
//!    Single-block payloads are mapped exactly while they live.
//! 2. Each run is freed exactly once (its owner, a refc binary, frees it when its reference
//!    count reaches zero). Setting and clearing a run's bits, and taking an empty carrier out of
//!    the table before unmapping it, happen under one lock, so no allocation can be handed pages
//!    of a carrier that is being unmapped, and a free can run on any thread.
//! 3. A run's usable size is the page-rounded size it was allocated with; writers stay within it.
//! 4. Fragmentation bound: one live run keeps its whole carrier mapped, so in the worst case
//!    (every live run alone in its carrier) mapped run memory is at most
//!    `live runs × CARRIER_BYTES + SPARE_CARRIERS × CARRIER_BYTES`, that is at most
//!    `CARRIER_BYTES / page` times the live run bytes plus the spare (256 times for one-page
//!    runs, 32 times for 32 KiB runs, with 4 KiB pages). First fit fills the lowest carriers
//!    first, so carriers above the live set empty and go back as their runs die.

use std::sync::Mutex;

/// OTP `binary_alloc`'s single-block carrier threshold (`sbct`, 512 KiB:
/// `erts/emulator/beam/erl_alloc_util.h`, `ERTS_DEFAULT_ALLCTR_INIT`; `binary_alloc` keeps the
/// default in `set_default_binary_alloc_opts`, `erl_alloc.c`).
pub(crate) const SINGLE_BLOCK_THRESHOLD: usize = 512 * 1024;

/// OTP's smallest multiblock carrier (`smbcs`, 1 MiB, same default). Carriers do not grow in
/// stages (`lmbcs`, `mbcgs`): those only reduce the number of mappings of large allocators,
/// and these carriers are shared by all threads.
pub(crate) const CARRIER_BYTES: usize = 1024 * 1024;

/// Empty carriers kept mapped. OTP's segment cache (`mcs`, 10) is emptied by a timer; with no
/// timer here, one carrier bounds what an idle process keeps while avoiding a map and an unmap
/// each time the live size crosses a carrier boundary.
pub(crate) const SPARE_CARRIERS: usize = 1;

/// Smallest page size supported (4 KiB, the smallest on every native target). Not a tuning
/// constant: it only sizes the per-carrier page bitmap.
const MIN_PAGE: usize = 4096;
/// Largest number of pages a carrier holds, derived: [`CARRIER_BYTES`] of [`MIN_PAGE`] pages
/// (256). Larger pages need fewer bits.
const MAX_PAGES: usize = CARRIER_BYTES / MIN_PAGE;
const WORDS: usize = MAX_PAGES.div_ceil(64);

/// Where carriers and single blocks come from: anonymous mappings
/// (`sys::memory::MmapSource`), or ordinary allocations in tests (Miri cannot map).
pub(crate) trait PageSource {
    /// The page size: a power of two from [`MIN_PAGE`] to [`CARRIER_BYTES`]. The one source
    /// of the page size for the carriers built on this source.
    fn page(&self) -> usize;
    /// Maps `bytes` (a multiple of the page size) aligned to `align` (a power of two, at least
    /// a page); null when the memory is not there.
    fn map(&self, bytes: usize, align: usize) -> *mut u8;
    /// Unmaps what [`PageSource::map`] returned for the same `bytes` and `align`.
    ///
    /// # Safety
    /// `ptr` came from `map(bytes, align)` and is not used afterwards.
    unsafe fn unmap(&self, ptr: *mut u8, bytes: usize, align: usize);
}

/// One multiblock carrier: its base address and which of its pages runs use.
struct Carrier {
    /// The carrier's mapping (keeps the pointer's provenance for the runs carved from it).
    base: *mut u8,
    used: [u64; WORDS],
    used_pages: usize,
}

impl Carrier {
    fn new(base: *mut u8) -> Self {
        Carrier {
            base,
            used: [0; WORDS],
            used_pages: 0,
        }
    }

    fn bit(&self, i: usize) -> bool {
        self.used[i / 64] & (1 << (i % 64)) != 0
    }

    fn set(&mut self, at: usize, n: usize, on: bool) {
        for i in at..at + n {
            let mask = 1u64 << (i % 64);
            if on {
                self.used[i / 64] |= mask;
            } else {
                self.used[i / 64] &= !mask;
            }
        }
    }

    /// First free run of `n` pages among `pages`.
    fn find(&self, n: usize, pages: usize) -> Option<usize> {
        if pages - self.used_pages < n {
            return None;
        }
        let mut start = 0;
        let mut len = 0;
        for i in 0..pages {
            if self.bit(i) {
                len = 0;
                start = i + 1;
            } else {
                len += 1;
                if len == n {
                    return Some(start);
                }
            }
        }
        None
    }
}

struct Table {
    /// Carriers holding at least one run, by base address.
    carriers: Vec<Carrier>,
    /// Empty carriers kept mapped (at most [`SPARE_CARRIERS`]).
    spare: Vec<*mut u8>,
}

// SAFETY: the table only holds the addresses of mappings it owns; they are touched under the
// table's lock, and a run's bytes belong to whoever allocated it.
unsafe impl Send for Table {}

/// The carriers of one page source.
pub(crate) struct Carriers<S: PageSource> {
    source: S,
    page: usize,
    table: Mutex<Table>,
}

/// A payload's storage: `bytes` (page-rounded) at `ptr`. Its holder owns the bytes, on
/// whatever thread. A new run's contents are undefined: pages reused within a carrier keep
/// what an earlier run wrote there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Run {
    pub ptr: *mut u8,
    pub bytes: usize,
}

// SAFETY: a run is a handle to bytes owned by its holder, freed once (invariant 2).
unsafe impl Send for Run {}

impl<S: PageSource> Carriers<S> {
    /// Carriers whose page size is `source.page()`.
    pub(crate) fn new(source: S) -> Self {
        let page = source.page();
        assert!(
            page.is_power_of_two() && (MIN_PAGE..=CARRIER_BYTES).contains(&page),
            "carrier page size {page}"
        );
        Carriers {
            source,
            page,
            table: Mutex::new(Table {
                carriers: Vec::new(),
                spare: Vec::new(),
            }),
        }
    }

    fn pages_per_carrier(&self) -> usize {
        CARRIER_BYTES / self.page
    }

    fn table(&self) -> std::sync::MutexGuard<'_, Table> {
        self.table.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Storage for a payload of `bytes`, which must not be zero (a zero-byte payload has no
    /// storage; asserted): `None` when the memory is not there. The run's size is `bytes`
    /// rounded up to whole pages, and its contents are undefined.
    pub(crate) fn alloc(&self, bytes: usize) -> Option<Run> {
        assert!(bytes != 0, "a carrier run of zero bytes");
        let rounded = bytes.checked_add(self.page - 1)? & !(self.page - 1);
        if rounded >= SINGLE_BLOCK_THRESHOLD {
            let ptr = self.source.map(rounded, self.page);
            return (!ptr.is_null()).then_some(Run {
                ptr,
                bytes: rounded,
            });
        }
        let n = rounded / self.page;
        let pages = self.pages_per_carrier();
        let mut t = self.table();
        for c in t.carriers.iter_mut() {
            if let Some(at) = c.find(n, pages) {
                c.set(at, n, true);
                c.used_pages += n;
                return Some(Run {
                    // SAFETY: `at + n <= pages`: the run is inside the carrier's mapping.
                    ptr: unsafe { c.base.add(at * self.page) },
                    bytes: rounded,
                });
            }
        }
        let base = match t.spare.pop() {
            Some(base) => base,
            None => {
                let ptr = self.source.map(CARRIER_BYTES, CARRIER_BYTES);
                if ptr.is_null() {
                    return None;
                }
                ptr
            }
        };
        let mut c = Carrier::new(base);
        c.set(0, n, true);
        c.used_pages = n;
        let at = t
            .carriers
            .partition_point(|c| (c.base as usize) < base as usize);
        t.carriers.insert(at, c);
        Some(Run {
            ptr: base,
            bytes: rounded,
        })
    }

    /// Frees a run [`Carriers::alloc`] returned. Freeing a run of a carrier twice, or a run no
    /// carrier holds, panics (checked under the lock, before any bit changes).
    ///
    /// # Safety
    /// `run` came from `alloc` on this value and was not freed; nothing uses it afterwards.
    pub(crate) unsafe fn free(&self, run: Run) {
        if run.bytes >= SINGLE_BLOCK_THRESHOLD {
            // SAFETY: a single block maps exactly `run.bytes` at `run.ptr` (caller contract).
            unsafe { self.source.unmap(run.ptr, run.bytes, self.page) };
            return;
        }
        let offset = run.ptr as usize & (CARRIER_BYTES - 1);
        let base = run.ptr.wrapping_sub(offset);
        let n = run.bytes / self.page;
        let at = offset / self.page;
        let unmap = {
            let mut t = self.table();
            let Ok(i) = t
                .carriers
                .binary_search_by_key(&(base as usize), |c| c.base as usize)
            else {
                panic!("carrier free of a run outside every carrier");
            };
            let c = &mut t.carriers[i];
            assert!((at..at + n).all(|p| c.bit(p)), "a run freed twice");
            c.set(at, n, false);
            c.used_pages -= n;
            if c.used_pages != 0 {
                None
            } else {
                t.carriers.remove(i);
                if t.spare.len() < SPARE_CARRIERS {
                    t.spare.push(base);
                    None
                } else {
                    Some(base)
                }
            }
        };
        if let Some(base) = unmap {
            // SAFETY: the carrier left the table under the lock with no run in it, so nothing
            // can allocate from it or free into it again.
            unsafe { self.source.unmap(base, CARRIER_BYTES, CARRIER_BYTES) };
        }
    }

    /// `(carriers holding runs, spare carriers, used pages)`.
    pub(crate) fn census(&self) -> (usize, usize, usize) {
        let t = self.table();
        (
            t.carriers.len(),
            t.spare.len(),
            t.carriers.iter().map(|c| c.used_pages).sum(),
        )
    }
}

impl<S: PageSource> Drop for Carriers<S> {
    /// Unmaps the spare carriers. Carriers that still hold runs stay mapped: their runs'
    /// holders may outlive this value (the runtime's carriers are never dropped).
    fn drop(&mut self) {
        let t = self.table.get_mut().unwrap_or_else(|e| e.into_inner());
        for base in t.spare.drain(..) {
            // SAFETY: an empty carrier this value mapped; nothing refers to it.
            unsafe { self.source.unmap(base, CARRIER_BYTES, CARRIER_BYTES) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    const PAGE: usize = 4096;

    /// Allocations from the Rust allocator, counted (runs under Miri). With `fail`, every map
    /// returns null.
    struct CountingSource {
        page: usize,
        fail: bool,
        mapped: AtomicUsize,
        maps: AtomicUsize,
    }

    impl CountingSource {
        fn new(page: usize) -> Self {
            CountingSource {
                page,
                fail: false,
                mapped: AtomicUsize::new(0),
                maps: AtomicUsize::new(0),
            }
        }
    }

    impl PageSource for CountingSource {
        fn page(&self) -> usize {
            self.page
        }
        fn map(&self, bytes: usize, align: usize) -> *mut u8 {
            if self.fail {
                return core::ptr::null_mut();
            }
            self.mapped.fetch_add(bytes, Ordering::Relaxed);
            self.maps.fetch_add(1, Ordering::Relaxed);
            let layout = std::alloc::Layout::from_size_align(bytes, align).unwrap();
            // SAFETY: nonzero size.
            unsafe { std::alloc::alloc(layout) }
        }
        unsafe fn unmap(&self, ptr: *mut u8, bytes: usize, align: usize) {
            self.mapped.fetch_sub(bytes, Ordering::Relaxed);
            let layout = std::alloc::Layout::from_size_align(bytes, align).unwrap();
            // SAFETY: allocated by `map` with this layout.
            unsafe { std::alloc::dealloc(ptr, layout) };
        }
    }

    impl PageSource for Arc<CountingSource> {
        fn page(&self) -> usize {
            (**self).page()
        }
        fn map(&self, bytes: usize, align: usize) -> *mut u8 {
            (**self).map(bytes, align)
        }
        unsafe fn unmap(&self, ptr: *mut u8, bytes: usize, align: usize) {
            unsafe { (**self).unmap(ptr, bytes, align) }
        }
    }

    fn carriers_with(page: usize) -> (Carriers<Arc<CountingSource>>, Arc<CountingSource>) {
        let source = Arc::new(CountingSource::new(page));
        (Carriers::new(source.clone()), source)
    }

    fn carriers() -> (Carriers<Arc<CountingSource>>, Arc<CountingSource>) {
        carriers_with(PAGE)
    }

    #[test]
    fn runs_are_page_rounded_first_fit_and_carriers_go_back_when_empty() {
        let (c, source) = carriers();
        let a = c.alloc(PAGE + 1).unwrap();
        assert_eq!(a.bytes, 2 * PAGE);
        let b = c.alloc(32 << 10).unwrap();
        assert_eq!(
            b.ptr as usize,
            a.ptr as usize + 2 * PAGE,
            "first fit after `a`"
        );
        assert_eq!(c.census(), (1, 0, 2 + 8));
        unsafe { c.free(a) };
        let d = c.alloc(PAGE).unwrap();
        assert_eq!(d.ptr, a.ptr, "the lowest free page is reused");
        unsafe { c.free(d) };
        unsafe { c.free(b) };
        // The empty carrier is the one spare: still mapped, no run in it.
        assert_eq!(c.census(), (0, 1, 0));
        assert_eq!(source.mapped.load(Ordering::Relaxed), CARRIER_BYTES);
        // A second empty carrier is unmapped.
        let runs: Vec<Run> = (0..2 * (CARRIER_BYTES / (64 << 10)))
            .map(|_| c.alloc(64 << 10).unwrap())
            .collect();
        assert_eq!(c.census().0, 2);
        for r in runs {
            unsafe { c.free(r) };
        }
        assert_eq!(c.census(), (0, 1, 0));
        assert_eq!(source.mapped.load(Ordering::Relaxed), CARRIER_BYTES);
    }

    #[test]
    fn single_blocks_have_their_own_mapping() {
        let (c, source) = carriers();
        let big = c.alloc(SINGLE_BLOCK_THRESHOLD).unwrap();
        assert_eq!(big.bytes, SINGLE_BLOCK_THRESHOLD);
        assert_eq!(c.census(), (0, 0, 0));
        assert_eq!(
            source.mapped.load(Ordering::Relaxed),
            SINGLE_BLOCK_THRESHOLD
        );
        unsafe { c.free(big) };
        assert_eq!(source.mapped.load(Ordering::Relaxed), 0);
        let below = c.alloc(SINGLE_BLOCK_THRESHOLD - PAGE).unwrap();
        assert_eq!(
            c.census().0,
            1,
            "just below the threshold: a run in a carrier"
        );
        unsafe { c.free(below) };
    }

    /// Invariant 4, the worst case: each live run alone in a carrier.
    #[test]
    fn one_live_run_keeps_its_carrier_and_no_more() {
        let (c, source) = carriers();
        let per = CARRIER_BYTES / (32 << 10);
        let runs: Vec<Run> = (0..4 * per).map(|_| c.alloc(32 << 10).unwrap()).collect();
        assert_eq!(c.census().0, 4);
        let (keep, drop): (Vec<_>, Vec<_>) = runs
            .into_iter()
            .enumerate()
            .partition(|(i, _)| i % per == 0);
        for (_, r) in drop {
            unsafe { c.free(r) };
        }
        let live = keep.len() * (32 << 10);
        let mapped = source.mapped.load(Ordering::Relaxed);
        assert!(mapped <= keep.len() * CARRIER_BYTES + SPARE_CARRIERS * CARRIER_BYTES);
        assert_eq!(
            mapped / live,
            CARRIER_BYTES / (32 << 10),
            "{mapped} mapped for {live} live"
        );
        for (_, r) in keep {
            unsafe { c.free(r) };
        }
        assert!(source.mapped.load(Ordering::Relaxed) <= SPARE_CARRIERS * CARRIER_BYTES);
    }

    /// A source with no memory: allocation answers `None` and the table is left as it was.
    #[test]
    fn a_source_without_memory_gives_none_and_no_carrier() {
        let source = CountingSource {
            fail: true,
            ..CountingSource::new(PAGE)
        };
        let c = Carriers::new(source);
        assert_eq!(c.alloc(PAGE), None);
        assert_eq!(c.alloc(SINGLE_BLOCK_THRESHOLD), None);
        assert_eq!(c.census(), (0, 0, 0));
    }

    /// 16 KiB pages (AArch64 macOS): 64 pages per carrier, sizes rounded to 16 KiB.
    #[test]
    fn sixteen_kib_pages_round_and_fill_carriers_of_64_pages() {
        let page = 16 << 10;
        let (c, source) = carriers_with(page);
        let a = c.alloc(1).unwrap();
        assert_eq!(a.bytes, page);
        let mut runs = vec![a];
        runs.extend((1..CARRIER_BYTES / page).map(|_| c.alloc(page).unwrap()));
        assert_eq!(c.census(), (1, 0, 64));
        let next = c.alloc(page + 1).unwrap();
        assert_eq!(next.bytes, 2 * page);
        assert_eq!(c.census(), (2, 0, 66));
        runs.push(next);
        for r in runs {
            unsafe { c.free(r) };
        }
        assert_eq!(c.census(), (0, 1, 0));
        assert_eq!(source.mapped.load(Ordering::Relaxed), CARRIER_BYTES);
    }

    #[test]
    #[should_panic(expected = "zero bytes")]
    fn a_zero_byte_run_panics() {
        let (c, _) = carriers();
        let _ = c.alloc(0);
    }

    /// Freeing a run twice panics before any bit changes; the carrier's other run is intact.
    #[test]
    fn a_run_freed_twice_panics() {
        let (c, source) = carriers();
        let a = c.alloc(PAGE).unwrap();
        let b = c.alloc(PAGE).unwrap();
        unsafe { c.free(a) };
        let twice = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe { c.free(a) }));
        let message = twice.unwrap_err();
        let message = message
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| message.downcast_ref::<String>().cloned());
        assert_eq!(message.as_deref(), Some("a run freed twice"));
        assert_eq!(c.census(), (1, 0, 1));
        unsafe { c.free(b) };
        assert_eq!(c.census(), (0, 1, 0));
        assert_eq!(source.mapped.load(Ordering::Relaxed), CARRIER_BYTES);
    }

    /// Several threads allocate, write a pattern, hand runs to each other through a shared
    /// queue and free them on another thread after checking the pattern. Runs of 8 to 40 pages
    /// with 16 queued keep the live set across several carriers, so threads allocate and free
    /// in different carriers at once. At the end only the spare carrier stays mapped
    /// (invariant 1), however many threads took part. `whole`: write and check every byte, or
    /// (under Miri, where each byte is slow) the first byte of each page and the last byte.
    fn stress<S: PageSource + Send + Sync + 'static>(
        c: Carriers<S>,
        threads: usize,
        rounds: usize,
        whole: bool,
        single_blocks: bool,
    ) -> Arc<Carriers<S>> {
        let c = Arc::new(c);
        let page = c.page;
        let queue = Arc::new(Mutex::new(Vec::<(Run, u8)>::new()));
        let write = move |r: Run, tag: u8| unsafe {
            if whole {
                core::ptr::write_bytes(r.ptr, tag, r.bytes);
            } else {
                for p in (0..r.bytes).step_by(page) {
                    r.ptr.add(p).write(tag);
                }
                r.ptr.add(r.bytes - 1).write(tag);
            }
        };
        let check = move |r: Run, tag: u8| unsafe {
            let ok = if whole {
                core::slice::from_raw_parts(r.ptr, r.bytes)
                    .iter()
                    .all(|&b| b == tag)
            } else {
                (0..r.bytes)
                    .step_by(page)
                    .chain([r.bytes - 1])
                    .all(|p| r.ptr.add(p).read() == tag)
            };
            assert!(ok, "a run's bytes changed while it was live");
        };
        let carriers_seen = Arc::new(AtomicUsize::new(0));
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                let (c, queue, seen) = (c.clone(), queue.clone(), carriers_seen.clone());
                std::thread::spawn(move || {
                    let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ t as u64;
                    for i in 0..rounds {
                        seed ^= seed << 13;
                        seed ^= seed >> 7;
                        seed ^= seed << 17;
                        let pages = 8 + (seed % 33) as usize;
                        let bytes = if single_blocks && seed.is_multiple_of(97) {
                            SINGLE_BLOCK_THRESHOLD + page
                        } else {
                            pages * page
                        };
                        let run = c.alloc(bytes).unwrap();
                        let tag = (i % 251) as u8;
                        write(run, tag);
                        seen.fetch_max(c.census().0, Ordering::Relaxed);
                        let other = {
                            let mut q = queue.lock().unwrap();
                            q.push((run, tag));
                            if q.len() > 16 {
                                let k = (seed % q.len() as u64) as usize;
                                Some(q.swap_remove(k))
                            } else {
                                None
                            }
                        };
                        if let Some((r, tag)) = other {
                            check(r, tag);
                            unsafe { c.free(r) };
                        }
                    }
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
        for (r, tag) in queue.lock().unwrap().drain(..) {
            check(r, tag);
            unsafe { c.free(r) };
        }
        assert!(
            carriers_seen.load(Ordering::Relaxed) >= 2,
            "the live set stayed in one carrier"
        );
        assert_eq!(c.census(), (0, 1, 0));
        c
    }

    #[test]
    fn runs_freed_on_other_threads_keep_their_bytes_and_return_every_carrier() {
        let source = Arc::new(CountingSource::new(PAGE));
        let (threads, rounds) = if cfg!(miri) { (3, 30) } else { (8, 4000) };
        // Held while checking: dropping the carriers unmaps the spare.
        let _carriers = stress(
            Carriers::new(source.clone()),
            threads,
            rounds,
            !cfg!(miri),
            !cfg!(miri),
        );
        assert_eq!(
            source.mapped.load(Ordering::Relaxed),
            SPARE_CARRIERS * CARRIER_BYTES
        );
    }

    #[cfg(not(miri))]
    #[test]
    fn mapped_carriers_under_threads_keep_their_bytes_and_return_every_carrier() {
        stress(
            Carriers::new(crate::sys::memory::MmapSource::system()),
            8,
            4000,
            true,
            true,
        );
    }

    #[cfg(not(miri))]
    #[test]
    fn mapped_runs_and_single_blocks_are_page_aligned_and_writable() {
        let c = Carriers::new(crate::sys::memory::MmapSource::system());
        let page = c.page;
        let small = c.alloc(page).unwrap();
        let big = c.alloc(SINGLE_BLOCK_THRESHOLD).unwrap();
        assert_eq!(
            small.ptr as usize % CARRIER_BYTES,
            0,
            "carriers are carrier-aligned"
        );
        assert_eq!(big.ptr as usize % page, 0);
        unsafe {
            core::ptr::write_bytes(small.ptr, 1, small.bytes);
            core::ptr::write_bytes(big.ptr, 2, big.bytes);
            c.free(small);
            c.free(big);
        }
    }
}
