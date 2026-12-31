//! Carriers for page-granularity runtime payloads (off-heap refc binaries of at least one page
//! and medium process heap blocks in `heap.rs`): memory the runtime maps itself and gives back
//! to the OS as soon as no payload uses it, whatever thread allocated or frees it (OTP's
//! `binary_alloc` / `eheap_alloc` carriers, `erts/emulator/beam/erl_alloc_util.c`).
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
//!   its smallest multiblock carrier), placed by best fit among carriers (the one whose
//!   longest free run is the shortest that holds the run) and first fit within it (lowest
//!   page), within the allocating thread's shard ([`Carriers`]). A carrier that holds no run
//!   leaves its shard and is unmapped, except up to [`SPARE_CARRIERS`] kept empty, for all
//!   shards, for the next allocations, so that a live size swinging by up to that many carriers does not map, fault
//!   and unmap them at every swing.
//!
//! These three are the only tuning constants ([`MAX_PAGES`] is derived from the smallest page);
//! payloads below one page are not placed here.
//!
//! # Invariants
//!
//! 1. Mapped for runs: exactly the carriers that hold at least one live run, plus at most
//!    [`SPARE_CARRIERS`] (10) empty ones: idle, at most the live runs' carriers plus 10 MiB.
//!    The empty carriers kept are one pool for every shard, so that part does not depend on
//!    how many threads or shards allocate or free. One part does: each thread that has read
//!    from TCP keeps one 32 KiB run as its read buffer for its life, in its own shard's
//!    carrier, so idle, at least one carrier per normal scheduler that has read from TCP stays
//!    mapped (1 MiB each; resident only the pages written), plus the shared shard's.
//!    Single-block payloads are mapped exactly while they live.
//!
//! Every carrier and every single block is one mapping, so their number counts against
//! `vm.max_map_count` on Linux (65,530 by default; e.g. 64 GiB of live carriers).
//! 2. Each run is freed exactly once (its owner — a refc binary when its reference count
//!    reaches zero, or a medium heap `BlockAllocation` on drop — frees it). Setting and clearing
//!    a run's bits, and taking an empty carrier out of its shard, happen under that shard's lock
//!    (a free on another thread takes the lock of the run's shard); the pool of empty carriers
//!    has a lock of its own, always taken after a shard's, never before. So no allocation can
//!    be handed pages of a carrier that is being unmapped or moved, and a free can run on any
//!    thread.
//! 3. A run's usable size is the page-rounded size it was allocated with; writers stay within it.
//! 4. Fragmentation bound: one live run keeps its whole carrier mapped, so in the worst case
//!    (every live run alone in its carrier) mapped run memory is at most
//!    `live runs × CARRIER_BYTES + SPARE_CARRIERS × CARRIER_BYTES`, that is at most
//!    `CARRIER_BYTES / page` times the live run bytes plus the spare (256 times for one-page
//!    runs, 32 times for 32 KiB runs, with 4 KiB pages). Sharding does not change that bound,
//!    but a shard's holes serve that shard only: compared with one table for all threads, each
//!    shard can keep partly used carriers another shard's runs would have filled. Within a
//!    shard, best fit by carrier fills the fullest carriers first and takes a carrier from the
//!    pool last, so the emptiest carriers empty and go back as their runs die.
//! 5. Cost independent of the number of carriers: an allocation looks up, in its shard's
//!    bitmap of the 257 possible longest-free-run lengths, the shortest length that holds it,
//!    takes any carrier listed under that length and searches that carrier's page bitmap (a
//!    word at a time); a free goes straight to its carrier by the run's shard and slot.
//!    Carriers enter a shard (from the pool or a new mapping) and leave it (to the pool or
//!    unmapped) by slot, in O(1); nothing walks or shifts the carriers (measured in
//!    `search_cost_when_only_the_highest_carriers_fit`).

use std::sync::Mutex;

/// OTP `binary_alloc`'s single-block carrier threshold (`sbct`, 512 KiB:
/// `erts/emulator/beam/erl_alloc_util.h`, `ERTS_DEFAULT_ALLCTR_INIT`; `binary_alloc` keeps the
/// default in `set_default_binary_alloc_opts`, `erl_alloc.c`).
pub(crate) const SINGLE_BLOCK_THRESHOLD: usize = 512 * 1024;

/// OTP's smallest multiblock carrier (`smbcs`, 1 MiB, same default). Carriers do not grow in
/// stages (`lmbcs`, `mbcgs`): those only reduce the number of mappings of large allocators,
/// and a shard's carriers are shared by every thread of that shard.
pub(crate) const CARRIER_BYTES: usize = 1024 * 1024;

/// Empty carriers kept mapped: OTP's segment cache size (`mcs`, 10:
/// `ERTS_MSEG_INIT_DEFAULT_INITIALIZER`, `erts/emulator/sys/common/erl_mseg.c`), with two
/// differences. It is one cache for the whole instance (OTP has one per scheduler's mseg
/// allocator), so what an idle instance keeps does not grow with its threads; and it holds
/// empty carriers only, never single blocks (OTP caches those too, in the same slots, and a
/// timer empties the cache while idle: a count of single blocks of any size would bound
/// nothing here). Measured (4 GiB upload in 4 MiB blocks, 48 schedulers): one spare carrier
/// faults ~0.78 M more pages than ten (live size swings by about four carriers per block).
pub(crate) const SPARE_CARRIERS: usize = 10;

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
    /// One bit per page, set while a run uses it; the bits past the carrier's pages are set.
    used: [u64; WORDS],
    used_pages: usize,
    /// How many of its pages, from the first on, a run ever used.
    touched: usize,
    /// The longest free run, in pages: the carrier is listed under it in
    /// [`Shard::by_longest`].
    longest: usize,
    /// Where in that list.
    place: usize,
}

impl Carrier {
    /// An empty carrier of `pages` pages, the first `front` of which hold no runs.
    fn new(base: *mut u8, pages: usize, front: usize) -> Self {
        let mut c = Carrier {
            base,
            used: [0; WORDS],
            used_pages: 0,
            touched: 0,
            longest: pages - front,
            place: 0,
        };
        c.set(0, front, true);
        c.set(pages, WORDS * 64 - pages, true);
        c
    }

    fn bit(&self, i: usize) -> bool {
        self.used[i / 64] & (1 << (i % 64)) != 0
    }

    /// Sets (`on`) or clears pages `at .. at + n`, a word at a time.
    fn set(&mut self, at: usize, n: usize, on: bool) {
        let end = at + n;
        let mut i = at;
        while i < end {
            let w = i / 64;
            let hi = end.min((w + 1) * 64);
            let len = hi - i;
            let mask = if len == 64 {
                !0
            } else {
                ((1u64 << len) - 1) << (i % 64)
            };
            if on {
                self.used[w] |= mask;
            } else {
                self.used[w] &= !mask;
            }
            i = hi;
        }
    }

    /// The first page at or after `from` that is used (`used`) or free (`!used`); `WORDS * 64`
    /// when there is none.
    fn next(&self, from: usize, used: bool) -> usize {
        let mut w = from / 64;
        if w >= WORDS {
            return WORDS * 64;
        }
        let word = |w: usize| if used { self.used[w] } else { !self.used[w] };
        let mut x = word(w) & (!0u64 << (from % 64));
        loop {
            if x != 0 {
                return w * 64 + x.trailing_zeros() as usize;
            }
            w += 1;
            if w == WORDS {
                return WORDS * 64;
            }
            x = word(w);
        }
    }

    /// The free runs, as `(first page, pages)`, lowest first (a word at a time).
    fn free_runs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut pos = 0;
        core::iter::from_fn(move || {
            let start = self.next(pos, false);
            if start >= WORDS * 64 {
                return None;
            }
            let end = self.next(start, true);
            pos = end;
            Some((start, end - start))
        })
    }

    /// First free run of `n` pages.
    fn find(&self, n: usize) -> Option<usize> {
        if self.longest < n {
            return None;
        }
        self.free_runs()
            .find(|&(_, len)| len >= n)
            .map(|(at, _)| at)
    }

    /// Marks pages `at .. at + n` used (`on`) or free and recomputes `longest`.
    fn mark(&mut self, at: usize, n: usize, on: bool) {
        self.set(at, n, on);
        if on {
            self.used_pages += n;
        } else {
            self.used_pages -= n;
        }
        self.longest = self.free_runs().map(|(_, len)| len).max().unwrap_or(0);
    }
}

/// Words of [`Shard::nonempty`]: one bit per longest-free-run length, 0 to [`MAX_PAGES`].
const LENGTH_WORDS: usize = (MAX_PAGES + 1).div_ceil(64);

/// One shard's carriers: those holding at least one run (a shard keeps no empty carrier, but for
/// the last one of a scope's own: [`Carriers::own`]).
struct Shard {
    /// Carriers by slot, in no order; a slot no carrier uses is `None` (listed in
    /// `free_slots`). A run records its slot, so a free goes straight to its carrier.
    slots: Vec<Option<Carrier>>,
    free_slots: Vec<u32>,
    /// `by_longest[k]`: the slots of the carriers whose longest free run is `k` pages, in no
    /// order (each carrier knows its place, [`Carrier::place`]).
    by_longest: Vec<Vec<u32>>,
    /// Bit `k` set while `by_longest[k]` is not empty.
    nonempty: [u64; LENGTH_WORDS],
}

// SAFETY: a shard only holds the addresses of mappings its carriers own; they are touched
// under the shard's lock, and a run's bytes belong to whoever allocated it.
unsafe impl Send for Shard {}

impl Shard {
    fn new() -> Self {
        Shard {
            slots: Vec::new(),
            free_slots: Vec::new(),
            by_longest: (0..=MAX_PAGES).map(|_| Vec::new()).collect(),
            nonempty: [0; LENGTH_WORDS],
        }
    }

    fn carrier(&mut self, slot: u32) -> &mut Carrier {
        self.slots[slot as usize]
            .as_mut()
            .expect("a listed slot holds a carrier")
    }

    /// Adds a carrier, not yet listed under its longest free run; returns its slot.
    fn insert(&mut self, c: Carrier) -> u32 {
        match self.free_slots.pop() {
            Some(slot) => {
                self.slots[slot as usize] = Some(c);
                slot
            }
            None => {
                let slot = u32::try_from(self.slots.len()).expect("carrier slots fit in u32");
                crate::account::allocations::cache_push(&mut self.slots, Some(c));
                slot
            }
        }
    }

    /// Removes the carrier at `slot`, already taken out of its list ([`Shard::unlink`]).
    fn remove(&mut self, slot: u32) -> Carrier {
        let c = self.slots[slot as usize]
            .take()
            .expect("a removed slot holds a carrier");
        crate::account::allocations::cache_push(&mut self.free_slots, slot);
        c
    }

    /// Lists the carrier at `slot` under its longest free run.
    fn link(&mut self, slot: u32) {
        let k = self.carrier(slot).longest;
        let place = self.by_longest[k].len();
        self.carrier(slot).place = place;
        crate::account::allocations::cache_push(&mut self.by_longest[k], slot);
        self.nonempty[k / 64] |= 1 << (k % 64);
    }

    /// Takes the carrier at `slot` out of its list, before its longest free run changes or it
    /// leaves.
    fn unlink(&mut self, slot: u32) {
        let c = self.carrier(slot);
        let (k, place) = (c.longest, c.place);
        let list = &mut self.by_longest[k];
        list.swap_remove(place);
        if let Some(&moved) = list.get(place) {
            self.carrier(moved).place = place;
        } else if list.is_empty() {
            self.nonempty[k / 64] &= !(1 << (k % 64));
        }
    }

    /// The shortest longest-free-run length, at least `n`, that some carrier has.
    fn fitting(&self, n: usize) -> Option<usize> {
        let mut w = n / 64;
        let mut x = self.nonempty[w] & (!0u64 << (n % 64));
        loop {
            if x != 0 {
                return Some(w * 64 + x.trailing_zeros() as usize);
            }
            w += 1;
            if w == LENGTH_WORDS {
                return None;
            }
            x = self.nonempty[w];
        }
    }
}

/// Empty carriers kept mapped, shared by every shard (at most [`SPARE_CARRIERS`]).
struct Spare(Vec<*mut u8>);

// SAFETY: the addresses of empty mappings this value owns, touched under its lock.
unsafe impl Send for Spare {}

/// The carriers of one page source, in shards: the runtime has one per normal scheduler and
/// one more that every other thread shares (OTP gives each scheduler its own `binary_alloc`
/// instance, `thr_spec`). An allocation takes its shard's lock only; a free takes the lock of
/// the shard its run came from, whatever thread frees it. Empty carriers leave their shard
/// for one pool that all shards share, so what is kept mapped idle does not grow with the
/// number of shards.
///
/// Two departures from OTP, both for what an idle process keeps: a free from another thread
/// takes the owner shard's lock instead of queueing the block for the owner to free later
/// (OTP's delayed dealloc queue, `handle_delayed_dealloc`): a scheduler that went to sleep
/// would keep its queue's memory until it woke. And partly used carriers stay in their
/// shard (OTP moves carriers below `acul` utilization to its carrier pool, `cpool_insert`):
/// only empty carriers move, so a shard's holes serve that shard only (invariant 4).
pub(crate) struct Carriers<S: PageSource> {
    source: S,
    page: usize,
    shards: Box<[Mutex<Shard>]>,
    spare: Mutex<Spare>,
    /// Pages at the start of every carrier that its source uses itself.
    front: usize,
}

/// A payload's storage: `bytes` (page-rounded) at `ptr`, from carrier `slot` of shard
/// `shard` (both unused for a single block). Its holder owns the bytes, on whatever thread.
/// A new run's contents are undefined: pages reused within a carrier keep what an earlier
/// run wrote there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Run {
    pub ptr: *mut u8,
    pub bytes: usize,
    pub shard: u32,
    pub slot: u32,
}

// SAFETY: a run is a handle to bytes owned by its holder, freed once (invariant 2).
unsafe impl Send for Run {}

impl<S: PageSource> Carriers<S> {
    /// Carriers whose page size is `source.page()`, in `shards` shards (at least one).
    pub(crate) fn new(source: S, shards: usize) -> Self {
        let page = source.page();
        assert!(
            page.is_power_of_two() && (MIN_PAGE..=CARRIER_BYTES).contains(&page),
            "carrier page size {page}"
        );
        assert!(
            (1..=u32::MAX as usize).contains(&shards),
            "carrier shards {shards}"
        );
        Carriers {
            source,
            page,
            shards: (0..shards).map(|_| Mutex::new(Shard::new())).collect(),
            spare: Mutex::new(Spare(Vec::new())),
            front: 0,
        }
    }

    /// The carriers of a scope that pays for them (`heap::storage`): one shard, and no pool of
    /// empty ones. Its last carrier stays when it is empty ([`Carriers::trim`]). The first page of
    /// each is the source's.
    pub(crate) fn own(source: S) -> Self {
        let mut own = Self::new(source, 1);
        own.front = 1;
        own
    }

    fn pages_per_carrier(&self) -> usize {
        CARRIER_BYTES / self.page
    }

    fn shard(&self, i: usize) -> std::sync::MutexGuard<'_, Shard> {
        self.shards[i].lock().unwrap_or_else(|e| e.into_inner())
    }

    fn spare(&self) -> std::sync::MutexGuard<'_, Spare> {
        self.spare.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Storage for a payload of `bytes`, which must not be zero (a zero-byte payload has no
    /// storage; asserted), from shard `shard`; an index past the last shard means the last
    /// (the shared one). `None` when the memory is not there. The run's size is `bytes`
    /// rounded up to whole pages, and its contents are undefined.
    pub(crate) fn alloc(&self, shard: usize, bytes: usize) -> Option<Run> {
        self.place(shard, bytes).map(|(run, _)| run)
    }

    /// [`Carriers::alloc`], with the bytes of its carrier that no run used before this one.
    pub(crate) fn place(&self, shard: usize, bytes: usize) -> Option<(Run, usize)> {
        assert!(bytes != 0, "a carrier run of zero bytes");
        let rounded = bytes.checked_add(self.page - 1)? & !(self.page - 1);
        if rounded >= SINGLE_BLOCK_THRESHOLD {
            let ptr = self.source.map(rounded, self.page);
            let run = Run { ptr, bytes: rounded, shard: u32::MAX, slot: u32::MAX };
            return (!ptr.is_null()).then_some((run, rounded));
        }
        let n = rounded / self.page;
        let pages = self.pages_per_carrier();
        let shard = shard.min(self.shards.len() - 1);
        let mut s = self.shard(shard);
        let (slot, at) = match s.fitting(n) {
            Some(k) => {
                let slot = *s.by_longest[k].last().expect("a length marked as listed");
                s.unlink(slot);
                let at = s
                    .carrier(slot)
                    .find(n)
                    .expect("a carrier whose longest free run holds the run");
                (slot, at)
            }
            None => {
                // No carrier of this shard holds the run: an empty one from the pool, or a
                // new mapping. Lock order: a shard, then the pool.
                // The pool's lock is released before any mapping.
                let pooled = self.spare().0.pop();
                let base = match pooled {
                    Some(base) => base,
                    None => {
                        let ptr = self.source.map(CARRIER_BYTES, CARRIER_BYTES);
                        if ptr.is_null() {
                            return None;
                        }
                        ptr
                    }
                };
                (s.insert(Carrier::new(base, pages, self.front)), self.front)
            }
        };
        let c = s.carrier(slot);
        c.mark(at, n, true);
        let touched = c.touched.max(at + n);
        let grown = touched - std::mem::replace(&mut c.touched, touched);
        // SAFETY: `at + n <= pages`: the run is inside the carrier's mapping.
        let ptr = unsafe { c.base.add(at * self.page) };
        s.link(slot);
        Some((Run { ptr, bytes: rounded, shard: shard as u32, slot }, grown * self.page))
    }

    /// Frees a run [`Carriers::alloc`] returned, on any thread. Freeing a run twice, or a run
    /// its shard and slot do not hold, panics (checked under the shard's lock, before any bit
    /// changes). Returns the bytes that went with it if it was the last of its carrier: those
    /// that a run ever used.
    ///
    /// # Safety
    /// `run` came from `alloc` on this value and was not freed; nothing uses it afterwards.
    pub(crate) unsafe fn free(&self, run: Run) -> usize {
        if run.bytes >= SINGLE_BLOCK_THRESHOLD {
            // SAFETY: a single block maps exactly `run.bytes` at `run.ptr` (caller contract).
            unsafe { self.source.unmap(run.ptr, run.bytes, self.page) };
            return run.bytes;
        }
        let offset = run.ptr as usize & (CARRIER_BYTES - 1);
        let base = run.ptr.wrapping_sub(offset);
        let n = run.bytes / self.page;
        let at = offset / self.page;
        let emptied = {
            let shard = run.shard as usize;
            assert!(
                shard < self.shards.len(),
                "carrier free of a run outside every shard"
            );
            let mut s = self.shard(shard);
            let held = s
                .slots
                .get(run.slot as usize)
                .and_then(Option::as_ref)
                .is_some_and(|c| c.base == base);
            assert!(held, "carrier free of a run outside every carrier");
            let c = s.carrier(run.slot);
            assert!((at..at + n).all(|p| c.bit(p)), "a run freed twice");
            s.unlink(run.slot);
            let c = s.carrier(run.slot);
            c.mark(at, n, false);
            let used = c.used_pages != 0;
            let last = s.slots.len() - s.free_slots.len() == 1;
            if used || self.front != 0 && last {
                s.link(run.slot);
                None
            } else {
                Some(s.remove(run.slot))
            }
        };
        let Some(Carrier { base, touched, .. }) = emptied else { return 0 };
        let unmap = self.front != 0 || {
            let mut spare = self.spare();
            if spare.0.len() < SPARE_CARRIERS {
                crate::account::allocations::cache_push(&mut spare.0, base);
                false
            } else {
                true
            }
        };
        if unmap {
            // SAFETY: the carrier left its shard under the shard's lock with no run in it, so
            // nothing can allocate from it or free into it again.
            unsafe { self.source.unmap(base, CARRIER_BYTES, CARRIER_BYTES) };
        }
        touched * self.page
    }

    /// Unmaps the empty carriers that a shard kept ([`Carriers::own`]); returns the bytes of them
    /// that a run ever used.
    pub(crate) fn trim(&self) -> usize {
        let mut freed = 0;
        for i in 0..self.shards.len() {
            let mut s = self.shard(i);
            for slot in 0..s.slots.len() as u32 {
                if s.slots[slot as usize].as_ref().is_some_and(|c| c.used_pages == 0) {
                    s.unlink(slot);
                    let c = s.remove(slot);
                    freed += c.touched * self.page;
                    // SAFETY: no run is in it, and it left its shard under the lock.
                    unsafe { self.source.unmap(c.base, CARRIER_BYTES, CARRIER_BYTES) };
                }
            }
        }
        freed
    }

    /// The page size runs are counted in.
    pub(crate) fn page(&self) -> usize {
        self.page
    }

    /// Bytes the shards' carrier tables take (their capacity).
    #[cfg(test)]
    pub(crate) fn table_bytes(&self) -> usize {
        (0..self.shards.len())
            .map(|i| self.shard(i).slots.capacity() * core::mem::size_of::<Option<Carrier>>())
            .sum()
    }

    /// `(carriers holding runs, spare (empty) carriers, used pages)`, over every shard.
    #[cfg(test)]
    pub(crate) fn census(&self) -> (usize, usize, usize) {
        let (mut carriers, mut used) = (0, 0);
        for i in 0..self.shards.len() {
            let s = self.shard(i);
            // The length index lists every carrier once, under its longest free run; a shard
            // holds no empty carrier, and its free slots are exactly its `None` slots.
            let mut listed = 0;
            for (k, list) in s.by_longest.iter().enumerate() {
                assert_eq!(s.nonempty[k / 64] & (1 << (k % 64)) != 0, !list.is_empty());
                for (place, &slot) in list.iter().enumerate() {
                    let c = s.slots[slot as usize].as_ref().expect("a listed carrier");
                    assert_eq!((c.longest, c.place), (k, place));
                    listed += 1;
                }
            }
            let live: Vec<&Carrier> = s.slots.iter().flatten().collect();
            assert_eq!(listed, live.len());
            assert!(self.front != 0 || live.iter().all(|c| c.used_pages != 0));
            assert_eq!(s.free_slots.len(), s.slots.len() - live.len());
            carriers += live.len();
            used += live.iter().map(|c| c.used_pages).sum::<usize>();
        }
        (carriers, self.spare().0.len(), used)
    }
}

impl<S: PageSource> Drop for Carriers<S> {
    /// Unmaps the spare carriers. Carriers that still hold runs stay mapped: their runs'
    /// holders may outlive this value (the runtime's carriers are never dropped).
    fn drop(&mut self) {
        let spare = self.spare.get_mut().unwrap_or_else(|e| e.into_inner());
        for base in spare.0.drain(..) {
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
    /// Shards of the test carriers: the stress tests' threads allocate from shards by their
    /// index, so runs are freed into shards other than the freeing thread's.
    const SHARDS: usize = 3;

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
        (Carriers::new(source.clone(), SHARDS), source)
    }

    fn carriers() -> (Carriers<Arc<CountingSource>>, Arc<CountingSource>) {
        carriers_with(PAGE)
    }

    #[test]
    fn runs_are_page_rounded_first_fit_and_carriers_go_back_when_empty() {
        let (c, source) = carriers();
        let a = c.alloc(0, PAGE + 1).unwrap();
        assert_eq!(a.bytes, 2 * PAGE);
        let b = c.alloc(0, 32 << 10).unwrap();
        assert_eq!(
            b.ptr as usize,
            a.ptr as usize + 2 * PAGE,
            "first fit after `a`"
        );
        assert_eq!(c.census(), (1, 0, 2 + 8));
        unsafe { c.free(a) };
        let d = c.alloc(0, PAGE).unwrap();
        assert_eq!(d.ptr, a.ptr, "the lowest free page is reused");
        unsafe { c.free(d) };
        unsafe { c.free(b) };
        // The empty carrier is a spare: still mapped, no run in it.
        assert_eq!(c.census(), (0, 1, 0));
        assert_eq!(source.mapped.load(Ordering::Relaxed), CARRIER_BYTES);
        // Empty carriers past `SPARE_CARRIERS` are unmapped.
        let carriers = SPARE_CARRIERS + 2;
        let runs: Vec<Run> = (0..carriers * (CARRIER_BYTES / (64 << 10)))
            .map(|_| c.alloc(0, 64 << 10).unwrap())
            .collect();
        assert_eq!(c.census().0, carriers);
        for r in runs {
            unsafe { c.free(r) };
        }
        assert_eq!(c.census(), (0, SPARE_CARRIERS, 0));
        assert_eq!(
            source.mapped.load(Ordering::Relaxed),
            SPARE_CARRIERS * CARRIER_BYTES
        );
    }

    /// Best fit by carrier: a run goes to the carrier whose longest free run is the shortest
    /// that holds it, whatever the carriers' addresses.
    #[test]
    fn a_run_goes_to_the_carrier_whose_longest_free_run_fits_best() {
        let (c, _) = carriers();
        let quarter = CARRIER_BYTES / 4;
        let runs: Vec<Run> = (0..8).map(|_| c.alloc(0, quarter).unwrap()).collect();
        assert_eq!(c.census(), (2, 0, 2 * MAX_PAGES));
        let carrier = |r: &Run| r.ptr as usize & !(CARRIER_BYTES - 1);
        let (one, two) = (carrier(&runs[0]), carrier(&runs[4]));
        let mut kept = Vec::new();
        for (i, r) in runs.into_iter().enumerate() {
            // A 64-page hole in the first carrier, 128 pages in the second.
            if i == 1 || i == 4 || i == 5 {
                unsafe { c.free(r) };
            } else {
                kept.push(r);
            }
        }
        let small = c.alloc(0, 32 * PAGE).unwrap();
        assert_eq!(carrier(&small), one, "the 64-page hole fits best");
        let large = c.alloc(0, 100 * PAGE).unwrap();
        assert_eq!(
            carrier(&large),
            two,
            "only the 128-page hole holds 100 pages"
        );
        let rest = c.alloc(0, 32 * PAGE).unwrap();
        assert_eq!(
            carrier(&rest),
            one,
            "32 pages left in the first, 28 in the second"
        );
        assert_eq!(c.census().0, 2);
        for r in kept.into_iter().chain([small, large, rest]) {
            unsafe { c.free(r) };
        }
        assert_eq!(c.census(), (0, 2, 0));
    }

    /// A request no live carrier holds, one at a time: the carrier it maps leaves its shard for
    /// the shared pool between frees, and every later request, from any shard, takes that same
    /// carrier back: one map, however many pairs.
    #[test]
    fn an_emptied_carrier_goes_to_the_pool_and_any_shard_takes_it_back() {
        let (c, source) = carriers();
        let quarter = CARRIER_BYTES / 4;
        let live: Vec<Run> = (0..12).map(|_| c.alloc(0, quarter).unwrap()).collect();
        assert_eq!(c.census(), (3, 0, 3 * MAX_PAGES), "three full carriers");
        let maps = source.maps.load(Ordering::Relaxed);
        let carrier = |r: &Run| r.ptr as usize & !(CARRIER_BYTES - 1);
        let first = c.alloc(0, 16 * PAGE).unwrap();
        let home = carrier(&first);
        assert!(live.iter().all(|r| carrier(r) != home));
        unsafe { c.free(first) };
        assert_eq!(c.census(), (3, 1, 3 * MAX_PAGES), "empty, in the pool");
        for i in 0..if cfg!(miri) { 20 } else { 1000 } {
            let r = c.alloc(i % SHARDS, 16 * PAGE).unwrap();
            assert_eq!(carrier(&r), home, "the pool's carrier is taken back");
            assert_eq!(r.shard as usize, i % SHARDS);
            assert_eq!(c.census(), (4, 0, 3 * MAX_PAGES + 16));
            unsafe { c.free(r) };
            assert_eq!(c.census(), (3, 1, 3 * MAX_PAGES));
        }
        assert_eq!(source.maps.load(Ordering::Relaxed), maps + 1, "one map");
        for r in live {
            unsafe { c.free(r) };
        }
        assert_eq!(c.census(), (0, 4, 0));
    }

    /// Runs allocated in one shard and freed on threads that allocate in others: each free
    /// takes its run's shard, and an emptied carrier goes to the pool, not the freeing
    /// thread's shard.
    #[test]
    fn a_run_from_one_shard_freed_on_another_thread_goes_back_to_its_shard() {
        let (c, _) = carriers();
        let c = Arc::new(c);
        let runs: Vec<Run> = (0..64).map(|i| c.alloc(i % 2, 8 * PAGE).unwrap()).collect();
        assert!(runs.iter().all(|r| r.shard < 2));
        let (live, ..) = c.census();
        let freer = {
            let c = c.clone();
            std::thread::spawn(move || {
                for r in runs {
                    unsafe { c.free(r) };
                }
                // The freeing thread allocates from the last shard: none of the freed
                // carriers landed there.
                let r = c.alloc(SHARDS - 1, PAGE).unwrap();
                assert_eq!(r.shard as usize, SHARDS - 1);
                r
            })
        };
        let r = freer.join().unwrap();
        assert_eq!(c.census(), (1, live.min(SPARE_CARRIERS) - 1, 1));
        unsafe { c.free(r) };
        assert_eq!(c.census(), (0, live.min(SPARE_CARRIERS), 0));
    }

    /// A shard index past the last shard means the shared, last one.
    #[test]
    fn a_shard_past_the_last_is_the_shared_one() {
        let (c, _) = carriers();
        let r = c.alloc(usize::MAX, PAGE).unwrap();
        assert_eq!(r.shard as usize, SHARDS - 1);
        unsafe { c.free(r) };
    }

    #[test]
    fn single_blocks_have_their_own_mapping() {
        let (c, source) = carriers();
        let big = c.alloc(0, SINGLE_BLOCK_THRESHOLD).unwrap();
        assert_eq!(big.bytes, SINGLE_BLOCK_THRESHOLD);
        assert_eq!(c.census(), (0, 0, 0));
        assert_eq!(
            source.mapped.load(Ordering::Relaxed),
            SINGLE_BLOCK_THRESHOLD
        );
        unsafe { c.free(big) };
        assert_eq!(source.mapped.load(Ordering::Relaxed), 0);
        let below = c.alloc(0, SINGLE_BLOCK_THRESHOLD - PAGE).unwrap();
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
        let runs: Vec<Run> = (0..4 * per)
            .map(|_| c.alloc(0, 32 << 10).unwrap())
            .collect();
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
        let c = Carriers::new(source, SHARDS);
        assert_eq!(c.alloc(0, PAGE), None);
        assert_eq!(c.alloc(0, SINGLE_BLOCK_THRESHOLD), None);
        assert_eq!(c.census(), (0, 0, 0));
    }

    /// 16 KiB pages (AArch64 macOS): 64 pages per carrier, sizes rounded to 16 KiB.
    #[test]
    fn sixteen_kib_pages_round_and_fill_carriers_of_64_pages() {
        let page = 16 << 10;
        let (c, source) = carriers_with(page);
        let a = c.alloc(0, 1).unwrap();
        assert_eq!(a.bytes, page);
        let mut runs = vec![a];
        runs.extend((1..CARRIER_BYTES / page).map(|_| c.alloc(0, page).unwrap()));
        assert_eq!(c.census(), (1, 0, 64));
        let next = c.alloc(0, page + 1).unwrap();
        assert_eq!(next.bytes, 2 * page);
        assert_eq!(c.census(), (2, 0, 66));
        runs.push(next);
        for r in runs {
            unsafe { c.free(r) };
        }
        let spare = 2.min(SPARE_CARRIERS);
        assert_eq!(c.census(), (0, spare, 0));
        assert_eq!(source.mapped.load(Ordering::Relaxed), spare * CARRIER_BYTES);
    }

    #[test]
    #[should_panic(expected = "zero bytes")]
    fn a_zero_byte_run_panics() {
        let (c, _) = carriers();
        let _ = c.alloc(0, 0);
    }

    /// The word-at-a-time bitmap search agrees with a page-at-a-time one: first fit and the
    /// cached longest free run, over random marks and frees, for 256- and 64-page carriers.
    #[test]
    fn carrier_search_matches_a_page_by_page_scan() {
        fn naive(c: &Carrier, pages: usize, n: usize) -> (Option<usize>, usize) {
            let (mut first, mut longest, mut len) = (None, 0, 0);
            for i in 0..pages {
                if c.bit(i) {
                    len = 0;
                } else {
                    len += 1;
                    longest = longest.max(len);
                    if len == n && first.is_none() {
                        first = Some(i + 1 - n);
                    }
                }
            }
            (first, longest)
        }
        let mut x: u64 = 0x9e3779b97f4a7c15;
        let mut rnd = |m: usize| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x % m as u64) as usize
        };
        for pages in [MAX_PAGES, 64] {
            let mut c = Carrier::new(core::ptr::null_mut(), pages, 0);
            let mut live: Vec<(usize, usize)> = Vec::new();
            for _ in 0..if cfg!(miri) { 300 } else { 20_000 } {
                let any = rnd(4) == 0;
                let n = 1 + rnd(if any { pages } else { 16 });
                let (first, longest) = naive(&c, pages, n);
                assert_eq!(c.longest, longest);
                assert_eq!(c.find(n), first);
                if let (Some(at), true) = (first, rnd(3) != 0 || live.is_empty()) {
                    c.mark(at, n, true);
                    live.push((at, n));
                } else if !live.is_empty() {
                    let (at, n) = live.swap_remove(rnd(live.len()));
                    c.mark(at, n, false);
                }
                assert_eq!(c.used_pages, live.iter().map(|r| r.1).sum::<usize>());
            }
        }
    }

    /// Freeing a run twice panics before any bit changes; the carrier's other run is intact.
    #[test]
    fn a_run_freed_twice_panics() {
        let (c, source) = carriers();
        let a = c.alloc(0, PAGE).unwrap();
        let b = c.alloc(0, PAGE).unwrap();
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
                        let run = c.alloc(t, bytes).unwrap();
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
        let (live, spare, _) = c.census();
        assert!(live == 0 && (1..=SPARE_CARRIERS).contains(&spare));
        c
    }

    #[test]
    fn runs_freed_on_other_threads_keep_their_bytes_and_return_every_carrier() {
        let source = Arc::new(CountingSource::new(PAGE));
        let (threads, rounds) = if cfg!(miri) { (3, 30) } else { (8, 4000) };
        // Held while checking: dropping the carriers unmaps the spare.
        let _carriers = stress(
            Carriers::new(source.clone(), SHARDS),
            threads,
            rounds,
            !cfg!(miri),
            !cfg!(miri),
        );
        assert_eq!(
            source.mapped.load(Ordering::Relaxed),
            _carriers.census().1 * CARRIER_BYTES
        );
    }

    #[cfg(not(miri))]
    #[test]
    fn mapped_carriers_under_threads_keep_their_bytes_and_return_every_carrier() {
        stress(
            Carriers::new(crate::sys::memory::MmapSource::system(), 4),
            8,
            4000,
            true,
            true,
        );
    }

    #[cfg(not(miri))]
    #[test]
    fn mapped_runs_and_single_blocks_are_page_aligned_and_writable() {
        let c = Carriers::new(crate::sys::memory::MmapSource::system(), 1);
        let page = c.page;
        let small = c.alloc(0, page).unwrap();
        let big = c.alloc(0, SINGLE_BLOCK_THRESHOLD).unwrap();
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

/// Measurement (#1399 review P1-2), not a regression test: every carrier is fragmented
/// (one-page holes) except the highest-addressed 64 MiB, which have 16-page holes, so every
/// allocation of 2–16 pages passes every other carrier first, whatever order the kernel maps
/// in. Single thread: an allocation's time is the time it holds the carriers' lock. Run with
/// `LIVE_MIB=… cargo test --release -p beamrt --lib search_cost -- --ignored --nocapture`.
#[cfg(all(test, not(miri)))]
mod search_bench {
    use super::*;
    use std::time::Instant;

    #[test]
    #[ignore]
    fn search_cost_when_only_the_highest_carriers_fit() {
        let env = |k: &str, d: usize| {
            std::env::var(k)
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(d)
        };
        let (live_mib, ops) = (env("LIVE_MIB", 4096), env("OPS", 20_000));
        let c = Carriers::new(crate::sys::memory::MmapSource::system(), 1);
        let page = c.page();
        let mut runs: Vec<Run> = (0..(live_mib << 20) / page)
            .map(|_| c.alloc(0, page).unwrap())
            .collect();
        runs.sort_by_key(|r| r.ptr as usize);
        let split = runs.len() - (64 << 20) / page;
        let mut kept = Vec::new();
        for (i, r) in runs.into_iter().enumerate() {
            let free = if i >= split {
                ((i - split) / 16).is_multiple_of(2)
            } else {
                i % 8 == 7
            };
            if free {
                unsafe { c.free(r) };
            } else {
                kept.push(r);
            }
        }
        let carriers = c.census().0;
        let mut x: u64 = 0x9e3779b97f4a7c15;
        let mut window: Vec<Run> = Vec::with_capacity(384);
        let mut lat = Vec::with_capacity(ops);
        let t0 = Instant::now();
        for i in 0..ops {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let n = 2 + (x % 15) as usize;
            let a = Instant::now();
            let r = c.alloc(0, n * page).unwrap();
            lat.push(a.elapsed().as_nanos() as u64);
            if window.len() == 384 {
                let old = std::mem::replace(&mut window[i % 384], r);
                unsafe { c.free(old) };
            } else {
                window.push(r);
            }
        }
        let wall = t0.elapsed();
        lat.sort_unstable();
        let q = |f: f64| lat[((lat.len() - 1) as f64 * f) as usize];
        println!(
            "SEARCH live_mib={live_mib} carriers={carriers} after={} ops={ops} ops_per_s={:.0} alloc_ns p50={} p99={} max={} mean={}",
            c.census().0,
            ops as f64 / wall.as_secs_f64(),
            q(0.5),
            q(0.99),
            q(1.0),
            lat.iter().sum::<u64>() / ops as u64
        );
        for r in window.into_iter().chain(kept) {
            unsafe { c.free(r) };
        }
    }
}
