//! Cache-line isolation for global runtime state touched by every scheduler.
//!
//! A global written on a hot path (a GC statistic bumped by every minor GC) that shares a
//! cache line with a global read on another hot path (`nif::lookup`'s "any NIF loaded?"
//! flag, read by every dynamic / BIF call) makes every scheduler's read miss whenever any
//! other scheduler writes: false sharing. [`CachePadded`] gives a global a line pair of its
//! own (128 bytes: x86-64 adjacent-line prefetch and Apple M-series lines are 128 bytes);
//! [`StripedCounter`] spreads a counter written by every scheduler over per-thread stripes,
//! so writers never contend and readers (statistics, tests) sum the stripes.

use std::ops::Deref;
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};

/// `T` alone on its own 128-byte, 128-byte-aligned block.
#[repr(align(128))]
pub struct CachePadded<T>(pub T);

impl<T> CachePadded<T> {
    pub const fn new(v: T) -> Self {
        CachePadded(v)
    }
}

impl<T> Deref for CachePadded<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T {
        &self.0
    }
}

/// Number of stripes of a [`StripedCounter`]: threads beyond it share stripes (still
/// correct, only no longer contention-free).
pub const STRIPES: usize = 32;

static NEXT_STRIPE: CachePadded<AtomicUsize> = CachePadded::new(AtomicUsize::new(0));

thread_local! {
    static STRIPE: usize = NEXT_STRIPE.fetch_add(1, Ordering::Relaxed) % STRIPES;
}

/// This thread's stripe index.
#[inline]
pub fn stripe() -> usize {
    STRIPE.try_with(|s| *s).unwrap_or(0)
}

/// A counter written by many threads: one padded signed cell per stripe; the value is the
/// sum of all stripes (exact once the writers are done, a consistent-enough snapshot while
/// they run, like any relaxed counter).
pub struct StripedCounter {
    cells: [CachePadded<AtomicI64>; STRIPES],
}

impl Default for StripedCounter {
    fn default() -> Self {
        Self::new()
    }
}

impl StripedCounter {
    pub const fn new() -> Self {
        StripedCounter {
            cells: [const { CachePadded::new(AtomicI64::new(0)) }; STRIPES],
        }
    }
    /// Adds `n` (may be negative) on this thread's stripe.
    #[inline]
    pub fn add(&self, n: i64) {
        self.cells[stripe()].fetch_add(n, Ordering::Relaxed);
    }
    /// The total, clamped at 0 (as an unsigned count).
    pub fn load(&self, order: Ordering) -> u64 {
        let s: i64 = self.cells.iter().map(|c| c.load(order)).sum();
        s.max(0) as u64
    }
}
