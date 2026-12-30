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
    /// [`Self::add`] on a stripe looked up before, for several counters at once.
    #[inline]
    pub(crate) fn add_at(&self, stripe: usize, n: i64) {
        self.cells[stripe % STRIPES].fetch_add(n, Ordering::Relaxed);
    }
    /// The total, clamped at 0 (as an unsigned count).
    pub fn load(&self, order: Ordering) -> u64 {
        let s: i64 = self.cells.iter().map(|c| c.load(order)).sum();
        s.max(0) as u64
    }
}

/// Fast non-cryptographic hasher for internal runtime-generated monotonic integer IDs
/// (PIDs, port IDs, ETS tids, timer/monitor/resource refs, OS `RawFd`).
///
/// # Security boundary
/// NEVER use this hasher for attacker-controlled or user-supplied keys (`Term`, `Atom`,
/// `String`, byte slices, or ETS user keys) — those MUST keep `std::collections::HashMap`'s
/// randomized SipHash-1-3.
///
/// `ROT` rotates right past low shard-selector bits (`0` for unsharded tables, `5` for
/// 32-shard `PortTable`, `6` for 64-shard `ProcTable`) before Fibonacci multiplication and
/// upper-to-lower folding so same-shard IDs spread across both low-bit `hashbrown` bucket
/// indices and high-7-bit `h2` SIMD tags.
#[derive(Default)]
pub(crate) struct FastIdHasher<const ROT: u32 = 0>(u64);

impl<const ROT: u32> std::hash::Hasher for FastIdHasher<ROT> {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self
                .0
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .wrapping_add(u64::from(b));
        }
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        let h = i.rotate_right(ROT).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        self.0 = h ^ (h >> 32);
    }
    #[inline]
    fn write_i64(&mut self, i: i64) {
        self.write_u64(i as u64);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.write_u64(u64::from(i));
    }
    #[inline]
    fn write_i32(&mut self, i: i32) {
        self.write_u64(i as u32 as u64);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
}

mod sealed {
    pub trait FastIdKey {}
    impl FastIdKey for u64 {}
    impl FastIdKey for i64 {}
    impl FastIdKey for u32 {}
    impl FastIdKey for i32 {}
    impl FastIdKey for usize {}
}

/// Sealed marker trait for integer ID types hashed directly by [`FastIdHasher`].
/// Prevents composite keys or byte slices from silently falling back to byte-by-byte
/// `Hasher::write`.
pub(crate) trait FastIdKey: sealed::FastIdKey {}
impl<T: sealed::FastIdKey> FastIdKey for T {}

/// `HashMap` keyed by internal monotonic integer IDs using [`FastIdHasher`].
///
/// Wrapped as a transparent newtype so the [`FastIdKey`] bound is enforced at compile time.
#[repr(transparent)]
pub(crate) struct FastIdMap<K: FastIdKey, V, const ROT: u32 = 0>(
    std::collections::HashMap<K, V, std::hash::BuildHasherDefault<FastIdHasher<ROT>>>,
);

impl<K: FastIdKey, V, const ROT: u32> Default for FastIdMap<K, V, ROT> {
    #[inline]
    fn default() -> Self {
        Self(std::collections::HashMap::default())
    }
}

impl<K: FastIdKey, V, const ROT: u32> Deref for FastIdMap<K, V, ROT> {
    type Target =
        std::collections::HashMap<K, V, std::hash::BuildHasherDefault<FastIdHasher<ROT>>>;
    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<K: FastIdKey, V, const ROT: u32> std::ops::DerefMut for FastIdMap<K, V, ROT> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<K: FastIdKey, V, const ROT: u32> IntoIterator for FastIdMap<K, V, ROT> {
    type Item = (K, V);
    type IntoIter = std::collections::hash_map::IntoIter<K, V>;
    #[inline(always)]
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, K: FastIdKey, V, const ROT: u32> IntoIterator for &'a FastIdMap<K, V, ROT> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::collections::hash_map::Iter<'a, K, V>;
    #[inline(always)]
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a, K: FastIdKey, V, const ROT: u32> IntoIterator for &'a mut FastIdMap<K, V, ROT> {
    type Item = (&'a K, &'a mut V);
    type IntoIter = std::collections::hash_map::IterMut<'a, K, V>;
    #[inline(always)]
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::hash::{BuildHasher, BuildHasherDefault};

    #[test]
    fn fast_id_hasher_distributes_u64_and_i32_keys() {
        // Unsharded u64 and RawFd (i32) keys must produce identical hashes for the same
        // non-negative integer and spread across low-5-bit buckets and high-7-bit h2 tags.
        let bh0 = BuildHasherDefault::<FastIdHasher<0>>::default();
        let mut low_i32 = HashSet::new();
        let mut tag_i32 = HashSet::new();
        for fd in 0i32..64 {
            let h_i32 = bh0.hash_one(fd);
            let h_u64 = bh0.hash_one(fd as u64);
            assert_eq!(h_i32, h_u64, "write_i32 must delegate directly to write_u64");
            low_i32.insert(h_i32 & 63);
            tag_i32.insert(h_i32 >> 57);
        }
        assert!(low_i32.len() >= 32, "low_i32={}", low_i32.len());
        assert!(tag_i32.len() >= 32, "tag_i32={}", tag_i32.len());

        // Sharded 32-way (ROT = 5) and 64-way (ROT = 6) keys.
        let bh5 = BuildHasherDefault::<FastIdHasher<5>>::default();
        for shard in [0u64, 1, 17, 31] {
            let low: HashSet<u64> = (0..16u64).map(|k| bh5.hash_one(shard + k * 32) & 31).collect();
            let tag: HashSet<u64> = (0..16u64).map(|k| bh5.hash_one(shard + k * 32) >> 57).collect();
            assert!(low.len() >= 10, "ROT=5 shard={shard} low={}", low.len());
            assert!(tag.len() >= 14, "ROT=5 shard={shard} tag={}", tag.len());
        }
        let bh6 = BuildHasherDefault::<FastIdHasher<6>>::default();
        for shard in [0u64, 1, 7, 63] {
            let low: HashSet<u64> = (0..64u64).map(|k| bh6.hash_one(shard + k * 64) & 63).collect();
            let tag: HashSet<u64> = (0..64u64).map(|k| bh6.hash_one(shard + k * 64) >> 57).collect();
            assert!(low.len() >= 32, "ROT=6 shard={shard} low={}", low.len());
            assert!(tag.len() >= 32, "ROT=6 shard={shard} tag={}", tag.len());
        }
    }
}
