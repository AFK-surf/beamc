//! Maps: flat small maps (<= 32 keys, keys sorted in map-key order) and persistent HAMT
//! large maps. All payload words are terms so the GC scans maps like tuples.
//!
//! Layouts (`HDR_MAP`, `meta` is always a small integer `(x << 2) | kind`):
//! * flat (kind 0):       `[hdr][meta n<<2|0][k0..k(n-1)][v0..v(n-1)]` (both runtime and beamc literals)
//! * HAMT root (kind 2):  `[hdr][meta bitmap<<2|2][size][children...]`
//! * HAMT inner (kind 1): `[hdr][meta bitmap<<2|1][children...]`
//! * collision (kind 3):  `[hdr][meta n<<2|3][k0 v0 k1 v1 ...]`
//!
//! A HAMT child is either a cons `[K|V]` (leaf) or a boxed inner/collision node. Each
//! level consumes 5 bits of the 64-bit structural hash ([`crate::term::hash_term`]).

use crate::heap::{self, TermAlloc};
use crate::scope;
use crate::term::{self, header, Eterm};
use beamc_core::abi;
use beamc_core::abi_names::term_layout::{
    MAP_KIND_FLAT as KIND_FLAT, MAP_KIND_MASK, MAP_KIND_ROOT as KIND_ROOT, MAP_KIND_SHIFT,
    MAP_META, MAP_ROOT_SIZE,
};
use core::cmp::Ordering;

pub const FLAT_MAX: usize = 32;
const KIND_INNER: i64 = 1;
const KIND_COLL: i64 = 3;
const BITS: u32 = 5;
const MAX_DEPTH: u32 = 12;

/// `(kind, x)` of a map node. Both runtime maps and beamc literal flatmaps
/// (`encode::build_literals`) store `meta` as the canonical small integer `(x << 2) | kind`.
#[inline]
fn meta(m: Eterm) -> (i64, i64) {
    let v = m.word_term(MAP_META - 1).small_value();
    (v & MAP_KIND_MASK, v >> MAP_KIND_SHIFT)
}

/// The hash whose digits place a key in a HAMT map. Public for `examples/map_wf.rs` only.
#[doc(hidden)]
#[inline]
pub fn key_hash(k: Eterm) -> u64 {
    term::hash_term(k, 0x4D41_5053)
}

/// Exact multiplicities for non-moving terms (BIF traps or an owned match
/// specification). Store the full hash so growing the table never walks a
/// term again. No entry owns its term, so dropping the table needs no walk.
#[derive(Default)]
pub(crate) struct ExactCounts {
    table: hashbrown::HashTable<(u64, term::ExactKey, usize)>,
    #[cfg(test)]
    comparisons: usize,
}

impl ExactCounts {
    fn count(&mut self, hash: u64, key: Eterm) -> Option<&mut usize> {
        self.table.find_mut(hash, |&(stored, other, _)| {
            if stored != hash {
                return false;
            }
            #[cfg(test)]
            { self.comparisons += 1; }
            other == term::ExactKey(key)
        }).map(|entry| &mut entry.2)
    }

    /// Whether this is the first occurrence.
    pub(crate) fn add(&mut self, key: Eterm) -> Result<bool, term::Refused> {
        self.add_hashed(key_hash(key), key)
    }

    fn add_hashed(&mut self, hash: u64, key: Eterm) -> Result<bool, term::Refused> {
        if let Some(count) = self.count(hash, key) {
            *count += 1;
            return Ok(false);
        }
        if self.table.len() == self.table.capacity() {
            self.grow()?;
        }
        self.table.insert_unique(hash, (hash, term::ExactKey(key), 1), |entry| entry.0);
        Ok(true)
    }

    // No tombstones: hashbrown doubles a full allocation. One control byte
    // per bucket, plus at most one group of trailing control bytes.
    #[cold]
    fn grow(&mut self) -> Result<(), term::Refused> {
        let buckets = self.table.num_buckets().saturating_mul(2).max(4);
        let bytes = buckets.saturating_mul(size_of::<(u64, term::ExactKey, usize)>() + 1).saturating_add(16);
        if bytes > scope::WIDE_BYTES && !scope::has_room(bytes) {
            return Err(term::Refused);
        }
        self.table.try_reserve(1, |entry| entry.0).map_err(|_| term::Refused)
    }

    pub(crate) fn take(&mut self, key: Eterm) -> bool {
        if self.table.is_empty() {
            return false;
        }
        let Some(count) = self.count(key_hash(key), key) else { return false };
        if *count == 0 {
            return false;
        }
        *count -= 1;
        true
    }
}

pub fn empty<A: TermAlloc + ?Sized>(a: &mut A) -> Eterm {
    Eterm::make_boxed(alloc_flat(a, 0))
}

pub fn size(m: Eterm) -> usize {
    let (kind, x) = meta(m);
    match kind {
        KIND_FLAT => x as usize,
        KIND_ROOT => m.word_term(MAP_ROOT_SIZE - 1).small_value() as usize,
        _ => {
            let mut n = 0;
            for_each(m, &mut |_, _| n += 1);
            n
        }
    }
}

pub(crate) fn term_type(m: Eterm) -> &'static str {
    match meta(m).0 {
        KIND_FLAT => "flatmap",
        KIND_ROOT => "hashmap",
        _ => "hashmap_node",
    }
}

pub(crate) fn tuple_keys(p: &mut crate::process::Process, args: &[Eterm]) -> crate::bif::BifResult {
    let map = args[0];
    if !map.is_map() {
        return Err(crate::bif::Exc::error2(p, crate::atom!("badmap"), map));
    }
    if meta(map).0 != KIND_FLAT {
        return Err(crate::bif::Exc::badarg());
    }
    let keys: Vec<Eterm> = flat_keys(map).iter().copied().map(Eterm).collect();
    Ok(crate::heap::make_tuple(p, &keys))
}

pub(crate) fn hashmap_children(
    p: &mut crate::process::Process,
    args: &[Eterm],
) -> crate::bif::BifResult {
    let map = args[0];
    if !map.is_map() {
        return Err(crate::bif::Exc::error2(p, crate::atom!("badmap"), map));
    }
    let children = match meta(map).0 {
        KIND_ROOT => &map.payload()[2..],
        KIND_INNER => &map.payload()[1..],
        KIND_COLL => {
            let mut children = Eterm::NIL;
            for &[key, value] in map.payload()[1..].as_chunks::<2>().0 {
                let child = crate::heap::make_cons(p, Eterm(key), Eterm(value));
                children = crate::heap::make_cons(p, child, children);
            }
            return Ok(children);
        }
        _ => return Err(crate::bif::Exc::badarg()),
    };
    let mut list = Eterm::NIL;
    for &child in children {
        list = crate::heap::make_cons(p, Eterm(child), list);
    }
    Ok(list)
}

fn flat_keys(m: Eterm) -> &'static [u64] {
    let n = meta(m).1 as usize;
    &m.payload()[1..1 + n]
}
fn flat_vals(m: Eterm) -> &'static [u64] {
    let n = meta(m).1 as usize;
    &m.payload()[1 + n..1 + 2 * n]
}

/// Returns `(keys, vals)` slices if `m` is a flat map, or `None` if `m` is a HAMT map.
pub fn flat_parts(m: Eterm) -> Option<(&'static [u64], &'static [u64])> {
    if !m.is_map() {
        return None;
    }
    let (kind, _) = meta(m);
    if kind == KIND_FLAT {
        Some((flat_keys(m), flat_vals(m)))
    } else {
        None
    }
}

/// Runtime flatmaps are ordered. Verify simple keys in compiled literals,
/// which retain the order of the serialized entries.
pub(crate) fn has_ordered_flat_parts(m: Eterm) -> bool {
    let (kind, n) = meta(m);
    if kind != KIND_FLAT {
        return false;
    }
    n <= 1
        || !heap::is_literal(m.ptr_addr())
        || flat_keys(m).windows(2).all(|keys| {
            matches!(
                term::simple_key_order(Eterm(keys[0]), Eterm(keys[1])),
                Some(Ordering::Less)
            )
        })
}

/// Reads up to the first 8 bytes of `bytes` into a big-endian `u64` (zero-padded on the right).
/// Order-preserving prefix for lexicographical `&[u8]` comparison: `P(a) < P(b) => a < b`.
#[inline(always)]
fn read_prefix8(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    if len >= 8 {
        return u64::from_be_bytes(unsafe { ptr.cast::<[u8; 8]>().read_unaligned() });
    }
    let mut v = 0u64;
    let mut i = 0;
    if len >= 4 {
        v = (u32::from_be_bytes(unsafe { ptr.cast::<[u8; 4]>().read_unaligned() }) as u64) << 32;
        i = 4;
    }
    if len - i >= 2 {
        v |= (u16::from_be_bytes(unsafe { ptr.add(i).cast::<[u8; 2]>().read_unaligned() }) as u64)
            << (48 - i * 8);
        i += 2;
    }
    if i < len {
        v |= (unsafe { *ptr.add(i) } as u64) << (56 - i * 8);
    }
    v
}

#[cfg(test)]
fn cmp_bytes_prefix8(ap: u64, a: &[u8], bp: u64, b: &[u8]) -> Ordering {
    if ap != bp {
        return ap.cmp(&bp);
    }
    if a.len() > 8 && b.len() > 8 {
        a[8..].cmp(&b[8..])
    } else {
        a.len().cmp(&b.len())
    }
}

#[inline]
pub(crate) fn key_eq(a: Eterm, b: Eterm) -> bool {
    a.0 == b.0 || (!a.is_word_only_immed() && !b.is_word_only_immed() && term::eq_exact(a, b))
}

#[inline]
fn flat_key_index(keys: &[u64], k: Eterm) -> Option<usize> {
    if k.is_word_only_immed() {
        keys.iter().position(|&word| word == k.0)
    } else {
        flat_key_index_by_value(keys, k)
    }
}

#[cold]
#[inline(never)]
fn flat_key_index_by_value(keys: &[u64], k: Eterm) -> Option<usize> {
    scope::pass_wide(keys.len());
    if k.is_bitstring() {
        if let Some(kb) = crate::binary::as_bytes(k) {
            let k_len = kb.len();
            let k_prefix = read_prefix8(kb);
            return keys.iter().position(|&word| {
                if word == k.0 {
                    return true;
                }
                let term = Eterm(word);
                if !term.is_bitstring() {
                    return false;
                }
                let Some(b) = crate::binary::as_bytes(term) else {
                    return term::eq_exact(term, k);
                };
                b.len() == k_len && read_prefix8(b) == k_prefix && (k_len <= 8 || crate::binary::eq_bytes(&b[8..], &kb[8..]))
            });
        }
    }
    if keys.len() > scope::WIDE {
        return keys.iter().position(|&word| term::equal_again(Eterm(word), k, true));
    }
    keys.iter().position(|&word| key_eq(Eterm(word), k))
}

#[inline]
fn small_key_bounds(keys: &[u64]) -> bool {
    // In exact order, small integers occupy one interval between the negative
    // bignums and the positive bignums. An ordered map with two small endpoints
    // therefore consists entirely of small keys.
    keys.len() >= 16 && Eterm(keys[0]).is_small() && Eterm(keys[keys.len() - 1]).is_small()
}

#[inline]
fn ordered_small_key_index(keys: &[u64], k: Eterm) -> Option<usize> {
    // The signed tagged words have the same order as their small integer values.
    let word = k.0 as i64;
    let first = Eterm(keys[0]);
    if word < first.0 as i64 || word > keys[keys.len() - 1] as i64 {
        return None;
    }
    // The distance from the first key is the exact rank in a dense prefix.
    // Verify the word before using the estimate, so gaps fall back to binary search.
    let estimate = (k.small_value() - first.small_value()) as usize;
    if keys.get(estimate) == Some(&k.0) {
        return Some(estimate);
    }
    let index = keys.partition_point(|&key| (key as i64) < word);
    (keys.get(index) == Some(&k.0)).then_some(index)
}

#[inline]
pub(crate) fn flat_get(keys: &[u64], vals: &[u64], k: Eterm) -> Option<Eterm> {
    flat_key_index(keys, k).map(|i| Eterm(vals[i]))
}

pub fn get(m: Eterm, k: Eterm) -> Option<Eterm> {
    if let Some((keys, values)) = flat_parts(m) {
        if k.is_small() && small_key_bounds(keys) && !heap::is_literal(m.ptr_addr()) {
            return ordered_small_key_index(keys, k).map(|i| Eterm(values[i]));
        }
        return flat_get(keys, values, k);
    }
    hamt_get(m, k)
}

pub(crate) fn hamt_get(m: Eterm, k: Eterm) -> Option<Eterm> {
    let h = key_hash(k);
    let mut node = m;
    let mut level = 0u32;
    loop {
        let (kind, x) = meta(node);
        if kind == KIND_COLL {
            let p = &node.payload()[1..];
            for i in 0..x as usize {
                if key_eq(Eterm(p[2 * i]), k) {
                    return Some(Eterm(p[2 * i + 1]));
                }
            }
            return None;
        }
        let bitmap = x as u32;
        let idx = ((h >> (level * BITS)) & 31) as u32;
        if bitmap & (1 << idx) == 0 {
            return None;
        }
        let pos = (bitmap & ((1u32 << idx) - 1)).count_ones() as usize;
        let first = if kind == KIND_ROOT { 2 } else { 1 };
        let child = node.word_term(first + pos);
        if child.is_cons() {
            return if key_eq(child.head(), k) {
                Some(child.tail())
            } else {
                None
            };
        }
        node = child;
        level += 1;
    }
}

/// The entries or child nodes immediately contained in one map node.
#[derive(Clone, Copy)]
pub(crate) enum NodeEntries {
    Flat(&'static [u64], &'static [u64]),
    Collision(&'static [[u64; 2]]),
    Children(&'static [u64]),
}

#[inline]
pub(crate) fn node_entries(m: Eterm) -> NodeEntries {
    match meta(m).0 {
        KIND_FLAT => NodeEntries::Flat(flat_keys(m), flat_vals(m)),
        KIND_COLL => NodeEntries::Collision(m.payload()[1..].as_chunks::<2>().0),
        KIND_ROOT => NodeEntries::Children(&m.payload()[2..]),
        _ => NodeEntries::Children(&m.payload()[1..]),
    }
}

const PATH_BITS: u32 = BITS * MAX_DEPTH;
const PATH_DIGIT: u128 = (1 << BITS) - 1;

/// A bounded DFS cursor. Its portable position is an ordinal per branch and,
/// above those bits, an ordinal within a collision bucket.
pub(crate) struct HamtIter {
    branches: [(&'static [u64], usize); MAX_DEPTH as usize],
    depth: usize,
    collision: &'static [[u64; 2]],
    collision_index: usize,
    reverse: bool,
}

impl HamtIter {
    pub(crate) fn from_position(map: Eterm, position: u128, reverse: bool) -> Option<Self> {
        let mut cursor = Self {
            branches: [(&[], 0); MAX_DEPTH as usize],
            depth: 0,
            collision: &[],
            collision_index: 0,
            reverse,
        };
        let bucket_index = usize::try_from(position >> PATH_BITS).ok()?;
        cursor.descend(map, position & ((1 << PATH_BITS) - 1), bucket_index)?;
        Some(cursor)
    }

    fn descend(&mut self, mut node: Eterm, mut path: u128, bucket_index: usize) -> Option<()> {
        while !node.is_cons() {
            match node_entries(node) {
                NodeEntries::Children(children) => {
                    let index = (path & PATH_DIGIT) as usize;
                    node = Eterm(*entry_at(children, index, self.reverse)?);
                    *self.branches.get_mut(self.depth)? = (children, index);
                    self.depth += 1;
                    path >>= BITS;
                }
                NodeEntries::Collision(entries) => {
                    if path != 0 || bucket_index >= entries.len() {
                        return None;
                    }
                    self.collision = entries;
                    self.collision_index = bucket_index;
                    return Some(());
                }
                NodeEntries::Flat(..) => return None,
            }
        }
        (path == 0 && bucket_index == 0).then_some(())
    }

    fn advance_branch(&mut self) {
        while self.depth != 0 {
            let (children, index) = &mut self.branches[self.depth - 1];
            *index += 1;
            if let Some(&child) = entry_at(children, *index, self.reverse) {
                // A stored branch only contains valid children. Restart each
                // newly visited subtree at its first entry in this direction.
                let _ = self.descend(Eterm(child), 0, 0);
                return;
            }
            self.depth -= 1;
        }
    }

    pub(crate) fn position(&self) -> Option<u128> {
        if self.depth == 0 && self.collision.is_empty() {
            return None;
        }
        let mut path = 0;
        for &(_, index) in self.branches[..self.depth].iter().rev() {
            path = (path << BITS) | index as u128;
        }
        Some(path | (self.collision_index as u128) << PATH_BITS)
    }
}

impl Iterator for HamtIter {
    type Item = (Eterm, Eterm);

    fn next(&mut self) -> Option<Self::Item> {
        if !self.collision.is_empty() {
            let &[key, value] = entry_at(self.collision, self.collision_index, self.reverse)?;
            self.collision_index += 1;
            if self.collision_index == self.collision.len() {
                self.collision = &[];
                self.collision_index = 0;
                self.advance_branch();
            }
            return Some((Eterm(key), Eterm(value)));
        }
        let &(children, index) = self.branches.get(self.depth.checked_sub(1)?)?;
        let leaf = Eterm(*entry_at(children, index, self.reverse)?);
        let pair = (leaf.head(), leaf.tail());
        self.advance_branch();
        Some(pair)
    }
}

#[inline]
fn entry_at<T>(entries: &[T], index: usize, reverse: bool) -> Option<&T> {
    if reverse {
        entries.iter().rev().nth(index)
    } else {
        entries.get(index)
    }
}

/// The same traversal order as `for_each`, with a cursor that can be
/// stored across a trap while the caller's heap is fixed.
pub(crate) enum Entries {
    Flat(core::iter::Zip<core::slice::Iter<'static, u64>, core::slice::Iter<'static, u64>>),
    Hamt(Box<HamtIter>),
    Empty,
}

impl Entries {
    pub(crate) fn new(map: Eterm) -> Self {
        if let Some((keys, values)) = flat_parts(map) {
            Self::Flat(keys.iter().zip(values))
        } else if map.is_map() {
            HamtIter::from_position(map, 0, false)
                .map_or(Self::Empty, |entries| Self::Hamt(Box::new(entries)))
        } else {
            Self::Empty
        }
    }
}

impl Iterator for Entries {
    type Item = (Eterm, Eterm);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Flat(pairs) => pairs
                .next()
                .map(|(&key, &value)| (Eterm(key), Eterm(value))),
            Self::Hamt(entries) => entries.next(),
            Self::Empty => None,
        }
    }
}

pub fn for_each(m: Eterm, f: &mut dyn FnMut(Eterm, Eterm)) {
    match node_entries(m) {
        NodeEntries::Flat(keys, values) => {
            for (&k, &v) in keys.iter().zip(values) {
                f(Eterm(k), Eterm(v));
            }
        }
        NodeEntries::Collision(entries) => {
            for &[k, v] in entries {
                f(Eterm(k), Eterm(v));
            }
        }
        NodeEntries::Children(children) => {
            for &c in children {
                let c = Eterm(c);
                if c.is_cons() {
                    f(c.head(), c.tail());
                } else {
                    for_each(c, f);
                }
            }
        }
    }
}

/// All of `m`; nothing where the scope has no room for it, which then ends.
pub(crate) fn entries(m: Eterm) -> Vec<(Eterm, Eterm)> {
    let mut v = Vec::new();
    if scope::grow(&mut v, size(m)) {
        for_each(m, &mut |k, val| v.push((k, val)));
    }
    v
}

/// Entries sorted in map-key order.
pub fn sorted_entries(m: Eterm) -> Vec<(Eterm, Eterm)> {
    let mut v = entries(m);
    if !has_ordered_flat_parts(m) {
        term::sort_map_entries(&mut v);
    }
    v
}

/// Whether the keys of `m` are in order, or it is no flat map. Unlike [`has_ordered_flat_parts`] this
/// compares keys of any kind.
pub(crate) fn flat_keys_in_order(m: Eterm) -> bool {
    flat_parts(m).is_none_or(|(keys, _)| {
        keys.windows(2).all(|pair| term::cmp_exact(Eterm(pair[0]), Eterm(pair[1])) == Ordering::Less)
    })
}

/// A runtime copy of `m`, its keys put in order, when `m` is a compiled literal flat map whose keys
/// are not known to be: every flat map outside the literal area has to be ordered
/// ([`has_ordered_flat_parts`]). `None` for any other term, which can be copied word by word.
pub(crate) fn order_literal<A: TermAlloc + ?Sized>(a: &mut A, m: Eterm) -> Option<Eterm> {
    let unordered = flat_parts(m).is_some() && !has_ordered_flat_parts(m);
    unordered.then(|| make_flat(a, &sorted_entries(m)))
}

fn alloc_flat(a: &mut (impl TermAlloc + ?Sized), n: usize) -> *mut u64 {
    let p = a.alloc_words(2 + 2 * n);
    unsafe {
        *p = header(abi::HDR_MAP, 1 + 2 * n);
        *p.add(MAP_META) = Eterm::small((n as i64) << MAP_KIND_SHIFT | KIND_FLAT).0;
    }
    p
}

fn make_flat<A: TermAlloc + ?Sized>(a: &mut A, entries: &[(Eterm, Eterm)]) -> Eterm {
    make_flat_from(a, entries.iter().copied())
}

/// A flat map of any size with `entries` in the order given, in registered literal storage, as the
/// compiler emits a literal map. Registration is permanent, so the storage is leaked.
#[cfg(test)]
pub(crate) fn leak_literal_flat<A: TermAlloc + ?Sized>(a: &mut A, entries: &[(Eterm, Eterm)]) -> Eterm {
    let map = make_flat(a, entries);
    let words = unsafe { core::slice::from_raw_parts(map.boxed_ptr(), map.payload().len() + 1) };
    let storage = Box::leak(words.to_vec().into_boxed_slice());
    heap::register_literal_area(storage.as_ptr() as usize, core::mem::size_of_val(storage));
    Eterm::make_boxed(storage.as_ptr())
}

fn make_flat_from<A: TermAlloc + ?Sized>(
    a: &mut A,
    entries: impl ExactSizeIterator<Item = (Eterm, Eterm)>,
) -> Eterm {
    let n = entries.len();
    let p = alloc_flat(a, n);
    for (i, entry) in entries.enumerate() {
        unsafe { write_flat_entry(p, n, i, entry) };
    }
    Eterm::make_boxed(p)
}

/// Writes entry `i < n` into a flat map allocated for `n` entries.
#[inline]
unsafe fn write_flat_entry(map: *mut u64, n: usize, i: usize, (k, v): (Eterm, Eterm)) {
    unsafe {
        *map.add(2 + i) = k.0;
        *map.add(2 + n + i) = v.0;
    }
}

/// Fast map-key comparator for common flat-map key types (small ints, byte-aligned binaries,
/// atoms) before falling back to `term::cmp_exact`.
#[inline]
fn cmp_flat_key(a: Eterm, b: Eterm) -> Ordering {
    if a.0 == b.0 {
        return Ordering::Equal;
    }
    if a.is_small() && b.is_small() {
        return (a.0 as i64).cmp(&(b.0 as i64));
    }
    if a.is_bitstring() && b.is_bitstring() {
        if let (Some(ab), Some(bb)) = (crate::binary::as_bytes(a), crate::binary::as_bytes(b)) {
            return crate::binary::cmp_bytes(ab, bb);
        }
    }
    term::cmp_exact(a, b)
}

/// Non-generic two-pointer merge of two already-ordered flat maps into `out` (right wins on
/// duplicate keys). Returns `None` if the merged entry count exceeds `FLAT_MAX`.
fn merge_ordered_flat_pairs(
    lk: &[u64],
    lv: &[u64],
    rk: &[u64],
    rv: &[u64],
    out: &mut [core::mem::MaybeUninit<(Eterm, Eterm)>; FLAT_MAX],
) -> Option<usize> {
    assert!(lk.len() == lv.len() && rk.len() == rv.len());
    let (mut i, mut j, mut n) = (0usize, 0usize, 0usize);
    while i < lk.len() && j < rk.len() {
        if n == FLAT_MAX {
            return None;
        }
        // SAFETY: `i < lk.len() == lv.len()`, `j < rk.len() == rv.len()`, and `n < FLAT_MAX`.
        let kl = Eterm(unsafe { *lk.get_unchecked(i) });
        let kr = Eterm(unsafe { *rk.get_unchecked(j) });
        let entry = match cmp_flat_key(kl, kr) {
            Ordering::Less => {
                let v = Eterm(unsafe { *lv.get_unchecked(i) });
                i += 1;
                (kl, v)
            }
            Ordering::Greater => {
                let v = Eterm(unsafe { *rv.get_unchecked(j) });
                j += 1;
                (kr, v)
            }
            Ordering::Equal => {
                let v = Eterm(unsafe { *rv.get_unchecked(j) });
                i += 1;
                j += 1;
                (kr, v)
            }
        };
        unsafe { out.get_unchecked_mut(n).write(entry) };
        n += 1;
    }
    let rem_l = lk.len() - i;
    if rem_l > 0 {
        if n + rem_l > FLAT_MAX {
            return None;
        }
        for idx in i..lk.len() {
            unsafe {
                out.get_unchecked_mut(n)
                    .write((Eterm(*lk.get_unchecked(idx)), Eterm(*lv.get_unchecked(idx))));
            }
            n += 1;
        }
    }
    let rem_r = rk.len() - j;
    if rem_r > 0 {
        if n + rem_r > FLAT_MAX {
            return None;
        }
        for idx in j..rk.len() {
            unsafe {
                out.get_unchecked_mut(n)
                    .write((Eterm(*rk.get_unchecked(idx)), Eterm(*rv.get_unchecked(idx))));
            }
            n += 1;
        }
    }
    Some(n)
}

/// Merges two already-ordered flat maps in linear time without sorting (right wins on duplicates).
/// Returns `None` if the merged map exceeds `FLAT_MAX` keys.
pub(crate) fn merge_ordered_flat(
    a: &mut crate::process::Process,
    lk: &[u64],
    lv: &[u64],
    rk: &[u64],
    rv: &[u64],
) -> Option<Eterm> {
    let mut out = [core::mem::MaybeUninit::<(Eterm, Eterm)>::uninit(); FLAT_MAX];
    let n = merge_ordered_flat_pairs(lk, lv, rk, rv, &mut out)?;
    // SAFETY: `merge_ordered_flat_pairs` initialized `out[..n]`.
    let entries = unsafe { core::slice::from_raw_parts(out.as_ptr().cast(), n) };
    Some(make_flat(a, entries))
}

/// Builds a map from pairs (later duplicates win).
pub fn from_pairs<A: TermAlloc + ?Sized>(a: &mut A, pairs: &[(Eterm, Eterm)]) -> Eterm {
    if pairs.len() < 2 {
        return make_flat(a, pairs);
    }
    if pairs.len() == 2 {
        return match cmp_flat_key(pairs[0].0, pairs[1].0) {
            Ordering::Less => make_flat(a, pairs),
            Ordering::Greater => make_flat(a, &[pairs[1], pairs[0]]),
            Ordering::Equal => make_flat(a, &[pairs[1]]),
        };
    }
    if pairs.len() <= FLAT_MAX {
        let mut out = [0u8; FLAT_MAX];
        let kept = sort_flat_pairs_indices(pairs, &mut out);
        return make_flat_from(a, out[..kept].iter().map(|&idx| pairs[idx as usize]));
    }
    let Ok(mut sorted) = scope::gather(pairs.iter().copied()) else {
        // The scope ends: it does not matter what map there is.
        return make_flat(a, &[]);
    };
    term::sort_pairs_by_key_exact(&mut sorted);
    // The sort is stable, so equal keys stay in insertion order; keep the last of each run.
    sorted.dedup_by(|next, kept| {
        let same = term::equal_again(next.0, kept.0, true);
        if same {
            *kept = *next;
        }
        same
    });
    if sorted.len() <= FLAT_MAX {
        make_flat(a, &sorted)
    } else {
        promote_flat(a, sorted.into_iter())
    }
}

/// Builds a canonical map from key-value pairs, returning `None` if any two keys are
/// identical under exact equality (`=:=`). Avoids heap allocations for flat maps (`<= FLAT_MAX`)
/// and performs a single sort across all sizes.
pub fn from_pairs_unique<A: TermAlloc + ?Sized>(a: &mut A, pairs: &[(Eterm, Eterm)]) -> Option<Eterm> {
    if pairs.len() < 2 {
        return Some(make_flat(a, pairs));
    }
    if pairs.len() == 2 {
        return match cmp_flat_key(pairs[0].0, pairs[1].0) {
            Ordering::Less => Some(make_flat(a, pairs)),
            Ordering::Greater => Some(make_flat(a, &[pairs[1], pairs[0]])),
            Ordering::Equal => None,
        };
    }
    if pairs.len() <= FLAT_MAX {
        let mut out = [0u8; FLAT_MAX];
        let kept = sort_flat_pairs_indices(pairs, &mut out);
        if kept != pairs.len() {
            return None;
        }
        return Some(make_flat_from(
            a,
            out[..kept].iter().map(|&idx| pairs[idx as usize]),
        ));
    }
    let mut sorted = scope::gather(pairs.iter().copied()).ok()?;
    term::sort_pairs_by_key_exact(&mut sorted);
    let unique = !sorted.windows(2).any(|w| term::equal_again(w[0].0, w[1].0, true));
    unique.then(|| promote_flat(a, sorted.into_iter()))
}

#[derive(Clone, Copy)]
struct BinKeyEntry {
    prefix: u64,
    len: u32,
    idx: u32,
}

#[cold]
fn cmp_bin_tail(pairs: &[(Eterm, Eterm)], a_idx: u32, b_idx: u32) -> Ordering {
    let a = crate::binary::as_bytes(pairs[a_idx as usize].0).unwrap_or(&[]);
    let b = crate::binary::as_bytes(pairs[b_idx as usize].0).unwrap_or(&[]);
    crate::binary::cmp_bytes(&a[8..], &b[8..])
}

#[cold]
fn cmp_atom_tail(pairs: &[(Eterm, Eterm)], a_idx: u32, b_idx: u32) -> Ordering {
    let ka = pairs[a_idx as usize].0;
    let kb = pairs[b_idx as usize].0;
    if ka.0 == kb.0 {
        return Ordering::Equal;
    }
    let a = crate::atom::name(ka.atom_id()).unwrap_or("").as_bytes();
    let b = crate::atom::name(kb.atom_id()).unwrap_or("").as_bytes();
    a[8..].cmp(&b[8..])
}

/// Fast 8-byte big-endian prefix for word-padded `HDR_HEAP_BIN` (zero branches for `len >= 8`,
/// single shift-mask for `1..=7`, never reads past the allocated word).
#[inline(always)]
fn read_heap_bin_prefix8(t: Eterm, len: usize) -> u64 {
    if len == 0 {
        return 0;
    }
    let raw = u64::from_be(t.word(1));
    if len >= 8 {
        raw
    } else {
        raw & (!0u64 << ((8 - len) * 8))
    }
}

/// Inserts `item` into the strictly sorted `sorted[..*kept]` slice (later duplicates win).
/// Uses a manual backward shift instead of `copy_within` to avoid libc `memmove` calls on
/// small flat maps (`<= FLAT_MAX` entries).
#[inline(always)]
fn insert_sorted_dedup<T: Copy>(
    sorted: &mut [core::mem::MaybeUninit<T>; FLAT_MAX],
    kept: &mut usize,
    item: T,
    mut cmp: impl FnMut(&T, &T) -> Ordering,
) {
    let n = *kept;
    if n == 0 {
        sorted[0].write(item);
        *kept = 1;
        return;
    }
    // SAFETY: `sorted[..n]` is initialized.
    let last = unsafe { sorted[n - 1].assume_init_ref() };
    match cmp(&item, last) {
        Ordering::Greater => {
            sorted[n].write(item);
            *kept = n + 1;
        }
        Ordering::Equal => {
            sorted[n - 1].write(item);
        }
        Ordering::Less => {
            let mut pos = n - 1;
            while pos > 0 {
                let prev = unsafe { sorted[pos - 1].assume_init_ref() };
                match cmp(&item, prev) {
                    Ordering::Greater => break,
                    Ordering::Equal => {
                        sorted[pos - 1].write(item);
                        return;
                    }
                    Ordering::Less => pos -= 1,
                }
            }
            let mut j = n;
            while j > pos {
                sorted[j] = sorted[j - 1];
                j -= 1;
            }
            sorted[pos].write(item);
            *kept = n + 1;
        }
    }
}

/// Non-generic flat-map key sorter & deduplicator (`2 <= pairs.len() <= FLAT_MAX`).
/// Writes deduplicated indices into `out[..kept]` in strict Erlang map-key order.
fn sort_flat_pairs_indices(pairs: &[(Eterm, Eterm)], out: &mut [u8; FLAT_MAX]) -> usize {
    let first_key = pairs[0].0;
    if first_key.is_bitstring() {
        let mut sorted = [core::mem::MaybeUninit::<BinKeyEntry>::uninit(); FLAT_MAX];
        let mut kept = 0usize;
        let mut all_aligned = true;
        for (i, &pair) in pairs.iter().enumerate() {
            let k = pair.0;
            let entry = if k.is_boxed() && k.subtag() == abi::HDR_HEAP_BIN {
                let bits = k.word(0);
                if bits & 7 == 0 {
                    u32::try_from(bits >> 3).ok().map(|len| BinKeyEntry {
                        prefix: read_heap_bin_prefix8(k, len as usize),
                        len,
                        idx: i as u32,
                    })
                } else {
                    None
                }
            } else if let Some(bytes) = crate::binary::as_bytes(k) {
                u32::try_from(bytes.len()).ok().map(|len| BinKeyEntry {
                    prefix: read_prefix8(bytes),
                    len,
                    idx: i as u32,
                })
            } else {
                None
            };
            if let Some(entry) = entry {
                insert_sorted_dedup(&mut sorted, &mut kept, entry, |l, r| {
                    if l.prefix != r.prefix {
                        l.prefix.cmp(&r.prefix)
                    } else if l.len <= 8 || r.len <= 8 {
                        l.len.cmp(&r.len)
                    } else {
                        cmp_bin_tail(pairs, l.idx, r.idx)
                    }
                });
                continue;
            }
            all_aligned = false;
            break;
        }
        if all_aligned {
            for (slot, item) in out[..kept].iter_mut().zip(&sorted[..kept]) {
                *slot = unsafe { item.assume_init_ref().idx as u8 };
            }
            return kept;
        }
    } else if first_key.is_atom() {
        let mut sorted = [core::mem::MaybeUninit::<BinKeyEntry>::uninit(); FLAT_MAX];
        let mut kept = 0usize;
        let mut all_atom = true;
        for (i, &pair) in pairs.iter().enumerate() {
            if pair.0.is_atom() {
                let name = crate::atom::name(pair.0.atom_id())
                    .unwrap_or("")
                    .as_bytes();
                let entry = BinKeyEntry {
                    prefix: read_prefix8(name),
                    len: name.len() as u32,
                    idx: i as u32,
                };
                insert_sorted_dedup(&mut sorted, &mut kept, entry, |l, r| {
                    if l.prefix != r.prefix {
                        l.prefix.cmp(&r.prefix)
                    } else if l.len <= 8 || r.len <= 8 {
                        l.len.cmp(&r.len)
                    } else {
                        cmp_atom_tail(pairs, l.idx, r.idx)
                    }
                });
                continue;
            }
            all_atom = false;
            break;
        }
        if all_atom {
            for (slot, item) in out[..kept].iter_mut().zip(&sorted[..kept]) {
                *slot = unsafe { item.assume_init_ref().idx as u8 };
            }
            return kept;
        }
    } else if first_key.is_small() {
        let mut sorted = [core::mem::MaybeUninit::<(i64, u32)>::uninit(); FLAT_MAX];
        let mut kept = 0usize;
        let mut all_small = true;
        for (i, &pair) in pairs.iter().enumerate() {
            if pair.0.is_small() {
                insert_sorted_dedup(&mut sorted, &mut kept, (pair.0.0 as i64, i as u32), |l, r| {
                    l.0.cmp(&r.0)
                });
                continue;
            }
            all_small = false;
            break;
        }
        if all_small {
            for (slot, item) in out[..kept].iter_mut().zip(&sorted[..kept]) {
                *slot = unsafe { item.assume_init_ref().1 as u8 };
            }
            return kept;
        }
    }
    let mut sorted = [core::mem::MaybeUninit::<(Eterm, u32)>::uninit(); FLAT_MAX];
    let mut kept = 0usize;
    for (i, &pair) in pairs.iter().enumerate() {
        insert_sorted_dedup(&mut sorted, &mut kept, (pair.0, i as u32), |l, r| {
            term::cmp_exact(l.0, r.0)
        });
    }
    for (slot, item) in out[..kept].iter_mut().zip(&sorted[..kept]) {
        *slot = unsafe { item.assume_init_ref().1 as u8 };
    }
    kept
}

/// Applies a map update in operand order. Exact updates return the first missing key.
pub(crate) fn put_many<A: TermAlloc + ?Sized>(
    a: &mut A,
    m: Eterm,
    pairs: &[(Eterm, Eterm)],
    exact: bool,
) -> Result<Eterm, Eterm> {
    if pairs.is_empty() {
        return Ok(m);
    }
    if let [(key, value)] = pairs {
        if !exact {
            return Ok(put(a, m, *key, *value));
        }
    }
    let Some((keys, values)) = flat_parts(m) else {
        let mut result = m;
        for &(key, value) in pairs {
            if exact && meta(result).0 == KIND_ROOT {
                result = hamt_update(a, result, key, value, key_hash(key), true).ok_or(key)?;
                continue;
            }
            if exact && get(result, key).is_none() {
                return Err(key);
            }
            result = put(a, result, key, value);
        }
        return Ok(result);
    };
    if keys.is_empty() {
        return if exact {
            Err(pairs[0].0)
        } else {
            Ok(from_pairs(a, pairs))
        };
    }
    if let [(key, value)] = pairs {
        let index = flat_key_index(keys, *key).ok_or(*key)?;
        if has_ordered_flat_parts(m) {
            return Ok(if values[index] == value.0 {
                m
            } else {
                replace_flat(a, m, keys.len(), core::iter::once((index, *value)))
            });
        }
    }
    if keys.len() > FLAT_MAX {
        return put_many_large_flat(a, m, pairs, exact);
    }

    let ordered = has_ordered_flat_parts(m);
    let small_keys = ordered && small_key_bounds(keys);
    let key_index = |key: Eterm| {
        if small_keys && key.is_small() {
            ordered_small_key_index(keys, key)
        } else {
            flat_key_index(keys, key)
        }
    };
    let mut replacements = [core::mem::MaybeUninit::uninit(); FLAT_MAX];
    let mut changed = 0u32;
    let mut added = [core::mem::MaybeUninit::uninit(); FLAT_MAX];
    let mut nadded = 0;
    for (pos, &(key, value)) in pairs.iter().enumerate() {
        if let Some(index) = key_index(key) {
            let bit = 1 << index;
            if values[index] == value.0 {
                changed &= !bit;
            } else {
                replacements[index].write(value);
                changed |= bit;
            }
            continue;
        }
        if exact {
            return Err(key);
        }
        // SAFETY: additions are written before nadded advances. The slice only covers
        // that initialized prefix, including earlier duplicate operands.
        let added_prefix: &mut [(Eterm, Eterm)] =
            unsafe { core::slice::from_raw_parts_mut(added.as_mut_ptr().cast(), nadded) };
        if let Some(entry) = added_prefix.iter_mut().find(|entry| key_eq(entry.0, key)) {
            entry.1 = value;
        } else if keys.len() + nadded == FLAT_MAX {
            let entries = updated_pairs(keys, values, &replacements, changed)
                .chain(added_prefix.iter().copied())
                .chain(core::iter::once((key, value)));
            let mut result = promote_flat(a, entries);
            for &(key, value) in &pairs[pos + 1..] {
                result = put(a, result, key, value);
            }
            return Ok(result);
        } else {
            added[nadded].write((key, value));
            nadded += 1;
        }
    }

    if ordered && nadded == 0 {
        if changed == 0 {
            return Ok(m);
        }
        let edits = core::iter::from_fn(|| {
            if changed == 0 {
                return None;
            }
            let index = changed.trailing_zeros() as usize;
            changed &= changed - 1;
            // SAFETY: the bit was set only after writing this replacement.
            Some((index, unsafe { replacements[index].assume_init() }))
        });
        return Ok(replace_flat(a, m, keys.len(), edits));
    }

    // SAFETY: the slice only covers the nadded initialized insertions.
    let added = unsafe { core::slice::from_raw_parts(added.as_ptr().cast(), nadded) };
    let updated = updated_pairs(keys, values, &replacements, changed);
    if ordered {
        return Ok(merge_flat(a, keys, updated, added));
    }

    let mut entries = [core::mem::MaybeUninit::uninit(); FLAT_MAX];
    let n = keys.len() + nadded;
    for (slot, entry) in entries.iter_mut().zip(updated.chain(added.iter().copied())) {
        slot.write(entry);
    }
    // SAFETY: the iterators supplied keys.len() + nadded entries, all written above.
    let entries: &mut [(Eterm, Eterm)] =
        unsafe { core::slice::from_raw_parts_mut(entries.as_mut_ptr().cast(), n) };
    term::sort_pairs_by_key_exact(entries);
    Ok(make_flat(a, entries))
}

/// Merges newly inserted entries with the existing sorted keys directly in the result.
fn merge_flat(
    a: &mut (impl TermAlloc + ?Sized),
    mut keys: &[u64],
    mut old: impl ExactSizeIterator<Item = (Eterm, Eterm)>,
    added: &[(Eterm, Eterm)],
) -> Eterm {
    let mut order = [0u8; FLAT_MAX];
    let kept = if added.len() > 1 {
        sort_flat_pairs_indices(added, &mut order)
    } else {
        added.len()
    };
    let n = old.len() + kept;
    let p = alloc_flat(a, n);
    let mut index = 0;
    let mut write = |entry| {
        // The two input sequences provide exactly n entries.
        unsafe { write_flat_entry(p, n, index, entry) };
        index += 1;
    };
    for &added_index in &order[..kept] {
        let new = added[added_index as usize];
        let goes_before = |&key: &u64| term::cmp_exact(Eterm(key), new.0) != Ordering::Greater;
        let prefix = if keys.last().is_some_and(goes_before) {
            keys.len()
        } else {
            keys.partition_point(goes_before)
        };
        for entry in old.by_ref().take(prefix) {
            write(entry);
        }
        keys = &keys[prefix..];
        write(new);
    }
    for entry in old {
        write(entry);
    }
    Eterm::make_boxed(p)
}

fn updated_pairs<'a>(
    keys: &'a [u64],
    values: &'a [u64],
    replacements: &'a [core::mem::MaybeUninit<Eterm>; FLAT_MAX],
    changed: u32,
) -> impl ExactSizeIterator<Item = (Eterm, Eterm)> + 'a {
    keys.iter()
        .zip(values)
        .enumerate()
        .map(move |(index, (&key, &value))| {
            let value = if changed & (1 << index) != 0 {
                // SAFETY: the bit was set only after writing this replacement.
                unsafe { replacements[index].assume_init() }
            } else {
                Eterm(value)
            };
            (Eterm(key), value)
        })
}

fn replace_flat(
    a: &mut (impl TermAlloc + ?Sized),
    m: Eterm,
    n: usize,
    edits: impl Iterator<Item = (usize, Eterm)>,
) -> Eterm {
    let p = a.alloc_words(2 + 2 * n);
    unsafe {
        std::ptr::copy_nonoverlapping(m.boxed_ptr(), p, 2 + 2 * n);
        for (index, value) in edits {
            *p.add(2 + n + index) = value.0;
        }
    }
    Eterm::make_boxed(p)
}

/// A compiled flat literal can hold more than the runtime's small-map limit.
#[cold]
fn put_many_large_flat<A: TermAlloc + ?Sized>(
    a: &mut A,
    m: Eterm,
    pairs: &[(Eterm, Eterm)],
    exact: bool,
) -> Result<Eterm, Eterm> {
    let n = size(m);
    let mut entries = entries(m);
    if entries.len() < n || !scope::pass_wide(n.saturating_mul(pairs.len())) {
        return Ok(m);
    }
    for &(key, value) in pairs {
        if let Some(entry) = entries.iter_mut().find(|entry| term::equal_again(entry.0, key, true)) {
            entry.1 = value;
        } else if exact {
            return Err(key);
        } else {
            scope::keep(&mut entries, (key, value));
        }
    }
    if entries.len() > n {
        Ok(promote_flat(a, entries.into_iter()))
    } else {
        if !has_ordered_flat_parts(m) {
            term::sort_map_entries(&mut entries);
        }
        Ok(make_flat(a, &entries))
    }
}

fn promote_flat(
    a: &mut (impl TermAlloc + ?Sized),
    entries: impl Iterator<Item = (Eterm, Eterm)>,
) -> Eterm {
    // The update already resolved duplicate keys by flatmap lookup semantics.
    let entries = scope::gather(entries.map(|(key, value)| (key_hash(key), key, value)));
    // (To sort them takes as much again.)
    let roomy = |n| n <= scope::WIDE || scope::has_room_for::<(u64, Eterm, Eterm)>(n);
    match entries {
        Ok(mut entries) if roomy(entries.len()) => build_hamt(a, &mut entries, 0, true),
        // The scope ends: it does not matter what map there is.
        _ => make_flat(a, &[]),
    }
}

/// Sorts HAMT entries by their hash slot at `level`, stable (outside the generic
/// `build_hamt`, so every allocator shares one instance of the sort).
#[inline(never)]
fn sort_by_hash_slot(entries: &mut [(u64, Eterm, Eterm)], level: u32) {
    entries.sort_by_key(|e| (e.0 >> (level * BITS)) & 31);
}

fn build_hamt<A: TermAlloc + ?Sized>(
    a: &mut A,
    entries: &mut [(u64, Eterm, Eterm)],
    level: u32,
    root: bool,
) -> Eterm {
    if level >= MAX_DEPTH {
        return emit_collision(a, entries.iter().map(|&(_, key, value)| (key, value)));
    }
    sort_by_hash_slot(entries, level);
    let mut children = [Eterm::NIL; 1 << BITS];
    let mut nchildren = 0usize;
    let mut bitmap = 0u32;
    let mut i = 0;
    while i < entries.len() {
        let idx = ((entries[i].0 >> (level * BITS)) & 31) as u32;
        let mut j = i + 1;
        while j < entries.len() && ((entries[j].0 >> (level * BITS)) & 31) as u32 == idx {
            j += 1;
        }
        bitmap |= 1 << idx;
        children[nchildren] = if j - i == 1 {
            heap::make_cons(a, entries[i].1, entries[i].2)
        } else {
            build_hamt(a, &mut entries[i..j], level + 1, false)
        };
        nchildren += 1;
        i = j;
    }
    emit_node(
        a,
        bitmap,
        &children[..nchildren],
        if root { Some(entries.len()) } else { None },
    )
}

/// Incremental bulk builder. The order key places the low hash digits first
/// (HAMT traversal order), breaking collisions by the canonical exact key.
#[derive(Default)]
pub(crate) struct MapBuilder {
    sorted: std::collections::BTreeMap<(u64, term::ExactKey), (Eterm, Eterm)>,
    size: Option<usize>,
    branches: Vec<BuildBranch>,
    previous: u64,
}

struct BuildBranch {
    bitmap: u32,
    children: Vec<Eterm>,
}

impl BuildBranch {
    fn new() -> Self {
        Self {
            bitmap: 0,
            children: Vec::new(),
        }
    }

    fn push(&mut self, slot: u32, child: Eterm) {
        debug_assert!(self.bitmap < 1 << slot);
        self.bitmap |= 1 << slot;
        self.children.push(child);
    }
}

fn path_shared(a: u64, b: u64) -> usize {
    ((a ^ b).leading_zeros() - (64 - PATH_BITS)) as usize / BITS as usize
}

fn path_slot(path: u64, depth: usize) -> u32 {
    ((path >> (PATH_BITS as usize - (depth + 1) * BITS as usize)) & 31) as u32
}

impl MapBuilder {
    /// Adds `key => value`, replacing an exactly equal key's value; `false` when it did.
    pub(crate) fn insert(&mut self, key: Eterm, value: Eterm) -> bool {
        debug_assert!(self.size.is_none());
        let mut hash = key_hash(key);
        let mut path = 0;
        for _ in 0..MAX_DEPTH {
            path = path << BITS | hash & 31;
            hash >>= BITS;
        }
        self.sorted
            .insert((path, term::ExactKey(key)), (key, value))
            .is_none()
    }

    pub(crate) fn step(
        &mut self,
        out: &mut impl TermAlloc,
        budget: usize,
    ) -> (usize, Option<Eterm>) {
        let size = *self.size.get_or_insert(self.sorted.len());
        if size <= FLAT_MAX {
            let entries: Vec<_> = core::mem::take(&mut self.sorted).into_values().collect();
            return (size, Some(from_pairs(out, &entries)));
        }
        let mut work = 0;
        while work < budget {
            let Some(((path, _), (key, value))) = self.sorted.pop_first() else {
                self.close_branches(out, 0);
                let root = self.branches.pop().expect("large map has a root");
                return (
                    work,
                    Some(emit_node(out, root.bitmap, &root.children, Some(size))),
                );
            };
            let mut collision = Vec::new();
            while self
                .sorted
                .first_key_value()
                .is_some_and(|(&(next, _), _)| path == next)
            {
                if collision.is_empty() {
                    collision.push((key, value));
                }
                collision.push(self.sorted.pop_first().expect("collision exists").1);
            }
            let previous_depth = if self.branches.is_empty() {
                0
            } else {
                path_shared(self.previous, path)
            };
            self.close_branches(out, previous_depth);
            let next_depth = self
                .sorted
                .first_key_value()
                .map_or(0, |(&(next, _), _)| path_shared(path, next));
            let mut depth = previous_depth.max(next_depth);
            let child = if collision.is_empty() {
                heap::make_cons(out, key, value)
            } else {
                // A collision node is only valid below all hash digits.
                depth = MAX_DEPTH as usize - 1;
                emit_collision(out, collision.iter().copied())
            };
            while self.branches.len() <= depth {
                self.branches.push(BuildBranch::new());
            }
            self.branches[depth].push(path_slot(path, depth), child);
            self.previous = path;
            work += collision.len().max(1);
        }
        (work, None)
    }

    fn close_branches(&mut self, out: &mut impl TermAlloc, depth: usize) {
        while self.branches.len() > depth + 1 {
            let branch = self.branches.pop().expect("nested branch");
            let parent_depth = self.branches.len() - 1;
            let child = emit_node(out, branch.bitmap, &branch.children, None);
            self.branches[parent_depth].push(path_slot(self.previous, parent_depth), child);
        }
    }
}

fn emit_collision<A: TermAlloc + ?Sized>(
    a: &mut A,
    entries: impl ExactSizeIterator<Item = (Eterm, Eterm)>,
) -> Eterm {
    let n = entries.len();
    scope::crowd(n);
    let p = a.alloc_words(2 + 2 * n);
    unsafe {
        *p = header(abi::HDR_MAP, 1 + 2 * n);
        *p.add(MAP_META) = Eterm::small((n as i64) << MAP_KIND_SHIFT | KIND_COLL).0;
        for (i, (key, value)) in entries.enumerate() {
            *p.add(2 + 2 * i) = key.0;
            *p.add(3 + 2 * i) = value.0;
        }
    }
    Eterm::make_boxed(p)
}

fn emit_node<A: TermAlloc + ?Sized>(
    a: &mut A,
    bitmap: u32,
    children: &[Eterm],
    root_size: Option<usize>,
) -> Eterm {
    let (node, dst) = alloc_node(a, bitmap, children.len(), root_size);
    for (i, child) in children.iter().enumerate() {
        unsafe { *dst.add(i) = child.0 };
    }
    node
}

fn alloc_node<A: TermAlloc + ?Sized>(
    a: &mut A,
    bitmap: u32,
    children: usize,
    root_size: Option<usize>,
) -> (Eterm, *mut u64) {
    let extra = if root_size.is_some() { 2 } else { 1 };
    let p = a.alloc_words(1 + extra + children);
    unsafe {
        *p = header(abi::HDR_MAP, extra + children);
        let kind = if root_size.is_some() {
            KIND_ROOT
        } else {
            KIND_INNER
        };
        *p.add(MAP_META) = Eterm::small(((bitmap as i64) << MAP_KIND_SHIFT) | kind).0;
        if let Some(s) = root_size {
            *p.add(MAP_ROOT_SIZE) = Eterm::small(s as i64).0;
        }
        (Eterm::make_boxed(p), p.add(1 + extra))
    }
}

fn emit_edited_node<A: TermAlloc + ?Sized>(
    a: &mut A,
    bitmap: u32,
    root_size: Option<usize>,
    before: &[u64],
    child: Option<Eterm>,
    after: &[u64],
) -> Eterm {
    let len = before.len() + usize::from(child.is_some()) + after.len();
    let (node, dst) = alloc_node(a, bitmap, len, root_size);
    // The output is a fresh node. Copy each unchanged run once and fill the
    // edited child slot only when it is present in the new bitmap.
    unsafe {
        std::ptr::copy_nonoverlapping(before.as_ptr(), dst, before.len());
        let mut next = dst.add(before.len());
        if let Some(child) = child {
            *next = child.0;
            next = next.add(1);
        }
        std::ptr::copy_nonoverlapping(after.as_ptr(), next, after.len());
    }
    node
}

/// Single-key exact update `M#{K := V}`; returns `Err(K)` if `K` is absent.
pub(crate) fn put_exact1<A: TermAlloc + ?Sized>(
    a: &mut A,
    m: Eterm,
    k: Eterm,
    v: Eterm,
) -> Result<Eterm, Eterm> {
    let (kind, n) = meta(m);
    if kind == KIND_FLAT {
        let n = n as usize;
        if n == 0 {
            return Err(k);
        }
        let payload = m.payload();
        let ks = &payload[1..1 + n];
        let vs = &payload[1 + n..1 + 2 * n];
        let is_lit = n > 1 && heap::is_literal(m.ptr_addr());
        let index = if !is_lit && k.is_small() && small_key_bounds(ks) {
            ordered_small_key_index(ks, k)
        } else {
            flat_key_index(ks, k)
        }
        .ok_or(k)?;
        if !is_lit || has_ordered_flat_parts(m) {
            return Ok(if vs[index] == v.0 {
                m
            } else {
                replace_flat(a, m, n, core::iter::once((index, v)))
            });
        }
        return put_many(a, m, &[(k, v)], true);
    }
    if kind == KIND_ROOT {
        return hamt_update(a, m, k, v, key_hash(k), true).ok_or(k);
    }
    put_many(a, m, &[(k, v)], true)
}

/// `M#{K => V}`.
pub fn put<A: TermAlloc + ?Sized>(a: &mut A, m: Eterm, k: Eterm, v: Eterm) -> Eterm {
    let (kind, n) = meta(m);
    if kind == KIND_FLAT {
        let n = n as usize;
        if n == 0 {
            let p = alloc_flat(a, 1);
            unsafe {
                *p.add(2) = k.0;
                *p.add(3) = v.0;
            }
            return Eterm::make_boxed(p);
        }
        let m = if n <= 1 || !heap::is_literal(m.ptr_addr()) || has_ordered_flat_parts(m) {
            m
        } else {
            // A copy of a literal becomes a runtime map, so order its keys first.
            make_flat(a, &sorted_entries(m))
        };
        let payload = m.payload();
        let ks = &payload[1..1 + n];
        let vs = &payload[1 + n..1 + 2 * n];
        let pos = if k.is_small() && Eterm(ks[0]).is_small() && Eterm(ks[n - 1]).is_small() {
            let kw = k.0 as i64;
            if kw > ks[n - 1] as i64 {
                n
            } else if kw < ks[0] as i64 {
                0
            } else {
                let p = ks.partition_point(|&word| (word as i64) < kw);
                if p < n && ks[p] == k.0 {
                    return if vs[p] == v.0 {
                        m
                    } else {
                        replace_flat(a, m, n, core::iter::once((p, v)))
                    };
                }
                p
            }
        } else {
            if let Some(i) = flat_key_index(ks, k) {
                return if vs[i] == v.0 {
                    m
                } else {
                    replace_flat(a, m, n, core::iter::once((i, v)))
                };
            }
            if term::cmp_exact(Eterm(ks[n - 1]), k) == Ordering::Less {
                n
            } else {
                ks.partition_point(|&word| term::cmp_exact(Eterm(word), k) == Ordering::Less)
            }
        };
        if n < FLAT_MAX {
            let p = alloc_flat(a, n + 1);
            unsafe {
                let dk = p.add(2);
                let dv = p.add(3 + n);
                if pos > 0 {
                    std::ptr::copy_nonoverlapping(ks.as_ptr(), dk, pos);
                    std::ptr::copy_nonoverlapping(vs.as_ptr(), dv, pos);
                }
                *dk.add(pos) = k.0;
                *dv.add(pos) = v.0;
                let tail = n - pos;
                if tail > 0 {
                    std::ptr::copy_nonoverlapping(ks.as_ptr().add(pos), dk.add(pos + 1), tail);
                    std::ptr::copy_nonoverlapping(vs.as_ptr().add(pos), dv.add(pos + 1), tail);
                }
            }
            return Eterm::make_boxed(p);
        }
        let pairs = |range: core::ops::Range<usize>| range.map(|i| (Eterm(ks[i]), Eterm(vs[i])));
        return promote_flat(a, pairs(0..pos).chain(core::iter::once((k, v))).chain(pairs(pos..n)));
    }
    if kind != KIND_ROOT {
        // Debug BIFs can expose interior nodes as standalone maps.
        let mut pairs = entries(m);
        pairs.push((k, v));
        return from_pairs(a, &pairs);
    }
    hamt_put(a, m, k, v, key_hash(k))
}

fn hamt_put<A: TermAlloc + ?Sized>(
    a: &mut A,
    map: Eterm,
    key: Eterm,
    value: Eterm,
    hash: u64,
) -> Eterm {
    match hamt_update(a, map, key, value, hash, false) {
        Some(m) => m,
        None => unreachable!("an inserting HAMT update always succeeds"),
    }
}

/// One walk from the root to `key`'s slot, then path copying. With `exact` (`M#{K := V}`)
/// an absent key returns `None` before anything is allocated, so an exact update hashes
/// and searches once instead of a lookup followed by a second, inserting walk.
fn hamt_update<A: TermAlloc + ?Sized>(
    a: &mut A,
    map: Eterm,
    key: Eterm,
    value: Eterm,
    hash: u64,
    exact: bool,
) -> Option<Eterm> {
    // `(parent_node, parent_bitmap, bit, child_pos)`
    let mut path = [(Eterm::NIL, 0u32, 0u32, 0usize); MAX_DEPTH as usize];
    let mut depth = 0;
    let mut node = map;
    let (mut replacement, added) = loop {
        let (kind, x) = meta(node);
        if kind == KIND_COLL {
            let entries = node.payload()[1..].as_chunks::<2>().0;
            let found = entries
                .iter()
                .position(|&[word, _]| key_eq(Eterm(word), key));
            let added = found.is_none();
            if added && exact {
                return None;
            }
            let index = found.unwrap_or(entries.len());
            if !added && entries[index][1] == value.0 {
                return Some(map);
            }
            let edited = emit_collision(
                a,
                (0..entries.len() + usize::from(added)).map(|i| {
                    if i == index {
                        let stored_key = if added { key } else { Eterm(entries[i][0]) };
                        (stored_key, value)
                    } else {
                        let [key, value] = entries[i];
                        (Eterm(key), Eterm(value))
                    }
                }),
            );
            break (edited, added);
        }

        let bitmap = x as u32;
        let bit = 1u32 << ((hash >> (depth as u32 * BITS)) & 31);
        let pos = (bitmap & (bit - 1)).count_ones() as usize;
        path[depth] = (node, bitmap, bit, pos);
        depth += 1;
        if bitmap & bit == 0 {
            if exact {
                return None;
            }
            break (heap::make_cons(a, key, value), true);
        }
        let child = node.word_term(1 + usize::from(kind == KIND_ROOT) + pos);
        if child.is_cons() {
            if key_eq(child.head(), key) {
                if child.tail() == value {
                    return Some(map);
                }
                break (heap::make_cons(a, key, value), false);
            }
            if exact {
                return None;
            }
            break (
                split_hamt_leaf(a, child, key, value, hash, depth as u32),
                true,
            );
        }
        node = child;
    };

    if !added {
        // Updating an existing key preserves every node's bitmap and root size:
        // copy each ancestor in one shot and overwrite just the edited child slot.
        for (idx, &(parent, _, _, pos)) in path[..depth].iter().enumerate().rev() {
            let extra = if idx == 0 { 2 } else { 1 };
            let words = 1 + parent.arity();
            let p = a.alloc_words(words);
            unsafe {
                std::ptr::copy_nonoverlapping(parent.boxed_ptr(), p, words);
                *p.add(1 + extra + pos) = replacement.0;
            }
            replacement = Eterm::make_boxed(p);
        }
        return Some(replacement);
    }

    let n = map.word_term(MAP_ROOT_SIZE - 1).small_value() as usize + 1;
    for (idx, &(parent, bitmap, bit, pos)) in path[..depth].iter().enumerate().rev() {
        let root = idx == 0;
        let old = &parent.payload()[1 + usize::from(root)..];
        let suffix = pos + usize::from(bitmap & bit != 0);
        replacement = emit_edited_node(
            a,
            bitmap | bit,
            root.then_some(n),
            &old[..pos],
            Some(replacement),
            &old[suffix..],
        );
    }
    Some(replacement)
}

/// Split at the first distinct hash digit, then build the shared levels upward.
fn split_hamt_leaf<A: TermAlloc + ?Sized>(
    a: &mut A,
    existing: Eterm,
    key: Eterm,
    value: Eterm,
    hash: u64,
    level: u32,
) -> Eterm {
    let old_hash = key_hash(existing.head());
    let common_depth = ((old_hash ^ hash).trailing_zeros() / BITS).min(MAX_DEPTH);
    debug_assert!(common_depth >= level);
    let mut branch = if common_depth == MAX_DEPTH {
        emit_collision(
            a,
            [(existing.head(), existing.tail()), (key, value)].into_iter(),
        )
    } else {
        let old_bit = 1u32 << ((old_hash >> (common_depth * BITS)) & 31);
        let bit = 1u32 << ((hash >> (common_depth * BITS)) & 31);
        let new = heap::make_cons(a, key, value);
        let children = if old_bit < bit {
            [existing, new]
        } else {
            [new, existing]
        };
        emit_node(a, old_bit | bit, &children, None)
    };
    for shift in (level..common_depth).rev() {
        let bit = 1u32 << ((hash >> (shift * BITS)) & 31);
        branch = emit_node(a, bit, &[branch], None);
    }
    branch
}

/// `maps:remove/2`.
pub fn remove<A: TermAlloc + ?Sized>(a: &mut A, m: Eterm, k: Eterm) -> Eterm {
    take(a, m, k).map_or(m, |(_, map)| map)
}

/// Removes one key and returns its original value together with the new map.
pub(crate) fn take<A: TermAlloc + ?Sized>(a: &mut A, m: Eterm, k: Eterm) -> Option<(Eterm, Eterm)> {
    if let Some((keys, values)) = flat_parts(m) {
        let removed = flat_key_index(keys, k)?;
        let remaining = (0..keys.len() - 1).map(|i| {
            let i = i + usize::from(i >= removed);
            (Eterm(keys[i]), Eterm(values[i]))
        });
        let map = if has_ordered_flat_parts(m) {
            make_flat_from(a, remaining)
        } else {
            let mut entries = scope::gather(remaining).ok()?;
            term::sort_map_entries(&mut entries);
            make_flat(a, &entries)
        };
        return Some((Eterm(values[removed]), map));
    }
    if meta(m).0 != KIND_ROOT {
        // The debug BIF exposes internal nodes. Preserve rebuilding an
        // ordinary map when an exposed node is edited as a standalone term.
        let value = hamt_get(m, k)?;
        let mut entries = entries(m);
        entries.retain(|&(key, _)| !key_eq(key, k));
        return Some((value, from_pairs(a, &entries)));
    }
    hamt_take(a, m, k, key_hash(k))
}

fn hamt_take<A: TermAlloc + ?Sized>(
    a: &mut A,
    map: Eterm,
    key: Eterm,
    hash: u64,
) -> Option<(Eterm, Eterm)> {
    let mut path = [(Eterm::NIL, 0u32, 0usize); MAX_DEPTH as usize];
    let mut depth = 0;
    let mut node = map;
    let (removed_key, value, collision) = loop {
        let (kind, x) = meta(node);
        if kind == KIND_COLL {
            let entries = node.payload()[1..].as_chunks::<2>().0;
            let index = entries
                .iter()
                .position(|&[word, _]| key_eq(Eterm(word), key))?;
            let [word, value] = entries[index];
            break (Eterm(word), Eterm(value), Some((entries, index)));
        }
        let bit = 1u32 << ((hash >> (depth as u32 * BITS)) & 31);
        let bitmap = x as u32;
        if bitmap & bit == 0 {
            return None;
        }
        let pos = (bitmap & (bit - 1)).count_ones() as usize;
        path[depth] = (node, bit, pos);
        depth += 1;
        let child = node.word_term(1 + usize::from(kind == KIND_ROOT) + pos);
        if child.is_cons() {
            let stored_key = child.head();
            if !key_eq(stored_key, key) {
                return None;
            }
            break (stored_key, child.tail(), None);
        }
        node = child;
    };

    let n = size(map) - 1;
    if n <= FLAT_MAX {
        let mut entries = [(Eterm::NIL, Eterm::NIL); FLAT_MAX];
        let mut len = 0;
        for_each(map, &mut |key, value| {
            if key != removed_key {
                entries[len] = (key, value);
                len += 1;
            }
        });
        return Some((value, from_pairs(a, &entries[..len])));
    }

    let mut replacement = collision.map(|(entries, removed)| {
        if entries.len() == 2 {
            let [key, value] = entries[1 - removed];
            return heap::make_cons(a, Eterm(key), Eterm(value));
        }
        emit_collision(
            a,
            (0..entries.len() - 1).map(|i| {
                let [key, value] = entries[i + usize::from(i >= removed)];
                (Eterm(key), Eterm(value))
            }),
        )
    });
    for &(parent, bit, pos) in path[..depth].iter().rev() {
        let (kind, bitmap) = meta(parent);
        let root = kind == KIND_ROOT;
        let old = &parent.payload()[1 + usize::from(root)..];
        let (before, after) = old.split_at(pos);
        let next = if replacement.is_some() {
            bitmap as u32
        } else {
            bitmap as u32 & !bit
        };
        if next == 0 {
            continue;
        }
        // A leaf has an exact key check. A boxed child still needs its
        // original hash level, even if it is the only child.
        if !root && next.is_power_of_two() {
            let only = replacement.unwrap_or_else(|| Eterm(old[usize::from(pos == 0)]));
            if only.is_cons() {
                replacement = Some(only);
                continue;
            }
        }
        replacement = Some(emit_edited_node(
            a,
            next,
            root.then_some(n),
            before,
            replacement,
            &after[1..],
        ));
    }
    Some((
        value,
        replacement.expect("HAMT root remains above the flat size limit"),
    ))
}

pub fn cmp_maps(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    let sa = size(a);
    let sb = size(b);
    if sa != sb {
        return sa.cmp(&sb);
    }
    let ea = sorted_entries(a);
    let eb = sorted_entries(b);
    for (x, y) in ea.iter().zip(&eb) {
        let o = term::cmp_exact(x.0, y.0);
        if o != Ordering::Equal {
            return o;
        }
    }
    for (x, y) in ea.iter().zip(&eb) {
        let o = if exact {
            term::cmp_exact(x.1, y.1)
        } else {
            term::cmp(x.1, y.1)
        };
        if o != Ordering::Equal {
            return o;
        }
    }
    Ordering::Equal
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::HeapFrag;

    #[test]
    fn exact_counts_compare_only_full_hash_matches() {
        let mut heap = crate::heap::HeapFrag::new();
        let integer = Eterm::small(1);
        let float = crate::heap::make_float(&mut heap, 1.0);
        let mut counts = ExactCounts::default();
        assert!(counts.add_hashed(7, integer).unwrap());
        assert!(counts.add_hashed(7, float).unwrap());
        assert!(!counts.add_hashed(7, integer).unwrap());
        assert_eq!(counts.count(7, integer).copied(), Some(2));
        assert_eq!(counts.count(7, float).copied(), Some(1));

        for n in [128, 2048] {
            let mut counts = ExactCounts::default();
            let mut keys = Vec::new();
            for i in 0..n {
                let mut key = Eterm::small(i);
                for _ in 0..32 {
                    key = crate::heap::make_cons(&mut heap, Eterm::OK, key);
                }
                assert!(counts.add(key).unwrap());
                keys.push(key);
            }
            for key in keys {
                assert!(counts.take(key));
                assert!(!counts.take(key));
            }
            assert_eq!(counts.comparisons, 2 * n as usize);
        }
    }

    #[test]
    fn structural_keys_fill_hamt_root_branches() {
        for (shape, make_key) in term::tests::HASH_TEST_KEYS {
            let mut source = HeapFrag::new();
            let pairs: Vec<_> = (0..1_024)
                .map(|i| (make_key(&mut source, i), Eterm::small(i)))
                .collect();
            let map = from_pairs(&mut source, &pairs);
            let (kind, bitmap) = meta(map);
            assert_eq!(kind, KIND_ROOT);
            assert!(
                bitmap.count_ones() >= 30,
                "{shape} keys occupied only {} root branches",
                bitmap.count_ones()
            );

            let mut queries = HeapFrag::new();
            for i in 0..1_024 {
                assert_eq!(get(map, make_key(&mut queries, i)), Some(Eterm::small(i)));
            }
        }
    }

    #[test]
    fn ordered_small_maps_handle_signed_keys_and_gaps() {
        let mut heap = HeapFrag::new();
        let dense = core::array::from_fn::<_, 18, _>(|i| i as i64 - 9);
        let mut sparse = dense.map(|key| key * 37);
        sparse[0] = term::MIN_SMALL;
        sparse[17] = term::MAX_SMALL;
        for keys in [dense, sparse] {
            let pairs = keys.map(|key| (Eterm::small(key), Eterm::NIL));
            let map = from_pairs(&mut heap, &pairs);
            for (key, value) in pairs {
                assert_eq!(get(map, key), Some(value));
            }
            let missing = Eterm::small(13);
            assert_eq!(get(map, missing), None);
            let first = Eterm::small(keys[0]);
            let last = Eterm::small(keys[17]);
            let edits = [(last, Eterm::TRUE), (missing, Eterm::FALSE), (first, Eterm::TRUE)];
            assert_eq!(put_many(&mut heap, map, &edits, true), Err(missing));
            let added = put_many(&mut heap, map, &edits, false).expect("associative update");
            assert_eq!(size(added), keys.len() + 1);
            assert_eq!(get(added, first), Some(Eterm::TRUE));
            assert_eq!(get(added, last), Some(Eterm::TRUE));
            assert_eq!(get(added, missing), Some(Eterm::FALSE));
            assert_eq!(get(map, last), Some(Eterm::NIL));
        }
    }

    #[test]
    fn top_level_local_identifiers_are_exact_keys() {
        let mut heap = HeapFrag::new();
        let node = term::local_node();
        let pid = term::make_ext_pid(&mut heap, node, 17, 0, 0);
        let port = term::make_ext_port(&mut heap, node, 17, 0);
        for (local, boxed) in [(Eterm::from_pid(17), pid), (Eterm::from_port(17), port)] {
            assert!(term::eq_exact(local, boxed));
            for (key, alias) in [(local, boxed), (boxed, local)] {
                for extra_keys in [0, FLAT_MAX + 1] {
                    let map = empty(&mut heap);
                    let mut map = put(&mut heap, map, key, Eterm::TRUE);
                    for i in 0..extra_keys {
                        map = put(&mut heap, map, Eterm::small(i as i64), Eterm::NIL);
                    }
                    assert_eq!(flat_parts(map).is_some(), extra_keys == 0);
                    assert_eq!(get(map, alias), Some(Eterm::TRUE));
                    let replaced = put(&mut heap, map, alias, Eterm::FALSE);
                    assert_eq!(size(replaced), extra_keys + 1);
                    assert_eq!(get(replaced, key), Some(Eterm::FALSE));
                    let removed = remove(&mut heap, map, alias);
                    assert_eq!(size(removed), extra_keys);
                    assert_eq!(get(removed, key), None);
                    assert_eq!(get(removed, alias), None);
                }
            }
        }
    }

    #[test]
    fn batch_flat_replacements_allocate_once_and_keep_operand_error_order() {
        let mut heap = HeapFrag::new();
        let key = Eterm::small;
        let pairs: Vec<_> = (0..29).map(|n| (key(n), key(-n))).collect();
        let original = from_pairs(&mut heap, &pairs);
        let changes = [(key(4), key(500)), (key(1), key(600)), (key(4), key(700))];
        let used = heap.used_words();
        let result = put_many(&mut heap, original, &changes, true).expect("keys exist");
        assert_eq!(heap.used_words() - used, 2 + 2 * 29);
        assert_eq!(get(original, key(4)), Some(key(-4)));
        assert_eq!(get(result, key(4)), Some(key(700)));
        assert_eq!(get(result, key(1)), Some(key(600)));

        let restore = [(key(4), key(500)), (key(4), key(-4))];
        let used = heap.used_words();
        assert_eq!(put_many(&mut heap, original, &restore, true), Ok(original));
        assert_eq!(heap.used_words(), used);

        let missing = [(key(4), key(0)), (key(99), key(0)), (key(31), key(0))];
        let used = heap.used_words();
        assert_eq!(put_many(&mut heap, original, &missing, true), Err(key(99)));
        assert_eq!(heap.used_words(), used);
    }

    #[test]
    fn batch_update_from_empty_keeps_last_value_and_promotes_on_unique_count() {
        let mut heap = HeapFrag::new();
        let empty = from_pairs(&mut heap, &[]);
        let key = Eterm::small;
        let mut edits: Vec<_> = (0..FLAT_MAX as i64)
            .rev()
            .map(|n| (key(n), Eterm::NIL))
            .collect();
        let first = edits[0].0;
        edits.push((first, Eterm::TRUE));
        assert_eq!(put_many(&mut heap, empty, &[], true), Ok(empty));
        assert_eq!(put_many(&mut heap, empty, &edits, true), Err(first));

        let flat = put_many(&mut heap, empty, &edits, false).unwrap();
        assert_eq!(flat_parts(flat).unwrap().0.len(), FLAT_MAX);
        assert_eq!(get(flat, first), Some(Eterm::TRUE));

        let new_key = key(FLAT_MAX as i64);
        edits.extend([(new_key, Eterm::TRUE), (new_key, Eterm::FALSE)]);
        let hamt = put_many(&mut heap, empty, &edits, false).unwrap();
        assert!(flat_parts(hamt).is_none());
        assert_eq!(size(hamt), FLAT_MAX + 1);
        let mut sequential = empty;
        for (key, value) in edits {
            sequential = put(&mut heap, sequential, key, value);
        }
        assert!(term::eq_exact(hamt, sequential));
    }

    #[test]
    fn batch_assoc_restoring_last_key_leaves_original_map() {
        let mut heap = HeapFrag::new();
        let key = Eterm::small;
        let pairs = core::array::from_fn::<_, FLAT_MAX, _>(|i| (key(i as i64), Eterm::NIL));
        let original = from_pairs(&mut heap, &pairs);
        let last = pairs[FLAT_MAX - 1].0;
        let changes = [(last, Eterm::TRUE), (last, Eterm::NIL)];
        let used = heap.used_words();
        assert_eq!(put_many(&mut heap, original, &changes, false), Ok(original));
        assert_eq!(heap.used_words(), used);

        let changes = [(last, Eterm::TRUE), (last, Eterm::FALSE)];
        let updated = put_many(&mut heap, original, &changes, false).unwrap();
        assert_eq!(get(updated, last), Some(Eterm::FALSE));
        assert_eq!(get(original, last), Some(Eterm::NIL));
        assert_eq!(heap.used_words() - used, 2 + 2 * FLAT_MAX);
    }

    #[test]
    fn batch_assoc_handles_duplicates_and_crossing_the_flat_limit() {
        let mut heap = HeapFrag::new();
        let pairs: Vec<_> = (0..31).map(|n| (Eterm::small(n), Eterm::NIL)).collect();
        let original = from_pairs(&mut heap, &pairs);
        let update = [(29, 1), (-10, 2), (29, 3), (70, 4), (-10, 5), (80, 6)]
            .map(|(k, v)| (Eterm::small(k), Eterm::small(v)));
        let small = put_many(&mut heap, original, &update[..3], false).expect("assoc");
        assert_eq!(size(small), FLAT_MAX);
        assert_eq!(get(small, Eterm::small(29)), Some(Eterm::small(3)));
        let batch = put_many(&mut heap, original, &update, false).expect("assoc");
        let mut scalar = original;
        for (k, v) in update {
            scalar = put(&mut heap, scalar, k, v);
        }
        assert_eq!(size(batch), 34);
        assert!(term::eq_exact(batch, scalar));
    }

    #[test]
    fn batch_assoc_merges_insertions_before_between_and_after_old_keys() {
        let mut heap = HeapFrag::new();
        let pairs = [(0, 10), (2, 20), (4, 30)].map(|(k, v)| (Eterm::small(k), Eterm::small(v)));
        let original = from_pairs(&mut heap, &pairs);
        let changes = [(3, 7), (5, 8), (-1, 9), (2, 100), (3, 200)]
            .map(|(k, v)| (Eterm::small(k), Eterm::small(v)));
        let used = heap.used_words();
        let result = put_many(&mut heap, original, &changes, false).expect("assoc");
        let expected = [(-1, 9), (0, 10), (2, 100), (3, 200), (4, 30), (5, 8)]
            .map(|(k, v)| (Eterm::small(k), Eterm::small(v)));
        assert_eq!(heap.used_words() - used, 2 + 2 * expected.len());
        assert_eq!(entries(result), expected);
        assert_eq!(entries(original), pairs);
    }

    #[test]
    fn batch_assoc_boxed_keys_and_values_survive_collection_and_promotion() {
        use crate::process::{Entry, Process, MIN_HEAP_SIZE};

        let mut process = Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let pairs: Vec<_> = (0..FLAT_MAX - 1)
            .map(|n| (Eterm::small(n as i64), Eterm::NIL))
            .collect();
        let original = from_pairs(&mut process, &pairs);
        let inserted = heap::make_binary(&mut process, b"new key");
        let old_value = heap::make_binary(&mut process, b"earlier write");
        let new_value = heap::make_binary(&mut process, b"last write");
        let flat = put_many(
            &mut process,
            original,
            &[(inserted, old_value), (inserted, new_value)],
            false,
        )
        .expect("flat associative update");
        assert_eq!(size(flat), FLAT_MAX);
        assert!(flat_parts(flat).is_some());
        process.set_x(0, flat);
        process.set_x(1, inserted);
        crate::gc::collect(&mut process, 0, true);

        let flat = process.x(0);
        let inserted = process.x(1);
        let value = get(flat, inserted).expect("copied flat entry");
        assert_eq!(
            crate::binary::as_bytes(value),
            Some(b"last write".as_slice())
        );

        let added = heap::make_binary(&mut process, b"promoted key");
        let joined = heap::make_tuple(&mut process, &[added, value]);
        let hamt = put_many(
            &mut process,
            flat,
            &[(inserted, joined), (added, joined)],
            false,
        )
        .expect("promoting associative update");
        assert_eq!(size(hamt), FLAT_MAX + 1);
        assert!(flat_parts(hamt).is_none());
        process.set_x(0, hamt);
        process.set_x(1, inserted);
        process.set_x(2, added);
        crate::gc::collect(&mut process, 0, true);

        let hamt = process.x(0);
        let added = process.x(2);
        let joined = get(hamt, process.x(1)).expect("updated entry");
        assert_eq!(get(hamt, added), Some(joined));
        assert!(term::eq_exact(joined.word_term(0), added));
        assert_eq!(
            crate::binary::as_bytes(joined.word_term(1)),
            Some(b"last write".as_slice())
        );
    }

    /// The bounds the update thunk checks enclose the literal maps out of order and nothing before or
    /// after them; a range that is not whole objects counts as unordered.
    #[test]
    fn program_literals_out_of_order_are_found() {
        let mut heap = HeapFrag::new();
        let entries = |keys: &[i64]| keys.iter().map(|&k| (Eterm::small(k), Eterm::NIL)).collect::<Vec<_>>();
        let mut words = Vec::new();
        let mut push = |t: Eterm| {
            let start = words.len();
            let (at, n) = if t.is_cons() { (t.cons_ptr(), 2) } else { (t.boxed_ptr(), 1 + t.arity()) };
            words.extend_from_slice(unsafe { core::slice::from_raw_parts(at, n) });
            start * 8..words.len() * 8
        };
        let ordered = make_flat(&mut heap, &entries(&[1, 2, 3]));
        push(ordered);
        push(crate::heap::make_cons(&mut heap, Eterm::small(9), Eterm::NIL));
        let in_order = push(crate::heap::make_binary(&mut heap, b"not terms: 12345")).end;
        let first = push(make_flat(&mut heap, &entries(&[2, 1])));
        push(ordered);
        let last = push(make_flat(&mut heap, &entries(&[7, 5, 6])));
        push(ordered);
        let base = words.as_ptr() as usize;
        let find = |from: usize, to: usize| unsafe { heap::unordered_literal_maps(base + from, base + to) };
        assert_eq!(find(0, words.len() * 8), Some((base + first.start, base + last.end)));
        assert_eq!(find(0, in_order), None);
        assert_eq!(find(0, in_order - 8), Some((base, base + in_order - 8)));
    }

    #[test]
    fn batch_updates_order_compiled_literals_before_copying() {
        let mut heap = HeapFrag::new();
        for n in [3usize, FLAT_MAX + 1] {
            let old_values: Vec<_> = (1..=n)
                .rev()
                .map(|i| (Eterm::small(i as i64), Eterm::NIL))
                .collect();
            let literal = make_flat(&mut heap, &old_values);
            let literal_words = literal.payload().len() + 1;
            // Literal registration is permanent, so use equally long-lived storage.
            let words = unsafe { core::slice::from_raw_parts(literal.boxed_ptr(), literal_words) };
            let storage = Box::leak(words.to_vec().into_boxed_slice());
            heap::register_literal_area(storage.as_ptr() as usize, core::mem::size_of_val(storage));
            let literal = Eterm::make_boxed(storage.as_ptr());
            assert!(!has_ordered_flat_parts(literal));
            let changes = [
                (Eterm::small(2), Eterm::TRUE),
                (Eterm::small(1), Eterm::FALSE),
            ];
            let new = put_many(&mut heap, literal, &changes, true).expect("literal keys exist");
            assert!(has_ordered_flat_parts(new));
            let keys: Vec<_> = (1..=n).map(|i| Eterm::small(i as i64).0).collect();
            assert_eq!(flat_keys(new), &keys);
            assert_eq!(get(literal, Eterm::small(1)), Some(Eterm::NIL));
            assert_eq!(get(new, Eterm::small(1)), Some(Eterm::FALSE));
        }
    }

    #[test]
    fn flat_keys_use_exact_equality_and_otp_numeric_order() {
        let mut a = heap::HeapFrag::new();
        let positive_zero = heap::make_float(&mut a, 0.0);
        let negative_zero = heap::make_float(&mut a, -0.0);
        let negative_float = heap::make_float(&mut a, -10.0);
        let ten = Eterm::small(10);
        let minus_one = Eterm::small(-1);
        let original = from_pairs(
            &mut a,
            &[
                (positive_zero, Eterm::small(1)),
                (ten, Eterm::small(2)),
                (negative_zero, Eterm::small(3)),
                (negative_float, Eterm::small(4)),
                (ten, Eterm::small(5)),
            ],
        );
        let inserted = put(&mut a, original, minus_one, Eterm::small(6));
        let other_zero = heap::make_float(&mut a, -0.0);
        let changed = put(&mut a, inserted, other_zero, Eterm::small(7));
        assert_eq!(get(original, ten), Some(Eterm::small(5)));
        assert_eq!(get(original, minus_one), None);
        assert_eq!(get(changed, negative_zero), Some(Eterm::small(7)));
        assert_eq!(get(changed, positive_zero), Some(Eterm::small(1)));
        let float_ten = heap::make_float(&mut a, 10.0);
        assert_eq!(get(changed, float_ten), None);
        assert_eq!(
            sorted_entries(changed)
                .into_iter()
                .map(|(key, _)| key)
                .collect::<Vec<_>>(),
            [minus_one, ten, negative_float, negative_zero, positive_zero],
        );
    }

    #[test]
    fn flat_and_hamt_semantics() {
        let mut f = HeapFrag::new();
        let mut m = empty(&mut f);
        for i in 0..1000 {
            m = put(&mut f, m, Eterm::small(i), Eterm::small(i * 2));
            assert_eq!(size(m), (i + 1) as usize);
        }
        for i in 0..1000 {
            assert_eq!(get(m, Eterm::small(i)), Some(Eterm::small(i * 2)));
        }
        assert_eq!(get(m, Eterm::small(5000)), None);
        let fl = heap::make_float(&mut f, 1.0);
        assert_eq!(get(m, fl), None, "1.0 is a distinct key from 1");
        m = put(&mut f, m, Eterm::small(7), Eterm::small(-1));
        assert_eq!(size(m), 1000);
        assert_eq!(get(m, Eterm::small(7)), Some(Eterm::small(-1)));
        for i in 0..990 {
            m = remove(&mut f, m, Eterm::small(i));
        }
        assert_eq!(size(m), 10);
        assert_eq!(meta(m).0, KIND_FLAT);
        let pairs: Vec<(Eterm, Eterm)> = (990..1000)
            .map(|i| (Eterm::small(i), Eterm::small(i * 2)))
            .collect();
        let m2 = from_pairs(&mut f, &pairs);
        assert!(term::eq_exact(m, m2));
        // Large maps built different ways are equal.
        let pairs: Vec<(Eterm, Eterm)> = (0..100)
            .rev()
            .map(|i| (Eterm::small(i), Eterm::NIL))
            .collect();
        let a = from_pairs(&mut f, &pairs);
        let mut b = empty(&mut f);
        for i in 0..100 {
            b = put(&mut f, b, Eterm::small(i), Eterm::NIL);
        }
        assert!(term::eq_exact(a, b));
        assert_eq!(term::hash_term(a, 1), term::hash_term(b, 1));
    }

    #[test]
    fn hamt_removal_shares_unmodified_nodes_and_downgrades_to_flat() {
        for count in [100, 1_000] {
            let mut heap = HeapFrag::new();
            let mut reference_heap = HeapFrag::new();
            let pairs: Vec<_> = (0..count)
                .map(|key| (Eterm::small(key), Eterm::small(key * 2)))
                .collect();
            let original = from_pairs(&mut heap, &pairs);
            let mut map = original;

            let absent = Eterm::small(-1);
            let used = heap.used_words();
            assert_eq!(remove(&mut heap, map, absent), map);
            assert_eq!(take(&mut heap, map, absent), None);
            assert_eq!(heap.used_words(), used);

            for i in (1..pairs.len()).rev() {
                let (key, value) = pairs[i];
                let old = map;
                if i % 2 == 0 {
                    let (taken, next) = take(&mut heap, map, key).expect("present key");
                    assert_eq!(taken, value);
                    map = next;
                } else {
                    map = remove(&mut heap, map, key);
                }
                assert_eq!(get(old, key), Some(value));
                assert_eq!(get(map, key), None);
                assert_eq!(size(map), i);
                assert_eq!(flat_parts(map).is_some(), i <= FLAT_MAX);

                if i == pairs.len() - 1 {
                    let untouched = |node: Eterm| {
                        let (_, bitmap) = meta(node);
                        let changed = (key_hash(key) & 31) as u32;
                        (0..32)
                            .filter(|&slot| slot != changed && bitmap as u32 & (1 << slot) != 0)
                            .map(|slot| {
                                let pos =
                                    (bitmap as u32 & ((1u32 << slot) - 1)).count_ones() as usize;
                                node.word_term(2 + pos)
                            })
                            .collect::<Vec<_>>()
                    };
                    let shared = untouched(old);
                    assert!(!shared.is_empty());
                    assert_eq!(untouched(map), shared);
                }
                if i % 37 == 0 || i == FLAT_MAX || i == FLAT_MAX + 1 {
                    let expected = from_pairs(&mut reference_heap, &pairs[..i]);
                    assert!(term::eq_exact(map, expected));
                    assert_eq!(term::hash_term(map, 1), term::hash_term(expected, 1));
                    assert_eq!(sorted_entries(map), pairs[..i]);
                }
            }
            assert_eq!(sorted_entries(original), pairs);
        }
    }

    #[test]
    fn hamt_removal_shrinks_collisions_and_lifts_the_last_leaf() {
        let mut heap = HeapFrag::new();
        // Supply three identical 60-bit paths and unrelated keys in a
        // different root slot to keep the result above the flatmap limit.
        let mut entries: Vec<_> = (0..3)
            .map(|i| (0, Eterm::small(i), Eterm::small(i * 2)))
            .chain((3..36).map(|i| (1 | (i as u64) << BITS, Eterm::small(i), Eterm::NIL)))
            .collect();
        let original = build_hamt(&mut heap, &mut entries, 0, true);
        let other_root_child = original.word_term(3);
        let used = heap.used_words();
        assert_eq!(hamt_take(&mut heap, original, Eterm::small(-1), 0), None);
        assert_eq!(heap.used_words(), used);

        let (value, two) = hamt_take(&mut heap, original, Eterm::small(1), 0).unwrap();
        assert_eq!(value, Eterm::small(2));
        let mut bucket = two.word_term(2);
        for _ in 1..MAX_DEPTH {
            assert_eq!(meta(bucket), (KIND_INNER, 1));
            bucket = bucket.word_term(1);
        }
        assert_eq!(meta(bucket), (KIND_COLL, 2));
        assert_eq!(
            &bucket.payload()[1..],
            &[
                Eterm::small(0).0,
                Eterm::small(0).0,
                Eterm::small(2).0,
                Eterm::small(4).0
            ],
        );
        assert_eq!(two.word_term(3), other_root_child);

        let used = heap.used_words();
        let (value, one) = hamt_take(&mut heap, two, Eterm::small(0), 0).unwrap();
        assert_eq!(value, Eterm::small(0));
        let leaf = one.word_term(2);
        assert!(leaf.is_cons());
        assert_eq!(leaf.head(), Eterm::small(2));
        assert_eq!(leaf.tail(), Eterm::small(4));
        assert_eq!(one.word_term(3), other_root_child);
        assert_eq!(heap.used_words() - used, 2 + 5);

        let (_, none) = hamt_take(&mut heap, one, Eterm::small(2), 0).unwrap();
        assert_eq!(meta(none), (KIND_ROOT, 0b10));
        assert_eq!(none.word_term(2), other_root_child);
        assert_eq!(size(none), 33);
        let expected = build_hamt(&mut heap, &mut entries[3..], 0, true);
        // (Their keys are not where those are looked for.)
        assert!(term::cmp_exact(none, expected).is_eq());
        assert_eq!(term::hash_term(none, 1), term::hash_term(expected, 1));
        assert_eq!(sorted_entries(none), sorted_entries(expected));
        assert_eq!(size(original), 36);
    }

    #[test]
    fn hamt_put_updates_and_extends_a_collision_bucket() {
        let mut heap = HeapFrag::new();
        let mut entries: Vec<_> = (0..2)
            .map(|i| (0, Eterm::small(i), Eterm::small(i * 2)))
            .chain((2..35).map(|i| (1 | (i as u64) << BITS, Eterm::small(i), Eterm::NIL)))
            .collect();
        let original = build_hamt(&mut heap, &mut entries, 0, true);
        let key = Eterm::small(1);
        let new_key = Eterm::small(-1);
        let used = heap.used_words();
        assert_eq!(
            hamt_put(&mut heap, original, key, Eterm::small(2), 0),
            original
        );
        assert_eq!(heap.used_words(), used);
        let replaced = hamt_put(&mut heap, original, key, Eterm::TRUE, 0);
        let extended = hamt_put(&mut heap, replaced, new_key, Eterm::FALSE, 0);
        assert_eq!(size(replaced), 35);
        assert_eq!(size(extended), 36);
        assert_eq!(extended.word_term(3), original.word_term(3));
        let (value, rest) = hamt_take(&mut heap, extended, new_key, 0).unwrap();
        assert_eq!(value, Eterm::FALSE);
        assert!(term::cmp_exact(rest, replaced).is_eq());
        let (value, _) = hamt_take(&mut heap, rest, key, 0).unwrap();
        assert_eq!(value, Eterm::TRUE);
        let (value, _) = hamt_take(&mut heap, original, key, 0).unwrap();
        assert_eq!(value, Eterm::small(2));
    }

    #[test]
    fn exact_hamt_updates_walk_once_and_reject_absent_keys_without_allocating() {
        let mut heap = HeapFrag::new();
        let mut m = empty(&mut heap);
        for i in 0..4096 {
            m = put(&mut heap, m, Eterm::small(i), Eterm::small(0));
        }
        assert_eq!(meta(m).0, KIND_ROOT);
        // Absent keys: `{badkey, K}` from an empty walk, the heap untouched (bitmap miss,
        // other leaf, and through `put_many`).
        let used = heap.used_words();
        for absent in [Eterm::small(4096), Eterm::small(-7), Eterm::NIL] {
            assert_eq!(put_exact1(&mut heap, m, absent, Eterm::TRUE), Err(absent));
            assert_eq!(
                put_many(
                    &mut heap,
                    m,
                    &[(Eterm::small(1), Eterm::TRUE), (absent, Eterm::TRUE)],
                    true
                ),
                Err(absent)
            );
        }
        // The two-key batch above copied a path for its first (present) key only.
        let after_batches = heap.used_words();
        assert!(after_batches > used);
        // Present keys: replaced, everything else shared; same value is the same map.
        assert_eq!(
            put_exact1(&mut heap, m, Eterm::small(7), Eterm::small(0)),
            Ok(m)
        );
        let m2 = put_exact1(&mut heap, m, Eterm::small(7), Eterm::small(70)).unwrap();
        assert_eq!(size(m2), 4096);
        assert_eq!(get(m2, Eterm::small(7)), Some(Eterm::small(70)));
        assert_eq!(get(m, Eterm::small(7)), Some(Eterm::small(0)));
        for i in (0..4096).filter(|&i| i != 7) {
            assert_eq!(get(m2, Eterm::small(i)), Some(Eterm::small(0)));
        }
        let m3 = put_many(
            &mut heap,
            m2,
            &[
                (Eterm::small(1), Eterm::small(10)),
                (Eterm::small(4095), Eterm::small(40)),
            ],
            true,
        )
        .unwrap();
        assert_eq!(get(m3, Eterm::small(1)), Some(Eterm::small(10)));
        assert_eq!(get(m3, Eterm::small(4095)), Some(Eterm::small(40)));
        assert_eq!(get(m3, Eterm::small(7)), Some(Eterm::small(70)));
        assert_eq!(size(m3), 4096);
    }
    #[test]
    fn hamt_iterator_resumes_inside_a_collision_in_both_directions() {
        let mut heap = HeapFrag::new();
        let mut hashed: Vec<_> = (0..100)
            .map(|i| {
                (
                    if i < 70 { 0 } else { 1 },
                    Eterm::small(i),
                    Eterm::small(-i),
                )
            })
            .collect();
        let map = build_hamt(&mut heap, &mut hashed, 0, true);
        for reverse in [false, true] {
            let mut expected = entries(map);
            if reverse {
                expected.reverse();
            }
            let mut cursor = HamtIter::from_position(map, 0, reverse).unwrap();
            for pair in expected {
                let position = cursor.position().unwrap();
                let mut resumed = HamtIter::from_position(map, position, reverse).unwrap();
                assert_eq!(resumed.next(), Some(pair));
                assert_eq!(cursor.next(), Some(pair));
                assert_eq!(resumed.position(), cursor.position());
            }
            assert_eq!(cursor.next(), None);
            assert_eq!(cursor.position(), None);
        }
        assert!(HamtIter::from_position(map, u128::MAX, false).is_none());
    }

    #[test]
    fn prefix8_binary_comparison_matches_lexicographical_order() {
        let samples: &[&[u8]] = &[
            b"",
            b"\0",
            b"\0\0",
            b"\0a",
            b"a",
            b"a\0",
            b"a\0\0",
            b"a\0b",
            b"ab",
            b"abc",
            b"abcd",
            b"abcde",
            b"abcdef",
            b"abcdefg",
            b"abcdefgh",
            b"abcdefgh\0",
            b"abcdefgh1",
            b"abcdefgh2",
            b"abcdefgh1234567890",
            b"abcdefg\0",
            b"abcdefg\0a",
            b"a\0\0\0\0\0\0\0x",
            b"\xff",
            b"\xff\xff\xff\xff\xff\xff\xff\xff",
            b"\xff\xff\xff\xff\xff\xff\xff\xff\0",
        ];
        // Also test unaligned sub-slices (offset +1 from stack buffer).
        let mut unaligned_bufs: Vec<Vec<u8>> = Vec::with_capacity(samples.len());
        for s in samples {
            let mut v = Vec::with_capacity(s.len() + 1);
            v.push(0xAA);
            v.extend_from_slice(s);
            unaligned_bufs.push(v);
        }
        for (i, a) in samples.iter().enumerate() {
            let ua = &unaligned_bufs[i][1..];
            let ap = read_prefix8(ua);
            assert_eq!(ap, read_prefix8(a));
            for (j, b) in samples.iter().enumerate() {
                let ub = &unaligned_bufs[j][1..];
                let bp = read_prefix8(ub);
                assert_eq!(
                    cmp_bytes_prefix8(ap, ua, bp, ub),
                    a.cmp(b),
                    "mismatch for {:?} vs {:?}",
                    a,
                    b
                );
            }
        }
    }

    #[test]
    fn from_pairs_fast_paths_dedup_and_order_match_cmp_exact() {
        let mut heap = HeapFrag::new();

        // 1. All-binary flat map: duplicates (later wins), shared >8-byte prefix,
        //    embedded NULs, empty binary, and sub-binary at unaligned byte offset.
        let parent = heap::make_binary(&mut heap, b"Xabcdefgh2Y");
        let sub_unaligned = heap::make_sub_binary(&mut heap, parent, 8, 9 * 8);
        let raw_keys: &[&[u8]] = &[
            b"abcdefgh1",
            b"b",
            b"",
            b"a\0",
            b"a",
            b"abcdefgh",
            b"a\0b",
            b"b",
            b"abcdefgh1",
            b"abcdefgh\0",
        ];
        let mut bin_pairs: Vec<(Eterm, Eterm)> = raw_keys
            .iter()
            .enumerate()
            .map(|(i, s)| (heap::make_binary(&mut heap, s), Eterm::small(i as i64)))
            .collect();
        bin_pairs.push((sub_unaligned, Eterm::small(99)));
        let bmap = from_pairs(&mut heap, &bin_pairs);
        assert_eq!(size(bmap), 9);
        assert!(has_ordered_flat_parts(bmap));
        let b_entries = entries(bmap);
        for w in b_entries.windows(2) {
            assert_eq!(term::cmp_exact(w[0].0, w[1].0), Ordering::Less);
        }
        // Later duplicates must win: "b" at idx 7, "abcdefgh1" at idx 8.
        let kb = heap::make_binary(&mut heap, b"b");
        let k1 = heap::make_binary(&mut heap, b"abcdefgh1");
        let k2 = heap::make_binary(&mut heap, b"abcdefgh2");
        let k_miss = heap::make_binary(&mut heap, b"abcdefgh3");
        assert_eq!(get(bmap, kb), Some(Eterm::small(7)));
        assert_eq!(get(bmap, k1), Some(Eterm::small(8)));
        assert_eq!(get(bmap, k2), Some(Eterm::small(99)));
        assert_eq!(get(bmap, k_miss), None);

        // 2. All-small flat map: negative/positive/duplicates.
        let small_pairs = [
            (Eterm::small(10), Eterm::small(1)),
            (Eterm::small(-5), Eterm::small(2)),
            (Eterm::small(0), Eterm::small(3)),
            (Eterm::small(10), Eterm::small(4)),
            (Eterm::small(-5), Eterm::small(5)),
        ];
        let smap = from_pairs(&mut heap, &small_pairs);
        assert_eq!(size(smap), 3);
        assert_eq!(
            entries(smap),
            vec![
                (Eterm::small(-5), Eterm::small(5)),
                (Eterm::small(0), Eterm::small(3)),
                (Eterm::small(10), Eterm::small(4)),
            ]
        );

        // 3. Mixed keys (starts with binary, then non-byte-aligned bitstring + small + atom).
        let bit3 = heap::make_sub_binary(&mut heap, parent, 0, 3);
        let mixed_pairs = [
            (kb, Eterm::small(1)),
            (bit3, Eterm::small(2)),
            (Eterm::small(42), Eterm::small(3)),
            (Eterm::TRUE, Eterm::small(4)),
            (kb, Eterm::small(5)),
            (bit3, Eterm::small(6)),
        ];
        let mmap = from_pairs(&mut heap, &mixed_pairs);
        assert_eq!(size(mmap), 4);
        assert_eq!(get(mmap, kb), Some(Eterm::small(5)));
        assert_eq!(get(mmap, bit3), Some(Eterm::small(6)));
        assert_eq!(get(mmap, Eterm::small(42)), Some(Eterm::small(3)));
        assert_eq!(get(mmap, Eterm::TRUE), Some(Eterm::small(4)));
        let m_entries = entries(mmap);
        for w in m_entries.windows(2) {
            assert_eq!(term::cmp_exact(w[0].0, w[1].0), Ordering::Less);
        }

        // 4. Large map (> FLAT_MAX) exercises build_hamt stack children array.
        let large_pairs: Vec<(Eterm, Eterm)> = (0..64)
            .map(|i| {
                let s = format!("key_{i:02}_payload");
                (heap::make_binary(&mut heap, s.as_bytes()), Eterm::small(i))
            })
            .collect();
        let lmap = from_pairs(&mut heap, &large_pairs);
        assert_eq!(size(lmap), 64);
        assert!(flat_parts(lmap).is_none());
        for (k, v) in &large_pairs {
            assert_eq!(get(lmap, *k), Some(*v));
        }
    }

    #[test]
    fn flat_key_lookup_and_from_pairs_handle_bit_shifted_whole_byte_sub_binaries() {
        let mut heap = HeapFrag::new();
        // Pack `b"ab"` (`0x61, 0x62`) shifted right by 1 bit inside 3 bytes:
        // bit 0 = 1 (padding), bits 1..17 = 0x61 0x62, bits 17..24 = 0b1010101 (padding).
        let [b0, b1] = *b"ab";
        let packed = [
            0x80u8 | (b0 >> 1),
            (b0 << 7) | (b1 >> 1),
            (b1 << 7) | 0x55,
        ];
        let backing = heap::make_binary(&mut heap, &packed);
        let shifted = heap::make_sub_binary(&mut heap, backing, 1, 16);
        let aligned = heap::make_binary(&mut heap, b"ab");
        assert!(crate::binary::as_bytes(shifted).is_none());
        assert!(term::eq_exact(shifted, aligned));

        let k_other = heap::make_binary(&mut heap, b"zz");
        let m1 = from_pairs(
            &mut heap,
            &[(k_other, Eterm::small(1)), (shifted, Eterm::small(2))],
        );
        assert_eq!(size(m1), 2);
        assert_eq!(get(m1, aligned), Some(Eterm::small(2)));
        assert_eq!(get(m1, shifted), Some(Eterm::small(2)));
        assert_eq!(get(m1, k_other), Some(Eterm::small(1)));
        let e1 = entries(m1);
        assert_eq!(term::cmp_exact(e1[0].0, e1[1].0), Ordering::Less);

        // Duplicate across shifted + aligned keys: later wins.
        let m2 = from_pairs(
            &mut heap,
            &[
                (shifted, Eterm::small(10)),
                (k_other, Eterm::small(20)),
                (aligned, Eterm::small(30)),
            ],
        );
        assert_eq!(size(m2), 2);
        assert_eq!(get(m2, aligned), Some(Eterm::small(30)));
        assert_eq!(get(m2, shifted), Some(Eterm::small(30)));
    }

    #[test]
    fn small_flat_map_two_key_merge_and_equality_fast_paths() {
        let mut heap = HeapFrag::new();

        // 1. Two-key from_pairs: less, greater, and duplicate (later wins).
        let ka = heap::make_binary(&mut heap, b"a");
        let kb = heap::make_binary(&mut heap, b"b");
        let ka2 = heap::make_binary(&mut heap, b"a");
        let m_asc = from_pairs(&mut heap, &[(ka, Eterm::small(1)), (kb, Eterm::small(2))]);
        let m_desc = from_pairs(&mut heap, &[(kb, Eterm::small(2)), (ka2, Eterm::small(1))]);
        assert!(term::eq_exact(m_asc, m_desc));
        assert!(term::eq(m_asc, m_desc));
        let m_dup = from_pairs(&mut heap, &[(ka, Eterm::small(1)), (ka2, Eterm::small(9))]);
        assert_eq!(size(m_dup), 1);
        assert_eq!(get(m_dup, ka), Some(Eterm::small(9)));

        // 2. equal_flat_map: `==` vs `=:=` on values, and keys are always exact (`1 =/= 1.0`).
        let f1 = heap::make_float(&mut heap, 1.0);
        let m_int_val = from_pairs(&mut heap, &[(ka, Eterm::small(1)), (kb, Eterm::small(2))]);
        let m_flt_val = from_pairs(&mut heap, &[(ka2, f1), (kb, Eterm::small(2))]);
        assert!(term::eq(m_int_val, m_flt_val));
        assert!(!term::eq_exact(m_int_val, m_flt_val));

        let m_int_key = from_pairs(&mut heap, &[(Eterm::small(1), ka)]);
        let m_flt_key = from_pairs(&mut heap, &[(f1, ka2)]);
        assert!(!term::eq(m_int_key, m_flt_key));
        assert!(!term::eq_exact(m_int_key, m_flt_key));

        // Nested flat maps must compare accurately via iterative fallback.
        let m_nest1 = from_pairs(&mut heap, &[(ka, m_int_val), (kb, Eterm::TRUE)]);
        let m_nest2 = from_pairs(&mut heap, &[(ka2, m_flt_val), (kb, Eterm::TRUE)]);
        assert!(term::eq(m_nest1, m_nest2));
        assert!(!term::eq_exact(m_nest1, m_nest2));

        // 3. merge_ordered_flat_pairs: overlapping right-wins, >32 sum with overlap staying flat,
        //    and >32 unique returning None.
        let left_pairs: Vec<(Eterm, Eterm)> = (0..20i64)
            .map(|i| (Eterm::small(i), Eterm::small(i)))
            .collect();
        let right_pairs: Vec<(Eterm, Eterm)> = (10..30i64)
            .map(|i| (Eterm::small(i), Eterm::small(i + 100)))
            .collect();
        let ml = from_pairs(&mut heap, &left_pairs);
        let mr = from_pairs(&mut heap, &right_pairs);
        let (lk, lv) = flat_parts(ml).unwrap();
        let (rk, rv) = flat_parts(mr).unwrap();
        let mut out = [core::mem::MaybeUninit::<(Eterm, Eterm)>::uninit(); FLAT_MAX];
        let n = merge_ordered_flat_pairs(lk, lv, rk, rv, &mut out).expect("30 <= FLAT_MAX");
        assert_eq!(n, 30);
        let merged_slice = unsafe { core::slice::from_raw_parts(out.as_ptr().cast(), n) };
        let merged = make_flat(&mut heap, merged_slice);
        assert_eq!(get(merged, Eterm::small(5)), Some(Eterm::small(5)));
        assert_eq!(get(merged, Eterm::small(15)), Some(Eterm::small(115)));
        assert_eq!(get(merged, Eterm::small(29)), Some(Eterm::small(129)));

        // > 32 unique keys returns None so caller promotes to HAMT.
        let right_overflow: Vec<(Eterm, Eterm)> = (20..40i64)
            .map(|i| (Eterm::small(i), Eterm::small(i)))
            .collect();
        let mr_over = from_pairs(&mut heap, &right_overflow);
        let (rko, rvo) = flat_parts(mr_over).unwrap();
        assert!(merge_ordered_flat_pairs(lk, lv, rko, rvo, &mut out).is_none());
    }

    #[test]
    fn sort_flat_pairs_indices_matches_term_cmp_exact_on_atoms_and_heap_bins() {
        let mut heap = HeapFrag::new();

        // 1. Atom-key fast path: mix well-known/program atoms and dynamic atoms,
        //    common prefixes > 8 bytes, and duplicate keys (last value wins).
        let a_ok = Eterm::OK;
        let a_err = Eterm::ERROR;
        let a_true = Eterm::TRUE;
        let a_false = Eterm::FALSE;
        let a_p1 = Eterm::from_atom(crate::atom::intern("w3d22_prefix_alpha"));
        let a_p2 = Eterm::from_atom(crate::atom::intern("w3d22_prefix_beta"));
        let a_p3 = Eterm::from_atom(crate::atom::intern("w3d22_prefix_"));
        let a_p4 = Eterm::from_atom(crate::atom::intern("w3d22_pr")); // exact 8-byte prefix
        let a_short = Eterm::from_atom(crate::atom::intern("a"));
        let atom_pairs = [
            (a_p2, Eterm::small(1)),
            (a_ok, Eterm::small(2)),
            (a_p1, Eterm::small(3)),
            (a_true, Eterm::small(4)),
            (a_p3, Eterm::small(5)),
            (a_p2, Eterm::small(99)), // duplicate >8B prefix: last wins
            (a_false, Eterm::small(6)),
            (a_p4, Eterm::small(7)),
            (a_short, Eterm::small(8)),
            (a_err, Eterm::small(9)),
            (a_ok, Eterm::small(77)), // duplicate <=8B: last wins
        ];
        let mut out = [0u8; FLAT_MAX];
        let kept = sort_flat_pairs_indices(&atom_pairs, &mut out);
        assert_eq!(kept, 9);
        for w in 0..kept - 1 {
            let ka = atom_pairs[out[w] as usize].0;
            let kb = atom_pairs[out[w + 1] as usize].0;
            assert_eq!(
                term::cmp_exact(ka, kb),
                Ordering::Less,
                "atom sort order mismatch at {w}"
            );
        }
        let m_atom = from_pairs(&mut heap, &atom_pairs);
        assert_eq!(get(m_atom, a_p2), Some(Eterm::small(99)));
        assert_eq!(get(m_atom, a_ok), Some(Eterm::small(77)));
        assert_eq!(get(m_atom, a_p1), Some(Eterm::small(3)));
        assert_eq!(get(m_atom, a_p4), Some(Eterm::small(7)));

        // 2. HDR_HEAP_BIN fast path: lengths 0, 1, 7, 8, 9 with dirty tail padding
        //    (u64::MAX in unused tail bytes) + >8B common prefix + duplicates.
        let mut backing_bufs: Vec<Vec<u64>> = Vec::new();
        let mut make_dirty_heap_bin = |bytes: &[u8]| -> Eterm {
            let words = bytes.len().div_ceil(8);
            let mut buf = vec![u64::MAX; 2 + words];
            buf[0] = crate::term::header(abi::HDR_HEAP_BIN, 1 + words);
            buf[1] = (bytes.len() as u64) * 8;
            unsafe {
                let dst = buf.as_mut_ptr().add(2) as *mut u8;
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
            }
            let t = Eterm::make_boxed(buf.as_ptr());
            backing_bufs.push(buf);
            t
        };
        let b0 = make_dirty_heap_bin(b"");
        let b1_a = make_dirty_heap_bin(b"a");
        let b1_z = make_dirty_heap_bin(b"z");
        let b7 = make_dirty_heap_bin(b"1234567");
        let b8 = make_dirty_heap_bin(b"12345678");
        let b9_a = make_dirty_heap_bin(b"12345678a");
        let b9_b = make_dirty_heap_bin(b"12345678b");
        let b7_dup = make_dirty_heap_bin(b"1234567");
        let bin_pairs = [
            (b9_b, Eterm::small(1)),
            (b7, Eterm::small(2)),
            (b0, Eterm::small(3)),
            (b1_z, Eterm::small(4)),
            (b8, Eterm::small(5)),
            (b9_a, Eterm::small(6)),
            (b1_a, Eterm::small(7)),
            (b7_dup, Eterm::small(88)), // duplicate 7B key with dirty tail: last wins
        ];
        let kept_bin = sort_flat_pairs_indices(&bin_pairs, &mut out);
        assert_eq!(kept_bin, 7);
        for w in 0..kept_bin - 1 {
            let ka = bin_pairs[out[w] as usize].0;
            let kb = bin_pairs[out[w + 1] as usize].0;
            assert_eq!(
                term::cmp_exact(ka, kb),
                Ordering::Less,
                "heap-bin sort order mismatch at {w}"
            );
        }
        let m_bin = from_pairs(&mut heap, &bin_pairs);
        assert_eq!(get(m_bin, b7), Some(Eterm::small(88)));
        assert_eq!(get(m_bin, b0), Some(Eterm::small(3)));
        assert_eq!(get(m_bin, b8), Some(Eterm::small(5)));
        assert_eq!(get(m_bin, b9_a), Some(Eterm::small(6)));
        assert_eq!(get(m_bin, b9_b), Some(Eterm::small(1)));
        drop(backing_bufs);
    }

    #[test]
    fn from_pairs_unique_covers_flat_hamt_dups_and_exact_keys() {
        let mut heap = HeapFrag::new();

        // 0 and 1 entries
        let m0 = from_pairs_unique(&mut heap, &[]).expect("empty map");
        assert_eq!(size(m0), 0);
        let m1 = from_pairs_unique(&mut heap, &[(Eterm::OK, Eterm::small(1))]).expect("1-entry");
        assert_eq!(size(m1), 1);
        assert_eq!(get(m1, Eterm::OK), Some(Eterm::small(1)));

        // 2 entries: ordered, reversed, duplicate, and exact int vs float (1 =/= 1.0)
        let f1 = heap::make_float(&mut heap, 1.0);
        let m2_rev = from_pairs_unique(
            &mut heap,
            &[(Eterm::small(2), Eterm::small(20)), (Eterm::small(1), Eterm::small(10))],
        )
        .expect("2-entry reversed");
        assert_eq!(get(m2_rev, Eterm::small(1)), Some(Eterm::small(10)));
        assert_eq!(get(m2_rev, Eterm::small(2)), Some(Eterm::small(20)));
        assert!(
            from_pairs_unique(
                &mut heap,
                &[(Eterm::OK, Eterm::small(1)), (Eterm::OK, Eterm::small(2))]
            )
            .is_none()
        );
        let m2_exact = from_pairs_unique(
            &mut heap,
            &[(Eterm::small(1), Eterm::small(10)), (f1, Eterm::small(11))],
        )
        .expect("1 and 1.0 are distinct map keys");
        assert_eq!(size(m2_exact), 2);
        assert_eq!(get(m2_exact, Eterm::small(1)), Some(Eterm::small(10)));
        assert_eq!(get(m2_exact, f1), Some(Eterm::small(11)));

        // Flat boundary (FLAT_MAX = 32): unique succeeds, duplicate returns None
        let flat32: Vec<(Eterm, Eterm)> = (0..FLAT_MAX)
            .rev()
            .map(|i| {
                let k = Eterm::from_atom(crate::atom::intern(&format!("w3d64_k_{i:02}")));
                (k, Eterm::small(i as i64))
            })
            .collect();
        let m32 = from_pairs_unique(&mut heap, &flat32).expect("32 unique atom keys");
        assert_eq!(size(m32), FLAT_MAX);
        assert!(has_ordered_flat_parts(m32));
        for &(k, v) in &flat32 {
            assert_eq!(get(m32, k), Some(v));
        }
        let mut flat32_dup = flat32.clone();
        flat32_dup[FLAT_MAX - 1].0 = flat32_dup[0].0;
        assert!(from_pairs_unique(&mut heap, &flat32_dup).is_none());

        // HAMT boundary (FLAT_MAX + 1 = 33): unique succeeds, duplicate returns None
        let mut hamt33 = flat32;
        let k32 = Eterm::from_atom(crate::atom::intern("w3d64_k_32"));
        hamt33.push((k32, Eterm::small(32)));
        let m33 = from_pairs_unique(&mut heap, &hamt33).expect("33 unique atom keys (HAMT)");
        assert_eq!(size(m33), FLAT_MAX + 1);
        for &(k, v) in &hamt33 {
            assert_eq!(get(m33, k), Some(v));
        }
        let mut hamt33_dup = hamt33;
        hamt33_dup[FLAT_MAX].0 = hamt33_dup[5].0;
        assert!(from_pairs_unique(&mut heap, &hamt33_dup).is_none());
    }
}
