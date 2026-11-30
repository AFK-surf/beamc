//! Global atom table construction and closure-free sorting helpers (Aeneas subset:
//! no `HashMap`/`BTreeMap`, no closures, no `Vec::pop`/`remove`).
//!
//! Atom ids are assigned in order of first appearance; the 25 frozen well-known atoms are
//! always appended first, so they receive ids `0..25` exactly as `abi.rs` requires.

use alloc::string::String;
use alloc::vec::Vec;

/// Bytewise comparison: -1 / 0 / 1.
pub fn cmp_bytes(a: &[u8], b: &[u8]) -> i32 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0;
    let mut res = 0;
    while i < n && res == 0 {
        if a[i] < b[i] {
            res = -1;
        } else if a[i] > b[i] {
            res = 1;
        }
        i += 1;
    }
    if res != 0 {
        res
    } else if a.len() < b.len() {
        -1
    } else if a.len() > b.len() {
        1
    } else {
        0
    }
}

/// Stable bottom-up merge sort of `idx` by `names[idx]` (ties keep input order).
pub fn sort_by_name(idx: &mut [u32], names: &[String]) {
    let n = idx.len();
    let mut buf: Vec<u32> = Vec::new();
    buf.resize(n, 0);
    let mut width = 1;
    while width < n {
        let mut lo = 0;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n {
                lo + 2 * width
            } else {
                n
            };
            merge_names(idx, &mut buf, lo, mid, hi, names);
            lo += 2 * width;
        }
        let mut k = 0;
        while k < n {
            idx[k] = buf[k];
            k += 1;
        }
        width *= 2;
    }
}

fn merge_names(src: &[u32], dst: &mut [u32], lo: usize, mid: usize, hi: usize, names: &[String]) {
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    while k < hi {
        let take_left = if i < mid && j < hi {
            cmp_bytes(
                names[src[i] as usize].as_bytes(),
                names[src[j] as usize].as_bytes(),
            ) <= 0
        } else {
            i < mid
        };
        if take_left {
            dst[k] = src[i];
            i += 1;
        } else {
            dst[k] = src[j];
            j += 1;
        }
        k += 1;
    }
}

/// Stable bottom-up merge sort of `(key, payload)` pairs by `key`.
pub fn sort_pairs(v: &mut [(u64, u32)]) {
    let n = v.len();
    let mut buf: Vec<(u64, u32)> = Vec::new();
    buf.resize(n, (0, 0));
    let mut width = 1;
    while width < n {
        let mut lo = 0;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n {
                lo + 2 * width
            } else {
                n
            };
            merge_pairs(v, &mut buf, lo, mid, hi);
            lo += 2 * width;
        }
        let mut k = 0;
        while k < n {
            v[k] = buf[k];
            k += 1;
        }
        width *= 2;
    }
}

fn merge_pairs(src: &[(u64, u32)], dst: &mut [(u64, u32)], lo: usize, mid: usize, hi: usize) {
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    while k < hi {
        let take_left = if i < mid && j < hi {
            src[i].0 <= src[j].0
        } else {
            i < mid
        };
        if take_left {
            dst[k] = src[i];
            i += 1;
        } else {
            dst[k] = src[j];
            j += 1;
        }
        k += 1;
    }
}

/// Binary search a sorted `(key, payload)` vector; returns the payload of the first match.
pub fn find_pair(v: &[(u64, u32)], key: u64) -> Option<u32> {
    let mut lo = 0;
    let mut hi = v.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if v[mid].0 < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < v.len() && v[lo].0 == key {
        Some(v[lo].1)
    } else {
        None
    }
}

/// Collects atom names in appearance order, then assigns ids by first appearance.
pub struct AtomCollector {
    pub appearances: Vec<String>,
}

pub struct AtomTable {
    /// Atom names by global id.
    pub names: Vec<String>,
    /// Global ids sorted by name (for binary search).
    pub sorted: Vec<u32>,
    /// Global id of every appearance, in appearance order.
    pub appearance_ids: Vec<u32>,
}

impl AtomCollector {
    pub fn new() -> Self {
        AtomCollector {
            appearances: Vec::new(),
        }
    }

    /// Record one appearance; returns its appearance index.
    pub fn add(&mut self, name: &str) -> u32 {
        self.appearances.push(String::from(name));
        (self.appearances.len() - 1) as u32
    }

    pub fn finish(self) -> AtomTable {
        let n = self.appearances.len();
        let mut order: Vec<u32> = Vec::with_capacity(n);
        let mut i = 0;
        while i < n {
            order.push(i as u32);
            i += 1;
        }
        sort_by_name(&mut order, &self.appearances);
        // rep[a] = first (lowest) appearance with the same name (stable sort => group head).
        let mut rep: Vec<u32> = Vec::new();
        rep.resize(n, 0);
        let mut k = 0;
        while k < n {
            let a = order[k];
            if k > 0
                && cmp_bytes(
                    self.appearances[order[k - 1] as usize].as_bytes(),
                    self.appearances[a as usize].as_bytes(),
                ) == 0
            {
                rep[a as usize] = rep[order[k - 1] as usize];
            } else {
                rep[a as usize] = a;
            }
            k += 1;
        }
        let mut ids: Vec<u32> = Vec::new();
        ids.resize(n, 0);
        let mut names: Vec<String> = Vec::new();
        i = 0;
        while i < n {
            if rep[i] as usize == i {
                ids[i] = names.len() as u32;
                names.push(self.appearances[i].clone());
            } else {
                ids[i] = ids[rep[i] as usize];
            }
            i += 1;
        }
        let mut sorted: Vec<u32> = Vec::with_capacity(names.len());
        k = 0;
        while k < n {
            let a = order[k] as usize;
            if rep[a] as usize == a {
                sorted.push(ids[a]);
            }
            k += 1;
        }
        AtomTable {
            names,
            sorted,
            appearance_ids: ids,
        }
    }
}

impl AtomTable {
    pub fn lookup(&self, name: &str) -> Option<u32> {
        let key = name.as_bytes();
        let mut lo = 0;
        let mut hi = self.sorted.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if cmp_bytes(self.names[self.sorted[mid] as usize].as_bytes(), key) < 0 {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo < self.sorted.len()
            && cmp_bytes(self.names[self.sorted[lo] as usize].as_bytes(), key) == 0
        {
            Some(self.sorted[lo])
        } else {
            None
        }
    }
}
