//! Aeneas-friendly containers: dense bit sets and an index-cursor stack (no `Vec::pop`).

use alloc::vec::Vec;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitSet {
    pub words: Vec<u64>,
}

impl BitSet {
    pub fn new(n: usize) -> BitSet {
        let mut words = Vec::new();
        words.resize(n.div_ceil(64), 0u64);
        BitSet { words }
    }

    pub fn contains(&self, i: usize) -> bool {
        let w = i / 64;
        if w >= self.words.len() {
            false
        } else {
            (self.words[w] >> (i % 64)) & 1 == 1
        }
    }

    /// Returns `true` when the bit was newly set.
    pub fn insert(&mut self, i: usize) -> bool {
        let w = i / 64;
        if w >= self.words.len() {
            self.words.resize(w + 1, 0u64);
        }
        let mask = 1u64 << (i % 64);
        let old = self.words[w];
        self.words[w] = old | mask;
        old & mask == 0
    }

    pub fn clear_bit(&mut self, i: usize) {
        let w = i / 64;
        if w < self.words.len() {
            self.words[w] &= !(1u64 << (i % 64));
        }
    }

    /// `self |= other`; returns `true` when `self` changed.
    pub fn union_with(&mut self, other: &BitSet) -> bool {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0u64);
        }
        let mut changed = false;
        let mut i = 0;
        while i < other.words.len() {
            let n = self.words[i] | other.words[i];
            if n != self.words[i] {
                self.words[i] = n;
                changed = true;
            }
            i += 1;
        }
        changed
    }

    /// `self ⊆ other`.
    pub fn is_subset(&self, other: &BitSet) -> bool {
        let mut ok = true;
        let mut w = 0;
        while w < self.words.len() {
            let o = if w < other.words.len() { other.words[w] } else { 0u64 };
            if self.words[w] & !o != 0 {
                ok = false;
            }
            w += 1;
        }
        ok
    }

    pub fn copy_from(&mut self, other: &BitSet) {
        self.words.resize(other.words.len(), 0u64);
        let mut i = 0;
        while i < other.words.len() {
            self.words[i] = other.words[i];
            i += 1;
        }
    }
}

/// Explicit LIFO stack with an index cursor (Aeneas models `push` + indexing, not `pop`).
#[derive(Debug, Clone)]
pub struct Stack<T: Copy> {
    items: Vec<T>,
    len: usize,
}

impl<T: Copy> Stack<T> {
    pub fn new() -> Stack<T> {
        Stack {
            items: Vec::new(),
            len: 0,
        }
    }

    pub fn push(&mut self, x: T) {
        if self.len < self.items.len() {
            self.items[self.len] = x;
        } else {
            self.items.push(x);
        }
        self.len += 1;
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Precondition: `!is_empty()`.
    pub fn take(&mut self) -> T {
        self.len -= 1;
        self.items[self.len]
    }

    pub fn top_mut(&mut self) -> &mut T {
        &mut self.items[self.len - 1]
    }
}

impl<T: Copy> Default for Stack<T> {
    fn default() -> Self {
        Stack::new()
    }
}

/// In-place heap sort of `u64` keys (no closures, no `slice::sort`).
pub fn sort_u64(v: &mut [u64]) {
    let n = v.len();
    if n < 2 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        sift_down(v, start, n);
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        v.swap(0, end);
        sift_down(v, 0, end);
    }
}

fn sift_down(v: &mut [u64], start: usize, end: usize) {
    let mut root = start;
    let mut done = false;
    while !done {
        let child = 2 * root + 1;
        if child >= end {
            done = true;
        } else {
            let mut sw = root;
            if v[sw] < v[child] {
                sw = child;
            }
            if child + 1 < end && v[sw] < v[child + 1] {
                sw = child + 1;
            }
            if sw == root {
                done = true;
            } else {
                v.swap(root, sw);
                root = sw;
            }
        }
    }
}
