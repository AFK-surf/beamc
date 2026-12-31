//! Byte-slice tables and ordering shared by the native outliners.

use alloc::{vec, vec::Vec};

use crate::encode::FuncCode;

pub(super) const MAX_TAIL_INSNS: usize = 24;
pub(super) const MAX_CALL_INSNS: usize = 16;
pub(super) const MAX_CANDIDATES: usize = 250_000;

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) stub: usize,
    pub(super) is_tail: bool,
}

#[inline]
fn hash_bytes(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < bytes.len() {
        h ^= u64::from(bytes[i]);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    // Mix length and final avalanche.
    h ^= bytes.len() as u64;
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h
}

/// Compact open-addressed table mapping exact byte slices (stored by `(fi, start, end)` into
/// `codes`) to `(count, first_fi, first_start, first_end)`.
pub(super) struct SliceCounter<M> {
    max_entries: usize,
    /// Slot stores `entry_idx + 1`, or `0` for empty.
    slots: Vec<u32>,
    mask: usize,
    pub(super) entries: Vec<CounterEntry<M>>,
}

#[derive(Clone, Copy)]
pub(super) struct CounterEntry<M> {
    pub(super) hash: u64,
    pub(super) fi: u32,
    pub(super) metadata: M,
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) count: u32,
}

impl<M: Copy> SliceCounter<M> {
    pub(super) fn with_capacity(cap: usize, max_entries: usize) -> Self {
        let mut size = 1024usize;
        while size < cap * 2 {
            size <<= 1;
        }
        Self {
            max_entries,
            slots: vec![0; size],
            mask: size - 1,
            entries: Vec::with_capacity(cap),
        }
    }

    fn grow(&mut self) {
        let new_size = self.slots.len() * 2;
        let new_mask = new_size - 1;
        let mut new_slots = vec![0u32; new_size];
        let mut idx = 0usize;
        while idx < self.entries.len() {
            let mut pos = (self.entries[idx].hash as usize) & new_mask;
            while new_slots[pos] != 0 {
                pos = (pos + 1) & new_mask;
            }
            new_slots[pos] = (idx + 1) as u32;
            idx += 1;
        }
        self.slots = new_slots;
        self.mask = new_mask;
    }

    #[inline]
    pub(super) fn insert(&mut self, codes: &[FuncCode], fi: u32, metadata: M, start: u32, end: u32) {
        let bytes = &codes[fi as usize].text[start as usize..end as usize];
        let hash = hash_bytes(bytes);
        let at_cap = self.entries.len() >= self.max_entries;
        if !at_cap && (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mut pos = (hash as usize) & self.mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                if at_cap {
                    return;
                }
                let id = self.entries.len();
                self.entries.push(CounterEntry {
                    hash,
                    fi,
                    metadata,
                    start,
                    end,
                    count: 1,
                });
                self.slots[pos] = (id + 1) as u32;
                return;
            }
            let e = &mut self.entries[(slot - 1) as usize];
            if e.hash == hash && (e.end - e.start) == (end - start) {
                let existing = &codes[e.fi as usize].text[e.start as usize..e.end as usize];
                if existing == bytes {
                    e.count = e.count.saturating_add(1);
                    return;
                }
            }
            pos = (pos + 1) & self.mask;
        }
    }
}

/// Compact open-addressed lookup table from exact byte slice -> candidate index.
pub(super) struct CandIndex<M> {
    slots: Vec<u32>,
    mask: usize,
    pub(super) cands: Vec<CandInfo<M>>,
}

#[derive(Clone, Copy)]
pub(super) struct CandInfo<M> {
    pub(super) hash: u64,
    pub(super) fi: u32,
    pub(super) metadata: M,
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) net: i64,
}

impl<M> CandIndex<M> {
    pub(super) fn build(cands: Vec<CandInfo<M>>) -> Self {
        let mut size = 64usize;
        while size < cands.len() * 2 {
            size <<= 1;
        }
        let mask = size - 1;
        let mut slots = vec![0u32; size];
        let mut i = 0;
        while i < cands.len() {
            let mut pos = (cands[i].hash as usize) & mask;
            while slots[pos] != 0 {
                pos = (pos + 1) & mask;
            }
            slots[pos] = (i + 1) as u32;
            i += 1;
        }
        Self { slots, mask, cands }
    }

    #[inline]
    pub(super) fn get(&self, codes: &[FuncCode], bytes: &[u8]) -> Option<usize> {
        if self.cands.is_empty() {
            return None;
        }
        let hash = hash_bytes(bytes);
        let mut pos = (hash as usize) & self.mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                return None;
            }
            let ci = (slot - 1) as usize;
            let c = &self.cands[ci];
            if c.hash == hash && (c.end - c.start) as usize == bytes.len() {
                let target = &codes[c.fi as usize].text[c.start as usize..c.end as usize];
                if target == bytes {
                    return Some(ci);
                }
            }
            pos = (pos + 1) & self.mask;
        }
    }
}

pub(super) fn sort_cands_deterministic<M>(codes: &[FuncCode], cands: &mut [CandInfo<M>]) {
    // Longest-first avoids fragmenting long high-benefit sequences with tiny sub-sequences,
    // then breaks ties by total net savings and canonical byte order for determinism.
    cands.sort_unstable_by(|a, b| {
        (b.end - b.start)
            .cmp(&(a.end - a.start))
            .then_with(|| b.net.cmp(&a.net))
            .then_with(|| {
                let sa = &codes[a.fi as usize].text[a.start as usize..a.end as usize];
                let sb = &codes[b.fi as usize].text[b.start as usize..b.end as usize];
                sa.cmp(sb)
            })
    });
}

pub(super) fn sites_ranges(sites: &[Site]) -> Vec<(u32, u32, bool)> {
    let mut out = Vec::with_capacity(sites.len());
    for s in sites {
        out.push((s.start, s.end, s.is_tail));
    }
    out
}

#[cfg(test)]
pub(super) fn make_func(text: Vec<u8>, outline: crate::encode::OutlineInfo, sp_pc: u32) -> FuncCode {
    use crate::abi::{PclnEntry, StackMapEntry};
    use crate::encode::{empty_meta, FuncLayout};

    let mut meta = empty_meta();
    if sp_pc != u32::MAX {
        meta.stack_maps.push(StackMapEntry {
            pc_offset: sp_pc,
            frame_size: 32,
            roots: Vec::new(),
        });
        meta.pcln.push(PclnEntry {
            pc_offset: 0,
            mod_atom: 1,
            fun_atom: 2,
            arity: 1,
            line: 10,
            inline_parent: -1,
        });
        meta.pcln.push(PclnEntry {
            pc_offset: sp_pc,
            mod_atom: 1,
            fun_atom: 2,
            arity: 1,
            line: 25,
            inline_parent: -1,
        });
    }
    FuncCode {
        layout: FuncLayout {
            start: 0,
            len: text.len() as u32,
            safepoint_pcs: if sp_pc != u32::MAX { vec![sp_pc] } else { Vec::new() },
        },
        text,
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        prim_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        meta,
        align: 16,
        outline,
        steps: Vec::new(),
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::OutlineInfo;

    #[test]
    fn candidate_order_prefers_length_then_savings_then_bytes() {
        let codes = [make_func(vec![3, 0, 2, 0, 1, 0, 4, 0, 0, 5], OutlineInfo::default(), u32::MAX)];
        let mut cands = [(0, 2, 6), (2, 4, 7), (9, 10, 100), (4, 6, 7), (6, 9, 1)]
            .map(|(start, end, net)| CandInfo {
                hash: hash_bytes(&codes[0].text[start..end]),
                fi: 0,
                metadata: (),
                start: start as u32,
                end: end as u32,
                net,
            });
        sort_cands_deterministic(&codes, &mut cands);
        assert_eq!(cands.map(|cand| cand.start), [6, 4, 2, 0, 9]);

        let index = CandIndex::build(cands.to_vec());
        for (priority, cand) in cands.iter().enumerate() {
            let bytes = &codes[0].text[cand.start as usize..cand.end as usize];
            assert_eq!(index.get(&codes, bytes), Some(priority));
        }
        assert_eq!(index.get(&codes, &[0xff]), None);
    }

    #[test]
    fn capped_counter_keeps_counting_existing_slices() {
        let codes = [make_func(vec![1, 2, 1], OutlineInfo::default(), u32::MAX)];
        let mut counter = SliceCounter::with_capacity(1, 1);
        counter.insert(&codes, 0, 10, 0, 1);
        counter.insert(&codes, 0, 20, 1, 2);
        counter.insert(&codes, 0, 30, 2, 3);
        assert_eq!(counter.entries.len(), 1);
        let entry = counter.entries[0];
        assert_eq!((entry.start, entry.metadata, entry.count), (0, 10, 2));
    }
}
