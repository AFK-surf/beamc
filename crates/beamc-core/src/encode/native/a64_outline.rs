//! Cross-function AArch64 machine-code outliner (Pure Tail `b` + Safe Subsequence `bl`/`ret`).
//!
//! Operates on post-relax `FuncCode`s right before `cold_pool::append` and `assemble_functions`:
//! - **Pure Tail Outlining (`b rel26`)**: shares identical pure `Ret` / `FrameExit + Ret` tails
//!   across all functions (including zero-frame leaf functions) with zero extra stack depth and
//!   zero `LR` clobber.
//! - **Safe Subsequence Call-Outlining (`bl rel26` + shared `ret`)**: shares identical
//!   straight-line pure instruction slices (zero safepoints, zero branches, zero relocs/fixups,
//!   zero `LR` reads/writes, zero `SP` writes). Because `bl` does not modify `SP`, `[sp, #off]`
//!   loads/stores inside framed functions (`frame_size > 0`, strictly where `LR` is saved on the
//!   stack after `FrameEnter` and before `FrameExit`) can be outlined directly with zero offset
//!   adjustment. Loop bodies (`FLAG_IN_LOOP`), recursive SCCs, and hot callees within
//!   `HOT_PROTECT_HOPS` (4) hot-edge hops are excluded from Pass B `bl`-outlining to protect
//!   throughput while preserving Pass A pure tail sharing (`b`).
//!
//! Outlined stubs are emitted into the `.text` pool with `FuncLayout` + `FuncFixup` entries so
//! `branch_islands::resolve` patches every `b`/`bl` with full range checking. Outlining is gated
//! on `total_text <= MAX_OUTLINE_TEXT` (112 MiB < 128 MiB `BRANCH_REACH`) so `branch_islands`
//! never inserts a veneer (which would clobber `IP0`/`S0`) for an outlined site.

use alloc::vec;
use alloc::vec::Vec;

use crate::encode::aarch64::{b, bl, A64Emitter, RET};
use crate::encode::{enc_err, patch_u32, read_u32, FuncCode, FuncFixup, FuncLayout, OutlinePatch};
use crate::CompileError;

pub(in crate::encode) use super::{
    OUTLINE_FLAG_COLD as FLAG_COLD, OUTLINE_FLAG_IN_LOOP as FLAG_IN_LOOP,
    OUTLINE_FLAG_NO_CALL_OUTLINE as FLAG_NO_CALL_OUTLINE, OUTLINE_FLAG_TAIL as FLAG_TAIL,
};

const SITE_BYTES: usize = 4; // `b rel26` or `bl rel26`
const CALL_STUB_OVERHEAD: usize = 4; // trailing `ret`
const TAIL_STUB_OVERHEAD: usize = 0; // tail already ends with `ret`
const MIN_TAIL_BYTES: usize = 8;
const MIN_CALL_BYTES: usize = 8;
const MAX_TAIL_INSNS: usize = 24;
const MAX_CALL_INSNS: usize = 16;
const MAX_CANDIDATES: usize = 250_000;
const MAX_COUNTER_ENTRIES: usize = 1_000_000;
const MAX_CALL_OCCS: usize = 2_000_000;
/// Leave 16 MiB headroom below AArch64 `BRANCH_REACH` (128 MiB) so direct `b`/`bl` sites to
/// outlined stubs never need a `branch_islands` veneer (which clobbers `IP0`/`S0`).
pub(in crate::encode) const MAX_OUTLINE_TEXT_BYTES: usize = 112 * 1024 * 1024;

struct OutlinedStub {
    bytes: Vec<u8>,
    is_tail: bool,
}

struct PoolFixup {
    func: usize,
    /// Byte offset of the `b(0)` / `bl(0)` instruction inside the rewritten `FuncCode::text`.
    pos: u32,
    stub: usize,
}

#[derive(Default)]
pub(in crate::encode) struct OutlinedPool {
    stubs: Vec<OutlinedStub>,
    fixups: Vec<PoolFixup>,
}

#[cfg(test)]
impl OutlinedPool {
    pub(in crate::encode) fn has_call_stub(&self) -> bool {
        self.stubs.iter().any(|s| !s.is_tail)
    }
}

#[derive(Clone, Copy)]
struct Site {
    start: u32,
    end: u32,
    stub: usize,
    is_tail: bool,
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
    h ^= bytes.len() as u64;
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h
}

struct SliceCounter {
    slots: Vec<u32>,
    mask: usize,
    entries: Vec<CounterEntry>,
}

#[derive(Clone, Copy)]
struct CounterEntry {
    hash: u64,
    fi: u32,
    start: u32,
    end: u32,
    count: u32,
}

impl SliceCounter {
    fn with_capacity(cap: usize) -> Self {
        let mut size = 1024usize;
        while size < cap * 2 {
            size <<= 1;
        }
        Self {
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
    fn insert(&mut self, codes: &[FuncCode], fi: u32, start: u32, end: u32) {
        let bytes = &codes[fi as usize].text[start as usize..end as usize];
        let hash = hash_bytes(bytes);
        let at_cap = self.entries.len() >= MAX_COUNTER_ENTRIES;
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

struct CandIndex {
    slots: Vec<u32>,
    mask: usize,
    cands: Vec<CandInfo>,
}

#[derive(Clone, Copy)]
struct CandInfo {
    hash: u64,
    fi: u32,
    start: u32,
    end: u32,
    net: i64,
}

impl CandIndex {
    fn build(cands: Vec<CandInfo>) -> Self {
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
    fn get(&self, codes: &[FuncCode], bytes: &[u8]) -> Option<usize> {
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

/// Run cross-function tail + safe subsequence outlining across `codes`, rewriting functions in
/// place and returning the deduplicated stub pool to emit before `branch_islands::resolve`.
pub(in crate::encode) fn outline_program(codes: &mut [FuncCode]) -> Result<OutlinedPool, CompileError> {
    outline_program_with_limit(codes, MAX_OUTLINE_TEXT_BYTES)
}

fn outline_program_with_limit(
    codes: &mut [FuncCode],
    max_text: usize,
) -> Result<OutlinedPool, CompileError> {
    if codes.len() < 2 {
        return Ok(OutlinedPool::default());
    }

    let mut total_runs = 0usize;
    let mut total_text = 0usize;
    let mut fi = 0;
    while fi < codes.len() {
        total_runs += codes[fi].outline.runs.len();
        total_text = total_text.saturating_add(codes[fi].text.len());
        fi += 1;
    }
    if total_runs == 0 || total_text > max_text {
        return Ok(OutlinedPool::default());
    }

    // Protect hot paths of recursive SCCs and their hot callees within `HOT_PROTECT_HOPS` (4) hops
    // from Pass B `bl`-outlining (`FLAG_NO_CALL_OUTLINE`), while preserving Pass A pure tail sharing (`b`).
    let protect_hot = super::collect_hot_protected_funcs(codes);
    fi = 0;
    while fi < codes.len() {
        if protect_hot[fi] {
            let runs = &mut codes[fi].outline.runs;
            let mut ri = 0;
            while ri < runs.len() {
                if (runs[ri].flags & FLAG_COLD) == 0 {
                    runs[ri].flags |= FLAG_NO_CALL_OUTLINE;
                }
                ri += 1;
            }
        }
        fi += 1;
    }

    let mut pool = OutlinedPool::default();
    let mut per_func_sites: Vec<Vec<Site>> = vec![Vec::new(); codes.len()];

    let mut run_call_limit: Vec<Vec<u16>> = Vec::with_capacity(codes.len());
    fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut limits = Vec::with_capacity(runs.len());
        let mut ri = 0;
        while ri < runs.len() {
            limits.push(runs[ri].call_end_count);
            ri += 1;
        }
        run_call_limit.push(limits);
        fi += 1;
    }

    // Pass A: Pure Tail Outlining (`b rel26`, zero LR clobber, zero stack depth).
    outline_tails(codes, &mut run_call_limit, &mut per_func_sites, &mut pool);

    // Pass B: Safe Subsequence Call-Outlining (`bl rel26` + shared `ret`).
    outline_subseqs(codes, &run_call_limit, &mut per_func_sites, &mut pool);

    if pool.stubs.is_empty() {
        return Ok(pool);
    }

    // Pass C: Rewrite each modified FuncCode and remap local branches/metadata.
    fi = 0;
    while fi < codes.len() {
        if !per_func_sites[fi].is_empty() {
            rewrite_function(fi, &mut codes[fi], &mut per_func_sites[fi], &mut pool.fixups)?;
        }
        fi += 1;
    }

    Ok(pool)
}

fn outline_tails(
    codes: &[FuncCode],
    run_call_limit: &mut [Vec<u16>],
    per_func_sites: &mut [Vec<Site>],
    pool: &mut OutlinedPool,
) {
    let mut counter = SliceCounter::with_capacity(4096);
    let mut fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut ri = 0;
        while ri < runs.len() {
            let run = &runs[ri];
            if (run.flags & FLAG_TAIL) != 0
                && (run.flags & FLAG_IN_LOOP) == 0
                && !run.insn_ends.is_empty()
            {
                let m = run.insn_ends.len();
                let end = run.start + u32::from(run.insn_ends[m - 1]);
                let min_k = m.saturating_sub(MAX_TAIL_INSNS);
                let mut k = m;
                while k > min_k {
                    k -= 1;
                    let s = run.start + if k == 0 { 0 } else { u32::from(run.insn_ends[k - 1]) };
                    let bytes = (end - s) as usize;
                    if bytes >= MIN_TAIL_BYTES {
                        counter.insert(codes, fi as u32, s, end);
                    }
                }
            }
            ri += 1;
        }
        fi += 1;
    }

    let mut cands: Vec<CandInfo> = Vec::new();
    let mut ei = 0;
    while ei < counter.entries.len() {
        let e = counter.entries[ei];
        let bytes = (e.end - e.start) as usize;
        if e.count >= 2 && bytes >= MIN_TAIL_BYTES {
            let net = (e.count as i64) * ((bytes - SITE_BYTES) as i64)
                - ((bytes + TAIL_STUB_OVERHEAD) as i64);
            if net > 0 {
                cands.push(CandInfo {
                    hash: e.hash,
                    fi: e.fi,
                    start: e.start,
                    end: e.end,
                    net,
                });
            }
        }
        ei += 1;
    }
    drop(counter);
    if cands.is_empty() {
        return;
    }
    if cands.len() > MAX_CANDIDATES {
        cands.select_nth_unstable_by(MAX_CANDIDATES, |a, b| {
            b.net
                .cmp(&a.net)
                .then_with(|| (b.end - b.start).cmp(&(a.end - a.start)))
                .then_with(|| {
                    let sa = &codes[a.fi as usize].text[a.start as usize..a.end as usize];
                    let sb = &codes[b.fi as usize].text[b.start as usize..b.end as usize];
                    sa.cmp(sb)
                })
        });
        cands = cands[..MAX_CANDIDATES].to_vec();
    }
    sort_cands_deterministic(codes, &mut cands);

    let index = CandIndex::build(cands);
    type TailOcc = (u32, u32, u16, u32, u32);
    let mut occ: Vec<Vec<TailOcc>> = vec![Vec::new(); index.cands.len()];

    fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut ri = 0;
        while ri < runs.len() {
            let run = &runs[ri];
            if (run.flags & FLAG_TAIL) != 0
                && (run.flags & FLAG_IN_LOOP) == 0
                && !run.insn_ends.is_empty()
            {
                let m = run.insn_ends.len();
                let end = run.start + u32::from(run.insn_ends[m - 1]);
                let min_k = m.saturating_sub(MAX_TAIL_INSNS);
                let mut k = m;
                while k > min_k {
                    k -= 1;
                    let s = run.start + if k == 0 { 0 } else { u32::from(run.insn_ends[k - 1]) };
                    let bytes = (end - s) as usize;
                    if bytes >= MIN_TAIL_BYTES {
                        let slice = &codes[fi].text[s as usize..end as usize];
                        if let Some(ci) = index.get(codes, slice) {
                            occ[ci].push((fi as u32, ri as u32, k as u16, s, end));
                        }
                    }
                }
            }
            ri += 1;
        }
        fi += 1;
    }

    let mut run_used: Vec<Vec<bool>> = Vec::with_capacity(codes.len());
    fi = 0;
    while fi < codes.len() {
        run_used.push(vec![false; codes[fi].outline.runs.len()]);
        fi += 1;
    }

    let mut ci = 0;
    while ci < index.cands.len() {
        let cand = index.cands[ci];
        let bytes = (cand.end - cand.start) as usize;
        let mut avail = 0usize;
        let mut oi = 0;
        while oi < occ[ci].len() {
            let (f_idx, r_idx, _, _, _) = occ[ci][oi];
            if !run_used[f_idx as usize][r_idx as usize] {
                avail += 1;
            }
            oi += 1;
        }
        let net = (avail as i64) * ((bytes - SITE_BYTES) as i64)
            - ((bytes + TAIL_STUB_OVERHEAD) as i64);
        if avail >= 2 && net > 0 {
            let stub_id = pool.stubs.len();
            let stub_bytes =
                codes[cand.fi as usize].text[cand.start as usize..cand.end as usize].to_vec();
            pool.stubs.push(OutlinedStub {
                bytes: stub_bytes,
                is_tail: true,
            });
            oi = 0;
            while oi < occ[ci].len() {
                let (f_idx, r_idx, k, s, e) = occ[ci][oi];
                let fu = f_idx as usize;
                let ru = r_idx as usize;
                if !run_used[fu][ru] {
                    run_used[fu][ru] = true;
                    if k < run_call_limit[fu][ru] {
                        run_call_limit[fu][ru] = k;
                    }
                    per_func_sites[fu].push(Site {
                        start: s,
                        end: e,
                        stub: stub_id,
                        is_tail: true,
                    });
                }
                oi += 1;
            }
        }
        ci += 1;
    }
}

fn outline_subseqs(
    codes: &[FuncCode],
    run_call_limit: &[Vec<u16>],
    per_func_sites: &mut [Vec<Site>],
    pool: &mut OutlinedPool,
) {
    let mut counter = SliceCounter::with_capacity(32_768);
    let mut fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut ri = 0;
        while ri < runs.len() {
            let run = &runs[ri];
            if (run.flags & (FLAG_IN_LOOP | FLAG_NO_CALL_OUTLINE)) == 0 {
                let limit = run_call_limit[fi][ri] as usize;
                let mut a = 0;
                while a < limit {
                    let s = run.start + if a == 0 { 0 } else { u32::from(run.insn_ends[a - 1]) };
                    let max_b = (a + MAX_CALL_INSNS).min(limit);
                    let mut b_idx = a + 1;
                    while b_idx <= max_b {
                        let e = run.start + u32::from(run.insn_ends[b_idx - 1]);
                        let bytes = (e - s) as usize;
                        if bytes >= MIN_CALL_BYTES {
                            counter.insert(codes, fi as u32, s, e);
                        }
                        b_idx += 1;
                    }
                    a += 1;
                }
            }
            ri += 1;
        }
        fi += 1;
    }

    let mut cands: Vec<CandInfo> = Vec::new();
    let mut ei = 0;
    while ei < counter.entries.len() {
        let e = counter.entries[ei];
        let bytes = (e.end - e.start) as usize;
        if e.count >= 2 && bytes >= MIN_CALL_BYTES {
            let net = (e.count as i64) * ((bytes - SITE_BYTES) as i64)
                - ((bytes + CALL_STUB_OVERHEAD) as i64);
            if net > 0 {
                cands.push(CandInfo {
                    hash: e.hash,
                    fi: e.fi,
                    start: e.start,
                    end: e.end,
                    net,
                });
            }
        }
        ei += 1;
    }
    drop(counter);
    if cands.is_empty() {
        return;
    }
    if cands.len() > MAX_CANDIDATES {
        cands.select_nth_unstable_by(MAX_CANDIDATES, |a, b| {
            b.net
                .cmp(&a.net)
                .then_with(|| (b.end - b.start).cmp(&(a.end - a.start)))
                .then_with(|| {
                    let sa = &codes[a.fi as usize].text[a.start as usize..a.end as usize];
                    let sb = &codes[b.fi as usize].text[b.start as usize..b.end as usize];
                    sa.cmp(sb)
                })
        });
        cands = cands[..MAX_CANDIDATES].to_vec();
    }
    sort_cands_deterministic(codes, &mut cands);

    let index = CandIndex::build(cands);
    type CallOcc = (u32, u32, u16, u16, u32, u32);
    let mut occ: Vec<Vec<CallOcc>> = vec![Vec::new(); index.cands.len()];
    let mut total_occs = 0usize;

    fi = 0;
    while fi < codes.len() && total_occs < MAX_CALL_OCCS {
        let runs = &codes[fi].outline.runs;
        let mut ri = 0;
        while ri < runs.len() && total_occs < MAX_CALL_OCCS {
            let run = &runs[ri];
            if (run.flags & (FLAG_IN_LOOP | FLAG_NO_CALL_OUTLINE)) == 0 {
                let limit = run_call_limit[fi][ri] as usize;
                let mut a = 0;
                while a < limit && total_occs < MAX_CALL_OCCS {
                    let s = run.start + if a == 0 { 0 } else { u32::from(run.insn_ends[a - 1]) };
                    let max_b = (a + MAX_CALL_INSNS).min(limit);
                    let mut b_idx = a + 1;
                    while b_idx <= max_b && total_occs < MAX_CALL_OCCS {
                        let e = run.start + u32::from(run.insn_ends[b_idx - 1]);
                        let bytes = (e - s) as usize;
                        if bytes >= MIN_CALL_BYTES {
                            let slice = &codes[fi].text[s as usize..e as usize];
                            if let Some(ci) = index.get(codes, slice) {
                                occ[ci].push((fi as u32, ri as u32, a as u16, b_idx as u16, s, e));
                                total_occs += 1;
                            }
                        }
                        b_idx += 1;
                    }
                    a += 1;
                }
            }
            ri += 1;
        }
        fi += 1;
    }

    let mut covered: Vec<Vec<Vec<bool>>> = Vec::with_capacity(codes.len());
    fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut rcov = Vec::with_capacity(runs.len());
        let mut ri = 0;
        while ri < runs.len() {
            rcov.push(vec![false; run_call_limit[fi][ri] as usize]);
            ri += 1;
        }
        covered.push(rcov);
        fi += 1;
    }

    let mut ci = 0;
    while ci < index.cands.len() {
        let cand = index.cands[ci];
        let bytes = (cand.end - cand.start) as usize;
        let mut chosen: Vec<CallOcc> = Vec::new();
        let mut last_f = u32::MAX;
        let mut last_r = u32::MAX;
        let mut last_b = 0u16;
        let mut oi = 0;
        while oi < occ[ci].len() {
            let item = occ[ci][oi];
            let (f_idx, r_idx, a, b_idx, _, _) = item;
            if f_idx == last_f && r_idx == last_r && a < last_b {
                oi += 1;
                continue;
            }
            let cov = &covered[f_idx as usize][r_idx as usize];
            let mut overlap = false;
            let mut k = a as usize;
            while k < b_idx as usize {
                if cov[k] {
                    overlap = true;
                    break;
                }
                k += 1;
            }
            if !overlap {
                chosen.push(item);
                last_f = f_idx;
                last_r = r_idx;
                last_b = b_idx;
            }
            oi += 1;
        }
        let avail = chosen.len();
        let net = (avail as i64) * ((bytes - SITE_BYTES) as i64)
            - ((bytes + CALL_STUB_OVERHEAD) as i64);
        if avail >= 2 && net > 0 {
            let stub_id = pool.stubs.len();
            let stub_bytes =
                codes[cand.fi as usize].text[cand.start as usize..cand.end as usize].to_vec();
            pool.stubs.push(OutlinedStub {
                bytes: stub_bytes,
                is_tail: false,
            });
            let mut k = 0;
            while k < chosen.len() {
                let (f_idx, r_idx, a, b_idx, s, e) = chosen[k];
                let cov = &mut covered[f_idx as usize][r_idx as usize];
                let mut m = a as usize;
                while m < b_idx as usize {
                    cov[m] = true;
                    m += 1;
                }
                per_func_sites[f_idx as usize].push(Site {
                    start: s,
                    end: e,
                    stub: stub_id,
                    is_tail: false,
                });
                k += 1;
            }
        }
        ci += 1;
    }
}

fn sort_cands_deterministic(codes: &[FuncCode], cands: &mut [CandInfo]) {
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

fn rewrite_function(
    fi: usize,
    code: &mut FuncCode,
    sites: &mut [Site],
    fixups: &mut Vec<PoolFixup>,
) -> Result<(), CompileError> {
    sites.sort_unstable_by_key(|s| s.start);

    let mut removed = Vec::with_capacity(sites.len() + 1);
    removed.push(0u32);
    let mut total_removed = 0u32;
    let mut i = 0;
    while i < sites.len() {
        let s = sites[i];
        if (s.start & 3) != 0 || (s.end & 3) != 0 {
            return Err(enc_err("aarch64 outliner: unaligned site"));
        }
        if s.end <= s.start + SITE_BYTES as u32 {
            return Err(enc_err("aarch64 outliner: non-shrinking site"));
        }
        if i > 0 && s.start < sites[i - 1].end {
            return Err(enc_err("aarch64 outliner: overlapping sites"));
        }
        total_removed += (s.end - s.start) - SITE_BYTES as u32;
        removed.push(total_removed);
        i += 1;
    }

    let remap = |pc: u32| -> u32 {
        if pc == u32::MAX {
            return u32::MAX;
        }
        let idx = sites.partition_point(|s| s.end <= pc);
        pc - removed[idx]
    };

    let mut ranges = Vec::with_capacity(sites.len());
    for s in sites.iter() {
        ranges.push((s.start, s.end, s.is_tail));
    }
    super::super::verify::mark_outlined(&mut code.steps, &ranges);

    let old_text = &code.text;
    let mut new_text = Vec::with_capacity(old_text.len() - total_removed as usize);
    let mut cursor = 0usize;
    i = 0;
    while i < sites.len() {
        let s = sites[i];
        new_text.extend_from_slice(&old_text[cursor..s.start as usize]);
        let site_pos = new_text.len() as u32;
        let word = if s.is_tail { b(0) } else { bl(0) };
        new_text.extend_from_slice(&word.to_le_bytes());
        fixups.push(PoolFixup {
            func: fi,
            pos: site_pos,
            stub: s.stub,
        });
        cursor = s.end as usize;
        i += 1;
    }
    new_text.extend_from_slice(&old_text[cursor..]);

    // Re-patch every local AArch64 branch (`B`/`BL`, `B.cond`/`CBZ`/`CBNZ`, `TBZ`/`TBNZ`).
    i = 0;
    while i < code.outline.patches.len() {
        let p: OutlinePatch = code.outline.patches[i];
        let new_pos = remap(p.disp_pos) as usize;
        let new_base = remap(p.base_pc);
        let new_target = remap(p.target);
        let raw_delta = i64::from(new_target) - i64::from(new_base);
        if (raw_delta & 3) != 0 {
            return Err(enc_err("aarch64 outliner: unaligned branch delta"));
        }
        let delta = raw_delta / 4;
        let word = read_u32(&new_text, new_pos);
        let patched = if p.width == 26 {
            if delta < -(1 << 25) || delta >= (1 << 25) {
                return Err(enc_err("aarch64 outliner: b26 displacement overflow"));
            }
            (word & 0xFC00_0000) | ((delta as u32) & 0x03FF_FFFF)
        } else if p.width == 19 {
            if delta < -(1 << 18) || delta >= (1 << 18) {
                return Err(enc_err("aarch64 outliner: b19 displacement overflow"));
            }
            (word & 0xFF00_001F) | (((delta as u32) & 0x7FFFF) << 5)
        } else if p.width == 14 {
            if delta < -(1 << 13) || delta >= (1 << 13) {
                return Err(enc_err("aarch64 outliner: b14 displacement overflow"));
            }
            (word & 0xFFF8_001F) | (((delta as u32) & 0x3FFF) << 5)
        } else {
            return Err(enc_err("aarch64 outliner: invalid patch width"));
        };
        patch_u32(&mut new_text, new_pos, patched);
        i += 1;
    }

    // Remap relocs, fixups, safepoints, StackMaps, and Pcln entries.
    i = 0;
    while i < code.relocs.len() {
        code.relocs[i].offset = remap(code.relocs[i].offset);
        i += 1;
    }
    i = 0;
    while i < code.func_fixups.len() {
        code.func_fixups[i].pos = remap(code.func_fixups[i].pos);
        i += 1;
    }
    i = 0;
    while i < code.sym_fixups.len() {
        code.sym_fixups[i].0 = remap(code.sym_fixups[i].0);
        i += 1;
    }
    i = 0;
    while i < code.prim_fixups.len() {
        code.prim_fixups[i].pos = remap(code.prim_fixups[i].pos);
        i += 1;
    }
    i = 0;
    while i < code.layout.safepoint_pcs.len() {
        code.layout.safepoint_pcs[i] = remap(code.layout.safepoint_pcs[i]);
        i += 1;
    }
    i = 0;
    while i < code.meta.stack_maps.len() {
        code.meta.stack_maps[i].pc_offset = remap(code.meta.stack_maps[i].pc_offset);
        i += 1;
    }
    i = 0;
    while i < code.meta.pcln.len() {
        code.meta.pcln[i].pc_offset = remap(code.meta.pcln[i].pc_offset);
        i += 1;
    }

    code.text = new_text;
    code.layout.len = code.text.len() as u32;
    Ok(())
}

/// Emit the deduplicated outlined stub pool into `.text`, registering each stub as a `FuncLayout`
/// and adding sorted `FuncFixup` entries so `branch_islands::resolve` patches every `b`/`bl`.
/// Returns `Some((first_stub_func, end_stub_func))` when at least one stub was emitted.
pub(in crate::encode) fn emit_pool(
    e: &mut A64Emitter,
    fixups: &mut Vec<FuncFixup>,
    layouts: &mut Vec<FuncLayout>,
    pool: OutlinedPool,
) -> Option<(u32, u32)> {
    if pool.stubs.is_empty() {
        return None;
    }
    let first_stub_func = layouts.len() as u32;
    let mut stub_funcs = Vec::with_capacity(pool.stubs.len());
    let mut i = 0;
    while i < pool.stubs.len() {
        let stub = &pool.stubs[i];
        let func = layouts.len() as u32;
        let start = e.pos();
        e.buf.extend_from_slice(&stub.bytes);
        if !stub.is_tail {
            e.w(RET);
        }
        layouts.push(FuncLayout {
            start,
            len: e.pos() - start,
            safepoint_pcs: Vec::new(),
        });
        stub_funcs.push(func);
        i += 1;
    }
    let end_stub_func = layouts.len() as u32;
    i = 0;
    while i < pool.fixups.len() {
        let fx = &pool.fixups[i];
        let site_pos = layouts[fx.func].start + fx.pos;
        fixups.push(FuncFixup {
            pos: site_pos,
            func: stub_funcs[fx.stub],
        });
        i += 1;
    }
    fixups.sort_unstable_by_key(|fixup| fixup.pos);
    Some((first_stub_func, end_stub_func))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{PclnEntry, StackMapEntry};
    use crate::encode::aarch64::{b_cond, ldr_uimm, movz, NOP, SP};
    use crate::encode::{empty_meta, OutlineInfo, OutlineRun};
    use crate::mach::Cond;

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for &w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn make_func(text: Vec<u8>, outline: OutlineInfo, sp_pc: u32) -> FuncCode {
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

    #[test]
    fn remaps_b26_b19_b14_stackmaps_and_pcln() {
        // Layout before outlining (36 bytes = 9 instructions):
        //   [0]  b.eq +6 (target = 24)        width=19
        //   [4]  tbz x0, #0, +5 (target = 24) width=14
        //   [8..24]  4 repeated pure ops (16B) -> shrinks to 4B `bl(0)` (-12 bytes!)
        //   [24] b -6 (target = 0)            width=26
        //   [28] nop (safepoint @ 28)
        //   [32] ret
        let seq = [
            ldr_uimm(0, SP, 16),
            movz(1, 0x1111, 0),
            movz(2, 0x2222, 0),
            movz(3, 0x3333, 0),
        ];
        let tbz_word: u32 = 0x3600_0000 | (5 << 5); // tbz x0, #0, +5
        let build = || {
            let text = words_to_bytes(&[
                b_cond(Cond::Eq, 6),
                tbz_word,
                seq[0],
                seq[1],
                seq[2],
                seq[3],
                b(-6),
                NOP,
                RET,
            ]);
            let outline = OutlineInfo {
                runs: vec![OutlineRun {
                    start: 8,
                    insn_ends: vec![4, 8, 12, 16],
                    call_end_count: 4,
                    flags: FLAG_COLD,
                    rsp_disps: Vec::new(),
                }],
                patches: vec![
                    OutlinePatch { disp_pos: 0, base_pc: 0, target: 24, width: 19 },
                    OutlinePatch { disp_pos: 4, base_pc: 4, target: 24, width: 14 },
                    OutlinePatch { disp_pos: 24, base_pc: 24, target: 0, width: 26 },
                ],
                has_hot_loop: false,
                hot_fixup_count: 0,
            };
            make_func(text, outline, 28)
        };

        let mut codes = vec![build(), build(), build()];
        let pool = outline_program(&mut codes).expect("outline");
        assert_eq!(pool.stubs.len(), 1);
        assert_eq!(pool.stubs[0].bytes, words_to_bytes(&seq));
        assert!(!pool.stubs[0].is_tail);

        for c in &codes {
            // 36 - 12 = 24 bytes.
            assert_eq!(c.text.len(), 24);
            assert_eq!(c.layout.len, 24);
            // b.eq at 0 -> target 12: delta = +3 words.
            assert_eq!(read_u32(&c.text, 0), b_cond(Cond::Eq, 3));
            // tbz at 4 -> target 12: delta = +2 words.
            assert_eq!(read_u32(&c.text, 4), 0x3600_0000 | (2 << 5));
            // outlined call site at 8: `bl(0)`.
            assert_eq!(read_u32(&c.text, 8), bl(0));
            // backward b at 12 -> target 0: delta = -3 words.
            assert_eq!(read_u32(&c.text, 12), b(-3));
            // Safepoint, StackMap, and Pcln remapped 28 -> 16 (entry stays 0).
            assert_eq!(c.layout.safepoint_pcs, vec![16]);
            assert_eq!(c.meta.stack_maps[0].pc_offset, 16);
            assert_eq!(c.meta.pcln[0].pc_offset, 0);
            assert_eq!(c.meta.pcln[1].pc_offset, 16);
        }

        // Verify emit_pool appends FuncLayout + sorted FuncFixups.
        let mut e = A64Emitter::new();
        let mut layouts = Vec::new();
        for c in &codes {
            let start = e.pos();
            e.buf.extend_from_slice(&c.text);
            layouts.push(FuncLayout {
                start,
                len: c.text.len() as u32,
                safepoint_pcs: c.layout.safepoint_pcs.clone(),
            });
        }
        let mut func_fixups = Vec::new();
        emit_pool(&mut e, &mut func_fixups, &mut layouts, pool);
        assert_eq!(layouts.len(), 4);
        assert_eq!(layouts[3].len, 20); // 4 insns + RET
        assert_eq!(read_u32(&e.buf, (layouts[3].start + 16) as usize), RET);
        assert_eq!(func_fixups.len(), 3);
        assert_eq!(func_fixups[0].pos, 8);
        assert_eq!(func_fixups[1].pos, 24 + 8);
        assert_eq!(func_fixups[2].pos, 48 + 8);
        for fx in &func_fixups {
            assert_eq!(fx.func, 3);
        }
    }

    #[test]
    fn outlines_tail_with_b_and_respects_call_end_count_zero() {
        // Zero-frame leaf function: call_end_count = 0, FLAG_TAIL set.
        // Pass A outlines [movz x0, #1; movz x1, #2; ret] -> `b(0)` (12B -> 4B).
        let tail = [movz(0, 1, 0), movz(1, 2, 0), RET];
        let build = || {
            make_func(
                words_to_bytes(&tail),
                OutlineInfo {
                    runs: vec![OutlineRun {
                        start: 0,
                        insn_ends: vec![4, 8, 12],
                        call_end_count: 0,
                        flags: FLAG_COLD | FLAG_TAIL,
                        rsp_disps: Vec::new(),
                    }],
                    patches: Vec::new(),
                    has_hot_loop: false,
                    hot_fixup_count: 0,
                },
                u32::MAX,
            )
        };
        let mut codes = vec![build(), build(), build()];
        let pool = outline_program(&mut codes).expect("outline");
        assert_eq!(pool.stubs.len(), 1);
        assert!(pool.stubs[0].is_tail);
        assert_eq!(pool.stubs[0].bytes, words_to_bytes(&tail));
        for c in &codes {
            assert_eq!(c.text.len(), 4);
            assert_eq!(read_u32(&c.text, 0), b(0));
        }
    }

    #[test]
    fn skips_loop_bodies_and_respects_max_text_gate() {
        let seq = [movz(0, 1, 0), movz(1, 2, 0), movz(2, 3, 0)];
        let build = |flags: u8| {
            make_func(
                words_to_bytes(&seq),
                OutlineInfo {
                    runs: vec![OutlineRun {
                        start: 0,
                        insn_ends: vec![4, 8, 12],
                        call_end_count: 3,
                        flags,
                        rsp_disps: Vec::new(),
                    }],
                    patches: Vec::new(),
                    has_hot_loop: false,
                    hot_fixup_count: 0,
                },
                u32::MAX,
            )
        };
        // Loop-flagged runs are never call-outlined.
        let mut loop_codes = vec![build(FLAG_IN_LOOP), build(FLAG_IN_LOOP), build(FLAG_IN_LOOP)];
        let pool = outline_program(&mut loop_codes).expect("outline");
        assert!(pool.stubs.is_empty());

        // Total text exceeding branch-reach budget skips outlining cleanly.
        let mut big_codes = vec![build(FLAG_COLD), build(FLAG_COLD), build(FLAG_COLD)];
        let pool = outline_program_with_limit(&mut big_codes, 24).expect("outline");
        assert!(pool.stubs.is_empty());
        assert_eq!(big_codes[0].text.len(), 12);
    }

    #[test]
    fn protects_hot_callees_transitively_up_to_four_hops_and_preserves_tails() {
        let hot_seq = [movz(0, 1, 0), movz(1, 2, 0), movz(2, 3, 0)];
        let hot_tail = [movz(6, 7, 0), movz(7, 8, 0), RET];
        let cold_seq = [movz(3, 4, 0), movz(4, 5, 0), movz(5, 6, 0)];
        let hot_bytes = words_to_bytes(&hot_seq);
        let build = |callee: Option<u32>, self_rec: bool| {
            let mut words = Vec::new();
            words.extend_from_slice(&hot_seq);
            words.push(NOP);
            let tail_start = (words.len() * 4) as u32;
            words.extend_from_slice(&hot_tail);
            words.push(NOP);
            let cold_start = (words.len() * 4) as u32;
            words.extend_from_slice(&cold_seq);
            let mut fixups = Vec::new();
            if let Some(target) = callee {
                fixups.push(FuncFixup { pos: 12, func: target });
            }
            if self_rec {
                fixups.push(FuncFixup { pos: 12, func: 0 });
            }
            let hot_fixup_count = fixups.len() as u32;
            let mut f = make_func(
                words_to_bytes(&words),
                OutlineInfo {
                    runs: vec![
                        OutlineRun {
                            start: 0,
                            insn_ends: vec![4, 8, 12],
                            call_end_count: 3,
                            flags: 0,
                            rsp_disps: Vec::new(),
                        },
                        OutlineRun {
                            start: tail_start,
                            insn_ends: vec![4, 8, 12],
                            call_end_count: 2,
                            flags: FLAG_TAIL,
                            rsp_disps: Vec::new(),
                        },
                        OutlineRun {
                            start: cold_start,
                            insn_ends: vec![4, 8, 12],
                            call_end_count: 3,
                            flags: FLAG_COLD,
                            rsp_disps: Vec::new(),
                        },
                    ],
                    patches: Vec::new(),
                    has_hot_loop: self_rec,
                    hot_fixup_count,
                },
                u32::MAX,
            );
            f.func_fixups = fixups;
            f
        };

        let mut codes = vec![
            build(Some(1), true),
            build(Some(2), false),
            build(Some(3), false),
            build(Some(4), false),
            build(Some(5), false),
            build(None, false),
            build(None, false),
            build(None, false),
        ];
        let pool = outline_program(&mut codes).expect("outline");
        // 3 stubs: 1 Pass A pure tail (`b`) + 2 Pass B (`bl`: hot from 5..7, cold from 0..7).
        assert_eq!(pool.stubs.len(), 3);
        assert!(pool.stubs[0].is_tail);
        for idx in 0..=4 {
            assert_eq!(&codes[idx].text[0..12], &hot_bytes[..], "hop {idx} hot prefix must stay intact");
            assert_eq!(read_u32(&codes[idx].text, 16), b(0), "hop {idx} hot pure tail must still b-outline");
            // Tail shrunk 12B -> 4B, so cold starts at 16 + 4 + 4 = 24.
            assert_eq!(read_u32(&codes[idx].text, 24), bl(0), "hop {idx} cold must still bl-outline");
        }
        for idx in 5..=7 {
            assert_eq!(read_u32(&codes[idx].text, 0), bl(0), "func {idx} hot prefix must bl-outline");
            // Hot prefix shrunk 12B -> 4B, so tail starts at 4 + 4 = 8.
            assert_eq!(read_u32(&codes[idx].text, 8), b(0), "func {idx} hot pure tail must b-outline");
        }
    }

    #[test]
    fn does_not_propagate_hot_protection_across_cold_edges_or_empty_runs() {
        let hot_seq = [movz(0, 1, 0), movz(1, 2, 0), movz(2, 3, 0)];
        let make_hot_func = || {
            make_func(
                words_to_bytes(&hot_seq),
                OutlineInfo {
                    runs: vec![OutlineRun {
                        start: 0,
                        insn_ends: vec![4, 8, 12],
                        call_end_count: 3,
                        flags: 0,
                        rsp_disps: Vec::new(),
                    }],
                    patches: Vec::new(),
                    has_hot_loop: false,
                    hot_fixup_count: 0,
                },
                u32::MAX,
            )
        };

        // 0: loop root with hot call to 1.
        let mut f0 = make_func(
            words_to_bytes(&[NOP, RET]),
            OutlineInfo {
                runs: Vec::new(),
                patches: Vec::new(),
                has_hot_loop: true,
                hot_fixup_count: 1,
            },
            u32::MAX,
        );
        f0.func_fixups.push(FuncFixup { pos: 0, func: 1 });

        // 1: intermediate node with empty `runs` (e.g. AArch64 jump-table func) and ONLY a cold
        // call to 2 (`hot_fixup_count == 0`). Must NOT propagate hot protection to 2.
        let mut f1 = make_func(
            words_to_bytes(&[NOP, RET]),
            OutlineInfo {
                runs: Vec::new(),
                patches: Vec::new(),
                has_hot_loop: false,
                hot_fixup_count: 0,
            },
            u32::MAX,
        );
        f1.func_fixups.push(FuncFixup { pos: 0, func: 2 });

        let mut codes = vec![f0, f1, make_hot_func(), make_hot_func(), make_hot_func()];
        let pool = outline_program(&mut codes).expect("outline");
        assert_eq!(pool.stubs.len(), 1);
        for idx in 2..=4 {
            assert_eq!(
                read_u32(&codes[idx].text, 0),
                bl(0),
                "func {idx} reached only via cold edge must still outline"
            );
        }
    }
}
