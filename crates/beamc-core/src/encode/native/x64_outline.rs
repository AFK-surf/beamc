//! Cross-function x86-64 machine-code outliner (Pure Tail `jmp` + Safe Subsequence `call`/`ret`).
//!
//! Operates on post-relax `FuncCode`s right before `assemble_functions`:
//! - **Pure Tail Outlining (`jmp rel32`)**: shares identical pure `Ret` / `FrameExit + Ret` tails
//!   with zero extra stack depth and zero RSB pressure.
//! - **Safe Subsequence Call-Outlining (`call rel32` + shared `ret`)**: shares identical straight-line
//!   pure instruction slices (zero safepoints, zero branches, zero relocs/fixups, zero `[rsp]`
//!   accesses; `call` pushes 8B <= `X86_REGS.stack_slack`, preserving every GPR, XMM, and EFLAGS).
//!   Loop bodies (`FLAG_IN_LOOP`) are excluded from `call`-outlining to protect hot-loop throughput.
//!
//! All function-local `Jcc`/`Jmp`/`JumpTable` displacements, `StackMap`s, `pcln` rows, relocations,
//! and fixups are remapped monotonically when a function's `text` shrinks.

use alloc::vec;
use alloc::vec::Vec;

use crate::encode::x86_64::X86Emitter;
use crate::encode::{enc_err, patch_u32, FuncCode, FuncLayout, OutlinePatch};
use crate::mach::X86_REGS;
use crate::CompileError;

use super::outline::{
    sites_ranges, sort_cands_deterministic, CandIndex, CandInfo, Site, SliceCounter,
    MAX_CALL_INSNS, MAX_CANDIDATES, MAX_TAIL_INSNS,
};

pub(in crate::encode) use super::{
    OUTLINE_FLAG_COLD as FLAG_COLD, OUTLINE_FLAG_IN_LOOP as FLAG_IN_LOOP,
    OUTLINE_FLAG_NO_CALL_OUTLINE as FLAG_NO_CALL_OUTLINE, OUTLINE_FLAG_TAIL as FLAG_TAIL,
};

const SITE_BYTES: usize = 5; // `call rel32` (E8) or `jmp rel32` (E9)
const CALL_STUB_OVERHEAD: usize = 3; // `ret` (1B) + `ud2` (2B)
const TAIL_STUB_OVERHEAD: usize = 2; // `ud2` (2B) after `ret`
const MIN_TAIL_BYTES: usize = 6;
const MIN_CALL_COLD_BYTES: usize = 7;
const MIN_CALL_HOT_BYTES: usize = 7;

const _: () = assert!(X86_REGS.stack_slack as usize >= 8);

struct OutlinedStub {
    bytes: Vec<u8>,
    is_tail: bool,
}

struct PoolFixup {
    func: usize,
    /// Offset of the `rel32` immediate inside the rewritten `FuncCode::text`.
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

/// Run cross-function tail + safe subsequence outlining across `codes`, rewriting functions in place
/// and returning the deduplicated stub pool to emit after `assemble_functions`.
pub(in crate::encode) fn outline_program(codes: &mut [FuncCode]) -> Result<OutlinedPool, CompileError> {
    if codes.len() < 2 {
        return Ok(OutlinedPool::default());
    }

    let mut total_runs = 0usize;
    let mut fi = 0;
    while fi < codes.len() {
        total_runs += codes[fi].outline.runs.len();
        fi += 1;
    }
    if total_runs == 0 {
        return Ok(OutlinedPool::default());
    }

    // Protect hot runs of recursive SCCs and hot callees within `HOT_PROTECT_HOPS` (4) hops
    // from Pass B `call`-outlining (`FLAG_NO_CALL_OUTLINE`), while preserving Pass A pure tail
    // sharing (`jmp rel32`).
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

    // Track per-run remaining call-eligible prefix count (shrunk if tail-outlined).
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

    // -------------------------------------------------------------------------
    // Pass A: Cross-function Pure Tail Outlining (`jmp rel32`, 0 call/ret, 0 RSB)
    // -------------------------------------------------------------------------
    outline_tails(codes, &mut run_call_limit, &mut per_func_sites, &mut pool);

    // -------------------------------------------------------------------------
    // Pass B: Cross-function Safe Subsequence Call-Outlining (`call rel32` + `ret`)
    // -------------------------------------------------------------------------
    outline_subseqs(codes, &run_call_limit, &mut per_func_sites, &mut pool);

    if pool.stubs.is_empty() {
        return Ok(pool);
    }

    // -------------------------------------------------------------------------
    // Pass C: Rewrite each modified FuncCode and remap branches/tables/metadata
    // -------------------------------------------------------------------------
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
    let mut counter = SliceCounter::with_capacity(4096, usize::MAX);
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
                        counter.insert(codes, fi as u32, ri as u32, s, end);
                    }
                }
            }
            ri += 1;
        }
        fi += 1;
    }

    let mut cands: Vec<CandInfo<u32>> = Vec::new();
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
                    metadata: e.metadata,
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
    let mut counter = SliceCounter::with_capacity(32_768, usize::MAX);
    let mut fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut ri = 0;
        while ri < runs.len() {
            let run = &runs[ri];
            // Never call-outline inside loops or hot-protected callees (zero hot-loop perf regression).
            if (run.flags & (FLAG_IN_LOOP | FLAG_NO_CALL_OUTLINE)) == 0 {
                let limit = run_call_limit[fi][ri] as usize;
                let min_bytes = if (run.flags & FLAG_COLD) != 0 {
                    MIN_CALL_COLD_BYTES
                } else {
                    MIN_CALL_HOT_BYTES
                };
                let mut a = 0;
                while a < limit {
                    let s = run.start + if a == 0 { 0 } else { u32::from(run.insn_ends[a - 1]) };
                    let max_b = (a + MAX_CALL_INSNS).min(limit);
                    let mut b = a + 1;
                    while b <= max_b {
                        let e = run.start + u32::from(run.insn_ends[b - 1]);
                        let bytes = (e - s) as usize;
                        if bytes >= min_bytes {
                            counter.insert(codes, fi as u32, ri as u32, s, e);
                        }
                        b += 1;
                    }
                    a += 1;
                }
            }
            ri += 1;
        }
        fi += 1;
    }

    let mut cands: Vec<CandInfo<u32>> = Vec::new();
    let mut ei = 0;
    while ei < counter.entries.len() {
        let e = counter.entries[ei];
        let bytes = (e.end - e.start) as usize;
        if e.count >= 2 && bytes >= MIN_CALL_COLD_BYTES {
            let net = (e.count as i64) * ((bytes - SITE_BYTES) as i64)
                - ((bytes + CALL_STUB_OVERHEAD) as i64);
            if net > 0 {
                cands.push(CandInfo {
                    hash: e.hash,
                    fi: e.fi,
                    metadata: e.metadata,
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
    // (fi, ri, a, b, s, e)
    type CallOcc = (u32, u32, u16, u16, u32, u32);
    let mut occ: Vec<Vec<CallOcc>> = vec![Vec::new(); index.cands.len()];

    fi = 0;
    while fi < codes.len() {
        let runs = &codes[fi].outline.runs;
        let mut ri = 0;
        while ri < runs.len() {
            let run = &runs[ri];
            if (run.flags & (FLAG_IN_LOOP | FLAG_NO_CALL_OUTLINE)) == 0 {
                let limit = run_call_limit[fi][ri] as usize;
                let min_bytes = if (run.flags & FLAG_COLD) != 0 {
                    MIN_CALL_COLD_BYTES
                } else {
                    MIN_CALL_HOT_BYTES
                };
                let mut a = 0;
                while a < limit {
                    let s = run.start + if a == 0 { 0 } else { u32::from(run.insn_ends[a - 1]) };
                    let max_b = (a + MAX_CALL_INSNS).min(limit);
                    let mut b = a + 1;
                    while b <= max_b {
                        let e = run.start + u32::from(run.insn_ends[b - 1]);
                        let bytes = (e - s) as usize;
                        if bytes >= min_bytes {
                            let slice = &codes[fi].text[s as usize..e as usize];
                            if let Some(ci) = index.get(codes, slice) {
                                occ[ci].push((fi as u32, ri as u32, a as u16, b as u16, s, e));
                            }
                        }
                        b += 1;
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
            let (f_idx, r_idx, a, b, _, _) = item;
            if f_idx == last_f && r_idx == last_r && a < last_b {
                oi += 1;
                continue;
            }
            let cov = &covered[f_idx as usize][r_idx as usize];
            let mut overlap = false;
            let mut k = a as usize;
            while k < b as usize {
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
                last_b = b;
            }
            oi += 1;
        }
        let run = &codes[cand.fi as usize].outline.runs[cand.metadata as usize];
        let mut extra_disp0 = 0usize;
        let mut di = 0;
        while di < run.rsp_disps.len() {
            let (rel_pos, width) = run.rsp_disps[di];
            let abs_pos = run.start + u32::from(rel_pos);
            if width == 0 && abs_pos >= cand.start + 2 && abs_pos <= cand.end {
                extra_disp0 += 1;
            }
            di += 1;
        }
        let avail = chosen.len();
        let net = (avail as i64) * ((bytes - SITE_BYTES) as i64)
            - ((bytes + extra_disp0 + CALL_STUB_OVERHEAD) as i64);
        if avail >= 2 && net > 0 {
            let stub_id = pool.stubs.len();
            let raw = &codes[cand.fi as usize].text[cand.start as usize..cand.end as usize];
            // Inside a `call` stub, `rsp` is shifted by +8 bytes (pushed return address).
            // Rebuild `stub_bytes` in a single forward pass so `width == 0` (`[rsp+0]` -> `[rsp+8]`)
            // expands cleanly without `Vec::insert`.
            let mut stub_bytes = Vec::with_capacity(raw.len() + extra_disp0);
            let mut src_cursor = 0usize;
            di = 0;
            while di < run.rsp_disps.len() {
                let (rel_pos, width) = run.rsp_disps[di];
                let abs_pos = run.start + u32::from(rel_pos);
                if width == 0 && abs_pos >= cand.start + 2 && abs_pos <= cand.end {
                    let off = (abs_pos - cand.start) as usize;
                    stub_bytes.extend_from_slice(&raw[src_cursor..off]);
                    let modrm_idx = stub_bytes.len() - 2;
                    stub_bytes[modrm_idx] |= 0x40;
                    stub_bytes.push(8u8);
                    src_cursor = off;
                } else if width == 1 && abs_pos >= cand.start && abs_pos < cand.end {
                    let off = (abs_pos - cand.start) as usize;
                    stub_bytes.extend_from_slice(&raw[src_cursor..off]);
                    stub_bytes.push(raw[off].wrapping_add(8));
                    src_cursor = off + 1;
                } else if width == 4 && abs_pos >= cand.start && abs_pos + 4 <= cand.end {
                    let off = (abs_pos - cand.start) as usize;
                    stub_bytes.extend_from_slice(&raw[src_cursor..off]);
                    let cur = i32::from_le_bytes([
                        raw[off],
                        raw[off + 1],
                        raw[off + 2],
                        raw[off + 3],
                    ]);
                    stub_bytes.extend_from_slice(&(cur.wrapping_add(8)).to_le_bytes());
                    src_cursor = off + 4;
                }
                di += 1;
            }
            stub_bytes.extend_from_slice(&raw[src_cursor..]);
            pool.stubs.push(OutlinedStub {
                bytes: stub_bytes,
                is_tail: false,
            });
            let mut k = 0;
            while k < chosen.len() {
                let (f_idx, r_idx, a, b, s, e) = chosen[k];
                let cov = &mut covered[f_idx as usize][r_idx as usize];
                let mut m = a as usize;
                while m < b as usize {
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

fn rewrite_function(
    fi: usize,
    code: &mut FuncCode,
    sites: &mut [Site],
    fixups: &mut Vec<PoolFixup>,
) -> Result<(), CompileError> {
    sites.sort_unstable_by_key(|s| s.start);

    // Build prefix-sum of removed bytes.
    let mut removed = Vec::with_capacity(sites.len() + 1);
    removed.push(0u32);
    let mut total_removed = 0u32;
    let mut i = 0;
    while i < sites.len() {
        let s = sites[i];
        if s.end <= s.start + SITE_BYTES as u32 {
            return Err(enc_err("x86-64 outliner: non-shrinking site"));
        }
        if i > 0 && s.start < sites[i - 1].end {
            return Err(enc_err("x86-64 outliner: overlapping sites"));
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

    super::super::verify::mark_outlined(&mut code.steps, &sites_ranges(sites));

    // Build rewritten text.
    let old_text = &code.text;
    let mut new_text = Vec::with_capacity(old_text.len() - total_removed as usize);
    let mut cursor = 0usize;
    i = 0;
    while i < sites.len() {
        let s = sites[i];
        new_text.extend_from_slice(&old_text[cursor..s.start as usize]);
        let opcode = if s.is_tail { 0xE9u8 } else { 0xE8u8 };
        new_text.push(opcode);
        let disp_pos = new_text.len() as u32;
        new_text.extend_from_slice(&[0, 0, 0, 0]);
        fixups.push(PoolFixup {
            func: fi,
            pos: disp_pos,
            stub: s.stub,
        });
        cursor = s.end as usize;
        i += 1;
    }
    new_text.extend_from_slice(&old_text[cursor..]);

    // Re-patch every local branch and jump-table displacement.
    i = 0;
    while i < code.outline.patches.len() {
        let p: OutlinePatch = code.outline.patches[i];
        let new_disp_pos = remap(p.disp_pos) as usize;
        let new_base = remap(p.base_pc);
        let new_target = remap(p.target);
        let delta = i64::from(new_target) - i64::from(new_base);
        if p.width == 1 {
            let d = i8::try_from(delta)
                .map_err(|_| enc_err("x86-64 outliner: rel8 displacement overflow"))?;
            new_text[new_disp_pos] = d as u8;
        } else if p.width == 4 {
            let d = i32::try_from(delta)
                .map_err(|_| enc_err("x86-64 outliner: rel32 displacement overflow"))?;
            patch_u32(&mut new_text, new_disp_pos, d as u32);
        } else {
            return Err(enc_err("x86-64 outliner: invalid patch width"));
        }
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

/// Emit the deduplicated outlined stub pool at the end of `.text` and patch every call/jmp site.
pub(in crate::encode) fn emit_pool(
    e: &mut X86Emitter,
    layouts: &[FuncLayout],
    pool: OutlinedPool,
) -> Result<(), CompileError> {
    if pool.stubs.is_empty() {
        return Ok(());
    }
    let mut stub_offsets = Vec::with_capacity(pool.stubs.len());
    let mut i = 0;
    while i < pool.stubs.len() {
        let stub = &pool.stubs[i];
        stub_offsets.push(e.buf.len() as u32);
        e.buf.extend_from_slice(&stub.bytes);
        if !stub.is_tail {
            e.ret();
        }
        e.ud2();
        i += 1;
    }
    i = 0;
    while i < pool.fixups.len() {
        let fx = &pool.fixups[i];
        let site_pos = layouts[fx.func].start + fx.pos;
        let stub_pc = stub_offsets[fx.stub];
        let delta = i32::try_from(i64::from(stub_pc) - i64::from(site_pos + 4))
            .map_err(|_| enc_err("x86-64 outliner: stub target out of rel32 range"))?;
        patch_u32(&mut e.buf, site_pos as usize, delta as u32);
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::outline::make_func;
    use crate::encode::{OutlineInfo, OutlineRun};

    #[test]
    fn remaps_forward_backward_branches_jump_tables_stackmaps_and_pcln() {
        // Layout before outlining (32 bytes):
        //   [0..4]   Dense jump-table entry pointing to PC 24 (rel = +24 from base 0)
        //   [4..6]   Forward Jcc rel8 (75 <disp>) jumping over outlined block to PC 24 (disp = 24 - 6 = 18)
        //   [6..24]  18-byte repeated pure sequence (3 x 6B ops) -> shrinks to 5B `call rel32` (-13 bytes!)
        //   [24..30] Backward Jcc rel32 (0F 84 <disp>) jumping back to PC 4 (disp = 4 - 30 = -26)
        //   [30..32] Safepoint at PC 30 + ret
        let seq = [
            0x48, 0x81, 0xC0, 0x11, 0x22, 0x33, // 6B
            0x48, 0x81, 0xC1, 0x44, 0x55, 0x66, // 6B
            0x48, 0x81, 0xC2, 0x77, 0x88, 0x99, // 6B
        ];
        let build = || {
            let mut text = Vec::new();
            text.extend_from_slice(&(24i32).to_le_bytes()); // [0..4] table entry
            text.extend_from_slice(&[0x75, 18]); // [4..6] forward rel8 to 24
            text.extend_from_slice(&seq); // [6..24] outlined region
            text.extend_from_slice(&[0x0F, 0x84]);
            text.extend_from_slice(&(-26i32).to_le_bytes()); // [24..30] backward rel32 to 4
            text.extend_from_slice(&[0x90, 0xC3]); // [30..32] safepoint @ 30
            let outline = OutlineInfo {
                runs: vec![OutlineRun {
                    start: 6,
                    insn_ends: vec![6, 12, 18],
                    call_end_count: 3,
                    flags: FLAG_COLD,
                    rsp_disps: Vec::new(),
                }],
                patches: vec![
                    OutlinePatch { disp_pos: 0, base_pc: 0, target: 24, width: 4 },
                    OutlinePatch { disp_pos: 5, base_pc: 6, target: 24, width: 1 },
                    OutlinePatch { disp_pos: 26, base_pc: 30, target: 4, width: 4 },
                ],
                has_hot_loop: false,
                hot_fixup_count: 0,
            };
            make_func(text, outline, 30)
        };

        let mut codes = vec![build(), build(), build()];
        let pool = outline_program(&mut codes).expect("outline");
        assert_eq!(pool.stubs.len(), 1);
        assert_eq!(pool.stubs[0].bytes, seq);
        assert!(!pool.stubs[0].is_tail);

        for c in &codes {
            // Shrunk by 18 - 5 = 13 bytes: 32 -> 19 bytes.
            assert_eq!(c.text.len(), 19);
            assert_eq!(c.layout.len, 19);
            // Jump-table entry at [0..4]: target 24 -> 11, base 0 -> 0 => disp = 11.
            assert_eq!(i32::from_le_bytes(c.text[0..4].try_into().unwrap()), 11);
            // Forward rel8 at [5]: target 11, base 6 => disp = 5.
            assert_eq!(c.text[5] as i8, 5);
            // Outlined site at [6..11]: `call rel32` (0xE8).
            assert_eq!(c.text[6], 0xE8);
            // Backward rel32 at [13..17]: target 4, base 17 => disp = -13.
            assert_eq!(i32::from_le_bytes(c.text[13..17].try_into().unwrap()), -13);
            // Safepoint, StackMap, and Pcln remapped 30 -> 17 (entry row stays 0).
            assert_eq!(c.layout.safepoint_pcs, vec![17]);
            assert_eq!(c.meta.stack_maps[0].pc_offset, 17);
            assert_eq!(c.meta.pcln[0].pc_offset, 0);
            assert_eq!(c.meta.pcln[1].pc_offset, 17);
        }
    }

    #[test]
    fn shifts_rsp_disp0_disp8_disp32_in_call_stubs_and_preserves_tail_stubs() {
        // Call-outlined sequence with:
        //   [0..4]   mov rax, [rsp]        (48 8B 04 24)        width=0, rel_pos=4
        //   [4..9]   mov rcx, [rsp + 16]   (48 8B 4C 24 10)     width=1, rel_pos=8
        //   [9..17]  mov rdx, [rsp + 128]  (48 8B 94 24 80 00 00 00) width=4, rel_pos=13
        let call_seq = [
            0x48, 0x8B, 0x04, 0x24,
            0x48, 0x8B, 0x4C, 0x24, 0x10,
            0x48, 0x8B, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00,
        ];
        // Tail-outlined sequence ending with `add rsp, 32; ret` (should NOT shift `[rsp+16]`)
        let tail_seq = [
            0x48, 0x8B, 0x44, 0x24, 0x10, // mov rax, [rsp + 16]
            0x48, 0x83, 0xC4, 0x20,       // add rsp, 32
            0xC3,                         // ret
        ];
        let build = || {
            let mut text = Vec::new();
            text.extend_from_slice(&call_seq);
            text.push(0x90); // separator
            let tail_start = text.len() as u32;
            text.extend_from_slice(&tail_seq);
            let outline = OutlineInfo {
                runs: vec![
                    OutlineRun {
                        start: 0,
                        insn_ends: vec![4, 9, 17],
                        call_end_count: 3,
                        flags: FLAG_COLD,
                        rsp_disps: vec![(4, 0), (8, 1), (13, 4)],
                    },
                    OutlineRun {
                        start: tail_start,
                        insn_ends: vec![5, 9, 10],
                        call_end_count: 1,
                        flags: FLAG_COLD | FLAG_TAIL,
                        rsp_disps: vec![(4, 1)],
                    },
                ],
                patches: Vec::new(),
                has_hot_loop: false,
                hot_fixup_count: 0,
            };
            make_func(text, outline, u32::MAX)
        };

        let mut codes = vec![build(), build(), build()];
        let pool = outline_program(&mut codes).expect("outline");
        assert_eq!(pool.stubs.len(), 2);
        // Stub 0 is tail (Pass A runs first): untouched `[rsp + 16]`.
        assert!(pool.stubs[0].is_tail);
        assert_eq!(pool.stubs[0].bytes, tail_seq);
        // Stub 1 is call (Pass B): `[rsp+0] -> [rsp+8]`, `[rsp+16] -> [rsp+24]`, `[rsp+128] -> [rsp+136]`.
        assert!(!pool.stubs[1].is_tail);
        let expected_call_stub = [
            0x48, 0x8B, 0x44, 0x24, 0x08, // mov rax, [rsp + 8]
            0x48, 0x8B, 0x4C, 0x24, 0x18, // mov rcx, [rsp + 24]
            0x48, 0x8B, 0x94, 0x24, 0x88, 0x00, 0x00, 0x00, // mov rdx, [rsp + 136]
        ];
        assert_eq!(pool.stubs[1].bytes, expected_call_stub);
    }

    #[test]
    fn skips_loop_bodies_for_call_outlining() {
        let seq = [0x48, 0x81, 0xC0, 1, 2, 3, 0x48, 0x81, 0xC1, 4, 5, 6];
        let build = || {
            make_func(
                seq.to_vec(),
                OutlineInfo {
                    runs: vec![OutlineRun {
                        start: 0,
                        insn_ends: vec![6, 12],
                        call_end_count: 2,
                        flags: FLAG_IN_LOOP,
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
        assert!(pool.stubs.is_empty());
        assert_eq!(codes[0].text, seq);
    }

    #[test]
    fn skips_hot_outlining_in_mutually_recursive_scc_but_keeps_cold() {
        use crate::encode::FuncFixup;

        let hot_seq = [0x48, 0x81, 0xC0, 1, 2, 3, 0x48, 0x81, 0xC1, 4, 5, 6];
        let cold_seq = [0x48, 0x81, 0xC2, 7, 8, 9, 0x48, 0x81, 0xC3, 10, 11, 12];
        let build = |callee: Option<u32>| {
            let mut text = Vec::new();
            text.extend_from_slice(&hot_seq);
            text.push(0x90);
            let cold_start = text.len() as u32;
            text.extend_from_slice(&cold_seq);
            let mut f = make_func(
                text,
                OutlineInfo {
                    runs: vec![
                        OutlineRun {
                            start: 0,
                            insn_ends: vec![6, 12],
                            call_end_count: 2,
                            flags: 0, // hot
                            rsp_disps: Vec::new(),
                        },
                        OutlineRun {
                            start: cold_start,
                            insn_ends: vec![6, 12],
                            call_end_count: 2,
                            flags: FLAG_COLD,
                            rsp_disps: Vec::new(),
                        },
                    ],
                    patches: Vec::new(),
                    has_hot_loop: false,
                    hot_fixup_count: u32::from(callee.is_some()),
                },
                u32::MAX,
            );
            if let Some(target) = callee {
                f.func_fixups.push(FuncFixup {
                    pos: 12,
                    func: target,
                });
            }
            f
        };

        // 0 <-> 1 (mutual recursion), 1 -> 2 (1-hop hot callee), 3, 4, 5 non-recursive.
        let mut f1 = build(Some(0));
        f1.func_fixups.push(FuncFixup { pos: 12, func: 2 });
        f1.outline.hot_fixup_count = 2;
        let mut codes = vec![
            build(Some(1)),
            f1,
            build(None),
            build(None),
            build(None),
            build(None),
        ];
        let pool = outline_program(&mut codes).expect("outline");
        // Both hot (from 3, 4, 5) and cold (from 0..6) stubs are emitted.
        assert_eq!(pool.stubs.len(), 2);
        // Mutually recursive 0, 1 and 1-hop hot callee 2 keep hot untouched, while cold is outlined.
        for &idx in &[0usize, 1, 2] {
            assert_eq!(&codes[idx].text[0..12], &hot_seq);
            assert_eq!(codes[idx].text[13], 0xE8);
        }
        // Unprotected 3, 4, 5 outline both hot and cold.
        for &idx in &[3usize, 4, 5] {
            assert_eq!(codes[idx].text[0], 0xE8);
        }
    }

    #[test]
    fn protects_hot_callees_transitively_up_to_four_hops_and_preserves_tails() {
        use crate::encode::FuncFixup;

        let hot_seq = [0x48, 0x81, 0xC0, 1, 2, 3, 0x48, 0x81, 0xC1, 4, 5, 6];
        // 10-byte pure hot tail ending in `ret`: Pass A (`jmp`, 0xE9) must still share this even
        // on 1..4 hop protected functions.
        let hot_tail = [
            0x48, 0x81, 0xC2, 0x21, 0x22, 0x23, // 6B
            0x48, 0x83, 0xC4, 0x20,             // add rsp, 32 (4B)
            0xC3,                               // ret (1B)
        ];
        let cold_seq = [0x48, 0x81, 0xC3, 7, 8, 9, 0x48, 0x81, 0xC4, 10, 11, 12];
        let build = |callee: Option<u32>, self_rec: bool| {
            let mut text = Vec::new();
            text.extend_from_slice(&hot_seq);
            text.push(0x90);
            let tail_start = text.len() as u32;
            text.extend_from_slice(&hot_tail);
            text.push(0x90);
            let cold_start = text.len() as u32;
            text.extend_from_slice(&cold_seq);
            let mut fixups = Vec::new();
            if let Some(target) = callee {
                fixups.push(FuncFixup { pos: 12, func: target });
            }
            if self_rec {
                fixups.push(FuncFixup { pos: 12, func: 0 });
            }
            let hot_fixup_count = fixups.len() as u32;
            let mut f = make_func(
                text,
                OutlineInfo {
                    runs: vec![
                        OutlineRun {
                            start: 0,
                            insn_ends: vec![6, 12],
                            call_end_count: 2,
                            flags: 0,
                            rsp_disps: Vec::new(),
                        },
                        OutlineRun {
                            start: tail_start,
                            insn_ends: vec![6, 10, 11],
                            call_end_count: 1,
                            flags: FLAG_TAIL,
                            rsp_disps: Vec::new(),
                        },
                        OutlineRun {
                            start: cold_start,
                            insn_ends: vec![6, 12],
                            call_end_count: 2,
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

        // Chain: 0 (recursive) -> 1 -> 2 -> 3 -> 4 -> 5; plus unprotected 6, 7.
        let mut codes = vec![
            build(Some(1), true),  // 0: recursive root
            build(Some(2), false), // 1: hop 1 (protected)
            build(Some(3), false), // 2: hop 2 (protected)
            build(Some(4), false), // 3: hop 3 (protected)
            build(Some(5), false), // 4: hop 4 (protected)
            build(None, false),    // 5: hop 5 (beyond 4-hop cap -> hot call-outlined)
            build(None, false),    // 6: unprotected
            build(None, false),    // 7: unprotected
        ];
        let pool = outline_program(&mut codes).expect("outline");
        // 3 stubs: 1 Pass A pure tail (`jmp`) + 2 Pass B (`call`: hot from 5..7, cold from 0..7).
        assert_eq!(pool.stubs.len(), 3);
        assert!(pool.stubs[0].is_tail);
        for idx in 0..=4 {
            assert_eq!(&codes[idx].text[0..12], &hot_seq, "hop {idx} hot prefix must stay intact");
            assert_eq!(codes[idx].text[13], 0xE9, "hop {idx} hot pure tail must still jmp-outline");
            // Tail shrunk 11B -> 5B, so cold starts at 13 + 5 + 1 = 19.
            assert_eq!(codes[idx].text[19], 0xE8, "hop {idx} cold must still call-outline");
        }
        for idx in 5..=7 {
            assert_eq!(codes[idx].text[0], 0xE8, "func {idx} hot prefix must call-outline");
            // Hot prefix shrunk 12B -> 5B, so tail starts at 5 + 1 = 6.
            assert_eq!(codes[idx].text[6], 0xE9, "func {idx} hot pure tail must jmp-outline");
        }
    }

    #[test]
    fn does_not_propagate_hot_protection_across_cold_edges_or_empty_runs() {
        use crate::encode::FuncFixup;

        let hot_seq = [0x48, 0x81, 0xC0, 1, 2, 3, 0x48, 0x81, 0xC1, 4, 5, 6];
        let make_hot_func = || {
            make_func(
                hot_seq.to_vec(),
                OutlineInfo {
                    runs: vec![OutlineRun {
                        start: 0,
                        insn_ends: vec![6, 12],
                        call_end_count: 2,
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
            vec![0x90, 0xC3],
            OutlineInfo {
                runs: Vec::new(),
                patches: Vec::new(),
                has_hot_loop: true,
                hot_fixup_count: 1,
            },
            u32::MAX,
        );
        f0.func_fixups.push(FuncFixup { pos: 0, func: 1 });

        // 1: intermediate node with empty `runs` (e.g. jump-table/no-run func) and ONLY a cold
        // call to 2 (`hot_fixup_count == 0`). Must NOT propagate hot protection to 2.
        let mut f1 = make_func(
            vec![0x90, 0xC3],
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
                codes[idx].text[0], 0xE8,
                "func {idx} reached only via cold edge must still outline"
            );
        }
    }
}
