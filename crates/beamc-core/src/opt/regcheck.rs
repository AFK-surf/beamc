//! Register-allocation witness validator (V6 helper for `mach::select_and_validate`).
//!
//! Location model: `PhysLoc::Reg(r)` with `r < 32` = general-purpose register number,
//! `32 <= r < 64` = FP/SIMD register `r - 32`; `PhysLoc::SpillSlot(off)` = 8-byte slot at
//! byte offset `off` of the frame. Checked:
//!  1. assignments strictly sorted by `ValId`, each value at most once, every value that
//!     is defined in a reachable block has a location;
//!  2. registers are allocatable for the target (Track 2 canonical sets: pinned
//!     `r13/r14/r15` resp. `x26/x27/x28`, `rsp`, `x18/x29/x30/sp`, scratch `r10/r11`,
//!     `x15/x16/x17`, FP scratch `xmm14/xmm15` resp. `d30/d31` and the AAPCS64
//!     callee-saved `d8..d15` excluded) and of the right class: unboxed `F64` values live
//!     in FP registers, every other value in a GPR (`value_in_fpr`; Track 11C, matching
//!     `mach::X86_FALLOC` / `A64_FALLOC`);
//!  3. spill slots are 8-aligned and inside `frame_size`;
//!  4. no two simultaneously live values share a location (SSA interference: a def
//!     interferes with everything live after it, including the live-in of its side exit);
//!  5. values live across a call / send / receive are in spill slots (BEAM code keeps no
//!     callee-saved registers: process stacks are switched and scanned by the GC).

use super::cfg;
use super::ir;
use super::util::BitSet;
use crate::ssa::{SsaFunction, ValId, ValType};
use crate::witness::{FuncRegAllocWitness, PhysLoc};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

/// x86-64 allocatable GPRs (Track 2 canonical): rax rcx rdx rbx rbp rsi rdi r8 r9 r12.
/// Pinned r13/r14/r15, rsp; codegen scratch r10/r11.
pub const X86_64_GPR: [u8; 10] = [0, 1, 2, 3, 5, 6, 7, 8, 9, 12];
/// xmm0-13 (as 32 + n); xmm14/xmm15 are codegen FP scratch (`mach::X86_FALLOC`).
pub const X86_64_FPR: [u8; 14] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45];
/// AArch64 allocatable GPRs (Track 2 canonical): x0-x14, x19-x25. Pinned x26/x27/x28,
/// reserved x18 (Darwin platform register), x29 (fp), x30 (lr), sp; scratch x15/x16/x17.
pub const AARCH64_GPR: [u8; 22] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25];
/// d0-d7, d16-d29 (as 32 + n): d8-d15 are callee-saved in AAPCS64 / Darwin, d30/d31 are
/// codegen FP scratch (`mach::A64_FALLOC`).
pub const AARCH64_FPR: [u8; 22] = [
    32, 33, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
];

/// Register class of a value as consumed by `mach`: unboxed `F64` values are allocated to FP
/// registers, everything else to GPRs.
pub fn value_in_fpr(t: ValType) -> bool {
    match t {
        ValType::F64 => true,
        _ => false,
    }
}

pub fn allocatable(target: Target, fp: bool) -> &'static [u8] {
    match (target, fp) {
        (Target::LinuxX86_64, false) => &X86_64_GPR,
        (Target::LinuxX86_64, true) => &X86_64_FPR,
        (_, false) => &AARCH64_GPR,
        (_, true) => &AARCH64_FPR,
    }
}

fn in_set(s: &[u8], r: u8) -> bool {
    let mut k = 0;
    let mut f = false;
    while k < s.len() {
        if s[k] == r {
            f = true;
        }
        k += 1;
    }
    f
}

fn fail(msg: &str, f: &SsaFunction) -> CompileError {
    let mut s = String::from(msg);
    s.push_str(" (func ");
    super::wf::push_u32(&mut s, f.id.0);
    s.push(')');
    CompileError::new("regalloc_validate", s)
}

const LOC_NONE: u32 = u32::MAX;

/// Dense location index: registers 0..64, spill slots 64 + off/8.
fn loc_index(l: PhysLoc) -> u32 {
    match l {
        PhysLoc::Reg(r) => r as u32,
        PhysLoc::SpillSlot(off) => 64 + (off as u32) / 8,
    }
}

/// Block-level liveness (`live_in` per block) with side exits handled precisely.
pub fn liveness(f: &SsaFunction) -> Vec<BitSet> {
    let n = f.blocks.len();
    let nv = f.val_types.len();
    let g = cfg::build(f);
    let mut live_in: Vec<BitSet> = Vec::with_capacity(n);
    let mut b = 0;
    while b < n {
        live_in.push(BitSet::new(nv));
        b += 1;
    }
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds < n + 2 {
        changed = false;
        let mut r = g.rpo.len();
        while r > 0 {
            r -= 1;
            let blk = g.rpo[r] as usize;
            let li = block_live_in(f, blk, &live_in);
            if live_in[blk].union_with(&li) {
                changed = true;
            }
        }
        rounds += 1;
    }
    live_in
}

fn live_out(f: &SsaFunction, b: usize, live_in: &[BitSet]) -> BitSet {
    let mut s = BitSet::new(f.val_types.len());
    let mut succ: Vec<crate::ssa::BlockId> = Vec::new();
    ir::term_succs(&f.blocks[b].term, &mut succ);
    let mut k = 0;
    while k < succ.len() {
        s.union_with(&live_in[succ[k].0 as usize]);
        k += 1;
    }
    s
}

fn block_live_in(f: &SsaFunction, b: usize, live_in: &[BitSet]) -> BitSet {
    let blk = &f.blocks[b];
    let mut live = live_out(f, b, live_in);
    let mut tmp: Vec<ValId> = Vec::new();
    ir::term_uses(&blk.term, &mut tmp);
    insert_all(&mut live, &tmp);
    let mut i = blk.instrs.len();
    while i > 0 {
        i -= 1;
        tmp.clear();
        ir::instr_defs(&blk.instrs[i], &mut tmp);
        let mut k = 0;
        while k < tmp.len() {
            live.clear_bit(tmp[k].0 as usize);
            k += 1;
        }
        tmp.clear();
        ir::instr_uses(&blk.instrs[i], &mut tmp);
        insert_all(&mut live, &tmp);
        if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
            live.union_with(&live_in[t.0 as usize]);
        }
    }
    let mut p = 0;
    while p < blk.params.len() {
        live.clear_bit(blk.params[p].0 as usize);
        p += 1;
    }
    live
}

fn insert_all(s: &mut BitSet, v: &[ValId]) {
    let mut k = 0;
    while k < v.len() {
        s.insert(v[k].0 as usize);
        k += 1;
    }
}

/// Validate one function's witness. O(N · live) with dense tables (no hashing).
pub fn validate_function(
    f: &SsaFunction,
    w: &FuncRegAllocWitness,
    target: Target,
) -> Result<(), CompileError> {
    if w.func != f.id {
        return Err(fail("witness for another function", f));
    }
    let webs = crate::lower_rt::bs_webs(f);
    let nv = f.val_types.len();
    let mut loc: Vec<u32> = Vec::new();
    loc.resize(nv, LOC_NONE);
    let mut is_spill: Vec<bool> = Vec::new();
    is_spill.resize(nv, false);
    let mut k = 0;
    while k < w.assignments.len() {
        let (v, l) = w.assignments[k];
        if k > 0 && w.assignments[k - 1].0 .0 >= v.0 {
            return Err(fail("assignments not strictly sorted by ValId", f));
        }
        if v.0 as usize >= nv {
            return Err(fail("assignment for unknown value", f));
        }
        let fp = value_in_fpr(f.val_types[v.0 as usize]);
        match l {
            PhysLoc::Reg(r) => {
                if !in_set(allocatable(target, fp), r) {
                    return Err(fail("register not allocatable for this value/target", f));
                }
            }
            PhysLoc::SpillSlot(off) => {
                if off < 0 || off % 8 != 0 || (off as u64) + 8 > w.frame_size as u64 {
                    return Err(fail("spill slot outside frame", f));
                }
                is_spill[v.0 as usize] = true;
            }
        }
        loc[v.0 as usize] = loc_index(l);
        k += 1;
    }
    let g = cfg::build(f);
    let defs = cfg::def_sites(f);
    let mut v = 0;
    while v < nv {
        let blk = match defs[v] {
            cfg::DefSite::Param { block, .. } | cfg::DefSite::Instr { block, .. } => block as usize,
            _ => usize::MAX,
        };
        if blk != usize::MAX && g.reachable(blk) && loc[v] == LOC_NONE {
            return Err(fail("defined value has no location", f));
        }
        v += 1;
    }
    let live_in = liveness(f);
    // First error wins; loops stop once set (no early return from nested loops).
    let mut e: Option<&'static str> = None;
    let nlocs = 64 + (w.frame_size as usize) / 8 + 1;
    let mut occ: Vec<u32> = Vec::new();
    occ.resize(nlocs, LOC_NONE);
    let mut tmp: Vec<ValId> = Vec::new();
    let mut r = 0;
    while r < g.rpo.len() && e.is_none() {
        let b = g.rpo[r] as usize;
        let blk = &f.blocks[b];
        let mut live = live_out(f, b, &live_in);
        // occupancy from scratch for this block
        let mut q = 0;
        while q < occ.len() {
            occ[q] = LOC_NONE;
            q += 1;
        }
        if !occupy_all(&live, &loc, &mut occ) && e.is_none() {
            e = Some("two values live out of a block share a location");
        }
        tmp.clear();
        ir::term_uses(&blk.term, &mut tmp);
        if !add_live(&mut live, &tmp, &loc, &mut occ) && e.is_none() {
            e = Some("terminator operands collide with a live value");
        }
        let mut i = blk.instrs.len();
        while i > 0 && e.is_none() {
            i -= 1;
            let ins = &blk.instrs[i];
            let side = ir::instr_side_exit(ins);
            let mut ds: Vec<ValId> = Vec::new();
            ir::instr_defs(ins, &mut ds);
            // Defs vs. everything live after (and live into the side exit).
            let mut d = 0;
            while d < ds.len() {
                let dv = ds[d].0 as usize;
                let dl = loc[dv];
                if dl != LOC_NONE {
                    let o = occ[dl as usize];
                    if o != LOC_NONE && o as usize != dv && e.is_none() {
                        e = Some("definition clobbers a live value");
                    }
                    if let Some(t) = side {
                        if collides(&live_in[t.0 as usize], dv, dl, &loc) && e.is_none() {
                            e = Some("definition clobbers a value live into its side exit");
                        }
                    }
                    let mut e2 = d + 1;
                    while e2 < ds.len() {
                        if loc[ds[e2].0 as usize] == dl && e.is_none() {
                            e = Some("two results of one instruction share a location");
                        }
                        e2 += 1;
                    }
                }
                d += 1;
            }
            // Values live across a call must be spilled.
            if ir::is_call_like_w(f, &webs, ins) {
                let mut across = live.clone();
                if let Some(t) = side {
                    across.union_with(&live_in[t.0 as usize]);
                }
                d = 0;
                while d < ds.len() {
                    across.clear_bit(ds[d].0 as usize);
                    d += 1;
                }
                let mut x = 0;
                while x < nv {
                    if across.contains(x) && !is_spill[x] && e.is_none() {
                        e = Some("value live across a call is not spilled");
                    }
                    x += 1;
                }
            }
            d = 0;
            while d < ds.len() {
                let dv = ds[d].0 as usize;
                if live.contains(dv) {
                    live.clear_bit(dv);
                    if loc[dv] != LOC_NONE && occ[loc[dv] as usize] == dv as u32 {
                        occ[loc[dv] as usize] = LOC_NONE;
                    }
                }
                d += 1;
            }
            tmp.clear();
            ir::instr_uses(ins, &mut tmp);
            if !add_live(&mut live, &tmp, &loc, &mut occ) && e.is_none() {
                e = Some("operand collides with a live value");
            }
            if let Some(t) = side {
                let mut extra: Vec<ValId> = Vec::new();
                let mut x = 0;
                while x < nv {
                    if live_in[t.0 as usize].contains(x) {
                        extra.push(ValId(x as u32));
                    }
                    x += 1;
                }
                if !add_live(&mut live, &extra, &loc, &mut occ) && e.is_none() {
                    e = Some("side-exit live value collides");
                }
            }
        }
        // Block parameters: defined in parallel at block entry.
        let mut pi = 0;
        while pi < blk.params.len() {
            let pv = blk.params[pi].0 as usize;
            let pl = loc[pv];
            if pl != LOC_NONE {
                let o = occ[pl as usize];
                if o != LOC_NONE && o as usize != pv && e.is_none() {
                    e = Some("block parameter clobbers a live value");
                }
                let mut pj = pi + 1;
                while pj < blk.params.len() {
                    if loc[blk.params[pj].0 as usize] == pl && e.is_none() {
                        e = Some("two block parameters share a location");
                    }
                    pj += 1;
                }
            }
            pi += 1;
        }
        r += 1;
    }
    if let Some(m) = e {
        return Err(fail(m, f));
    }
    Ok(())
}

fn collides(s: &BitSet, dv: usize, dl: u32, loc: &[u32]) -> bool {
    let mut x = 0;
    let mut c = false;
    while x < loc.len() {
        if x != dv && s.contains(x) && loc[x] == dl {
            c = true;
        }
        x += 1;
    }
    c
}

fn occupy_all(live: &BitSet, loc: &[u32], occ: &mut [u32]) -> bool {
    let mut ok = true;
    let mut x = 0;
    while x < loc.len() {
        if live.contains(x) && loc[x] != LOC_NONE {
            let l = loc[x] as usize;
            if occ[l] != LOC_NONE && occ[l] as usize != x {
                ok = false;
            }
            occ[l] = x as u32;
        }
        x += 1;
    }
    ok
}

fn add_live(live: &mut BitSet, vs: &[ValId], loc: &[u32], occ: &mut [u32]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < vs.len() {
        let x = vs[k].0 as usize;
        if live.insert(x) && x < loc.len() && loc[x] != LOC_NONE {
            let l = loc[x] as usize;
            if occ[l] != LOC_NONE && occ[l] as usize != x {
                ok = false;
            }
            occ[l] = x as u32;
        }
        k += 1;
    }
    ok
}

/// Validate a whole-program witness list against `functions` (missing witnesses are
/// allowed: the backend then uses its own trivial all-spill allocation).
pub fn validate_program(
    fs: &[SsaFunction],
    ws: &[FuncRegAllocWitness],
    target: Target,
) -> Result<(), CompileError> {
    let mut res: Result<(), CompileError> = Ok(());
    let mut k = 0;
    while k < ws.len() && res.is_ok() {
        let fi = ws[k].func.0 as usize;
        res = if fi >= fs.len() {
            Err(CompileError::new(
                "regalloc_validate",
                String::from("witness for unknown function"),
            ))
        } else {
            validate_function(&fs[fi], &ws[k], target)
        };
        k += 1;
    }
    res
}
