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
use crate::ssa::{SsaBlock, SsaFunction, SsaInstr, ValId, ValType};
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

/// Is `live_in` a post-fixpoint of the block transfer on the reachable blocks (`rpo`):
/// `block_live_in(b) ⊆ live_in[b]` for every `b` in `rpo`? (`liveness` stops after
/// `n + 2` rounds; this re-checks that it converged.)
fn liveness_is_postfix(f: &SsaFunction, live_in: &[BitSet], rpo: &[u32]) -> bool {
    let mut ok = true;
    let mut r = 0;
    while r < rpo.len() {
        if !block_is_postfix(f, rpo[r] as usize, live_in) {
            ok = false;
        }
        r += 1;
    }
    ok
}

/// `block_live_in(f, b, live_in) ⊆ live_in[b]`.
fn block_is_postfix(f: &SsaFunction, b: usize, live_in: &[BitSet]) -> bool {
    let li = block_live_in(f, b, live_in);
    li.is_subset(&live_in[b])
}

/// The block defining a value (`usize::MAX` when undefined).
fn def_block(d: &cfg::DefSite) -> usize {
    match d {
        cfg::DefSite::Param { block, .. } | cfg::DefSite::Instr { block, .. } => *block as usize,
        _ => usize::MAX,
    }
}

/// Does some value `v < nv` defined in a reachable block (`rpo_index[b] != NONE`) have no
/// location (`loc[v] == LOC_NONE`)?
fn missing_location(nv: usize, defs: &[cfg::DefSite], rpo_index: &[u32], loc: &[u32]) -> bool {
    let mut missing = false;
    let mut v = 0;
    while v < nv {
        let blk = def_block(&defs[v]);
        if blk != usize::MAX && blk < rpo_index.len() && rpo_index[blk] != cfg::NONE && loc[v] == LOC_NONE {
            missing = true;
        }
        v += 1;
    }
    missing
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
        let mut ds: Vec<ValId> = Vec::new();
        ir::instr_defs(&blk.instrs[i], &mut ds);
        let mut k = 0;
        while k < ds.len() {
            live.clear_bit(ds[k].0 as usize);
            k += 1;
        }
        let mut us: Vec<ValId> = Vec::new();
        ir::instr_uses(&blk.instrs[i], &mut us);
        insert_all(&mut live, &us);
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

const ASSIGN_OK: u8 = 0;
const ASSIGN_UNSORTED: u8 = 1;
const ASSIGN_UNKNOWN: u8 = 2;
const ASSIGN_BAD_REG: u8 = 3;
const ASSIGN_BAD_SLOT: u8 = 4;

/// Check of one assignment `(v, l)` (index `k`) of the table (`ASSIGN_*`).
fn check_assignment(val_types: &[ValType], w: &FuncRegAllocWitness, target: Target, k: usize) -> u8 {
    let (v, l) = w.assignments[k];
    if k > 0 && w.assignments[k - 1].0 .0 >= v.0 {
        ASSIGN_UNSORTED
    } else if v.0 as usize >= val_types.len() {
        ASSIGN_UNKNOWN
    } else {
        let fp = value_in_fpr(val_types[v.0 as usize]);
        match l {
            PhysLoc::Reg(r) => {
                if in_set(allocatable(target, fp), r) {
                    ASSIGN_OK
                } else {
                    ASSIGN_BAD_REG
                }
            }
            PhysLoc::SpillSlot(off) => {
                if off < 0 || off % 8 != 0 || (off as u64) + 8 > w.frame_size as u64 {
                    ASSIGN_BAD_SLOT
                } else {
                    ASSIGN_OK
                }
            }
        }
    }
}

/// First failing assignment of the table, in table order (`ASSIGN_OK` if none): strictly
/// sorted by `ValId`, known values, allocatable registers of the value's class, 8-aligned
/// spill slots inside the frame.
fn check_assignments(val_types: &[ValType], w: &FuncRegAllocWitness, target: Target) -> u8 {
    let mut res = ASSIGN_OK;
    let mut k = 0;
    while k < w.assignments.len() {
        if res == ASSIGN_OK {
            res = check_assignment(val_types, w, target, k);
        }
        k += 1;
    }
    res
}

/// Machine-backend assignment check (mirrors `mach::validate_regalloc_w`): like
/// `check_assignment`, except an unboxed `F64` value may sit in either an allocatable
/// FP register (`r >= 32`) or an allocatable GPR (`r < 32`), while non-`F64` values
/// must sit in an allocatable GPR.
fn check_assignment_mach(
    val_types: &[ValType],
    w: &FuncRegAllocWitness,
    target: Target,
    k: usize,
) -> u8 {
    let (v, l) = w.assignments[k];
    if k > 0 && w.assignments[k - 1].0 .0 >= v.0 {
        ASSIGN_UNSORTED
    } else if v.0 as usize >= val_types.len() {
        ASSIGN_UNKNOWN
    } else {
        match l {
            PhysLoc::Reg(r) => {
                if r >= 32 {
                    if value_in_fpr(val_types[v.0 as usize]) && in_set(allocatable(target, true), r)
                    {
                        ASSIGN_OK
                    } else {
                        ASSIGN_BAD_REG
                    }
                } else if in_set(allocatable(target, false), r) {
                    ASSIGN_OK
                } else {
                    ASSIGN_BAD_REG
                }
            }
            PhysLoc::SpillSlot(off) => {
                if off < 0 || off % 8 != 0 || (off as u64) + 8 > w.frame_size as u64 {
                    ASSIGN_BAD_SLOT
                } else {
                    ASSIGN_OK
                }
            }
        }
    }
}

/// Machine-backend table check (first failing assignment in table order, `ASSIGN_OK` if none).
pub fn check_assignments_mach(
    val_types: &[ValType],
    w: &FuncRegAllocWitness,
    target: Target,
) -> u8 {
    let mut res = ASSIGN_OK;
    let mut k = 0;
    while k < w.assignments.len() {
        if res == ASSIGN_OK {
            res = check_assignment_mach(val_types, w, target, k);
        }
        k += 1;
    }
    res
}

/// Build dense per-value `(loc, is_spill)` lookup tables of length `nv` from `w.assignments`.
/// Pure Aeneas-extractable core of `validate_function`.
///
/// Precondition: callers must validate `w` with `check_assignments` or `check_assignments_mach`
/// first so every `(v, _)` entry satisfies `(v.0 as usize) < nv`.
pub fn build_loc_tables(nv: usize, w: &FuncRegAllocWitness) -> (Vec<u32>, Vec<bool>) {
    let mut loc: Vec<u32> = Vec::new();
    loc.resize(nv, LOC_NONE);
    let mut is_spill: Vec<bool> = Vec::new();
    is_spill.resize(nv, false);
    let mut k = 0;
    while k < w.assignments.len() {
        let (v, l) = w.assignments[k];
        if let PhysLoc::SpillSlot(_) = l {
            is_spill[v.0 as usize] = true;
        }
        loc[v.0 as usize] = loc_index(l);
        k += 1;
    }
    (loc, is_spill)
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
    match check_assignments(&f.val_types, w, target) {
        ASSIGN_OK => {}
        ASSIGN_UNSORTED => return Err(fail("assignments not strictly sorted by ValId", f)),
        ASSIGN_UNKNOWN => return Err(fail("assignment for unknown value", f)),
        ASSIGN_BAD_REG => return Err(fail("register not allocatable for this value/target", f)),
        _ => return Err(fail("spill slot outside frame", f)),
    }
    let (loc, mut is_spill) = build_loc_tables(nv, w);
    // Canonical callee-saved GPRs are preserved across calls and scanned by `beamrt`
    // via `GcLocKind::PhysReg`, except for `BinaryMatchBase` webs which must stay in slots.
    let mut ak = 0;
    while ak < w.assignments.len() {
        let (v, l) = w.assignments[ak];
        if let PhysLoc::Reg(r) = l {
            if crate::mach::is_csr(target, r)
                && webs.of(v) == crate::lower_rt::BS_WEB_NONE
            {
                is_spill[v.0 as usize] = true;
            }
        }
        ak += 1;
    }
    let g = cfg::build(f);
    let defs = cfg::def_sites(f);
    if missing_location(nv, &defs, &g.rpo_index, &loc) {
        return Err(fail("defined value has no location", f));
    }
    let live_in = liveness(f);
    if !liveness_is_postfix(f, &live_in, &g.rpo) {
        return Err(fail("block liveness did not reach a fixpoint", f));
    }
    // Per-instruction "call-like" flags (values live across them must be spilled).
    let mut calls: Vec<Vec<bool>> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut cb: Vec<bool> = Vec::new();
        let mut i = 0;
        while i < blk.instrs.len() {
            cb.push(ir::is_call_like_w(f, &webs, &blk.instrs[i]));
            i += 1;
        }
        calls.push(cb);
        b += 1;
    }
    let nlocs = 64 + (w.frame_size as usize) / 8 + 1;
    let e = check_interference(f, nlocs, &loc, &is_spill, &live_in, &g.rpo, &calls);
    if e != INTERF_OK {
        return Err(fail(interference_message(e), f));
    }
    Ok(())
}

const INTERF_OK: u8 = 0;
const INTERF_LIVE_OUT: u8 = 1;
const INTERF_TERM: u8 = 2;
const INTERF_DEF_LIVE: u8 = 3;
const INTERF_DEF_SIDE: u8 = 4;
const INTERF_DEF_DEF: u8 = 5;
const INTERF_CALL: u8 = 6;
const INTERF_OPERAND: u8 = 7;
const INTERF_SIDE: u8 = 8;
const INTERF_PARAM_LIVE: u8 = 9;
const INTERF_PARAM_PARAM: u8 = 10;

fn interference_message(e: u8) -> &'static str {
    match e {
        INTERF_LIVE_OUT => "two values live out of a block share a location",
        INTERF_TERM => "terminator operands collide with a live value",
        INTERF_DEF_LIVE => "definition clobbers a live value",
        INTERF_DEF_SIDE => "definition clobbers a value live into its side exit",
        INTERF_DEF_DEF => "two results of one instruction share a location",
        INTERF_CALL => "value live across a call is not spilled",
        INTERF_OPERAND => "operand collides with a live value",
        INTERF_SIDE => "side-exit live value collides",
        INTERF_PARAM_LIVE => "block parameter clobbers a live value",
        _ => "two block parameters share a location",
    }
}

/// SSA interference / spill check over the reachable blocks (`rpo`), given the dense
/// locations (`loc[v]`, `LOC_NONE` = unassigned, else `< nlocs`), the spilled values, the
/// block live-in sets and the per-instruction call-like flags. Returns the first violation
/// (`INTERF_*`, in the order the checks run) or `INTERF_OK`.
fn check_interference(
    f: &SsaFunction,
    nlocs: usize,
    loc: &[u32],
    is_spill: &[bool],
    live_in: &[BitSet],
    rpo: &[u32],
    calls: &[Vec<bool>],
) -> u8 {
    let mut e = INTERF_OK;
    let mut r = 0;
    while r < rpo.len() {
        if e == INTERF_OK {
            let b = rpo[r] as usize;
            e = check_block(f, &f.blocks[b], b, nlocs, loc, is_spill, live_in, &calls[b]);
        }
        r += 1;
    }
    e
}

/// `check_interference` of one block: walks it backwards from its live-out set, keeping
/// `occ[l]` = the live value at location `l`.
#[allow(clippy::too_many_arguments)]
fn check_block(
    f: &SsaFunction,
    blk: &SsaBlock,
    b: usize,
    nlocs: usize,
    loc: &[u32],
    is_spill: &[bool],
    live_in: &[BitSet],
    calls: &[bool],
) -> u8 {
    let mut e = INTERF_OK;
    let mut occ: Vec<u32> = Vec::new();
    occ.resize(nlocs, LOC_NONE);
    let mut live = live_out(f, b, live_in);
    if !occupy_all(&live, loc, &mut occ) {
        e = INTERF_LIVE_OUT;
    }
    let mut tmp: Vec<ValId> = Vec::new();
    ir::term_uses(&blk.term, &mut tmp);
    let term_ok = add_live(&mut live, &tmp, loc, &mut occ);
    if !term_ok && e == INTERF_OK {
        e = INTERF_TERM;
    }
    if e == INTERF_OK {
        e = check_instrs(f, &blk.instrs, loc, is_spill, live_in, calls, &mut live, &mut occ);
    }
    if e == INTERF_OK {
        e = check_params(&blk.params, loc, &occ);
    }
    e
}

/// The instructions of a block, last to first (`check_instr`), until the first violation.
#[allow(clippy::too_many_arguments)]
fn check_instrs(
    f: &SsaFunction,
    instrs: &[SsaInstr],
    loc: &[u32],
    is_spill: &[bool],
    live_in: &[BitSet],
    calls: &[bool],
    live: &mut BitSet,
    occ: &mut [u32],
) -> u8 {
    let mut e = INTERF_OK;
    let mut i = instrs.len();
    while i > 0 {
        i -= 1;
        if e == INTERF_OK {
            e = check_instr(f, &instrs[i], loc, is_spill, live_in, calls[i], live, occ);
        }
    }
    e
}

/// One instruction of the backward walk: its defs against what is live after it, the
/// call-spill rule, then the defs leave and the operands (and the side exit's live-in)
/// enter the live set.
#[allow(clippy::too_many_arguments)]
fn check_instr(
    f: &SsaFunction,
    ins: &SsaInstr,
    loc: &[u32],
    is_spill: &[bool],
    live_in: &[BitSet],
    call: bool,
    live: &mut BitSet,
    occ: &mut [u32],
) -> u8 {
    let nv = f.val_types.len();
    let mut e = INTERF_OK;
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
            if o != LOC_NONE && o as usize != dv && e == INTERF_OK {
                e = INTERF_DEF_LIVE;
            }
            if let Some(t) = side {
                if collides(&live_in[t.0 as usize], dv, dl, loc) && e == INTERF_OK {
                    e = INTERF_DEF_SIDE;
                }
            }
            let mut e2 = d + 1;
            while e2 < ds.len() {
                if loc[ds[e2].0 as usize] == dl && e == INTERF_OK {
                    e = INTERF_DEF_DEF;
                }
                e2 += 1;
            }
        }
        d += 1;
    }
    // Values live across a call must be spilled.
    if call {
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
            if across.contains(x) && !is_spill[x] && e == INTERF_OK {
                e = INTERF_CALL;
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
    let mut uses: Vec<ValId> = Vec::new();
    ir::instr_uses(ins, &mut uses);
    if !add_live(live, &uses, loc, occ) && e == INTERF_OK {
        e = INTERF_OPERAND;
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
        if !add_live(live, &extra, loc, occ) && e == INTERF_OK {
            e = INTERF_SIDE;
        }
    }
    e
}

/// Block parameters: defined in parallel at block entry.
fn check_params(params: &[ValId], loc: &[u32], occ: &[u32]) -> u8 {
    let mut e = INTERF_OK;
    let mut pi = 0;
    while pi < params.len() {
        let pv = params[pi].0 as usize;
        let pl = loc[pv];
        if pl != LOC_NONE {
            let o = occ[pl as usize];
            if o != LOC_NONE && o as usize != pv && e == INTERF_OK {
                e = INTERF_PARAM_LIVE;
            }
            let mut pj = pi + 1;
            while pj < params.len() {
                if loc[params[pj].0 as usize] == pl && e == INTERF_OK {
                    e = INTERF_PARAM_PARAM;
                }
                pj += 1;
            }
        }
        pi += 1;
    }
    e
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_rt;
    use crate::mach;
    use crate::ssa::{BlockId, CallConv, FuncId, PrimOp, SsaTerm};
    use alloc::vec;

    /// Adversarial regression across x86-64 and AArch64: when `BsStartMatch`'s source
    /// binary `v0` remains live after the start (fall-through or side exit), assigning
    /// `BsStartMatch`'s destination `v1` to the same spill slot (or register) MUST be
    /// rejected by both `regcheck::validate_function` and `mach::validate_regalloc_w`.
    #[test]
    fn bs_start_match_dst_cannot_clobber_live_source_on_both_arches() {
        // Case A: source v0 is live on fall-through after BsStartMatch(v0) -> v1.
        let f_fallthrough = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(2)],
                        op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 8 },
                        args: vec![ValId(1)],
                        fail: None,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(3),
                        elems: vec![ValId(0)],
                        stack_alloc: false,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(3)]),
            }],
            val_types: vec![ValType::Term, ValType::Term, ValType::Bool, ValType::Term],
        };

        // Case B: source v0 is live on the side-exit (`fail`) of BsStartMatch(v0) -> v1.
        let f_side_exit = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![
                        SsaInstr::Prim {
                            dsts: vec![ValId(1)],
                            op: PrimOp::BsStartMatch,
                            args: vec![ValId(0)],
                            fail: Some(BlockId(1)),
                        },
                        SsaInstr::Prim {
                            dsts: vec![ValId(2)],
                            op: PrimOp::BsGetTail,
                            args: vec![ValId(1)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Return(vec![ValId(2)]),
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Return(vec![ValId(0)]),
                },
            ],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
        };

        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let lv_a = lower_rt::compute_liveness(&f_fallthrough);
            let webs_a = lower_rt::bs_webs_lv(&f_fallthrough, &lv_a);

            // Bad witness: v0 and v1 share SpillSlot(0).
            let bad_slot = FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 16,
                assignments: vec![
                    (ValId(0), PhysLoc::SpillSlot(0)),
                    (ValId(1), PhysLoc::SpillSlot(0)),
                    (ValId(2), PhysLoc::Reg(0)),
                    (ValId(3), PhysLoc::Reg(0)),
                ],
            };
            let err = validate_function(&f_fallthrough, &bad_slot, target).unwrap_err();
            assert!(
                err.message.contains("clobbers a live value")
                    || err.message.contains("collides with a live value"),
                "{target:?}: {}",
                err.message
            );
            assert!(mach::validate_regalloc_w(&f_fallthrough, &lv_a, &webs_a, target, &bad_slot).is_err());

            // Good witness: v0 in SpillSlot(0), v1 in SpillSlot(8).
            let good_slot = FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 16,
                assignments: vec![
                    (ValId(0), PhysLoc::SpillSlot(0)),
                    (ValId(1), PhysLoc::SpillSlot(8)),
                    (ValId(2), PhysLoc::Reg(0)),
                    (ValId(3), PhysLoc::Reg(0)),
                ],
            };
            assert!(validate_function(&f_fallthrough, &good_slot, target).is_ok());
            assert!(mach::validate_regalloc_w(&f_fallthrough, &lv_a, &webs_a, target, &good_slot).is_ok());

            // Bad witness on side exit: v0 and v1 share SpillSlot(0).
            let lv_b = lower_rt::compute_liveness(&f_side_exit);
            let webs_b = lower_rt::bs_webs_lv(&f_side_exit, &lv_b);
            let bad_side = FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 16,
                assignments: vec![
                    (ValId(0), PhysLoc::SpillSlot(0)),
                    (ValId(1), PhysLoc::SpillSlot(0)),
                    (ValId(2), PhysLoc::Reg(0)),
                ],
            };
            let err_b = validate_function(&f_side_exit, &bad_side, target).unwrap_err();
            assert!(err_b.message.contains("side exit"), "{target:?}: {}", err_b.message);
            assert!(mach::validate_regalloc_w(&f_side_exit, &lv_b, &webs_b, target, &bad_side).is_err());

            let good_side = FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 16,
                assignments: vec![
                    (ValId(0), PhysLoc::SpillSlot(0)),
                    (ValId(1), PhysLoc::SpillSlot(8)),
                    (ValId(2), PhysLoc::Reg(0)),
                ],
            };
            assert!(validate_function(&f_side_exit, &good_side, target).is_ok());
            assert!(mach::validate_regalloc_w(&f_side_exit, &lv_b, &webs_b, target, &good_side).is_ok());
        }
    }

    #[test]
    fn check_assignments_mach_allows_f64_in_gpr_and_builds_tables() {
        let vt = vec![ValType::Term, ValType::F64, ValType::F64];
        let w = FuncRegAllocWitness {
            func: FuncId(0),
            frame_size: 16,
            assignments: vec![
                (ValId(0), PhysLoc::Reg(0)),
                (ValId(1), PhysLoc::Reg(1)),  // F64 in GPR: allowed by mach
                (ValId(2), PhysLoc::SpillSlot(8)),
            ],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            assert_eq!(check_assignments_mach(&vt, &w, target), ASSIGN_OK);
            assert_eq!(check_assignments(&vt, &w, target), ASSIGN_BAD_REG);
        }
        let (loc, is_spill) = build_loc_tables(3, &w);
        assert_eq!(loc, vec![0, 1, 65]);
        assert_eq!(is_spill, vec![false, false, true]);

        // Non-F64 in FPR must be rejected by check_assignments_mach.
        let bad = FuncRegAllocWitness {
            func: FuncId(0),
            frame_size: 16,
            assignments: vec![(ValId(0), PhysLoc::Reg(32))],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            assert_eq!(check_assignments_mach(&vt, &bad, target), ASSIGN_BAD_REG);
        }
    }
}
