//! V5 + V6: Instruction selection (x86-64 / AArch64) & CompCert-style RegAlloc validator (Track 2: opus-backend).
//!
//! Pipeline per function:
//! 1. `compute_liveness` on the lowered SSA (verified kernel code, never trusted from outside).
//! 2. If the oracle supplied a `FuncRegAllocWitness`, check it with `validate_regalloc`
//!    (O(N · live) translation-validation in the style of CompCert `Allocproof`):
//!    pinned / scratch registers never assigned, every defined value located, spill slots in
//!    frame and aligned, no two simultaneously-live values share a location (checked at every
//!    definition point and block entry), and every value live across a safepoint sits in a
//!    stack slot (so StackMap roots are valid and calls cannot clobber it).
//!    A rejected witness falls back to the built-in allocator — never a miscompile.
//! 3. Otherwise `baseline_regalloc` (linear scan over conservative live intervals, spill
//!    everywhere for values crossing safepoints); its result is validated by the same checker.
//! 4. Instruction selection to `MachOp` over physical registers (target register numbers).
//!
//! Register conventions (BEAM-internal ABI; every allocatable register is caller-saved):
//! - x86-64: pinned `r15` = ProcessCtx*, `r14` = reds_left, `r13` = heap_top; scratch `r10`, `r11`;
//!   allocatable `rax rcx rdx rbx rbp rsi rdi r8 r9 r12`; args `rdi rsi rdx rcx r8 r9`;
//!   returns `rax rdx rcx rsi rdi r8`; extra args/returns go to `ctx.x_regs`.
//! - AArch64: pinned `x28` = ProcessCtx*, `x27` = reds_left, `x26` = heap_top; scratch `x17`, `x15`
//!   (+ `x16` reserved for the encoder); `x18`, `x29`, `x30` never allocated;
//!   allocatable `x0..x14 x19..x25`; args/returns `x0..x7`.

// The Aeneas-extractable subset is written on purpose with explicit `while` loops, `match`
// instead of `Option` combinators, comparisons instead of `Range::contains`, and `Vec::resize`.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil,
    clippy::match_like_matches_macro,
    clippy::collapsible_match,
    clippy::implicit_saturating_add,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]

use crate::abi::{
    encode_atom, encode_small, make_header, GcLocKind, StackMapRoot, CTX_OFF_EXC_CLASS,
    CTX_OFF_HEAP_LIMIT, CTX_OFF_STACK_LIMIT, CTX_OFF_X_REGS, CTX_X_REG_COUNT, HDR_BIGNUM_NEG,
    HDR_BIGNUM_POS, HDR_FLOAT, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_LIST, TERM_NIL,
    TERM_THE_NON_VALUE,
};
use crate::lower_rt::{
    across_set, block_live_detail, bs_get, compute_liveness, const_table, imm32, instr_defs,
    instr_forces_spill, instr_is_safepoint, instr_uses, term_eq_is_pure, term_immediate, term_uses,
    BlockLive, Liveness, LowFunction, LowProgram,
};
use crate::ssa::{BlockId, FuncId, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use crate::witness::{FuncRegAllocWitness, PhysLoc};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

// ---------------------------------------------------------------------------------------------
// Machine IR.
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cond {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Ult,
    Ule,
    Ugt,
    Uge,
    /// Signed overflow after `AluRR`/`AluRI` Add/Sub (`jo` / `b.vs`).
    Ovf,
    NoOvf,
    /// Overflow after `MulOvf` (`jo` on x86-64, `b.ne` after the `smulh` check on AArch64).
    MulOvf,
}

pub fn negate_cond(c: Cond) -> Cond {
    match c {
        Cond::Eq => Cond::Ne,
        Cond::Ne => Cond::Eq,
        Cond::Lt => Cond::Ge,
        Cond::Ge => Cond::Lt,
        Cond::Le => Cond::Gt,
        Cond::Gt => Cond::Le,
        Cond::Ult => Cond::Uge,
        Cond::Uge => Cond::Ult,
        Cond::Ule => Cond::Ugt,
        Cond::Ugt => Cond::Ule,
        Cond::Ovf => Cond::NoOvf,
        Cond::NoOvf => Cond::Ovf,
        Cond::MulOvf => Cond::MulOvf,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AluOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
    /// Wrapping multiply (register form only).
    Mul,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ShiftOp {
    Shl,
    Sar,
    Shr,
}

/// Runtime helpers called through the C ABI on the scheduler OS stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RtSym {
    Yield,
    GcAlloc,
    GrowStack,
    Raise,
    ApplyMfa,
    Send,
    RecvPeek,
    RecvWait,
    RecvRemove,
    BifAdd,
    BifSub,
    BifMul,
    BifDiv,
    BifRem,
    BifCmp,
}

pub fn rt_sym_name(s: RtSym) -> &'static str {
    match s {
        RtSym::Yield => crate::abi::SYM_YIELD,
        RtSym::GcAlloc => crate::abi::SYM_GC_ALLOC,
        RtSym::GrowStack => crate::abi::SYM_GROW_STACK,
        RtSym::Raise => crate::abi::SYM_RAISE,
        RtSym::ApplyMfa => crate::abi::SYM_APPLY_MFA,
        RtSym::Send => crate::abi::SYM_SEND,
        RtSym::RecvPeek => crate::abi::SYM_RECV_PEEK,
        RtSym::RecvWait => crate::abi::SYM_RECV_WAIT,
        RtSym::RecvRemove => crate::abi::SYM_RECV_REMOVE,
        RtSym::BifAdd => crate::abi::SYM_BIF_ADD,
        RtSym::BifSub => crate::abi::SYM_BIF_SUB,
        RtSym::BifMul => crate::abi::SYM_BIF_MUL,
        RtSym::BifDiv => crate::abi::SYM_BIF_DIV,
        RtSym::BifRem => crate::abi::SYM_BIF_REM,
        RtSym::BifCmp => crate::abi::SYM_BIF_CMP,
    }
}

/// Marker for calls that are not GC safepoints.
pub const NO_SAFEPOINT: u32 = u32::MAX;

/// Physical machine operation. Registers are hardware register numbers of the target
/// (x86-64: 0..15, `4` = rsp as a base; AArch64: 0..30, `31` = sp as a base).
/// ALU forms are two-address: `dst = dst op src`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachOp {
    Label(u32),
    MovRR {
        dst: u8,
        src: u8,
    },
    MovRI {
        dst: u8,
        imm: u64,
    },
    Load {
        dst: u8,
        base: u8,
        off: i32,
    },
    Store {
        src: u8,
        base: u8,
        off: i32,
    },
    Lea {
        dst: u8,
        base: u8,
        off: i32,
    },
    AluRR {
        op: AluOp,
        dst: u8,
        src: u8,
    },
    /// Add/Sub/And/Or/Xor with a 32-bit signed immediate (never Mul).
    AluRI {
        op: AluOp,
        dst: u8,
        imm: i32,
    },
    /// Checked signed multiply; follow with `Jcc { cond: Cond::MulOvf, .. }`.
    MulOvf {
        dst: u8,
        src: u8,
    },
    Shift {
        op: ShiftOp,
        dst: u8,
        amt: u8,
    },
    CmpRR {
        a: u8,
        b: u8,
    },
    CmpRI {
        a: u8,
        imm: i32,
    },
    SetCC {
        cond: Cond,
        dst: u8,
    },
    Jmp {
        label: u32,
    },
    Jcc {
        cond: Cond,
        label: u32,
    },
    /// `S0 = S0 / S1` (or `S0 % S1`); the selector guarantees `S1 != 0` and no `MIN / -1`.
    DivRem {
        rem: bool,
    },
    /// Direct BEAM-ABI call to a compiled function of this program.
    CallFunc {
        func: u32,
        safepoint: u32,
    },
    /// C-ABI runtime call: spills `heap_top`/`reds_left` to the ctx, records `saved_sp`/`saved_pc`,
    /// switches to the scheduler OS stack, calls, switches back and reloads the pinned registers.
    CallRt {
        sym: RtSym,
        safepoint: u32,
    },
    TailJmpFunc {
        func: u32,
    },
    /// Prologue slow path: preserve argument registers, call `beamrt_grow_stack(ctx, frame)` on
    /// the scheduler stack, restore, and resume on `ctx.saved_sp` (which the runtime may move).
    GrowStack {
        frame: u32,
    },
    FrameEnter {
        frame: u32,
    },
    FrameExit {
        frame: u32,
    },
    Ret,
    Trap,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegAllocSource {
    /// Oracle witness accepted by the validator.
    Witness,
    /// No witness supplied: built-in linear scan.
    Baseline,
    /// Witness supplied but rejected by the validator: built-in linear scan.
    BaselineAfterRejectedWitness,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachSafepoint {
    pub line: u32,
    pub roots: Vec<StackMapRoot>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysMachProgram {
    pub atom_table: Vec<String>,
    pub functions: Vec<PhysMachFunction>,
    pub exports: Vec<(u32, u32, u32, FuncId)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysMachFunction {
    pub id: FuncId,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub nparams: u32,
    pub nrets: u32,
    /// Full frame size in bytes (x86-64: excludes the return address; AArch64: includes saved LR).
    pub frame_size: u32,
    pub num_labels: u32,
    pub ops: Vec<MachOp>,
    /// Indexed by the `safepoint` field of `CallFunc` / `CallRt`.
    pub safepoints: Vec<MachSafepoint>,
    pub regalloc: FuncRegAllocWitness,
    pub regalloc_source: RegAllocSource,
}

// ---------------------------------------------------------------------------------------------
// Register conventions.
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RegInfo {
    pub alloc: &'static [u8],
    pub args: &'static [u8],
    pub rets: &'static [u8],
    pub s0: u8,
    pub s1: u8,
    pub sp: u8,
    pub ctx: u8,
    pub reds: u8,
    pub heap: u8,
    /// C ABI return register.
    pub cret: u8,
    /// Extra stack bytes below the frame used by encoder expansions (x86 `DivRem` pushes).
    pub stack_slack: i32,
}

pub const X86_ALLOC: [u8; 10] = [0, 1, 2, 3, 5, 6, 7, 8, 9, 12];
pub const X86_ARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];
pub const X86_RETS: [u8; 6] = [0, 2, 1, 6, 7, 8];
pub const A64_ALLOC: [u8; 22] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25,
];
pub const A64_ARGS: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];

pub const X86_REGS: RegInfo = RegInfo {
    alloc: &X86_ALLOC,
    args: &X86_ARGS,
    rets: &X86_RETS,
    s0: 10,
    s1: 11,
    sp: 4,
    ctx: 15,
    reds: 14,
    heap: 13,
    cret: 0,
    stack_slack: 16,
};

pub const A64_REGS: RegInfo = RegInfo {
    alloc: &A64_ALLOC,
    args: &A64_ARGS,
    rets: &A64_ARGS,
    s0: 17,
    s1: 15,
    sp: 31,
    ctx: 28,
    reds: 27,
    heap: 26,
    cret: 0,
    stack_slack: 0,
};

pub fn reg_info(t: Target) -> RegInfo {
    match t {
        Target::LinuxX86_64 => X86_REGS,
        Target::LinuxAArch64 | Target::MacOSAArch64 => A64_REGS,
    }
}

/// Largest spill area accepted from a witness (keeps every slot offset within `i16`).
pub const MAX_SPILL_BYTES: u32 = 16384;
/// Largest frame (spill + stack-allocated objects + linkage).
pub const MAX_FRAME_BYTES: u32 = 32752;

fn err(msg: &str) -> CompileError {
    CompileError::new("mach", String::from(msg))
}

fn reg_allowed(ri: &RegInfo, r: u8) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < ri.alloc.len() {
        if ri.alloc[i] == r {
            found = true;
        }
        i += 1;
    }
    found
}

// ---------------------------------------------------------------------------------------------
// Baseline linear-scan allocator.
// ---------------------------------------------------------------------------------------------

struct Intervals {
    start: Vec<u32>,
    end: Vec<u32>,
    forced: Vec<bool>,
    max_point: u32,
}

fn touch(iv: &mut Intervals, set: &[u64], base: usize, words: usize, point: u32) {
    let mut w = 0;
    while w < words {
        let mut bits = set[base + w];
        let mut bit = 0u32;
        while bits != 0 {
            if (bits & 1) == 1 {
                let v = (w as u32) * 64 + bit;
                let vi = v as usize;
                if point < iv.start[vi] {
                    iv.start[vi] = point;
                }
                if point > iv.end[vi] {
                    iv.end[vi] = point;
                }
            }
            bits >>= 1;
            bit += 1;
        }
        w += 1;
    }
}

fn touch_val(iv: &mut Intervals, v: ValId, point: u32) {
    let vi = v.0 as usize;
    if point < iv.start[vi] {
        iv.start[vi] = point;
    }
    if point > iv.end[vi] {
        iv.end[vi] = point;
    }
}

fn mark_forced(iv: &mut Intervals, set: &[u64], words: usize) {
    let mut w = 0;
    while w < words {
        let mut bits = set[w];
        let mut bit = 0u32;
        while bits != 0 {
            if (bits & 1) == 1 {
                iv.forced[((w as u32) * 64 + bit) as usize] = true;
            }
            bits >>= 1;
            bit += 1;
        }
        w += 1;
    }
}

fn interval_block(f: &SsaFunction, lv: &Liveness, b: usize, pos: u32, iv: &mut Intervals) -> u32 {
    let words = lv.words;
    let det = block_live_detail(f, &lv.live_in, words, b);
    let blk = &f.blocks[b];
    let s = pos;
    touch(iv, &lv.live_in, b * words, words, 2 * s);
    touch(iv, &lv.live_in, b * words, words, 2 * s + 1);
    let mut p = 0;
    while p < blk.params.len() {
        touch_val(iv, blk.params[p], 2 * s + 1);
        p += 1;
    }
    let mut cur = pos + 1;
    let mut k = 0;
    while k < blk.instrs.len() {
        touch(iv, &det.before, k * words, words, 2 * cur);
        touch(iv, &det.after, k * words, words, 2 * cur + 1);
        touch(iv, &det.side, k * words, words, 2 * cur + 1);
        let mut defs = Vec::new();
        instr_defs(&blk.instrs[k], &mut defs);
        let mut d = 0;
        while d < defs.len() {
            touch_val(iv, defs[d], 2 * cur + 1);
            d += 1;
        }
        if instr_forces_spill(f, &blk.instrs[k]) {
            let across = across_set(f, &det, words, b, k);
            mark_forced(iv, &across, words);
        }
        cur += 1;
        k += 1;
    }
    touch(iv, &det.before, blk.instrs.len() * words, words, 2 * cur);
    cur + 1
}

fn compute_intervals(f: &SsaFunction, lv: &Liveness) -> Intervals {
    let nv = f.val_types.len();
    let mut iv = Intervals {
        start: Vec::new(),
        end: Vec::new(),
        forced: Vec::new(),
        max_point: 0,
    };
    iv.start.resize(nv, u32::MAX);
    iv.end.resize(nv, 0);
    iv.forced.resize(nv, false);
    let mut pos = 0u32;
    let mut b = 0;
    while b < f.blocks.len() {
        pos = interval_block(f, lv, b, pos, &mut iv);
        b += 1;
    }
    iv.max_point = 2 * pos + 2;
    iv
}

struct ScanState {
    reg_busy: Vec<bool>,
    reg_free_from: Vec<u32>,
    slot_busy: Vec<bool>,
    slot_free_from: Vec<u32>,
    /// 0 = none, 1 = reg (index into alloc list), 2 = slot index.
    kind: Vec<u8>,
    idx: Vec<u32>,
    active: Vec<u32>,
}

fn pick_slot(st: &mut ScanState, start: u32) -> u32 {
    let mut i = 0;
    let mut found = u32::MAX;
    while i < st.slot_busy.len() {
        if found == u32::MAX && !st.slot_busy[i] && st.slot_free_from[i] <= start {
            found = i as u32;
        }
        i += 1;
    }
    if found == u32::MAX {
        found = st.slot_busy.len() as u32;
        st.slot_busy.push(false);
        st.slot_free_from.push(0);
    }
    st.slot_busy[found as usize] = true;
    found
}

fn pick_reg(st: &mut ScanState, start: u32) -> u32 {
    let mut i = 0;
    let mut found = u32::MAX;
    while i < st.reg_busy.len() {
        if found == u32::MAX && !st.reg_busy[i] && st.reg_free_from[i] <= start {
            found = i as u32;
        }
        i += 1;
    }
    if found != u32::MAX {
        st.reg_busy[found as usize] = true;
    }
    found
}

fn expire(st: &mut ScanState, iv: &Intervals, start: u32) {
    let mut keep = Vec::with_capacity(st.active.len());
    let mut i = 0;
    while i < st.active.len() {
        let a = st.active[i] as usize;
        if iv.end[a] < start {
            let ix = st.idx[a] as usize;
            if st.kind[a] == 1 {
                st.reg_busy[ix] = false;
                st.reg_free_from[ix] = iv.end[a] + 1;
            } else if st.kind[a] == 2 {
                st.slot_busy[ix] = false;
                st.slot_free_from[ix] = iv.end[a] + 1;
            }
        } else {
            keep.push(st.active[i]);
        }
        i += 1;
    }
    st.active = keep;
}

fn order_by_start(iv: &Intervals) -> Vec<u32> {
    let np = iv.max_point as usize + 1;
    let mut count: Vec<u32> = Vec::new();
    count.resize(np + 1, 0);
    let mut v = 0;
    while v < iv.start.len() {
        if iv.start[v] != u32::MAX {
            count[iv.start[v] as usize + 1] += 1;
        }
        v += 1;
    }
    let mut c = 0;
    while c < np {
        count[c + 1] += count[c];
        c += 1;
    }
    let mut order: Vec<u32> = Vec::new();
    order.resize(count[np] as usize, 0);
    v = 0;
    while v < iv.start.len() {
        if iv.start[v] != u32::MAX {
            let s = iv.start[v] as usize;
            order[count[s] as usize] = v as u32;
            count[s] += 1;
        }
        v += 1;
    }
    order
}

/// Built-in linear-scan allocator (Poletto–Sarkar over conservative single intervals).
pub fn baseline_regalloc(f: &SsaFunction, lv: &Liveness, target: Target) -> FuncRegAllocWitness {
    let ri = reg_info(target);
    let iv = compute_intervals(f, lv);
    let order = order_by_start(&iv);
    let nv = f.val_types.len();
    let mut st = ScanState {
        reg_busy: Vec::new(),
        reg_free_from: Vec::new(),
        slot_busy: Vec::new(),
        slot_free_from: Vec::new(),
        kind: Vec::new(),
        idx: Vec::new(),
        active: Vec::new(),
    };
    st.reg_busy.resize(ri.alloc.len(), false);
    st.reg_free_from.resize(ri.alloc.len(), 0);
    st.kind.resize(nv, 0);
    st.idx.resize(nv, 0);
    let mut oi = 0;
    while oi < order.len() {
        let v = order[oi] as usize;
        let s = iv.start[v];
        expire(&mut st, &iv, s);
        if iv.forced[v] {
            st.kind[v] = 2;
            st.idx[v] = pick_slot(&mut st, s);
        } else {
            let r = pick_reg(&mut st, s);
            if r != u32::MAX {
                st.kind[v] = 1;
                st.idx[v] = r;
            } else {
                // Spill the active register holder with the furthest end, or `v` itself.
                let mut best = u32::MAX;
                let mut a = 0;
                while a < st.active.len() {
                    let cand = st.active[a] as usize;
                    if st.kind[cand] == 1
                        && (best == u32::MAX || iv.end[cand] > iv.end[best as usize])
                    {
                        best = cand as u32;
                    }
                    a += 1;
                }
                if best != u32::MAX && iv.end[best as usize] > iv.end[v] {
                    let bv = best as usize;
                    st.kind[v] = 1;
                    st.idx[v] = st.idx[bv];
                    st.kind[bv] = 2;
                    st.idx[bv] = pick_slot(&mut st, iv.start[bv]);
                } else {
                    st.kind[v] = 2;
                    st.idx[v] = pick_slot(&mut st, s);
                }
            }
        }
        st.active.push(v as u32);
        oi += 1;
    }
    let mut assignments = Vec::new();
    let mut v = 0;
    while v < nv {
        if st.kind[v] == 1 {
            assignments.push((ValId(v as u32), PhysLoc::Reg(ri.alloc[st.idx[v] as usize])));
        } else if st.kind[v] == 2 {
            assignments.push((ValId(v as u32), PhysLoc::SpillSlot((st.idx[v] as i32) * 8)));
        }
        v += 1;
    }
    FuncRegAllocWitness {
        func: f.id,
        frame_size: (st.slot_busy.len() as u32) * 8,
        assignments,
    }
}

// ---------------------------------------------------------------------------------------------
// RegAlloc validator (V6).
// ---------------------------------------------------------------------------------------------

/// Dense location table produced by a validated allocation (`None` = value never defined).
pub type LocTable = Vec<Option<PhysLoc>>;

fn loc_id(l: PhysLoc) -> usize {
    match l {
        PhysLoc::Reg(r) => r as usize,
        PhysLoc::SpillSlot(o) => 64 + (o as usize) / 8,
    }
}

struct Stamp {
    marks: Vec<u32>,
    cur: u32,
}

fn stamp_next(s: &mut Stamp) {
    s.cur += 1;
}

/// Stamp every member of `set` (except values in `skip`); returns false on a location clash.
fn stamp_set(
    s: &mut Stamp,
    locs: &LocTable,
    set: &[u64],
    base: usize,
    words: usize,
    skip: &[ValId],
) -> bool {
    let mut ok = true;
    let mut w = 0;
    while w < words {
        let mut bits = set[base + w];
        let mut bit = 0u32;
        while bits != 0 {
            if (bits & 1) == 1 {
                let v = (w as u32) * 64 + bit;
                let mut skipped = false;
                let mut j = 0;
                while j < skip.len() {
                    if skip[j].0 == v {
                        skipped = true;
                    }
                    j += 1;
                }
                if !skipped {
                    match locs[v as usize] {
                        Some(l) => {
                            let id = loc_id(l);
                            if s.marks[id] == s.cur {
                                ok = false;
                            }
                            s.marks[id] = s.cur;
                        }
                        None => ok = false,
                    }
                }
            }
            bits >>= 1;
            bit += 1;
        }
        w += 1;
    }
    ok
}

fn stamp_vals(s: &mut Stamp, locs: &LocTable, vals: &[ValId]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < vals.len() {
        match locs[vals[i].0 as usize] {
            Some(l) => {
                let id = loc_id(l);
                if s.marks[id] == s.cur {
                    ok = false;
                }
                s.marks[id] = s.cur;
            }
            None => ok = false,
        }
        i += 1;
    }
    ok
}

fn all_in_slots(locs: &LocTable, set: &[u64], words: usize) -> bool {
    let mut ok = true;
    let mut w = 0;
    while w < words {
        let mut bits = set[w];
        let mut bit = 0u32;
        while bits != 0 {
            if (bits & 1) == 1 {
                match locs[((w as u32) * 64 + bit) as usize] {
                    Some(PhysLoc::SpillSlot(_)) => {}
                    _ => ok = false,
                }
            }
            bits >>= 1;
            bit += 1;
        }
        w += 1;
    }
    ok
}

fn validate_block(
    f: &SsaFunction,
    lv: &Liveness,
    locs: &LocTable,
    stamp: &mut Stamp,
    b: usize,
) -> bool {
    let words = lv.words;
    let blk = &f.blocks[b];
    let det: BlockLive = block_live_detail(f, &lv.live_in, words, b);
    let mut ok = true;
    // Block entry: parameters and live-in values are simultaneously live.
    stamp_next(stamp);
    if !stamp_set(stamp, locs, &lv.live_in, b * words, words, &[]) {
        ok = false;
    }
    if !stamp_vals(stamp, locs, &blk.params) {
        ok = false;
    }
    let mut k = 0;
    while k < blk.instrs.len() {
        let ins = &blk.instrs[k];
        let mut defs = Vec::new();
        instr_defs(ins, &mut defs);
        if !defs.is_empty() {
            // Every def must differ from every other value live after it (fall-through or side exit).
            let mut live_after: Vec<u64> = Vec::new();
            live_after.resize(words, 0);
            let mut w = 0;
            while w < words {
                live_after[w] = det.after[k * words + w] | det.side[k * words + w];
                w += 1;
            }
            stamp_next(stamp);
            if !stamp_set(stamp, locs, &live_after, 0, words, &defs) {
                ok = false;
            }
            if !stamp_vals(stamp, locs, &defs) {
                ok = false;
            }
        }
        if instr_forces_spill(f, ins) {
            let across = across_set(f, &det, words, b, k);
            if !all_in_slots(locs, &across, words) {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

/// Validate an (untrusted) allocation against the verified liveness. Returns the dense
/// location table on success.
pub fn validate_regalloc(
    f: &SsaFunction,
    lv: &Liveness,
    target: Target,
    w: &FuncRegAllocWitness,
) -> Result<LocTable, CompileError> {
    let ri = reg_info(target);
    if w.func != f.id {
        return Err(err("regalloc witness: function id mismatch"));
    }
    if w.frame_size % 8 != 0 || w.frame_size > MAX_SPILL_BYTES {
        return Err(err("regalloc witness: invalid spill frame size"));
    }
    let nv = f.val_types.len();
    let mut locs: LocTable = Vec::new();
    locs.resize(nv, None);
    let mut prev: i64 = -1;
    let mut ok = true;
    let mut i = 0;
    while i < w.assignments.len() {
        let (v, l) = w.assignments[i];
        if (v.0 as i64) <= prev || (v.0 as usize) >= nv {
            ok = false;
        } else {
            prev = v.0 as i64;
            match l {
                PhysLoc::Reg(r) => {
                    if !reg_allowed(&ri, r) {
                        ok = false;
                    }
                }
                PhysLoc::SpillSlot(o) => {
                    if o < 0 || o % 8 != 0 || (o as i64) + 8 > w.frame_size as i64 {
                        ok = false;
                    }
                }
            }
            locs[v.0 as usize] = Some(l);
        }
        i += 1;
    }
    if !ok {
        return Err(err(
            "regalloc witness: unsorted, out-of-range or reserved location",
        ));
    }
    // Every defined value must have a location.
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut defs = Vec::new();
        let mut p = 0;
        while p < blk.params.len() {
            defs.push(blk.params[p]);
            p += 1;
        }
        let mut k = 0;
        while k < blk.instrs.len() {
            instr_defs(&blk.instrs[k], &mut defs);
            k += 1;
        }
        let mut d = 0;
        while d < defs.len() {
            if locs[defs[d].0 as usize].is_none() {
                ok = false;
            }
            d += 1;
        }
        b += 1;
    }
    if !ok {
        return Err(err("regalloc witness: defined value without location"));
    }
    let mut stamp = Stamp {
        marks: Vec::new(),
        cur: 0,
    };
    stamp
        .marks
        .resize(64 + (MAX_SPILL_BYTES as usize) / 8 + 1, 0);
    b = 0;
    while b < f.blocks.len() {
        if !validate_block(f, lv, &locs, &mut stamp, b) {
            ok = false;
        }
        b += 1;
    }
    if !ok {
        return Err(err(
            "regalloc witness: interference or safepoint-root violation",
        ));
    }
    Ok(locs)
}

// ---------------------------------------------------------------------------------------------
// Instruction selection.
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MLoc {
    Reg(u8),
    /// `[sp + off]`
    Slot(i32),
    /// `[ctx + off]`
    Ctx(i32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RtArg {
    Val(ValId),
    Imm(u64),
    Ctx,
}

const ATOM_TRUE_TERM: u64 = (1u64 << 6) | 0x0B;

/// Operand of a compare / Add / Sub folded into an immediate: `(other operand, imm, swapped)`.
/// For Term Add/Sub the immediate is the untagged-and-shifted addend `v << 4`.
pub fn folded_operand(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
) -> Option<(ValId, i32)> {
    match ins {
        SsaInstr::Add { dst, lhs, rhs, .. } | SsaInstr::Sub { dst, lhs, rhs, .. } => {
            match f.val_types[dst.0 as usize] {
                ValType::I64 => match imm32(consts[rhs.0 as usize]) {
                    Some(x) => Some((*lhs, x)),
                    None => None,
                },
                ValType::Term => match consts[rhs.0 as usize] {
                    Some(bits) => {
                        if (bits & 15) == 15 {
                            match imm32(Some(bits - 15)) {
                                Some(x) => Some((*lhs, x)),
                                None => None,
                            }
                        } else {
                            None
                        }
                    }
                    None => None,
                },
                _ => None,
            }
        }
        SsaInstr::CmpEq { lhs, rhs, .. } => {
            if f.val_types[lhs.0 as usize] == ValType::Term {
                match term_immediate(consts, *rhs) {
                    Some(x) => Some((*lhs, x)),
                    None => match term_immediate(consts, *lhs) {
                        Some(x) => Some((*rhs, x)),
                        None => None,
                    },
                }
            } else {
                match imm32(consts[rhs.0 as usize]) {
                    Some(x) => Some((*lhs, x)),
                    None => None,
                }
            }
        }
        SsaInstr::CmpLt { lhs, rhs, .. } => {
            if f.val_types[lhs.0 as usize] == ValType::Term {
                match consts[rhs.0 as usize] {
                    Some(bits) => {
                        if (bits & 15) == 15 {
                            match imm32(Some(bits)) {
                                Some(x) => Some((*lhs, x)),
                                None => None,
                            }
                        } else {
                            None
                        }
                    }
                    None => None,
                }
            } else {
                match imm32(consts[rhs.0 as usize]) {
                    Some(x) => Some((*lhs, x)),
                    None => None,
                }
            }
        }
        _ => None,
    }
}

/// The value folded away by `folded_operand` (the constant side).
fn folded_const_side(ins: &SsaInstr, other: ValId) -> Option<ValId> {
    match ins {
        SsaInstr::Add { lhs, rhs, .. }
        | SsaInstr::Sub { lhs, rhs, .. }
        | SsaInstr::CmpEq { lhs, rhs, .. }
        | SsaInstr::CmpLt { lhs, rhs, .. } => {
            if *lhs == other {
                Some(*rhs)
            } else {
                Some(*lhs)
            }
        }
        _ => None,
    }
}

/// A compare that can be fused into the block's `Branch` (flags consumed directly).
fn is_pure_compare(f: &SsaFunction, consts: &[Option<u64>], ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::CmpEq { dst, lhs, .. } | SsaInstr::CmpLt { dst, lhs, .. } => {
            let td = f.val_types[dst.0 as usize];
            let tl = f.val_types[lhs.0 as usize];
            if td != ValType::Bool || tl == ValType::F64 {
                false
            } else if tl != ValType::Term {
                true
            } else {
                match ins {
                    // Term `<`: fast path sets the flags, the slow path re-derives them from the
                    // runtime comparison result before rejoining at the branch.
                    SsaInstr::CmpLt { .. } => true,
                    _ => term_eq_is_pure(f, consts, ins),
                }
            }
        }
        _ => false,
    }
}

/// Per-function selection plan: constant folding, dead constant defs, compare/branch fusion.
struct Plan {
    consts: Vec<Option<u64>>,
    skip_def: Vec<bool>,
    /// Instruction index fused into the block's `Branch` (`usize::MAX` = none).
    fused: Vec<usize>,
}

fn make_plan(f: &SsaFunction) -> Plan {
    let consts = const_table(f);
    let nv = f.val_types.len();
    let mut total: Vec<u32> = Vec::new();
    total.resize(nv, 0);
    let mut folded: Vec<u32> = Vec::new();
    folded.resize(nv, 0);
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            let ins = &blk.instrs[k];
            let mut us = Vec::new();
            instr_uses(ins, &mut us);
            let mut u = 0;
            while u < us.len() {
                total[us[u].0 as usize] += 1;
                u += 1;
            }
            if let Some((other, _)) = folded_operand(f, &consts, ins) {
                if let Some(c) = folded_const_side(ins, other) {
                    folded[c.0 as usize] += 1;
                }
            }
            k += 1;
        }
        let mut tu = Vec::new();
        term_uses(&blk.term, &mut tu);
        let mut u = 0;
        while u < tu.len() {
            total[tu[u].0 as usize] += 1;
            u += 1;
        }
        b += 1;
    }
    let mut skip_def: Vec<bool> = Vec::new();
    skip_def.resize(nv, false);
    let mut v = 0;
    while v < nv {
        if consts[v].is_some() && total[v] == folded[v] {
            skip_def[v] = true;
        }
        v += 1;
    }
    let mut fused: Vec<usize> = Vec::new();
    b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut last = usize::MAX;
        let mut k = 0;
        while k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::Line { .. } => {}
                _ => last = k,
            }
            k += 1;
        }
        let mut fk = usize::MAX;
        if last != usize::MAX {
            if let SsaTerm::Branch { cond, .. } = &blk.term {
                let ins = &blk.instrs[last];
                let mut defs = Vec::new();
                instr_defs(ins, &mut defs);
                if defs.len() == 1
                    && defs[0] == *cond
                    && total[cond.0 as usize] == 1
                    && is_pure_compare(f, &consts, ins)
                {
                    fk = last;
                }
            }
        }
        fused.push(fk);
        b += 1;
    }
    Plan {
        consts,
        skip_def,
        fused,
    }
}

struct Sel<'a> {
    prog: &'a LowProgram,
    f: &'a SsaFunction,
    ri: RegInfo,
    locs: LocTable,
    plan: Plan,
    ops: Vec<MachOp>,
    cold: Vec<MachOp>,
    stubs: Vec<MachOp>,
    in_cold: bool,
    next_label: u32,
    frame: u32,
    stack_base: u32,
    stack_cursor: u32,
    propagate: u32,
    sp_next: u32,
    save_off: Vec<i32>,
    words: usize,
    det: BlockLive,
    cur_b: usize,
    cur_k: usize,
    /// Block laid out right after the current one (`u32::MAX` = none).
    next_block: u32,
}

fn emit(s: &mut Sel, op: MachOp) {
    if s.in_cold {
        s.cold.push(op);
    } else {
        s.ops.push(op);
    }
}

fn new_label(s: &mut Sel) -> u32 {
    let l = s.next_label;
    s.next_label += 1;
    l
}

fn next_safepoint(s: &mut Sel) -> u32 {
    let i = s.sp_next;
    s.sp_next += 1;
    i
}

fn vloc(s: &Sel, v: ValId) -> Result<MLoc, CompileError> {
    match s.locs[v.0 as usize] {
        Some(PhysLoc::Reg(r)) => Ok(MLoc::Reg(r)),
        Some(PhysLoc::SpillSlot(o)) => Ok(MLoc::Slot(o)),
        None => Err(err("value without location")),
    }
}

fn vtype(s: &Sel, v: ValId) -> ValType {
    s.f.val_types[v.0 as usize]
}

/// Register holding `v`, loading it into `scratch` if spilled.
fn get(s: &mut Sel, v: ValId, scratch: u8) -> Result<u8, CompileError> {
    match vloc(s, v)? {
        MLoc::Reg(r) => Ok(r),
        MLoc::Slot(o) => {
            let sp = s.ri.sp;
            emit(
                s,
                MachOp::Load {
                    dst: scratch,
                    base: sp,
                    off: o,
                },
            );
            Ok(scratch)
        }
        MLoc::Ctx(_) => Err(err("unexpected ctx location")),
    }
}

/// Copy `v` into register `r`.
fn get_into(s: &mut Sel, v: ValId, r: u8) -> Result<(), CompileError> {
    match vloc(s, v)? {
        MLoc::Reg(x) => {
            if x != r {
                emit(s, MachOp::MovRR { dst: r, src: x });
            }
            Ok(())
        }
        MLoc::Slot(o) => {
            let sp = s.ri.sp;
            emit(
                s,
                MachOp::Load {
                    dst: r,
                    base: sp,
                    off: o,
                },
            );
            Ok(())
        }
        MLoc::Ctx(_) => Err(err("unexpected ctx location")),
    }
}

/// Register a result should be computed into (its own register, or `scratch` if spilled).
fn dst_reg(s: &Sel, v: ValId, scratch: u8) -> Result<u8, CompileError> {
    match vloc(s, v)? {
        MLoc::Reg(r) => Ok(r),
        _ => Ok(scratch),
    }
}

/// Write register `r` into `v`'s location.
fn put(s: &mut Sel, v: ValId, r: u8) -> Result<(), CompileError> {
    match vloc(s, v)? {
        MLoc::Reg(d) => {
            if d != r {
                emit(s, MachOp::MovRR { dst: d, src: r });
            }
            Ok(())
        }
        MLoc::Slot(o) => {
            let sp = s.ri.sp;
            emit(
                s,
                MachOp::Store {
                    src: r,
                    base: sp,
                    off: o,
                },
            );
            Ok(())
        }
        MLoc::Ctx(_) => Err(err("unexpected ctx location")),
    }
}

fn emit_move(s: &mut Sel, src: MLoc, dst: MLoc) {
    let sp = s.ri.sp;
    let ctx = s.ri.ctx;
    let s0 = s.ri.s0;
    let src_reg = match src {
        MLoc::Reg(r) => r,
        MLoc::Slot(o) => {
            if let MLoc::Reg(d) = dst {
                emit(
                    s,
                    MachOp::Load {
                        dst: d,
                        base: sp,
                        off: o,
                    },
                );
                return;
            }
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: sp,
                    off: o,
                },
            );
            s0
        }
        MLoc::Ctx(o) => {
            if let MLoc::Reg(d) = dst {
                emit(
                    s,
                    MachOp::Load {
                        dst: d,
                        base: ctx,
                        off: o,
                    },
                );
                return;
            }
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: ctx,
                    off: o,
                },
            );
            s0
        }
    };
    match dst {
        MLoc::Reg(d) => {
            if d != src_reg {
                emit(
                    s,
                    MachOp::MovRR {
                        dst: d,
                        src: src_reg,
                    },
                );
            }
        }
        MLoc::Slot(o) => emit(
            s,
            MachOp::Store {
                src: src_reg,
                base: sp,
                off: o,
            },
        ),
        MLoc::Ctx(o) => emit(
            s,
            MachOp::Store {
                src: src_reg,
                base: ctx,
                off: o,
            },
        ),
    }
}

fn is_pending_src(srcs: &[MLoc], done: &[bool], loc: MLoc, except: usize) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < srcs.len() {
        if i != except && !done[i] && srcs[i] == loc {
            found = true;
        }
        i += 1;
    }
    found
}

/// Sequentialize a parallel move (destinations must be distinct). Memory-to-memory moves use
/// `S0`; cycles are broken through `S1`.
fn parallel_move(s: &mut Sel, srcs_in: &[MLoc], dsts: &[MLoc]) {
    let n = srcs_in.len();
    let mut srcs: Vec<MLoc> = Vec::with_capacity(n);
    let mut done: Vec<bool> = Vec::with_capacity(n);
    let mut remaining = 0;
    let mut i = 0;
    while i < n {
        srcs.push(srcs_in[i]);
        let same = srcs_in[i] == dsts[i];
        done.push(same);
        if !same {
            remaining += 1;
        }
        i += 1;
    }
    let tmp = MLoc::Reg(s.ri.s1);
    while remaining > 0 {
        let mut progress = true;
        while progress {
            progress = false;
            let mut j = 0;
            while j < n {
                if !done[j] && !is_pending_src(&srcs, &done, dsts[j], j) {
                    emit_move(s, srcs[j], dsts[j]);
                    done[j] = true;
                    remaining -= 1;
                    progress = true;
                }
                j += 1;
            }
        }
        if remaining > 0 {
            // Only disjoint simple cycles remain: save one destination and redirect its readers.
            let mut pick = n;
            let mut j = 0;
            while j < n {
                if pick == n && !done[j] {
                    pick = j;
                }
                j += 1;
            }
            let victim = dsts[pick];
            emit_move(s, victim, tmp);
            let mut r = 0;
            while r < n {
                if !done[r] && srcs[r] == victim {
                    srcs[r] = tmp;
                }
                r += 1;
            }
        }
    }
}

fn arg_loc(ri: &RegInfo, i: usize) -> Result<MLoc, CompileError> {
    if i < ri.args.len() {
        Ok(MLoc::Reg(ri.args[i]))
    } else if i - ri.args.len() < CTX_X_REG_COUNT {
        Ok(MLoc::Ctx(CTX_OFF_X_REGS + 8 * ((i - ri.args.len()) as i32)))
    } else {
        Err(err("too many arguments for the BEAM register ABI"))
    }
}

fn ret_loc(ri: &RegInfo, i: usize) -> Result<MLoc, CompileError> {
    if i < ri.rets.len() {
        Ok(MLoc::Reg(ri.rets[i]))
    } else if i - ri.rets.len() < CTX_X_REG_COUNT {
        Ok(MLoc::Ctx(CTX_OFF_X_REGS + 8 * ((i - ri.rets.len()) as i32)))
    } else {
        Err(err("too many return values for the BEAM register ABI"))
    }
}

fn vals_locs(s: &Sel, vals: &[ValId]) -> Result<Vec<MLoc>, CompileError> {
    let mut out = Vec::with_capacity(vals.len());
    let mut i = 0;
    while i < vals.len() {
        out.push(vloc(s, vals[i])?);
        i += 1;
    }
    Ok(out)
}

/// A value as a runtime-call argument (folded constants are passed as immediates).
fn rt_val(s: &Sel, v: ValId) -> RtArg {
    if s.plan.skip_def[v.0 as usize] {
        match s.plan.consts[v.0 as usize] {
            Some(bits) => RtArg::Imm(bits),
            None => RtArg::Val(v),
        }
    } else {
        RtArg::Val(v)
    }
}

fn call_rt(s: &mut Sel, sym: RtSym, args: &[RtArg], safepoint: u32) -> Result<(), CompileError> {
    let ri = s.ri;
    if args.len() > ri.args.len() {
        return Err(err("too many runtime helper arguments"));
    }
    let mut srcs = Vec::new();
    let mut dsts = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if let RtArg::Val(v) = args[i] {
            srcs.push(vloc(s, v)?);
            dsts.push(MLoc::Reg(ri.args[i]));
        }
        i += 1;
    }
    parallel_move(s, &srcs, &dsts);
    i = 0;
    while i < args.len() {
        match args[i] {
            RtArg::Imm(x) => emit(
                s,
                MachOp::MovRI {
                    dst: ri.args[i],
                    imm: x,
                },
            ),
            RtArg::Ctx => emit(
                s,
                MachOp::MovRR {
                    dst: ri.args[i],
                    src: ri.ctx,
                },
            ),
            RtArg::Val(_) => {}
        }
        i += 1;
    }
    emit(s, MachOp::CallRt { sym, safepoint });
    Ok(())
}

/// Registers holding values live across the current (cold) safepoint.
fn cold_live_regs(s: &Sel) -> Vec<u8> {
    let across = across_set(s.f, &s.det, s.words, s.cur_b, s.cur_k);
    let mut regs = Vec::new();
    let mut w = 0;
    while w < s.words {
        let mut bits = across[w];
        let mut bit = 0u32;
        while bits != 0 {
            if (bits & 1) == 1 {
                if let Some(PhysLoc::Reg(r)) = s.locs[((w as u32) * 64 + bit) as usize] {
                    regs.push(r);
                }
            }
            bits >>= 1;
            bit += 1;
        }
        w += 1;
    }
    regs
}

fn emit_saves(s: &mut Sel, regs: &[u8]) {
    let sp = s.ri.sp;
    let mut i = 0;
    while i < regs.len() {
        let off = s.save_off[regs[i] as usize];
        emit(
            s,
            MachOp::Store {
                src: regs[i],
                base: sp,
                off,
            },
        );
        i += 1;
    }
}

fn emit_restores(s: &mut Sel, regs: &[u8]) {
    let sp = s.ri.sp;
    let mut i = 0;
    while i < regs.len() {
        let off = s.save_off[regs[i] as usize];
        emit(
            s,
            MachOp::Load {
                dst: regs[i],
                base: sp,
                off,
            },
        );
        i += 1;
    }
}

/// Label taken when an exception edge / failure edge to `bb` fires: clears `exc_class`
/// (the edge consumes the pending exception) and jumps to the handler block.
fn exc_edge_label(s: &mut Sel, bb: BlockId) -> u32 {
    let l = new_label(s);
    let s0 = s.ri.s0;
    let ctx = s.ri.ctx;
    s.stubs.push(MachOp::Label(l));
    s.stubs.push(MachOp::MovRI { dst: s0, imm: 0 });
    s.stubs.push(MachOp::Store {
        src: s0,
        base: ctx,
        off: CTX_OFF_EXC_CLASS,
    });
    s.stubs.push(MachOp::Jmp { label: bb.0 });
    l
}

/// After a call: branch on a raised exception (`THE_NON_VALUE` in `nonvalue_reg`, or a non-zero
/// `ctx.exc_class` for unboxed callees) to the handler, or propagate to our caller.
fn exc_check(s: &mut Sel, nonvalue_reg: Option<u8>, exc: Option<BlockId>) {
    let target = match exc {
        Some(bb) => exc_edge_label(s, bb),
        None => s.propagate,
    };
    match nonvalue_reg {
        Some(r) => {
            emit(
                s,
                MachOp::CmpRI {
                    a: r,
                    imm: TERM_THE_NON_VALUE as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Eq,
                    label: target,
                },
            );
        }
        None => {
            let s0 = s.ri.s0;
            let ctx = s.ri.ctx;
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: ctx,
                    off: CTX_OFF_EXC_CLASS,
                },
            );
            emit(s, MachOp::CmpRI { a: s0, imm: 0 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: target,
                },
            );
        }
    }
}

fn finish_bool(s: &mut Sel, dst: ValId, r: u8) -> Result<(), CompileError> {
    match vtype(s, dst) {
        ValType::Term => {
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shl,
                    dst: r,
                    amt: 6,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Or,
                    dst: r,
                    imm: 0x0B,
                },
            );
        }
        ValType::Bool | ValType::I64 => {}
        _ => return Err(err("comparison result must be Bool or Term")),
    }
    put(s, dst, r)
}

fn require(cond: bool, msg: &str) -> Result<(), CompileError> {
    if cond {
        Ok(())
    } else {
        Err(err(msg))
    }
}

fn all_type(s: &Sel, vals: &[ValId], t: ValType) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < vals.len() {
        if vtype(s, vals[i]) != t {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn types_match(s: &Sel, vals: &[ValId], ts: &[ValType]) -> bool {
    if vals.len() != ts.len() {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while i < vals.len() {
        if vtype(s, vals[i]) != ts[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Emit the flag-setting compare of a pure (or fast-path) comparison; returns the condition.
fn emit_compare(s: &mut Sel, ins: &SsaInstr) -> Result<Cond, CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let (lt, lhs, rhs) = match ins {
        SsaInstr::CmpEq { lhs, rhs, .. } => (false, *lhs, *rhs),
        SsaInstr::CmpLt { lhs, rhs, .. } => (true, *lhs, *rhs),
        _ => return Err(err("internal: not a comparison")),
    };
    match folded_operand(s.f, &s.plan.consts, ins) {
        Some((other, imm)) => {
            let r = get(s, other, s1)?;
            emit(s, MachOp::CmpRI { a: r, imm });
        }
        None => {
            let ra = get(s, lhs, s1)?;
            let rb = get(s, rhs, s0)?;
            emit(s, MachOp::CmpRR { a: ra, b: rb });
        }
    }
    Ok(if lt { Cond::Lt } else { Cond::Eq })
}

/// Fused `Branch (a < b)` on Terms: small/small fast path sets the flags inline; otherwise the
/// runtime comparison result is compared with 0 so `Cond::Lt` holds on both paths.
fn emit_compare_lt_term(s: &mut Sel, ins: &SsaInstr) -> Result<Cond, CompileError> {
    let (lhs, rhs) = match ins {
        SsaInstr::CmpLt { lhs, rhs, .. } => (*lhs, *rhs),
        _ => return Err(err("internal: not a CmpLt")),
    };
    require(
        vtype(s, lhs) == ValType::Term && vtype(s, rhs) == ValType::Term,
        "comparison of Term with unboxed value",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let cret = s.ri.cret;
    let lslow = new_label(s);
    let lflags = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_regs(s);
    let a1 = rt_val(s, lhs);
    let a2 = rt_val(s, rhs);
    match folded_operand(s.f, &s.plan.consts, ins) {
        Some((_, imm)) => {
            get_into(s, lhs, s1)?;
            emit(s, MachOp::MovRR { dst: s0, src: s1 });
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::And,
                    dst: s0,
                    imm: 15,
                },
            );
            emit(s, MachOp::CmpRI { a: s0, imm: 15 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: lslow,
                },
            );
            emit(s, MachOp::CmpRI { a: s1, imm });
        }
        None => {
            get_into(s, lhs, s1)?;
            get_into(s, rhs, s0)?;
            emit(
                s,
                MachOp::AluRR {
                    op: AluOp::And,
                    dst: s0,
                    src: s1,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::And,
                    dst: s0,
                    imm: 15,
                },
            );
            emit(s, MachOp::CmpRI { a: s0, imm: 15 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: lslow,
                },
            );
            get_into(s, rhs, s0)?;
            emit(s, MachOp::CmpRR { a: s1, b: s0 });
        }
    }
    emit(s, MachOp::Label(lflags));
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2], sp)?;
    // Compare before restoring (a restored register may alias the C return register);
    // loads leave the flags intact.
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit_restores(s, &regs);
    emit(s, MachOp::Jmp { label: lflags });
    s.in_cold = false;
    Ok(Cond::Lt)
}

fn sel_arith_term(
    s: &mut Sel,
    ins: &SsaInstr,
    op: AluOp,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
    overflow: Option<BlockId>,
) -> Result<(), CompileError> {
    require(
        vtype(s, lhs) == ValType::Term && vtype(s, rhs) == ValType::Term,
        "Term arithmetic on non-Term",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let slow = match overflow {
        Some(bb) => bb.0,
        None => new_label(s),
    };
    let folded = match op {
        AluOp::Mul => None,
        _ => folded_operand(s.f, &s.plan.consts, ins),
    };
    let res = match folded {
        Some((_, imm)) => {
            // Constant small addend: tag-check the variable operand only.
            get_into(s, lhs, s1)?;
            emit(s, MachOp::MovRR { dst: s0, src: s1 });
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::And,
                    dst: s0,
                    imm: 15,
                },
            );
            emit(s, MachOp::CmpRI { a: s0, imm: 15 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: slow,
                },
            );
            emit(s, MachOp::AluRI { op, dst: s1, imm });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ovf,
                    label: slow,
                },
            );
            s1
        }
        None => {
            get_into(s, lhs, s1)?;
            get_into(s, rhs, s0)?;
            emit(
                s,
                MachOp::AluRR {
                    op: AluOp::And,
                    dst: s0,
                    src: s1,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::And,
                    dst: s0,
                    imm: 15,
                },
            );
            emit(s, MachOp::CmpRI { a: s0, imm: 15 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: slow,
                },
            );
            get_into(s, rhs, s0)?;
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Sub,
                    dst: s0,
                    imm: 15,
                },
            );
            match op {
                AluOp::Add => {
                    emit(
                        s,
                        MachOp::AluRR {
                            op: AluOp::Add,
                            dst: s0,
                            src: s1,
                        },
                    );
                    emit(
                        s,
                        MachOp::Jcc {
                            cond: Cond::Ovf,
                            label: slow,
                        },
                    );
                    s0
                }
                AluOp::Sub => {
                    emit(
                        s,
                        MachOp::AluRR {
                            op: AluOp::Sub,
                            dst: s1,
                            src: s0,
                        },
                    );
                    emit(
                        s,
                        MachOp::Jcc {
                            cond: Cond::Ovf,
                            label: slow,
                        },
                    );
                    s1
                }
                _ => {
                    emit(
                        s,
                        MachOp::Shift {
                            op: ShiftOp::Sar,
                            dst: s1,
                            amt: 4,
                        },
                    );
                    emit(s, MachOp::MulOvf { dst: s1, src: s0 });
                    emit(
                        s,
                        MachOp::Jcc {
                            cond: Cond::MulOvf,
                            label: slow,
                        },
                    );
                    emit(
                        s,
                        MachOp::AluRI {
                            op: AluOp::Or,
                            dst: s1,
                            imm: 15,
                        },
                    );
                    s1
                }
            }
        }
    };
    put(s, dst, res)?;
    if overflow.is_none() {
        let done = new_label(s);
        emit(s, MachOp::Label(done));
        let sym = match op {
            AluOp::Add => RtSym::BifAdd,
            AluOp::Sub => RtSym::BifSub,
            _ => RtSym::BifMul,
        };
        let sp = next_safepoint(s);
        let regs = cold_live_regs(s);
        let a1 = rt_val(s, lhs);
        let a2 = rt_val(s, rhs);
        s.in_cold = true;
        emit(s, MachOp::Label(slow));
        emit_saves(s, &regs);
        call_rt(s, sym, &[RtArg::Ctx, a1, a2], sp)?;
        let cret = s.ri.cret;
        emit(s, MachOp::MovRR { dst: s0, src: cret });
        emit_restores(s, &regs);
        exc_check(s, Some(s0), None);
        put(s, dst, s0)?;
        emit(s, MachOp::Jmp { label: done });
        s.in_cold = false;
    }
    Ok(())
}

fn sel_arith_i64(
    s: &mut Sel,
    ins: &SsaInstr,
    op: AluOp,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
    overflow: Option<BlockId>,
) -> Result<(), CompileError> {
    require(
        vtype(s, lhs) == ValType::I64
            && vtype(s, rhs) == ValType::I64
            && vtype(s, dst) == ValType::I64,
        "I64 arithmetic on non-I64",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let dloc = vloc(s, dst)?;
    let folded = match op {
        AluOp::Mul => None,
        _ => folded_operand(s.f, &s.plan.consts, ins),
    };
    let mut work = s1;
    match folded {
        Some((_, imm)) => {
            if let MLoc::Reg(d) = dloc {
                work = d;
            }
            get_into(s, lhs, work)?;
            emit(s, MachOp::AluRI { op, dst: work, imm });
        }
        None => {
            let rloc = vloc(s, rhs)?;
            if let MLoc::Reg(d) = dloc {
                if rloc != MLoc::Reg(d) || lhs == rhs {
                    work = d;
                }
            }
            get_into(s, lhs, work)?;
            let rb = get(s, rhs, s0)?;
            match op {
                AluOp::Mul => {
                    if overflow.is_some() {
                        emit(s, MachOp::MulOvf { dst: work, src: rb });
                    } else {
                        emit(
                            s,
                            MachOp::AluRR {
                                op: AluOp::Mul,
                                dst: work,
                                src: rb,
                            },
                        );
                    }
                }
                _ => emit(
                    s,
                    MachOp::AluRR {
                        op,
                        dst: work,
                        src: rb,
                    },
                ),
            }
        }
    }
    if let Some(bb) = overflow {
        let c = match op {
            AluOp::Mul => Cond::MulOvf,
            _ => Cond::Ovf,
        };
        emit(
            s,
            MachOp::Jcc {
                cond: c,
                label: bb.0,
            },
        );
    }
    put(s, dst, work)
}

fn sel_divrem(
    s: &mut Sel,
    rem: bool,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
    fail: BlockId,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    match vtype(s, dst) {
        ValType::I64 => {
            require(
                vtype(s, lhs) == ValType::I64 && vtype(s, rhs) == ValType::I64,
                "I64 division on non-I64",
            )?;
            get_into(s, lhs, s0)?;
            get_into(s, rhs, s1)?;
            emit(s, MachOp::CmpRI { a: s1, imm: 0 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Eq,
                    label: fail.0,
                },
            );
            let ldiv = new_label(s);
            let ldone = new_label(s);
            emit(s, MachOp::CmpRI { a: s1, imm: -1 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: ldiv,
                },
            );
            if rem {
                emit(s, MachOp::MovRI { dst: s0, imm: 0 });
            } else {
                emit(s, MachOp::MovRI { dst: s1, imm: 0 });
                emit(
                    s,
                    MachOp::AluRR {
                        op: AluOp::Sub,
                        dst: s1,
                        src: s0,
                    },
                );
                emit(
                    s,
                    MachOp::Jcc {
                        cond: Cond::Ovf,
                        label: fail.0,
                    },
                );
                emit(s, MachOp::MovRR { dst: s0, src: s1 });
            }
            emit(s, MachOp::Jmp { label: ldone });
            emit(s, MachOp::Label(ldiv));
            emit(s, MachOp::DivRem { rem });
            emit(s, MachOp::Label(ldone));
            put(s, dst, s0)
        }
        ValType::Term => {
            require(
                vtype(s, lhs) == ValType::Term && vtype(s, rhs) == ValType::Term,
                "Term division on non-Term",
            )?;
            let sp = next_safepoint(s);
            let sym = if rem { RtSym::BifRem } else { RtSym::BifDiv };
            let a1 = rt_val(s, lhs);
            let a2 = rt_val(s, rhs);
            call_rt(s, sym, &[RtArg::Ctx, a1, a2], sp)?;
            let cret = s.ri.cret;
            let l = exc_edge_label(s, fail);
            emit(
                s,
                MachOp::CmpRI {
                    a: cret,
                    imm: TERM_THE_NON_VALUE as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Eq,
                    label: l,
                },
            );
            put(s, dst, cret)
        }
        _ => Err(err("division result must be I64 or Term")),
    }
}

fn sel_cmp(
    s: &mut Sel,
    ins: &SsaInstr,
    lt: bool,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let tl = vtype(s, lhs);
    let tr = vtype(s, rhs);
    if tl == ValType::F64 || tr == ValType::F64 {
        return Err(err(
            "unboxed float comparison is not supported by the backend",
        ));
    }
    if tl != ValType::Term && tr != ValType::Term {
        let c = emit_compare(s, ins)?;
        emit(s, MachOp::SetCC { cond: c, dst: s0 });
        return finish_bool(s, dst, s0);
    }
    require(
        tl == ValType::Term && tr == ValType::Term,
        "comparison of Term with unboxed value",
    )?;
    if !lt && term_eq_is_pure(s.f, &s.plan.consts, ins) {
        let c = emit_compare(s, ins)?;
        emit(s, MachOp::SetCC { cond: c, dst: s0 });
        return finish_bool(s, dst, s0);
    }
    let lbool = new_label(s);
    let lslow = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_regs(s);
    let a1 = rt_val(s, lhs);
    let a2 = rt_val(s, rhs);
    let cret = s.ri.cret;
    if lt {
        match folded_operand(s.f, &s.plan.consts, ins) {
            Some((_, imm)) => {
                get_into(s, lhs, s1)?;
                emit(s, MachOp::MovRR { dst: s0, src: s1 });
                emit(
                    s,
                    MachOp::AluRI {
                        op: AluOp::And,
                        dst: s0,
                        imm: 15,
                    },
                );
                emit(s, MachOp::CmpRI { a: s0, imm: 15 });
                emit(
                    s,
                    MachOp::Jcc {
                        cond: Cond::Ne,
                        label: lslow,
                    },
                );
                emit(s, MachOp::CmpRI { a: s1, imm });
            }
            None => {
                get_into(s, lhs, s1)?;
                get_into(s, rhs, s0)?;
                emit(
                    s,
                    MachOp::AluRR {
                        op: AluOp::And,
                        dst: s0,
                        src: s1,
                    },
                );
                emit(
                    s,
                    MachOp::AluRI {
                        op: AluOp::And,
                        dst: s0,
                        imm: 15,
                    },
                );
                emit(s, MachOp::CmpRI { a: s0, imm: 15 });
                emit(
                    s,
                    MachOp::Jcc {
                        cond: Cond::Ne,
                        label: lslow,
                    },
                );
                get_into(s, rhs, s0)?;
                emit(s, MachOp::CmpRR { a: s1, b: s0 });
            }
        }
        emit(
            s,
            MachOp::SetCC {
                cond: Cond::Lt,
                dst: s0,
            },
        );
        emit(s, MachOp::Label(lbool));
        finish_bool(s, dst, s0)?;
        s.in_cold = true;
        emit(s, MachOp::Label(lslow));
        emit_saves(s, &regs);
        call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2], sp)?;
        emit(s, MachOp::CmpRI { a: cret, imm: 0 });
        emit(
            s,
            MachOp::SetCC {
                cond: Cond::Lt,
                dst: s0,
            },
        );
        emit_restores(s, &regs);
        emit(s, MachOp::Jmp { label: lbool });
        s.in_cold = false;
    } else {
        let ltrue = new_label(s);
        let lfalse = new_label(s);
        get_into(s, lhs, s1)?;
        get_into(s, rhs, s0)?;
        emit(s, MachOp::CmpRR { a: s1, b: s0 });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Eq,
                label: ltrue,
            },
        );
        // Different primary tags, or two distinct immediates: never exactly equal.
        emit(
            s,
            MachOp::AluRR {
                op: AluOp::Xor,
                dst: s0,
                src: s1,
            },
        );
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::And,
                dst: s0,
                imm: 3,
            },
        );
        emit(s, MachOp::CmpRI { a: s0, imm: 0 });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Ne,
                label: lfalse,
            },
        );
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::And,
                dst: s1,
                imm: 3,
            },
        );
        emit(s, MachOp::CmpRI { a: s1, imm: 3 });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Eq,
                label: lfalse,
            },
        );
        emit(s, MachOp::Jmp { label: lslow });
        emit(s, MachOp::Label(ltrue));
        emit(s, MachOp::MovRI { dst: s0, imm: 1 });
        emit(s, MachOp::Jmp { label: lbool });
        emit(s, MachOp::Label(lfalse));
        emit(s, MachOp::MovRI { dst: s0, imm: 0 });
        emit(s, MachOp::Label(lbool));
        finish_bool(s, dst, s0)?;
        s.in_cold = true;
        emit(s, MachOp::Label(lslow));
        emit_saves(s, &regs);
        call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2], sp)?;
        emit(s, MachOp::CmpRI { a: cret, imm: 0 });
        emit(
            s,
            MachOp::SetCC {
                cond: Cond::Eq,
                dst: s0,
            },
        );
        emit_restores(s, &regs);
        emit(s, MachOp::Jmp { label: lbool });
        s.in_cold = false;
    }
    Ok(())
}

fn sel_box(s: &mut Sel, dst: ValId, src: ValId) -> Result<(), CompileError> {
    require(
        vtype(s, src) == ValType::I64 && vtype(s, dst) == ValType::Term,
        "BoxI64 type mismatch",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let heap = s.ri.heap;
    let lbig = new_label(s);
    let ldone = new_label(s);
    get_into(s, src, s0)?;
    emit(s, MachOp::MovRR { dst: s1, src: s0 });
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shl,
            dst: s1,
            amt: 4,
        },
    );
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Sar,
            dst: s1,
            amt: 4,
        },
    );
    emit(s, MachOp::CmpRR { a: s1, b: s0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: lbig,
        },
    );
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shl,
            dst: s0,
            amt: 4,
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::Or,
            dst: s0,
            imm: 15,
        },
    );
    emit(s, MachOp::Label(ldone));
    put(s, dst, s0)?;
    // Cold: single-limb bignum (header + magnitude) in the words reserved by the HeapCheck.
    let lneg = new_label(s);
    let lst = new_label(s);
    s.in_cold = true;
    emit(s, MachOp::Label(lbig));
    emit(s, MachOp::CmpRI { a: s0, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Lt,
            label: lneg,
        },
    );
    emit(
        s,
        MachOp::MovRI {
            dst: s1,
            imm: make_header(HDR_BIGNUM_POS, 1),
        },
    );
    emit(s, MachOp::Jmp { label: lst });
    emit(s, MachOp::Label(lneg));
    emit(s, MachOp::MovRI { dst: s1, imm: 0 });
    emit(
        s,
        MachOp::AluRR {
            op: AluOp::Sub,
            dst: s1,
            src: s0,
        },
    );
    emit(s, MachOp::MovRR { dst: s0, src: s1 });
    emit(
        s,
        MachOp::MovRI {
            dst: s1,
            imm: make_header(HDR_BIGNUM_NEG, 1),
        },
    );
    emit(s, MachOp::Label(lst));
    emit(
        s,
        MachOp::Store {
            src: s1,
            base: heap,
            off: 0,
        },
    );
    emit(
        s,
        MachOp::Store {
            src: s0,
            base: heap,
            off: 8,
        },
    );
    emit(
        s,
        MachOp::Lea {
            dst: s0,
            base: heap,
            off: TAG_PRIMARY_BOXED as i32,
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::Add,
            dst: heap,
            imm: 16,
        },
    );
    emit(s, MachOp::Jmp { label: ldone });
    s.in_cold = false;
    Ok(())
}

fn sel_unbox(s: &mut Sel, dst: ValId, src: ValId, fail: BlockId) -> Result<(), CompileError> {
    require(
        vtype(s, src) == ValType::Term && vtype(s, dst) == ValType::I64,
        "UnboxI64 type mismatch",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    get_into(s, src, s0)?;
    emit(s, MachOp::MovRR { dst: s1, src: s0 });
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: s1,
            imm: 15,
        },
    );
    emit(s, MachOp::CmpRI { a: s1, imm: 15 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: fail.0,
        },
    );
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Sar,
            dst: s0,
            amt: 4,
        },
    );
    put(s, dst, s0)
}

fn sel_const(s: &mut Sel, dst: ValId, bits: u64) -> Result<(), CompileError> {
    if s.plan.skip_def[dst.0 as usize] {
        return Ok(());
    }
    let s0 = s.ri.s0;
    let d = dst_reg(s, dst, s0)?;
    emit(s, MachOp::MovRI { dst: d, imm: bits });
    put(s, dst, d)
}

fn sel_make_tuple(
    s: &mut Sel,
    dst: ValId,
    elems: &[ValId],
    stack_alloc: bool,
) -> Result<(), CompileError> {
    require(
        all_type(s, elems, ValType::Term),
        "tuple elements must be Term",
    )?;
    let tag: i32 = match vtype(s, dst) {
        ValType::Term => TAG_PRIMARY_BOXED as i32,
        ValType::RawHeapPtr => 0,
        _ => return Err(err("tuple result must be Term or RawHeapPtr")),
    };
    let s0 = s.ri.s0;
    let (base, off) = if stack_alloc {
        let off = (s.stack_base + s.stack_cursor) as i32;
        s.stack_cursor += 8 * (elems.len() as u32 + 1);
        (s.ri.sp, off)
    } else {
        (s.ri.heap, 0)
    };
    let mut i = 0;
    while i < elems.len() {
        let r = get(s, elems[i], s0)?;
        emit(
            s,
            MachOp::Store {
                src: r,
                base,
                off: off + 8 * (i as i32 + 1),
            },
        );
        i += 1;
    }
    emit(
        s,
        MachOp::MovRI {
            dst: s0,
            imm: make_header(HDR_TUPLE, elems.len() as u64),
        },
    );
    emit(s, MachOp::Store { src: s0, base, off });
    let d = dst_reg(s, dst, s0)?;
    emit(
        s,
        MachOp::Lea {
            dst: d,
            base,
            off: off + tag,
        },
    );
    if !stack_alloc {
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Add,
                dst: base,
                imm: 8 * (elems.len() as i32 + 1),
            },
        );
    }
    put(s, dst, d)
}

fn sel_cold_runtime(
    s: &mut Sel,
    sym: RtSym,
    args: &[RtArg],
    lslow: u32,
    lback: u32,
    sp: u32,
) -> Result<(), CompileError> {
    let regs = cold_live_regs(s);
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    call_rt(s, sym, args, sp)?;
    emit_restores(s, &regs);
    emit(s, MachOp::Jmp { label: lback });
    s.in_cold = false;
    Ok(())
}

fn sel_instr(s: &mut Sel, ins: &SsaInstr) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let heap = s.ri.heap;
    let ctx = s.ri.ctx;
    let cret = s.ri.cret;
    match ins {
        SsaInstr::ConstSmall { dst, val } => match vtype(s, *dst) {
            ValType::I64 | ValType::Bool => sel_const(s, *dst, *val as u64),
            ValType::Term => match encode_small(*val) {
                Some(bits) => sel_const(s, *dst, bits),
                None => Err(err("ConstSmall out of fixnum range")),
            },
            _ => Err(err("ConstSmall into unsupported type")),
        },
        SsaInstr::ConstAtom { dst, atom_id } => {
            require(vtype(s, *dst) == ValType::Term, "ConstAtom into non-Term")?;
            sel_const(s, *dst, encode_atom(*atom_id))
        }
        SsaInstr::ConstNil { dst } => {
            require(vtype(s, *dst) == ValType::Term, "ConstNil into non-Term")?;
            sel_const(s, *dst, TERM_NIL)
        }
        SsaInstr::ConstFloatBits { dst, bits } => match vtype(s, *dst) {
            ValType::F64 => sel_const(s, *dst, *bits),
            ValType::Term => {
                emit(
                    s,
                    MachOp::MovRI {
                        dst: s0,
                        imm: make_header(HDR_FLOAT, 1),
                    },
                );
                emit(
                    s,
                    MachOp::Store {
                        src: s0,
                        base: heap,
                        off: 0,
                    },
                );
                emit(
                    s,
                    MachOp::MovRI {
                        dst: s0,
                        imm: *bits,
                    },
                );
                emit(
                    s,
                    MachOp::Store {
                        src: s0,
                        base: heap,
                        off: 8,
                    },
                );
                emit(
                    s,
                    MachOp::Lea {
                        dst: s0,
                        base: heap,
                        off: TAG_PRIMARY_BOXED as i32,
                    },
                );
                emit(
                    s,
                    MachOp::AluRI {
                        op: AluOp::Add,
                        dst: heap,
                        imm: 16,
                    },
                );
                put(s, *dst, s0)
            }
            _ => Err(err("ConstFloatBits into unsupported type")),
        },
        SsaInstr::BoxI64 { dst, src } => sel_box(s, *dst, *src),
        SsaInstr::UnboxI64 { dst, src, fail } => sel_unbox(s, *dst, *src, *fail),
        SsaInstr::Add {
            dst,
            lhs,
            rhs,
            overflow,
        }
        | SsaInstr::Sub {
            dst,
            lhs,
            rhs,
            overflow,
        }
        | SsaInstr::Mul {
            dst,
            lhs,
            rhs,
            overflow,
        } => {
            let op = match ins {
                SsaInstr::Add { .. } => AluOp::Add,
                SsaInstr::Sub { .. } => AluOp::Sub,
                _ => AluOp::Mul,
            };
            match vtype(s, *dst) {
                ValType::Term => sel_arith_term(s, ins, op, *dst, *lhs, *rhs, *overflow),
                _ => sel_arith_i64(s, ins, op, *dst, *lhs, *rhs, *overflow),
            }
        }
        SsaInstr::IntDiv {
            dst,
            lhs,
            rhs,
            fail,
        } => sel_divrem(s, false, *dst, *lhs, *rhs, *fail),
        SsaInstr::IntRem {
            dst,
            lhs,
            rhs,
            fail,
        } => sel_divrem(s, true, *dst, *lhs, *rhs, *fail),
        SsaInstr::CmpEq { dst, lhs, rhs } => sel_cmp(s, ins, false, *dst, *lhs, *rhs),
        SsaInstr::CmpLt { dst, lhs, rhs } => sel_cmp(s, ins, true, *dst, *lhs, *rhs),
        SsaInstr::MakeTuple {
            dst,
            elems,
            stack_alloc,
        } => sel_make_tuple(s, *dst, elems, *stack_alloc),
        SsaInstr::TupleGet { dst, tuple, idx } => {
            let tag: i64 = match vtype(s, *tuple) {
                ValType::Term => TAG_PRIMARY_BOXED as i64,
                ValType::RawHeapPtr => 0,
                _ => return Err(err("TupleGet on non-tuple")),
            };
            require(
                vtype(s, *dst) == ValType::Term,
                "TupleGet result must be Term",
            )?;
            let disp = 8 * (*idx as i64 + 1) - tag;
            require(disp < (1i64 << 30), "tuple index too large")?;
            let rt = get(s, *tuple, s0)?;
            let d = dst_reg(s, *dst, s0)?;
            emit(
                s,
                MachOp::Load {
                    dst: d,
                    base: rt,
                    off: disp as i32,
                },
            );
            put(s, *dst, d)
        }
        SsaInstr::MakeCons { dst, head, tail } => {
            require(
                vtype(s, *head) == ValType::Term
                    && vtype(s, *tail) == ValType::Term
                    && vtype(s, *dst) == ValType::Term,
                "MakeCons type mismatch",
            )?;
            let rh = get(s, *head, s0)?;
            emit(
                s,
                MachOp::Store {
                    src: rh,
                    base: heap,
                    off: 0,
                },
            );
            let rt = get(s, *tail, s0)?;
            emit(
                s,
                MachOp::Store {
                    src: rt,
                    base: heap,
                    off: 8,
                },
            );
            let d = dst_reg(s, *dst, s0)?;
            emit(
                s,
                MachOp::Lea {
                    dst: d,
                    base: heap,
                    off: TAG_PRIMARY_LIST as i32,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Add,
                    dst: heap,
                    imm: 16,
                },
            );
            put(s, *dst, d)
        }
        SsaInstr::ConsHead { dst, list } | SsaInstr::ConsTail { dst, list } => {
            require(
                vtype(s, *list) == ValType::Term && vtype(s, *dst) == ValType::Term,
                "cons access type mismatch",
            )?;
            let off = match ins {
                SsaInstr::ConsHead { .. } => -(TAG_PRIMARY_LIST as i32),
                _ => 8 - (TAG_PRIMARY_LIST as i32),
            };
            let rl = get(s, *list, s0)?;
            let d = dst_reg(s, *dst, s0)?;
            emit(
                s,
                MachOp::Load {
                    dst: d,
                    base: rl,
                    off,
                },
            );
            put(s, *dst, d)
        }
        SsaInstr::CallDirect {
            dsts,
            callee,
            args,
            exc,
        } => {
            let ci = callee.0 as usize;
            require(ci < s.prog.functions.len(), "call to unknown function")?;
            let cf = &s.prog.functions[ci].ssa;
            require(
                types_match(s, args, &cf.param_types),
                "call argument count/type mismatch",
            )?;
            require(
                types_match(s, dsts, &cf.ret_types),
                "call result count/type mismatch",
            )?;
            let ret_term = !cf.ret_types.is_empty() && cf.ret_types[0] == ValType::Term;
            let srcs = vals_locs(s, args)?;
            let mut dl = Vec::with_capacity(args.len());
            let mut i = 0;
            while i < args.len() {
                dl.push(arg_loc(&s.ri, i)?);
                i += 1;
            }
            parallel_move(s, &srcs, &dl);
            let sp = next_safepoint(s);
            emit(
                s,
                MachOp::CallFunc {
                    func: callee.0,
                    safepoint: sp,
                },
            );
            let r0 = s.ri.rets[0];
            exc_check(s, if ret_term { Some(r0) } else { None }, *exc);
            let mut rs = Vec::with_capacity(dsts.len());
            i = 0;
            while i < dsts.len() {
                rs.push(ret_loc(&s.ri, i)?);
                i += 1;
            }
            let dd = vals_locs(s, dsts)?;
            parallel_move(s, &rs, &dd);
            Ok(())
        }
        SsaInstr::CallBif {
            dst,
            mod_atom,
            fun_atom,
            args,
            exc,
        } => {
            require(
                args.len() <= CTX_X_REG_COUNT,
                "BIF arity exceeds x register file",
            )?;
            require(
                all_type(s, args, ValType::Term) && vtype(s, *dst) == ValType::Term,
                "BIF operands must be Term",
            )?;
            let mut i = 0;
            while i < args.len() {
                let r = get(s, args[i], s0)?;
                emit(
                    s,
                    MachOp::Store {
                        src: r,
                        base: ctx,
                        off: CTX_OFF_X_REGS + 8 * (i as i32),
                    },
                );
                i += 1;
            }
            let sp = next_safepoint(s);
            call_rt(
                s,
                RtSym::ApplyMfa,
                &[
                    RtArg::Ctx,
                    RtArg::Imm(encode_atom(*mod_atom)),
                    RtArg::Imm(encode_atom(*fun_atom)),
                    RtArg::Imm(args.len() as u64),
                ],
                sp,
            )?;
            exc_check(s, Some(cret), *exc);
            put(s, *dst, cret)
        }
        SsaInstr::CallApply {
            dst,
            mod_val,
            fun_val,
            args,
            exc,
        } => {
            require(
                args.len() <= CTX_X_REG_COUNT,
                "apply arity exceeds x register file",
            )?;
            require(
                all_type(s, args, ValType::Term)
                    && vtype(s, *dst) == ValType::Term
                    && vtype(s, *mod_val) == ValType::Term
                    && vtype(s, *fun_val) == ValType::Term,
                "apply operands must be Term",
            )?;
            let mut i = 0;
            while i < args.len() {
                let r = get(s, args[i], s0)?;
                emit(
                    s,
                    MachOp::Store {
                        src: r,
                        base: ctx,
                        off: CTX_OFF_X_REGS + 8 * (i as i32),
                    },
                );
                i += 1;
            }
            let sp = next_safepoint(s);
            let m = rt_val(s, *mod_val);
            let fv = rt_val(s, *fun_val);
            call_rt(
                s,
                RtSym::ApplyMfa,
                &[RtArg::Ctx, m, fv, RtArg::Imm(args.len() as u64)],
                sp,
            )?;
            exc_check(s, Some(cret), *exc);
            put(s, *dst, cret)
        }
        SsaInstr::Send {
            dst,
            pid,
            msg,
            move_unique,
        } => {
            require(
                vtype(s, *dst) == ValType::Term
                    && vtype(s, *pid) == ValType::Term
                    && vtype(s, *msg) == ValType::Term,
                "send operands must be Term",
            )?;
            let sp = next_safepoint(s);
            let mu = if *move_unique { 1 } else { 0 };
            let p = rt_val(s, *pid);
            let m = rt_val(s, *msg);
            call_rt(s, RtSym::Send, &[RtArg::Ctx, p, m, RtArg::Imm(mu)], sp)?;
            exc_check(s, Some(cret), None);
            put(s, *dst, cret)
        }
        SsaInstr::RecvPeek { dst, has_msg } => {
            require(
                vtype(s, *dst) == ValType::Term,
                "received message must be Term",
            )?;
            let sp = next_safepoint(s);
            call_rt(s, RtSym::RecvPeek, &[RtArg::Ctx], sp)?;
            emit(
                s,
                MachOp::CmpRI {
                    a: cret,
                    imm: TERM_THE_NON_VALUE as i32,
                },
            );
            emit(
                s,
                MachOp::SetCC {
                    cond: Cond::Ne,
                    dst: s0,
                },
            );
            emit(s, MachOp::MovRR { dst: s1, src: cret });
            put(s, *dst, s1)?;
            finish_bool(s, *has_msg, s0)
        }
        SsaInstr::RecvWait {
            timeout,
            timeout_bb,
        } => {
            let sp = next_safepoint(s);
            let targ = match timeout {
                Some(t) => {
                    require(
                        vtype(s, *t) == ValType::Term,
                        "receive timeout must be Term",
                    )?;
                    rt_val(s, *t)
                }
                None => RtArg::Imm(TERM_THE_NON_VALUE),
            };
            call_rt(s, RtSym::RecvWait, &[RtArg::Ctx, targ], sp)?;
            if let Some(bb) = timeout_bb {
                emit(s, MachOp::CmpRI { a: cret, imm: 0 });
                emit(
                    s,
                    MachOp::Jcc {
                        cond: Cond::Ne,
                        label: bb.0,
                    },
                );
            }
            Ok(())
        }
        SsaInstr::RecvRemove => {
            let sp = next_safepoint(s);
            call_rt(s, RtSym::RecvRemove, &[RtArg::Ctx], sp)
        }
        SsaInstr::RedsCheck { cost } => {
            let c = if *cost > 4095 { 4095 } else { *cost as i32 };
            let reds = s.ri.reds;
            let lslow = new_label(s);
            let lback = new_label(s);
            let sp = next_safepoint(s);
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Sub,
                    dst: reds,
                    imm: c,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Le,
                    label: lslow,
                },
            );
            emit(s, MachOp::Label(lback));
            sel_cold_runtime(s, RtSym::Yield, &[RtArg::Ctx], lslow, lback, sp)
        }
        SsaInstr::HeapCheck { words } => {
            let lslow = new_label(s);
            let lback = new_label(s);
            let sp = next_safepoint(s);
            emit(
                s,
                MachOp::Lea {
                    dst: s0,
                    base: heap,
                    off: 8 * (*words as i32),
                },
            );
            emit(
                s,
                MachOp::Load {
                    dst: s1,
                    base: ctx,
                    off: CTX_OFF_HEAP_LIMIT,
                },
            );
            emit(s, MachOp::CmpRR { a: s0, b: s1 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ugt,
                    label: lslow,
                },
            );
            emit(s, MachOp::Label(lback));
            sel_cold_runtime(
                s,
                RtSym::GcAlloc,
                &[RtArg::Ctx, RtArg::Imm(*words as u64)],
                lslow,
                lback,
                sp,
            )
        }
        SsaInstr::Line { .. } => Ok(()),
    }
}

fn edge_moves(s: &mut Sel, target: BlockId, args: &[ValId]) -> Result<(), CompileError> {
    let params = &s.f.blocks[target.0 as usize].params;
    let mut ok = true;
    let mut i = 0;
    while i < params.len() {
        if vtype(s, params[i]) != vtype(s, args[i]) {
            ok = false;
        }
        i += 1;
    }
    require(ok, "block argument type mismatch")?;
    let srcs = vals_locs(s, args)?;
    let dsts = vals_locs(s, params)?;
    parallel_move(s, &srcs, &dsts);
    Ok(())
}

fn sel_term(s: &mut Sel, t: &SsaTerm) -> Result<(), CompileError> {
    match t {
        SsaTerm::Return(vals) => {
            require(
                types_match(s, vals, &s.f.ret_types),
                "return count/type mismatch",
            )?;
            let srcs = vals_locs(s, vals)?;
            let mut dsts = Vec::with_capacity(vals.len());
            let mut i = 0;
            while i < vals.len() {
                dsts.push(ret_loc(&s.ri, i)?);
                i += 1;
            }
            parallel_move(s, &srcs, &dsts);
            let frame = s.frame;
            emit(s, MachOp::FrameExit { frame });
            emit(s, MachOp::Ret);
            Ok(())
        }
        SsaTerm::Jump { target, args } => {
            edge_moves(s, *target, args)?;
            emit(s, MachOp::Jmp { label: target.0 });
            Ok(())
        }
        SsaTerm::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let s0 = s.ri.s0;
            let fk = s.plan.fused[s.cur_b];
            let ct = if fk != usize::MAX {
                let f = s.f;
                let ins = &f.blocks[s.cur_b].instrs[fk];
                let term_lt = match ins {
                    SsaInstr::CmpLt { lhs, .. } => vtype(s, *lhs) == ValType::Term,
                    _ => false,
                };
                if term_lt {
                    s.cur_k = fk;
                    let c = emit_compare_lt_term(s, ins)?;
                    s.cur_k = f.blocks[s.cur_b].instrs.len();
                    c
                } else {
                    emit_compare(s, ins)?
                }
            } else {
                let r = get(s, *cond, s0)?;
                match vtype(s, *cond) {
                    ValType::Term => {
                        emit(
                            s,
                            MachOp::CmpRI {
                                a: r,
                                imm: ATOM_TRUE_TERM as i32,
                            },
                        );
                        Cond::Eq
                    }
                    ValType::Bool | ValType::I64 => {
                        emit(s, MachOp::CmpRI { a: r, imm: 0 });
                        Cond::Ne
                    }
                    _ => return Err(err("branch condition must be Bool or Term")),
                }
            };
            let next = s.next_block;
            if then_args.is_empty() && else_args.is_empty() && then_bb.0 == next {
                emit(
                    s,
                    MachOp::Jcc {
                        cond: negate_cond(ct),
                        label: else_bb.0,
                    },
                );
            } else if else_args.is_empty() && else_bb.0 == next {
                // Fall through into `else`; the `then` edge (with its moves) goes out of line.
                let l = new_label(s);
                emit(s, MachOp::Jcc { cond: ct, label: l });
                let was = s.in_cold;
                s.in_cold = true;
                emit(s, MachOp::Label(l));
                edge_moves(s, *then_bb, then_args)?;
                emit(s, MachOp::Jmp { label: then_bb.0 });
                s.in_cold = was;
            } else if then_args.is_empty() && then_bb.0 == next {
                let l = new_label(s);
                emit(
                    s,
                    MachOp::Jcc {
                        cond: negate_cond(ct),
                        label: l,
                    },
                );
                let was = s.in_cold;
                s.in_cold = true;
                emit(s, MachOp::Label(l));
                edge_moves(s, *else_bb, else_args)?;
                emit(s, MachOp::Jmp { label: else_bb.0 });
                s.in_cold = was;
            } else if then_args.is_empty() {
                emit(
                    s,
                    MachOp::Jcc {
                        cond: ct,
                        label: then_bb.0,
                    },
                );
                edge_moves(s, *else_bb, else_args)?;
                emit(s, MachOp::Jmp { label: else_bb.0 });
            } else if else_args.is_empty() {
                emit(
                    s,
                    MachOp::Jcc {
                        cond: negate_cond(ct),
                        label: else_bb.0,
                    },
                );
                edge_moves(s, *then_bb, then_args)?;
                emit(s, MachOp::Jmp { label: then_bb.0 });
            } else {
                let lelse = new_label(s);
                emit(
                    s,
                    MachOp::Jcc {
                        cond: negate_cond(ct),
                        label: lelse,
                    },
                );
                edge_moves(s, *then_bb, then_args)?;
                emit(s, MachOp::Jmp { label: then_bb.0 });
                emit(s, MachOp::Label(lelse));
                edge_moves(s, *else_bb, else_args)?;
                emit(s, MachOp::Jmp { label: else_bb.0 });
            }
            Ok(())
        }
        SsaTerm::TailCallDirect { callee, args } => {
            let ci = callee.0 as usize;
            require(ci < s.prog.functions.len(), "tail call to unknown function")?;
            let cf = &s.prog.functions[ci].ssa;
            require(
                types_match(s, args, &cf.param_types),
                "tail call argument count/type mismatch",
            )?;
            require(
                cf.ret_types == s.f.ret_types,
                "tail call return types differ from caller",
            )?;
            let srcs = vals_locs(s, args)?;
            let mut dsts = Vec::with_capacity(args.len());
            let mut i = 0;
            while i < args.len() {
                dsts.push(arg_loc(&s.ri, i)?);
                i += 1;
            }
            parallel_move(s, &srcs, &dsts);
            let frame = s.frame;
            emit(s, MachOp::FrameExit { frame });
            emit(s, MachOp::TailJmpFunc { func: callee.0 });
            Ok(())
        }
        SsaTerm::Raise { class, reason } => {
            require(
                vtype(s, *reason) == ValType::Term,
                "raise reason must be Term",
            )?;
            let sp = next_safepoint(s);
            let r = rt_val(s, *reason);
            call_rt(s, RtSym::Raise, &[RtArg::Ctx, RtArg::Imm(*class), r], sp)?;
            let p = s.propagate;
            emit(s, MachOp::Jmp { label: p });
            Ok(())
        }
        SsaTerm::Unreachable => {
            emit(s, MachOp::Trap);
            Ok(())
        }
    }
}

fn stack_alloc_bytes(f: &SsaFunction) -> u32 {
    let mut total = 0u32;
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let SsaInstr::MakeTuple {
                elems, stack_alloc, ..
            } = &blk.instrs[k]
            {
                if *stack_alloc {
                    total = total.saturating_add(8 * (elems.len() as u32 + 1));
                }
            }
            k += 1;
        }
        b += 1;
    }
    total
}

pub fn frame_size_for(target: Target, content: u32) -> u32 {
    match target {
        Target::LinuxX86_64 => ((content + 8 + 15) / 16) * 16 - 8,
        Target::LinuxAArch64 | Target::MacOSAArch64 => ((content + 16 + 15) / 16) * 16,
    }
}

/// Drop `Jmp L` immediately followed by `Label L`.
fn peephole(ops: &[MachOp]) -> Vec<MachOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        let mut skip = false;
        if let MachOp::Jmp { label } = &ops[i] {
            if i + 1 < ops.len() {
                if let MachOp::Label(l) = &ops[i + 1] {
                    if *l == *label {
                        skip = true;
                    }
                }
            }
        }
        if !skip {
            out.push(ops[i].clone());
        }
        i += 1;
    }
    out
}

fn find_witness(ws: &[FuncRegAllocWitness], id: FuncId) -> Option<usize> {
    let mut i = 0;
    let mut found = None;
    while i < ws.len() {
        if found.is_none() && ws[i].func == id {
            found = Some(i);
        }
        i += 1;
    }
    found
}

/// Is the instruction at `(b, k)` a cold safepoint (register-saving slow path)?
fn is_cold_safepoint(f: &SsaFunction, consts: &[Option<u64>], b: usize, k: usize) -> bool {
    let blk = &f.blocks[b];
    if k >= blk.instrs.len() {
        false
    } else if instr_is_safepoint(f, consts, &blk.instrs[k]) {
        !instr_forces_spill(f, &blk.instrs[k])
    } else {
        false
    }
}

/// Assign a save slot (byte offset `base + 8·i`) to every register that holds a live value at
/// some cold safepoint. Returns `(offset by hw register, bytes)`.
fn plan_save_area(
    f: &SsaFunction,
    lv: &Liveness,
    consts: &[Option<u64>],
    locs: &LocTable,
    base: u32,
) -> (Vec<i32>, u32) {
    let mut used: Vec<bool> = Vec::new();
    used.resize(32, false);
    let words = lv.words;
    let mut b = 0;
    while b < f.blocks.len() {
        let det = block_live_detail(f, &lv.live_in, words, b);
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            if is_cold_safepoint(f, consts, b, k) {
                let across = across_set(f, &det, words, b, k);
                let mut w = 0;
                while w < words {
                    let mut bits = across[w];
                    let mut bit = 0u32;
                    while bits != 0 {
                        if (bits & 1) == 1 {
                            if let Some(PhysLoc::Reg(r)) = locs[((w as u32) * 64 + bit) as usize] {
                                used[(r & 31) as usize] = true;
                            }
                        }
                        bits >>= 1;
                        bit += 1;
                    }
                    w += 1;
                }
            }
            k += 1;
        }
        b += 1;
    }
    let mut off: Vec<i32> = Vec::new();
    off.resize(32, -1);
    let mut n = 0u32;
    let mut r = 0;
    while r < 32 {
        if used[r] {
            off[r] = (base + 8 * n) as i32;
            n += 1;
        }
        r += 1;
    }
    (off, 8 * n)
}

fn map_safepoints(
    low: &LowFunction,
    consts: &[Option<u64>],
    locs: &LocTable,
    save_off: &[i32],
    frame: u32,
) -> Result<Vec<MachSafepoint>, CompileError> {
    let f = &low.ssa;
    let mut out = Vec::with_capacity(low.safepoints.len());
    let mut i = 0;
    let mut ok = true;
    while i < low.safepoints.len() {
        let sp = &low.safepoints[i];
        let cold = is_cold_safepoint(f, consts, sp.block as usize, sp.instr as usize);
        let mut roots = Vec::with_capacity(sp.roots.len());
        let mut r = 0;
        while r < sp.roots.len() {
            let (v, kind) = sp.roots[r];
            // Constants are immediates (never heap pointers) and may never be materialized.
            let loc = if consts[v.0 as usize].is_some() {
                None
            } else {
                locs[v.0 as usize]
            };
            let is_const = consts[v.0 as usize].is_some();
            match loc {
                _ if is_const => {}
                Some(PhysLoc::SpillSlot(o)) => roots.push(StackMapRoot {
                    loc_kind: GcLocKind::StackSlot,
                    root_kind: kind,
                    reg_or_slot: o as i16,
                }),
                Some(PhysLoc::Reg(reg)) => {
                    let so = save_off[(reg & 31) as usize];
                    if cold && so >= 0 {
                        roots.push(StackMapRoot {
                            loc_kind: GcLocKind::StackSlot,
                            root_kind: kind,
                            reg_or_slot: so as i16,
                        });
                    } else {
                        ok = false;
                    }
                }
                None => ok = false,
            }
            r += 1;
        }
        out.push(MachSafepoint {
            line: sp.line,
            roots,
        });
        i += 1;
    }
    if !ok || frame > MAX_FRAME_BYTES {
        return Err(err("GC root outside the frame"));
    }
    Ok(out)
}

fn select_function(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
) -> Result<PhysMachFunction, CompileError> {
    let low = &prog.functions[fi];
    let f = &low.ssa;
    let lv = compute_liveness(f);
    let mut source = RegAllocSource::Baseline;
    let mut chosen: Option<(FuncRegAllocWitness, LocTable)> = None;
    if let Some(wi) = find_witness(regalloc, f.id) {
        match validate_regalloc(f, &lv, target, &regalloc[wi]) {
            Ok(locs) => {
                source = RegAllocSource::Witness;
                chosen = Some((regalloc[wi].clone(), locs));
            }
            Err(_) => source = RegAllocSource::BaselineAfterRejectedWitness,
        }
    }
    let (wit, locs) = match chosen {
        Some(c) => c,
        None => {
            let w = baseline_regalloc(f, &lv, target);
            let locs = validate_regalloc(f, &lv, target, &w)?;
            (w, locs)
        }
    };
    let plan = make_plan(f);
    let spill = wit.frame_size;
    let (save_off, save_bytes) = plan_save_area(f, &lv, &plan.consts, &locs, spill);
    let stack_base = spill + save_bytes;
    let content = stack_base.saturating_add(stack_alloc_bytes(f));
    let frame = frame_size_for(target, content);
    require(frame <= MAX_FRAME_BYTES, "stack frame too large")?;
    let safepoints = map_safepoints(low, &plan.consts, &locs, &save_off, frame)?;
    let ri = reg_info(target);
    let nb = f.blocks.len() as u32;
    let words = lv.words;
    let mut s = Sel {
        prog,
        f,
        ri,
        locs,
        plan,
        ops: Vec::new(),
        cold: Vec::new(),
        stubs: Vec::new(),
        in_cold: false,
        next_label: nb,
        frame,
        stack_base,
        stack_cursor: 0,
        propagate: 0,
        sp_next: 0,
        save_off,
        words,
        det: BlockLive {
            before: Vec::new(),
            after: Vec::new(),
            side: Vec::new(),
        },
        cur_b: 0,
        cur_k: 0,
        next_block: u32::MAX,
    };
    s.propagate = new_label(&mut s);
    // Prologue: stack-limit check before touching the frame.
    let lgrow = new_label(&mut s);
    let lgrow_back = new_label(&mut s);
    emit(
        &mut s,
        MachOp::Lea {
            dst: ri.s0,
            base: ri.sp,
            off: -((frame as i32) + ri.stack_slack),
        },
    );
    emit(
        &mut s,
        MachOp::Load {
            dst: ri.s1,
            base: ri.ctx,
            off: CTX_OFF_STACK_LIMIT,
        },
    );
    emit(&mut s, MachOp::CmpRR { a: ri.s0, b: ri.s1 });
    emit(
        &mut s,
        MachOp::Jcc {
            cond: Cond::Ult,
            label: lgrow,
        },
    );
    emit(&mut s, MachOp::Label(lgrow_back));
    emit(&mut s, MachOp::FrameEnter { frame });
    let params = &f.blocks[0].params;
    let mut asrc = Vec::with_capacity(params.len());
    let mut i = 0;
    while i < params.len() {
        asrc.push(arg_loc(&ri, i)?);
        i += 1;
    }
    let pdst = vals_locs(&s, params)?;
    parallel_move(&mut s, &asrc, &pdst);
    s.cold.push(MachOp::Label(lgrow));
    s.cold.push(MachOp::GrowStack { frame });
    s.cold.push(MachOp::Jmp { label: lgrow_back });
    // Layout: entry first, cold blocks (ending in `Raise` / `Unreachable`) last.
    let mut order: Vec<usize> = Vec::with_capacity(f.blocks.len());
    let mut pass = 0;
    while pass < 2 {
        let mut b = 0;
        while b < f.blocks.len() {
            let cold = match &f.blocks[b].term {
                SsaTerm::Raise { .. } | SsaTerm::Unreachable => b != 0,
                _ => false,
            };
            if cold == (pass == 1) {
                order.push(b);
            }
            b += 1;
        }
        pass += 1;
    }
    // Safepoint indices follow (block, instr) order of `low.safepoints`, independent of layout.
    let mut sp_base: Vec<u32> = Vec::new();
    sp_base.resize(f.blocks.len() + 1, 0);
    let mut q = 0;
    while q < low.safepoints.len() {
        sp_base[low.safepoints[q].block as usize + 1] += 1;
        q += 1;
    }
    let mut c = 0;
    while c < f.blocks.len() {
        sp_base[c + 1] += sp_base[c];
        c += 1;
    }
    let mut sp_ok = true;
    let mut oi = 0;
    while oi < order.len() {
        let b = order[oi];
        s.sp_next = sp_base[b];
        s.next_block = if oi + 1 < order.len() {
            order[oi + 1] as u32
        } else {
            u32::MAX
        };
        emit(&mut s, MachOp::Label(b as u32));
        s.det = block_live_detail(f, &lv.live_in, words, b);
        s.cur_b = b;
        let blk = &f.blocks[b];
        let fused = s.plan.fused[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            s.cur_k = k;
            if k != fused {
                sel_instr(&mut s, &blk.instrs[k])?;
            }
            k += 1;
        }
        s.cur_k = blk.instrs.len();
        sel_term(&mut s, &blk.term)?;
        if s.sp_next != sp_base[b + 1] {
            sp_ok = false;
        }
        oi += 1;
    }
    let p = s.propagate;
    s.stubs.push(MachOp::Label(p));
    s.stubs.push(MachOp::MovRI {
        dst: ri.rets[0],
        imm: TERM_THE_NON_VALUE,
    });
    s.stubs.push(MachOp::FrameExit { frame });
    s.stubs.push(MachOp::Ret);
    if !sp_ok || sp_base[f.blocks.len()] as usize != safepoints.len() {
        return Err(err("internal: safepoint numbering mismatch"));
    }
    let mut all = Vec::with_capacity(s.ops.len() + s.cold.len() + s.stubs.len());
    let mut j = 0;
    while j < s.ops.len() {
        all.push(s.ops[j].clone());
        j += 1;
    }
    j = 0;
    while j < s.cold.len() {
        all.push(s.cold[j].clone());
        j += 1;
    }
    j = 0;
    while j < s.stubs.len() {
        all.push(s.stubs[j].clone());
        j += 1;
    }
    let ops = peephole(&all);
    Ok(PhysMachFunction {
        id: f.id,
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: f.arity,
        nparams: f.param_types.len() as u32,
        nrets: f.ret_types.len() as u32,
        frame_size: frame,
        num_labels: s.next_label,
        ops,
        safepoints,
        regalloc: wit,
        regalloc_source: source,
    })
}

pub fn select_and_validate(
    prog: &LowProgram,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
) -> Result<PhysMachProgram, CompileError> {
    let mut functions = Vec::with_capacity(prog.functions.len());
    let mut i = 0;
    while i < prog.functions.len() {
        functions.push(select_function(prog, i, target, regalloc)?);
        i += 1;
    }
    Ok(PhysMachProgram {
        atom_table: prog.atom_table.clone(),
        functions,
        exports: prog.exports.clone(),
    })
}

/// Bit test helper re-exported for tests of the validator.
pub fn live_in_contains(lv: &Liveness, b: usize, v: ValId) -> bool {
    bs_get(&lv.live_in, b * lv.words, v.0)
}
