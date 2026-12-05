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
//!
//! Canonical `PhysLoc::Reg` numbering shared with Track 3 (`regalloc.rs`, `opt/regcheck.rs`):
//! `Reg(0..32)` are GPRs by hardware number, `Reg(32..64)` are FPRs (`xmm0..xmm15` /
//! `v0..v31` as `32 + n`). Unboxed `F64` values are allocated to FP registers (Track 11C):
//! x86-64 `xmm0..xmm13`, AArch64 `d0..d7 d16..d29` (`d8..d15` are callee-saved in the C ABI);
//! `xmm14`/`xmm15` resp. `d30`/`d31` are FP scratch. Like the GPRs, every allocatable FPR is
//! caller-saved: values crossing a call are spilled, cold safepoints save and restore them.
//! The BEAM call ABI stays GPR-only (an `F64` argument / result is its bit pattern in the
//! argument / return GPR); an `F64` may also be located in a GPR, and is then moved into an
//! FP scratch register by the selector (`fget`).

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
    encode_atom, encode_small, make_header, GcLocKind, GcRootKind, StackMapRoot, CTX_OFF_EXC_CLASS,
    CTX_OFF_HEAP_LIMIT, CTX_OFF_STACK_LIMIT, CTX_OFF_X_EXTRA, CTX_OFF_X_REGS, CTX_X_MAX_ARGS,
    CTX_X_REG_COUNT, HDR_BIGNUM_NEG,
    HDR_BIGNUM_POS, HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN, HDR_EXPORT, HDR_EXT_PID, HDR_EXT_PORT, HDR_EXT_REF, HDR_FLOAT, HDR_FUN,
    HDR_MAP, HDR_NATIVE_RECORD, HDR_REF, HDR_RESOURCE_BIN, HDR_SUBTAG_MASK, HDR_TUPLE,
    TAG_PRIMARY_BOXED, TAG_PRIMARY_LIST, TERM_NIL, TERM_THE_NON_VALUE,
};
use crate::lower_rt::{
    across_set, block_live_detail, bs_const_bits, bs_match_code, bs_webs, union_sorted,
    bs_webs_lv, compute_liveness, const_table, imm32, instr_defs, instr_forces_spill_w,
    instr_is_safepoint_w, instr_uses, prim_class, term_eq_is_pure, term_immediate, term_uses,
    BlockLive, BsWebs, Liveness, LowFunction, LowProgram, PrimClass, BSM_GET_BINARY,
    BSM_GET_TAIL, BS_WEB_NONE, bs_var_size_ok,
};
use crate::ssa::{
    BlockId, CmpOp, FloatOp, FuncId, InlineBif, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaRecordDef, SsaTerm,
    SwitchCase, SwitchKey, SwitchKind, TypeTest, ValId, ValType,
};
use crate::witness::{FuncRegAllocWitness, PhysLoc};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

// ---------------------------------------------------------------------------------------------
// Machine IR.
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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
    /// Unordered result of a `FloatCmp` (a NaN operand): `jp` / `b.vs`.
    Unord,
    /// Ordered result of a `FloatCmp`: `jnp` / `b.vc`.
    Ord,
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
        Cond::Unord => Cond::Ord,
        Cond::Ord => Cond::Unord,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AluOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
    /// Wrapping multiply (register form only).
    Mul,
}

/// Scalar IEEE-754 double-precision operations of `MachOp::FloatBin`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FloatBin {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ShiftOp {
    Shl,
    Sar,
    Shr,
}

/// Runtime helpers called through the C ABI on the scheduler OS stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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
    ApplyFun,
    MakeFun,
    Prim,
    /// `beamrt_bs_start_match(ctx, ms, bin)` (true/false atom).
    BsStartMatch,
    /// `beamrt_bs_match(ctx, ms, op, size_bits, flags)` (term or THE_NON_VALUE).
    BsMatch,
}

/// Generic primitive helper (`beamrt_prim(ctx, desc_index, nargs)`); proposed addition to `abi.rs`.
pub use crate::abi::SYM_PRIM;
/// `bs_start_match` into a compiled-code `BsMatchState` (exported by `beamrt`).
pub const SYM_BS_START_MATCH: &str = crate::abi::SYM_BS_START_MATCH;
/// x-entry stub that returns `ctx.x_regs[0]` (used by resolvers that executed a BIF themselves).
pub use crate::abi::SYM_XRET;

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
        RtSym::ApplyFun => crate::abi::SYM_APPLY_FUN,
        RtSym::MakeFun => crate::abi::SYM_MAKE_FUN,
        RtSym::Prim => SYM_PRIM,
        RtSym::BsStartMatch => SYM_BS_START_MATCH,
        RtSym::BsMatch => crate::abi::SYM_BS_MATCH,
    }
}

/// Marker for calls that are not GC safepoints.
pub const NO_SAFEPOINT: u32 = u32::MAX;

/// Physical machine operation. Registers are hardware register numbers of the target
/// (x86-64: 0..15, `4` = rsp as a base; AArch64: 0..30, `31` = sp as a base); FP registers
/// are `FPR_BASE + n` (`xmm n` / `d n`). `MovRR` (GPR/FPR in any combination: `mov`,
/// `movaps`, `movq`, `fmov`), `Load` and `Store` (`movsd` / `ldr d` / `str d` for an FPR
/// data register; the base is always a GPR) take either class; every other integer op takes
/// GPRs only. ALU forms are two-address: `dst = dst op src`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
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
    /// `dst = &symbol` (PC-relative; literal roots, x-entries, `beamc_xret`).
    LeaSym {
        dst: u8,
        sym: SymRef,
    },
    /// `dst =` program-global index of this function's primitive descriptor `local`.
    PrimDesc {
        dst: u8,
        local: u32,
    },
    /// Indirect BEAM-ABI call through a register (resolved x-entry).
    CallInd {
        reg: u8,
        safepoint: u32,
    },
    /// Indirect tail jump (frame already torn down).
    TailJmpInd {
        reg: u8,
    },
    /// `dst = zero-extended load of size (1, 2, 4 or 8) bytes at [base + index]`.
    LoadIdx {
        dst: u8,
        base: u8,
        index: u8,
        size: u8,
    },
    /// Byte swap of the low 32 bits (upper bits cleared, `wide == false`) or of all 64 bits.
    Bswap {
        dst: u8,
        wide: bool,
    },
    /// 64-bit rotate right by an immediate.
    RorRI {
        dst: u8,
        amt: u8,
    },
    /// `dst = lhs op rhs` on IEEE-754 doubles in FP registers (`FPR_BASE + n`). Any register
    /// may alias any other except that on x86-64 (two-address SSE2) `dst == rhs != lhs` is
    /// only allowed for `Add` / `Mul` (the selector computes into `fs0` otherwise). Leaves the
    /// integer flags unchanged.
    FloatBin {
        op: FloatBin,
        dst: u8,
        lhs: u8,
        rhs: u8,
    },
    /// `dst = sqrt(src)` (FP registers).
    FloatSqrt {
        dst: u8,
        src: u8,
    },
    /// `dst = -src` (sign flip, FP registers; x86-64 builds the sign mask in `fs1`, so
    /// neither operand is `fs1`).
    FloatNeg {
        dst: u8,
        src: u8,
    },
    /// FP register `dst =` the double nearest to the signed 64-bit integer in GPR `src`.
    IntToFloat {
        dst: u8,
        src: u8,
    },
    /// GPR `dst =` the double in FP register `src` truncated toward zero to a signed 64-bit
    /// integer (`cvttsd2si` / `fcvtzs`). Out of range, x86-64 yields `i64::MIN` and AArch64
    /// saturates; callers range-check the result (`sel_float_trunc`) or only convert
    /// magnitudes below 2^59, where both instructions are exact and agree.
    FloatToInt {
        dst: u8,
        src: u8,
    },
    /// Compare the doubles in FP registers `a` and `b` (`ucomisd` / `fcmp`) and set the flags
    /// as an unsigned integer compare would: `a < b` ⇔ `Cond::Ult`, `a >= b` ⇔ `Cond::Uge`
    /// for ordered operands; `Cond::Unord` ⇔ some operand is NaN.
    FloatCmp {
        a: u8,
        b: u8,
    },
}

/// Symbolic code/data addresses materialized with `MachOp::LeaSym`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SymRef {
    /// Tagged term of literal-pool node `n` (static object in the literal area).
    Literal(u32),
    /// x-entry of function `n` (arguments taken from `ctx.x_regs`).
    XEntry(u32),
    XRet,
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
    pub literals: Vec<LitNode>,
    pub on_load: Vec<FuncId>,
    pub records: Vec<SsaRecordDef>,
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
    pub jump_tables: Vec<JumpTable>,
    /// Indexed by the `safepoint` field of `CallFunc` / `CallRt`.
    pub safepoints: Vec<MachSafepoint>,
    pub regalloc: FuncRegAllocWitness,
    pub regalloc_source: RegAllocSource,
    /// Primitive descriptors referenced by `MachOp::PrimDesc { local }`.
    pub prims: Vec<PrimOp>,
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
    /// Allocatable FP registers (`FPR_BASE + n`), holding unboxed `F64` values only.
    pub falloc: &'static [u8],
    /// FP scratch registers (`FPR_BASE + n`, never allocated): `fs0` is the selector's
    /// spill-reload / result temporary, `fs1` its second operand temporary and the only FP
    /// register encoder expansions may clobber (it is never remembered by
    /// `forward_spill_loads`).
    pub fs0: u8,
    pub fs1: u8,
}

pub const X86_ALLOC: [u8; 10] = [0, 1, 2, 3, 5, 6, 7, 8, 9, 12];
pub const X86_ARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];
pub const X86_RETS: [u8; 6] = [0, 2, 1, 6, 7, 8];
pub const A64_ALLOC: [u8; 22] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25,
];
pub const A64_ARGS: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
/// x86-64 allocatable FP registers `xmm0..xmm13` (all caller-saved in System V);
/// `xmm14` / `xmm15` are the FP scratch registers.
pub const X86_FALLOC: [u8; 14] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45];
/// AArch64 allocatable FP registers `d0..d7`, `d16..d29`. `d8..d15` are callee-saved in
/// AAPCS64 / Darwin (the C-ABI wrappers that enter BEAM code would have to save them), so
/// they are never allocated; `d30` / `d31` are the FP scratch registers.
pub const A64_FALLOC: [u8; 22] = [
    32, 33, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
];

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
    falloc: &X86_FALLOC,
    fs0: 46,
    fs1: 47,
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
    falloc: &A64_FALLOC,
    fs0: 62,
    fs1: 63,
};

pub fn reg_info(t: Target) -> RegInfo {
    match t {
        Target::LinuxX86_64 => X86_REGS,
        Target::LinuxAArch64 | Target::MacOSAArch64 => A64_REGS,
    }
}

/// First `PhysLoc::Reg` number denoting a floating-point register.
pub const FPR_BASE: u8 = 32;
/// One past the last valid `PhysLoc::Reg` number.
pub const REG_LIMIT: u8 = 64;

/// Largest spill area accepted from a witness (keeps every slot offset within `i16`).
pub const MAX_SPILL_BYTES: u32 = 16384;
/// Largest frame (spill + stack-allocated objects + linkage).
pub const MAX_FRAME_BYTES: u32 = 32752;

fn err(msg: &str) -> CompileError {
    CompileError::new("mach", String::from(msg))
}

fn reg_allowed(ri: &RegInfo, r: u8) -> bool {
    register_allowed(ri.alloc, r)
}

/// Is `r` an allocatable FP register of the target?
fn freg_allowed(ri: &RegInfo, r: u8) -> bool {
    register_allowed(ri.falloc, r)
}

fn register_allowed(registers: &[u8], r: u8) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < registers.len() {
        if registers[i] == r {
            found = true;
        }
        i += 1;
    }
    found
}

/// Is register number `r` (selection / `MachOp` numbering) an FP register?
pub fn is_fpr(r: u8) -> bool {
    r >= FPR_BASE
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

fn touch(iv: &mut Intervals, set: &[ValId], point: u32) {
    let mut i = 0;
    while i < set.len() {
        touch_val(iv, set[i], point);
        i += 1;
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

fn mark_forced(iv: &mut Intervals, set: &[ValId]) {
    let mut i = 0;
    while i < set.len() {
        iv.forced[set[i].0 as usize] = true;
        i += 1;
    }
}

fn interval_block(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    b: usize,
    pos: u32,
    iv: &mut Intervals,
) -> u32 {
    let det = block_live_detail(f, lv, b);
    let blk = &f.blocks[b];
    let s = pos;
    touch(iv, lv.live_in(b), 2 * s);
    touch(iv, lv.live_in(b), 2 * s + 1);
    let mut p = 0;
    while p < blk.params.len() {
        touch_val(iv, blk.params[p], 2 * s + 1);
        p += 1;
    }
    let mut cur = pos + 1;
    let mut k = 0;
    while k < blk.instrs.len() {
        touch(iv, det.before(k), 2 * cur);
        touch(iv, det.after(k), 2 * cur + 1);
        touch(iv, det.side(k), 2 * cur + 1);
        let mut defs = Vec::new();
        instr_defs(&blk.instrs[k], &mut defs);
        let mut d = 0;
        while d < defs.len() {
            touch_val(iv, defs[d], 2 * cur + 1);
            d += 1;
        }
        if instr_forces_spill_w(f, webs, &blk.instrs[k]) {
            let across = across_set(f, &det, b, k);
            mark_forced(iv, &across);
        }
        cur += 1;
        k += 1;
    }
    touch(iv, det.before(blk.instrs.len()), 2 * cur);
    cur + 1
}

fn compute_intervals(f: &SsaFunction, lv: &Liveness, webs: &BsWebs) -> Intervals {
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
        pos = interval_block(f, lv, webs, b, pos, &mut iv);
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
    /// Assign hull spill slots (`pick_slot`). Off when the spilled values are coloured by
    /// `color_spill_slots` afterwards: spilled values then hold nothing and leave `active`
    /// at once, which keeps `expire` O(registers) per value (13k-slot EEx functions).
    track_slots: bool,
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

/// Lowest free register of the pool range `lo..hi` (GPRs, or FPRs for `F64` values).
fn pick_reg(st: &mut ScanState, start: u32, lo: usize, hi: usize) -> u32 {
    let mut i = lo;
    let mut found = u32::MAX;
    while i < hi {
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
        if !st.track_slots && st.kind[a] == 2 {
            // Spilled (coloured later): occupies no register and no hull slot.
        } else if iv.end[a] < start {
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
    let webs = bs_webs_lv(f, lv);
    baseline_regalloc_w(f, lv, &webs, target, true)
}

/// `baseline_regalloc` with the function's match-context webs precomputed.
pub fn baseline_regalloc_w(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
    color_slots: bool,
) -> FuncRegAllocWitness {
    let ri = reg_info(target);
    let iv = compute_intervals(f, lv, webs);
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
        track_slots: !color_slots,
    };
    // Register pool: the GPRs, then the FPRs (`F64` values only).
    let ng = ri.alloc.len();
    let npool = ng + ri.falloc.len();
    st.reg_busy.resize(npool, false);
    st.reg_free_from.resize(npool, 0);
    st.kind.resize(nv, 0);
    st.idx.resize(nv, 0);
    let mut oi = 0;
    while oi < order.len() {
        let v = order[oi] as usize;
        let s = iv.start[v];
        expire(&mut st, &iv, s);
        if iv.forced[v] {
            st.kind[v] = 2;
            if st.track_slots {
                st.idx[v] = pick_slot(&mut st, s);
            }
        } else {
            let fp = f.val_types[v] == ValType::F64;
            let (lo, hi) = if fp { (ng, npool) } else { (0, ng) };
            let r = pick_reg(&mut st, s, lo, hi);
            if r != u32::MAX {
                st.kind[v] = 1;
                st.idx[v] = r;
            } else {
                // Spill the active register holder with the furthest end, or `v` itself.
                let mut best = u32::MAX;
                let mut a = 0;
                while a < st.active.len() {
                    let cand = st.active[a] as usize;
                    let ci = st.idx[cand] as usize;
                    if st.kind[cand] == 1
                        && ci >= lo
                        && ci < hi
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
                    if st.track_slots {
                        st.idx[bv] = pick_slot(&mut st, iv.start[bv]);
                    }
                } else {
                    st.kind[v] = 2;
                    if st.track_slots {
                        st.idx[v] = pick_slot(&mut st, s);
                    }
                }
            }
        }
        if st.track_slots || st.kind[v] != 2 {
            st.active.push(v as u32);
        }
        oi += 1;
    }
    let mut nslots = st.slot_busy.len() as u32;
    if color_slots {
        let (slot, n) = color_spill_slots(f, lv, &st.kind);
        if n == u32::MAX {
            return baseline_regalloc_w(f, lv, webs, target, false);
        } else {
            let mut v = 0;
            while v < nv {
                if st.kind[v] == 2 {
                    st.idx[v] = slot[v];
                }
                v += 1;
            }
            nslots = n;
        }
    }
    let mut assignments = Vec::new();
    let mut v = 0;
    while v < nv {
        if st.kind[v] == 1 {
            let ix = st.idx[v] as usize;
            let r = if ix < ng { ri.alloc[ix] } else { ri.falloc[ix - ng] };
            assignments.push((ValId(v as u32), PhysLoc::Reg(r)));
        } else if st.kind[v] == 2 {
            assignments.push((ValId(v as u32), PhysLoc::SpillSlot((st.idx[v] as i32) * 8)));
        }
        v += 1;
    }
    FuncRegAllocWitness {
        func: f.id,
        frame_size: nslots * 8,
        assignments,
    }
}

/// Lowest slot whose mark is not `stamp` (grows `marks` when every slot is taken).
fn lowest_free_slot(marks: &mut Vec<u32>, stamp: u32) -> u32 {
    let mut s = 0;
    let mut found = u32::MAX;
    while s < marks.len() {
        if found == u32::MAX && marks[s] != stamp {
            found = s as u32;
        }
        s += 1;
    }
    if found == u32::MAX {
        found = marks.len() as u32;
        marks.push(0);
    }
    found
}

/// Mark the slots of the already-coloured spilled values of `vals` with `stamp`.
fn forbid_slots(marks: &mut [u32], slot: &[u32], vals: &[ValId], stamp: u32) {
    let mut i = 0;
    while i < vals.len() {
        let x = slot[vals[i].0 as usize];
        if x != u32::MAX {
            marks[x as usize] = stamp;
        }
        i += 1;
    }
}

/// Spill-slot reuse for the baseline allocator (Track 10A): colour the spilled values
/// (`kind == 2`) by their exact interference instead of the conservative linear-order hulls
/// of `compute_intervals`. Values are coloured at their definition, blocks in reverse
/// post-order (dominators first, unreachable blocks last), each taking the lowest slot not
/// held by a spilled value live after the definition (or, for block parameters, live into
/// the block) — exactly the clashes `validate_block` checks. In strict SSA (every use
/// dominated by its definition, which `lower_rt` verifies) a value interfering with `v` and
/// defined earlier in this order is live at `v`'s definition, so this greedy colouring of
/// the chordal interference graph is optimal for reachable code. Long EEx / HEEx templates
/// (thousands of short-lived temporaries whose hulls span the function because their
/// case-clause failure blocks are laid out last) shrink from >13,000 slots to max-live.
/// Returns `(slot per value, slot count)`, or `(_, u32::MAX)` when some spilled value has no
/// definition (the caller keeps the hull slots; `validate_regalloc` judges either result).
fn color_spill_slots(f: &SsaFunction, lv: &Liveness, kind: &[u8]) -> (Vec<u32>, u32) {
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    let mut slot: Vec<u32> = Vec::new();
    slot.resize(nv, u32::MAX);
    let g = crate::opt::cfg::build(f);
    let mut order: Vec<usize> = Vec::with_capacity(nb);
    let mut i = 0;
    while i < g.rpo.len() {
        order.push(g.rpo[i] as usize);
        i += 1;
    }
    let mut b = 0;
    while b < nb {
        if !g.reachable(b) {
            order.push(b);
        }
        b += 1;
    }
    let mut marks: Vec<u32> = Vec::new();
    let mut stamp = 0u32;
    let mut nslots = 0u32;
    let mut oi = 0;
    while oi < order.len() {
        let b = order[oi];
        let blk = &f.blocks[b];
        let mut any = false;
        let mut p = 0;
        while p < blk.params.len() {
            if kind[blk.params[p].0 as usize] == 2 {
                any = true;
            }
            p += 1;
        }
        if any {
            stamp += 1;
            forbid_slots(&mut marks, &slot, lv.live_in(b), stamp);
            forbid_slots(&mut marks, &slot, &blk.params, stamp);
            p = 0;
            while p < blk.params.len() {
                let v = blk.params[p].0 as usize;
                if kind[v] == 2 && slot[v] == u32::MAX {
                    let x = lowest_free_slot(&mut marks, stamp);
                    marks[x as usize] = stamp;
                    slot[v] = x;
                    if x + 1 > nslots {
                        nslots = x + 1;
                    }
                }
                p += 1;
            }
        }
        let mut has_def = false;
        let mut k = 0;
        while k < blk.instrs.len() {
            let mut defs = Vec::new();
            instr_defs(&blk.instrs[k], &mut defs);
            let mut d = 0;
            while d < defs.len() {
                if kind[defs[d].0 as usize] == 2 {
                    has_def = true;
                }
                d += 1;
            }
            k += 1;
        }
        if has_def {
            let det = block_live_detail(f, lv, b);
            k = 0;
            while k < blk.instrs.len() {
                let mut defs = Vec::new();
                instr_defs(&blk.instrs[k], &mut defs);
                let mut spilled = false;
                let mut d = 0;
                while d < defs.len() {
                    if kind[defs[d].0 as usize] == 2 && slot[defs[d].0 as usize] == u32::MAX {
                        spilled = true;
                    }
                    d += 1;
                }
                if spilled {
                    stamp += 1;
                    forbid_slots(&mut marks, &slot, det.after(k), stamp);
                    forbid_slots(&mut marks, &slot, det.side(k), stamp);
                    forbid_slots(&mut marks, &slot, &defs, stamp);
                    d = 0;
                    while d < defs.len() {
                        let v = defs[d].0 as usize;
                        if kind[v] == 2 && slot[v] == u32::MAX {
                            let x = lowest_free_slot(&mut marks, stamp);
                            marks[x as usize] = stamp;
                            slot[v] = x;
                            if x + 1 > nslots {
                                nslots = x + 1;
                            }
                        }
                        d += 1;
                    }
                }
                k += 1;
            }
        }
        oi += 1;
    }
    let mut ok = true;
    let mut v = 0;
    while v < nv {
        if kind[v] == 2 && slot[v] == u32::MAX {
            ok = false;
        }
        v += 1;
    }
    if ok {
        (slot, nslots)
    } else {
        (slot, u32::MAX)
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
fn stamp_set(s: &mut Stamp, locs: &LocTable, set: &[ValId], skip: &[ValId]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < set.len() {
        let v = set[i].0;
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
        i += 1;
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

fn all_in_slots(locs: &LocTable, set: &[ValId]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < set.len() {
        match locs[set[i].0 as usize] {
            Some(PhysLoc::SpillSlot(_)) => {}
            _ => ok = false,
        }
        i += 1;
    }
    ok
}

fn validate_block(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    locs: &LocTable,
    stamp: &mut Stamp,
    b: usize,
) -> bool {
    let blk = &f.blocks[b];
    let det: BlockLive = block_live_detail(f, lv, b);
    // Block entry: parameters and live-in values are simultaneously live.
    stamp_next(stamp);
    let live_ok = stamp_set(stamp, locs, lv.live_in(b), &[]);
    let params_ok = stamp_vals(stamp, locs, &blk.params);
    let mut ok = live_ok & params_ok;
    let mut k = 0;
    while k < blk.instrs.len() {
        let ins = &blk.instrs[k];
        let mut defs = Vec::new();
        instr_defs(ins, &mut defs);
        if !defs.is_empty() {
            // Every def must differ from every other value live after it (fall-through or side exit).
            let live_after = union_sorted(det.after(k), det.side(k));
            stamp_next(stamp);
            let live_ok = stamp_set(stamp, locs, &live_after, &defs);
            let defs_ok = stamp_vals(stamp, locs, &defs);
            ok &= live_ok & defs_ok;
        }
        if instr_forces_spill_w(f, webs, ins) {
            let across = across_set(f, &det, b, k);
            if !all_in_slots(locs, &across) {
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
    let webs = bs_webs(f);
    validate_regalloc_w(f, lv, &webs, target, w)
}

/// `validate_regalloc` with the function's match-context webs precomputed.
pub fn validate_regalloc_w(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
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
    let alloc = ri.alloc;
    let falloc = ri.falloc;
    let nv = f.val_types.len();
    let mut locs: LocTable = Vec::new();
    locs.resize(nv, None);
    let mut prev: i64 = -1;
    let mut ok = true;
    let mut fpr = false;
    let mut i = 0;
    while i < w.assignments.len() {
        let (v, l) = w.assignments[i];
        if (v.0 as i64) <= prev || (v.0 as usize) >= nv {
            ok = false;
        } else {
            prev = v.0 as i64;
            let value_type = f.val_types[v.0 as usize];
            match l {
                PhysLoc::Reg(r) => {
                    // FP registers hold unboxed `F64` values only; an `F64` value may also
                    // sit in a GPR (bit pattern: the selector moves it with `movq` / `fmov`).
                    if is_fpr(r) {
                        let allowed = register_allowed(falloc, r);
                        fpr |= !allowed | (value_type != ValType::F64);
                    } else {
                        let allowed = register_allowed(alloc, r);
                        ok &= allowed;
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
    if fpr {
        return Err(err(
            "regalloc witness: FP register that is not allocatable or holds a non-F64 value",
        ));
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
        if !validate_block(f, lv, webs, &locs, &mut stamp, b) {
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
    /// `[[ctx + CTX_OFF_X_EXTRA] + off]`: overflow x register (F2, `x16..x255`).
    XExtra(i32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RtArg {
    Val(ValId),
    Imm(u64),
    Ctx,
    Sym(SymRef),
    Desc(u32),
    /// Address of a byte offset of the current frame (`sp + off`).
    FrameAddr(i32),
    /// `ctx.x_regs[i]`.
    XReg(u32),
    /// A selector scratch register (`s0` / `s1`, never an argument register), copied last.
    Reg(u8),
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
        SsaInstr::Prim {
            op: PrimOp::Cmp(c),
            args,
            ..
        } => {
            if args.len() != 2 {
                None
            } else {
                match c {
                    CmpOp::EqExact | CmpOp::NeExact => match term_immediate(consts, args[1]) {
                        Some(x) => Some((args[0], x)),
                        None => match term_immediate(consts, args[0]) {
                            Some(x) => Some((args[1], x)),
                            None => None,
                        },
                    },
                    CmpOp::Lt | CmpOp::Ge => match consts[args[1].0 as usize] {
                        Some(bits) => {
                            if (bits & 15) == 15 {
                                match imm32(Some(bits)) {
                                    Some(x) => Some((args[0], x)),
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
        }
        _ => None,
    }
}

/// The value folded away by `folded_operand` (the constant side).
fn folded_const_side(ins: &SsaInstr, other: ValId) -> Option<ValId> {
    match ins {
        SsaInstr::Prim { args, .. } => {
            if args.len() != 2 {
                None
            } else if args[0] == other {
                Some(args[1])
            } else {
                Some(args[0])
            }
        }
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
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatCmp(c),
            args,
            ..
        } => {
            dsts.len() == 1
                && args.len() == 2
                && f.val_types[dsts[0].0 as usize] == ValType::Bool
                && f.val_types[args[0].0 as usize] == ValType::F64
                && f.val_types[args[1].0 as usize] == ValType::F64
                && (*c == CmpOp::Lt || *c == CmpOp::Ge)
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::Cmp(c),
            args,
            ..
        } => {
            if dsts.len() != 1
                || args.len() != 2
                || f.val_types[dsts[0].0 as usize] != ValType::Bool
                || f.val_types[args[0].0 as usize] != ValType::Term
                || f.val_types[args[1].0 as usize] != ValType::Term
            {
                false
            } else {
                match c {
                    CmpOp::Lt | CmpOp::Ge => true,
                    CmpOp::EqExact | CmpOp::NeExact => {
                        term_immediate(consts, args[0]).is_some()
                            || term_immediate(consts, args[1]).is_some()
                    }
                    _ => false,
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
    /// Values that are always fixnums (inline `bs_get` integers of at most 56 bits).
    small: Vec<bool>,
    /// Inline `bs_get` result consumed only by the next instruction, an `UnboxI64`: the raw
    /// integer goes straight into that unbox's result (`ValId(u32::MAX)` = none).
    bs_raw_into: Vec<ValId>,
    /// `UnboxI64`s whose work is done by the preceding `bs_get` (see `bs_raw_into`).
    unbox_noop: Vec<bool>,
    /// `BsGetPosition` results only used by `BsSetPosition` of their web: kept as the raw bit
    /// offset (never a GC root).
    raw_pos: Vec<bool>,
    /// Instruction index fused into the block's `Branch` (`usize::MAX` = none).
    fused: Vec<usize>,
    /// Per block: number of CFG edges into it (terminator arms and side exits, with
    /// multiplicity) and the last block with such an edge (`usize::MAX` = none). Computed once
    /// in O(blocks + edges) for `bs_bits_ensured` (was a scan of every block per `bs_get`).
    npred: Vec<u32>,
    last_pred: Vec<usize>,
}

fn count_imm_moves(consts: &[Option<u64>], vals: &[ValId], folded: &mut [u32]) {
    let mut k = 0;
    while k < vals.len() {
        if consts[vals[k].0 as usize].is_some() {
            folded[vals[k].0 as usize] += 1;
        }
        k += 1;
    }
}

/// Whether rematerializing a spilled immediate constant `bits` on each use is at least as
/// compact as spilling it to the stack (`Store [sp+off]` at def + `Load [sp+off]` at uses).
fn spilled_const_remat_ok(target: Target, bits: u64, uses: u32) -> bool {
    if uses <= 1 {
        return true;
    }
    match target {
        Target::LinuxX86_64 => {
            bits <= 0xFFFF_FFFF || ((bits as i64) >= -(1i64 << 31) && (bits as i64) < (1i64 << 31))
        }
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            bits <= 0xFFFF || (bits <= 0xFFFF_FFFF && uses <= 2)
        }
    }
}

fn make_plan(f: &SsaFunction, webs: &BsWebs, locs: &LocTable, target: Target) -> Plan {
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
            match ins {
                SsaInstr::CallDirect { args, .. } => count_imm_moves(&consts, args, &mut folded),
                SsaInstr::Prim { op: PrimOp::MapGetElements, args, dsts, .. }
                    if flatmap::immediate_keys(&consts, args, dsts.len()) =>
                {
                    count_imm_moves(&consts, &args[1..], &mut folded);
                }
                _ => {}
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
        // Constants moved by `move_vals` (results, block / call arguments) are immediates.
        match &blk.term {
            SsaTerm::Return(v) => count_imm_moves(&consts, v, &mut folded),
            SsaTerm::Jump { args, .. } | SsaTerm::TailCallDirect { args, .. } => count_imm_moves(&consts, args, &mut folded),
            SsaTerm::Branch { then_args, else_args, .. } => {
                count_imm_moves(&consts, then_args, &mut folded);
                count_imm_moves(&consts, else_args, &mut folded);
            }
            SsaTerm::Switch { cases, default_args, .. } => {
                let mut ci = 0;
                while ci < cases.len() {
                    count_imm_moves(&consts, &cases[ci].args, &mut folded);
                    ci += 1;
                }
                count_imm_moves(&consts, default_args, &mut folded);
            }
            _ => {}
        }
        b += 1;
    }
    let mut skip_def: Vec<bool> = Vec::new();
    skip_def.resize(nv, false);
    let mut v = 0;
    while v < nv {
        if let Some(bits) = consts[v] {
            let is_spilled = matches!(locs[v], Some(PhysLoc::SpillSlot(_)));
            if total[v] == folded[v] || (is_spilled && spilled_const_remat_ok(target, bits, total[v])) {
                skip_def[v] = true;
            }
        }
        // Inline match contexts live in their frame `BsMatchState`, never in their location.
        if webs.of(ValId(v as u32)) != BS_WEB_NONE {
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
                let simple = defs.as_slice() == [*cond]
                    && (is_pure_compare(f, &consts, ins)
                        || bs_test_ctx(webs, ins).0 != u32::MAX
                        || type_guard::candidate(ins).is_some());
                if total[cond.0 as usize] == 1
                    && (simple || branch_fusion::candidate(f, &consts, ins, *cond))
                {
                    fk = last;
                }
            }
        }
        fused.push(fk);
        b += 1;
    }
    let mut small: Vec<bool> = Vec::new();
    small.resize(nv, false);
    b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let SsaInstr::Prim {
                op: PrimOp::BsGet {
                    kind: crate::ssa::BsKind::Integer,
                    ..
                },
                args,
                dsts,
                ..
            } = &blk.instrs[k]
            {
                let bits = match &blk.instrs[k] {
                    SsaInstr::Prim { op, .. } => bs_const_bits(&consts, op, args),
                    _ => u64::MAX,
                };
                if dsts.len() == 1 && !args.is_empty() && webs.of(args[0]) != BS_WEB_NONE && bits <= 56 {
                    small[dsts[0].0 as usize] = true;
                }
            }
            k += 1;
        }
        b += 1;
    }
    let mut bs_raw_into: Vec<ValId> = Vec::new();
    bs_raw_into.resize(nv, ValId(u32::MAX));
    let mut unbox_noop: Vec<bool> = Vec::new();
    unbox_noop.resize(nv, false);
    let mut pos_ok: Vec<bool> = Vec::new();
    pos_ok.resize(nv, false);
    let mut pos_web: Vec<u32> = Vec::new();
    pos_web.resize(nv, BS_WEB_NONE);
    b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let SsaInstr::Prim {
                op, args, dsts, ..
            } = &blk.instrs[k]
            {
                if dsts.len() == 1 && small[dsts[0].0 as usize] && total[dsts[0].0 as usize] == 1 && k + 1 < blk.instrs.len() {
                    if let SsaInstr::UnboxI64 { dst: u, src, .. } = &blk.instrs[k + 1] {
                        if *src == dsts[0] {
                            bs_raw_into[dsts[0].0 as usize] = *u;
                            unbox_noop[u.0 as usize] = true;
                        }
                    }
                }
                if let PrimOp::BsGetPosition = op {
                    if dsts.len() == 1 && args.len() == 1 && webs.of(args[0]) != BS_WEB_NONE {
                        pos_ok[dsts[0].0 as usize] = true;
                        pos_web[dsts[0].0 as usize] = webs.of(args[0]);
                    }
                }
            }
            k += 1;
        }
        b += 1;
    }
    // A position stays raw only if every use is the position operand of a `BsSetPosition`
    // on its own web.
    let mut pos_uses: Vec<u32> = Vec::new();
    pos_uses.resize(nv, 0);
    b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let SsaInstr::Prim {
                op: PrimOp::BsSetPosition,
                args,
                ..
            } = &blk.instrs[k]
            {
                if args.len() == 2 && pos_ok[args[1].0 as usize] && webs.of(args[0]) == pos_web[args[1].0 as usize] && args[0] != args[1] {
                    pos_uses[args[1].0 as usize] += 1;
                }
            }
            k += 1;
        }
        b += 1;
    }
    let mut raw_pos: Vec<bool> = Vec::new();
    raw_pos.resize(nv, false);
    v = 0;
    while v < nv {
        raw_pos[v] = pos_ok[v] && pos_uses[v] == total[v] && total[v] > 0;
        v += 1;
    }
    let nb = f.blocks.len();
    let mut npred: Vec<u32> = Vec::new();
    npred.resize(nb, 0);
    let mut last_pred: Vec<usize> = Vec::new();
    last_pred.resize(nb, usize::MAX);
    let mut x = 0;
    while x < nb {
        let blk = &f.blocks[x];
        let mut ts: Vec<BlockId> = Vec::new();
        crate::lower_rt::term_succs(&blk.term, &mut ts);
        let mut q = 0;
        while q < blk.instrs.len() {
            if let Some(t) = crate::lower_rt::instr_side_exit(&blk.instrs[q]) {
                ts.push(t);
            }
            q += 1;
        }
        let mut t = 0;
        while t < ts.len() {
            let tb = ts[t].0 as usize;
            if tb < nb {
                npred[tb] += 1;
                last_pred[tb] = x;
            }
            t += 1;
        }
        x += 1;
    }
    Plan {
        consts,
        skip_def,
        small,
        bs_raw_into,
        unbox_noop,
        raw_pos,
        fused,
        npred,
        last_pred,
    }
}

struct Sel<'a> {
    prog: &'a LowProgram,
    f: &'a SsaFunction,
    target: Target,
    ri: RegInfo,
    locs: LocTable,
    plan: Plan,
    /// Saturating SSA use counts, computed on the first raw-switch query.
    use_counts: Vec<u8>,
    ops: Vec<MachOp>,
    cold: Vec<MachOp>,
    in_cold: bool,
    next_label: u32,
    frame: u32,
    stack_base: u32,
    stack_cursor: u32,
    propagate: u32,
    propagate_used: bool,
    sp_next: u32,
    skipped_safepoints: Vec<u32>,
    save_off: Vec<i32>,
    det: BlockLive,
    cur_b: usize,
    cur_k: usize,
    /// Block laid out right after the current one (`u32::MAX` = none).
    next_block: u32,
    prims: Vec<PrimOp>,
    jump_tables: Vec<JumpTable>,
    /// Inline match-context webs and the frame offset of their `BsMatchState` slots.
    webs: BsWebs,
    web_base: u32,
    /// Per web: the location shared by all its values, which then carries the current bit
    /// offset (the frame `BsMatchState.offset` is only synced around runtime calls).
    web_loc: Vec<Option<PhysLoc>>,
    /// Remaining bits established on this block's only incoming edge.
    bs_bound: Option<(u32, u64)>,
    /// Heap match context established by a successful instruction in this block.
    heap_context: Option<ValId>,
    /// Per program function: can never raise (`compute_nothrow`), so calls to it need no
    /// exception protocol.
    nothrow: &'a [bool],
    /// Leaf block of a leaf fast path whose test block 0 may skip (`u32::MAX` = none): block 0
    /// is only entered from the fast path's failed test (see `emit_entry_fast_return`).
    leaf_skip: u32,
    /// No framed control-flow edge can reach that leaf.
    elide_leaf: bool,
    /// Labels where a cold runtime path (`sel_cold_runtime`) rejoins, with the registers it
    /// restores (see `forward_spill_loads`).
    rejoin: Vec<(u32, u64)>,
    /// True for large cold functions (per `compute_compact_cold`) that prefer compact
    /// out-of-line runtime calls over speculative inline fast paths and cold slow-path stubs.
    compact_cold: bool,
}

fn emit(s: &mut Sel, op: MachOp) {
    if matches!(op, MachOp::Jmp { label } | MachOp::Jcc { label, .. } if label == s.propagate) {
        s.propagate_used = true;
    }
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

/// Register holding `v`, loading it into `scratch` if spilled (or rematerializing if skipped).
fn get(s: &mut Sel, v: ValId, scratch: u8) -> Result<u8, CompileError> {
    if s.plan.skip_def[v.0 as usize] {
        if let Some(bits) = s.plan.consts[v.0 as usize] {
            emit_const_bits(s, scratch, bits);
            return Ok(scratch);
        }
    }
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
        MLoc::Ctx(_) | MLoc::XExtra(_) => Err(err("unexpected ctx location")),
    }
}

/// Copy `v` into register `r`.
fn get_into(s: &mut Sel, v: ValId, r: u8) -> Result<(), CompileError> {
    if s.plan.skip_def[v.0 as usize] {
        if let Some(bits) = s.plan.consts[v.0 as usize] {
            emit_const_bits(s, r, bits);
            return Ok(());
        }
    }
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
        MLoc::Ctx(_) | MLoc::XExtra(_) => Err(err("unexpected ctx location")),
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
        MLoc::Ctx(_) | MLoc::XExtra(_) => Err(err("unexpected ctx location")),
    }
}

/// FP register holding the `F64` value `v`: its own FP register, else `v` loaded (from its
/// spill slot, or moved from a GPR) into the FP scratch register `fscratch`.
fn fget(s: &mut Sel, v: ValId, fscratch: u8) -> Result<u8, CompileError> {
    if s.plan.skip_def[v.0 as usize] {
        if let Some(bits) = s.plan.consts[v.0 as usize] {
            emit_const_bits(s, fscratch, bits);
            return Ok(fscratch);
        }
    }
    match vloc(s, v)? {
        MLoc::Reg(r) if is_fpr(r) => Ok(r),
        MLoc::Reg(r) => {
            emit(s, MachOp::MovRR { dst: fscratch, src: r });
            Ok(fscratch)
        }
        MLoc::Slot(o) => {
            let sp = s.ri.sp;
            emit(
                s,
                MachOp::Load {
                    dst: fscratch,
                    base: sp,
                    off: o,
                },
            );
            Ok(fscratch)
        }
        MLoc::Ctx(_) | MLoc::XExtra(_) => Err(err("unexpected ctx location")),
    }
}

/// FP register an `F64` result should be computed into (its own FP register, or `fscratch`;
/// `fput` then stores it).
fn fdst(s: &Sel, v: ValId, fscratch: u8) -> Result<u8, CompileError> {
    match vloc(s, v)? {
        MLoc::Reg(r) if is_fpr(r) => Ok(r),
        _ => Ok(fscratch),
    }
}

/// Materialize the bit pattern `bits` in register `d` (an FPR goes through `S0`).
fn emit_const_bits(s: &mut Sel, d: u8, bits: u64) {
    if is_fpr(d) {
        let s0 = s.ri.s0;
        emit(s, MachOp::MovRI { dst: s0, imm: bits });
        emit(s, MachOp::MovRR { dst: d, src: s0 });
    } else {
        emit(s, MachOp::MovRI { dst: d, imm: bits });
    }
}

#[derive(Clone, Copy)]
struct MoveRegs {
    sp: u8,
    ctx: u8,
    s0: u8,
    s1: u8,
}

impl MoveRegs {
    fn new(ri: &RegInfo) -> Self {
        Self {
            sp: ri.sp,
            ctx: ri.ctx,
            s0: ri.s0,
            s1: ri.s1,
        }
    }
}

fn emit_move_into(ops: &mut Vec<MachOp>, regs: MoveRegs, src: MLoc, dst: MLoc) {
    let MoveRegs { sp, ctx, s0, s1 } = regs;
    let src_reg = match src {
        MLoc::Reg(r) => r,
        MLoc::Slot(o) => {
            if let MLoc::Reg(d) = dst {
                ops.push(MachOp::Load {
                    dst: d,
                    base: sp,
                    off: o,
                });
                return;
            }
            ops.push(MachOp::Load {
                dst: s0,
                base: sp,
                off: o,
            });
            s0
        }
        MLoc::Ctx(o) => {
            if let MLoc::Reg(d) = dst {
                ops.push(MachOp::Load {
                    dst: d,
                    base: ctx,
                    off: o,
                });
                return;
            }
            ops.push(MachOp::Load {
                dst: s0,
                base: ctx,
                off: o,
            });
            s0
        }
        MLoc::XExtra(o) => {
            // The loaded base doubles as the GPR destination / `S0` (no extra register).
            let r = match dst {
                MLoc::Reg(d) if !is_fpr(d) => d,
                _ => s0,
            };
            ops.push(MachOp::Load {
                dst: r,
                base: ctx,
                off: CTX_OFF_X_EXTRA,
            });
            if let MLoc::Reg(d) = dst {
                ops.push(MachOp::Load {
                    dst: d,
                    base: r,
                    off: o,
                });
                return;
            }
            ops.push(MachOp::Load {
                dst: r,
                base: r,
                off: o,
            });
            r
        }
    };
    match dst {
        MLoc::Reg(d) => {
            if d != src_reg {
                ops.push(MachOp::MovRR {
                    dst: d,
                    src: src_reg,
                });
            }
        }
        MLoc::Slot(o) => ops.push(MachOp::Store {
            src: src_reg,
            base: sp,
            off: o,
        }),
        MLoc::Ctx(o) => ops.push(MachOp::Store {
            src: src_reg,
            base: ctx,
            off: o,
        }),
        MLoc::XExtra(o) => store_x_extra_into(ops, ctx, s1, src_reg, o),
    }
}

/// `[[ctx + CTX_OFF_X_EXTRA] + off] = src` through `S1` (`src` is never `S1`: overflow x
/// register stores are emitted before any parallel-move cycle uses `S1`).
fn store_x_extra(s: &mut Sel, src: u8, off: i32) {
    let s1 = s.ri.s1;
    let ctx = s.ri.ctx;
    if s.in_cold {
        store_x_extra_into(&mut s.cold, ctx, s1, src, off);
    } else {
        store_x_extra_into(&mut s.ops, ctx, s1, src, off);
    }
}

fn store_x_extra_into(ops: &mut Vec<MachOp>, ctx: u8, s1: u8, src: u8, off: i32) {
    ops.push(MachOp::Load {
        dst: s1,
        base: ctx,
        off: CTX_OFF_X_EXTRA,
    });
    ops.push(MachOp::Store { src, base: s1, off });
}

fn is_x_extra(l: MLoc) -> bool {
    matches!(l, MLoc::XExtra(_))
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
fn parallel_move(s: &mut Sel, srcs: &[MLoc], dsts: &[MLoc]) {
    let regs = MoveRegs::new(&s.ri);
    if s.in_cold {
        parallel_move_into(&mut s.cold, regs, srcs, dsts);
    } else {
        parallel_move_into(&mut s.ops, regs, srcs, dsts);
    }
}

fn parallel_move_into(ops: &mut Vec<MachOp>, regs: MoveRegs, srcs_in: &[MLoc], dsts: &[MLoc]) {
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
    // Overflow x registers are never both a source and a destination of one move (they are
    // outgoing arguments or incoming parameters/results only): stores into them go first
    // (`S1` is still free), loads from them last (their destinations are no longer read).
    i = 0;
    while i < n {
        if !done[i] && is_x_extra(dsts[i]) {
            emit_move_into(ops, regs, srcs[i], dsts[i]);
            done[i] = true;
            remaining -= 1;
        }
        i += 1;
    }
    let mut deferred: Vec<usize> = Vec::new();
    i = 0;
    while i < n {
        if !done[i] && is_x_extra(srcs[i]) {
            deferred.push(i);
            done[i] = true;
            remaining -= 1;
        }
        i += 1;
    }
    let tmp = MLoc::Reg(regs.s1);
    // `blockers[j]`: pending moves other than `j` that still read `dsts[j]` (what
    // `is_pending_src` scanned for on every sweep: O(n) per check made wide edges, e.g. EEx
    // blocks with ~90 parameters, cost O(n^2) per sweep).
    let mut blockers: Vec<u32> = Vec::new();
    blockers.resize(n, 0);
    let mut j0 = 0;
    while j0 < n {
        if !done[j0] && is_pending_src(&srcs, &done, dsts[j0], j0) {
            let mut c = 0u32;
            let mut i2 = 0;
            while i2 < n {
                if i2 != j0 && !done[i2] && srcs[i2] == dsts[j0] {
                    c += 1;
                }
                i2 += 1;
            }
            blockers[j0] = c;
        }
        j0 += 1;
    }
    while remaining > 0 {
        let mut progress = true;
        while progress {
            progress = false;
            let mut j = 0;
            while j < n {
                if !done[j] && blockers[j] == 0 {
                    emit_move_into(ops, regs, srcs[j], dsts[j]);
                    done[j] = true;
                    remaining -= 1;
                    progress = true;
                    // `srcs[j]` is no longer read by `j`.
                    let mut t = 0;
                    while t < n {
                        if t != j && !done[t] && dsts[t] == srcs[j] && blockers[t] > 0 {
                            blockers[t] -= 1;
                        }
                        t += 1;
                    }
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
            emit_move_into(ops, regs, victim, tmp);
            let mut r = 0;
            while r < n {
                if !done[r] && srcs[r] == victim {
                    srcs[r] = tmp;
                    // `victim` lost a reader, `tmp` gained one.
                    let mut t = 0;
                    while t < n {
                        if t != r && !done[t] && dsts[t] == victim && blockers[t] > 0 {
                            blockers[t] -= 1;
                        }
                        if t != r && !done[t] && dsts[t] == tmp {
                            blockers[t] += 1;
                        }
                        t += 1;
                    }
                }
                r += 1;
            }
        }
    }
    let mut k = 0;
    while k < deferred.len() {
        let j = deferred[k];
        emit_move_into(ops, regs, srcs[j], dsts[j]);
        k += 1;
    }
}

fn arg_loc(ri: &RegInfo, i: usize) -> Result<MLoc, CompileError> {
    if i < ri.args.len() {
        Ok(MLoc::Reg(ri.args[i]))
    } else if i - ri.args.len() < CTX_X_REG_COUNT {
        Ok(MLoc::Ctx(CTX_OFF_X_REGS + 8 * ((i - ri.args.len()) as i32)))
    } else if i - ri.args.len() < CTX_X_MAX_ARGS {
        Ok(MLoc::XExtra(8 * ((i - ri.args.len() - CTX_X_REG_COUNT) as i32)))
    } else {
        Err(err("too many arguments for the BEAM register ABI"))
    }
}

fn ret_loc(ri: &RegInfo, i: usize) -> Result<MLoc, CompileError> {
    if i < ri.rets.len() {
        Ok(MLoc::Reg(ri.rets[i]))
    } else if i - ri.rets.len() < CTX_X_REG_COUNT {
        Ok(MLoc::Ctx(CTX_OFF_X_REGS + 8 * ((i - ri.rets.len()) as i32)))
    } else if i - ri.rets.len() < CTX_X_MAX_ARGS {
        Ok(MLoc::XExtra(8 * ((i - ri.rets.len() - CTX_X_REG_COUNT) as i32)))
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

/// Move `vals` into `dsts` (a parallel move); constants whose definition was skipped (see
/// `make_plan`) are materialized as immediates into their destinations afterwards.
fn move_vals(s: &mut Sel, vals: &[ValId], dsts: &[MLoc]) -> Result<(), CompileError> {
    let mut ps: Vec<MLoc> = Vec::with_capacity(vals.len());
    let mut pd: Vec<MLoc> = Vec::with_capacity(vals.len());
    let mut cb: Vec<u64> = Vec::new();
    let mut cd: Vec<MLoc> = Vec::new();
    let mut i = 0;
    while i < vals.len() {
        let v = vals[i].0 as usize;
        match s.plan.consts[v] {
            Some(bits) if s.plan.skip_def[v] => {
                cb.push(bits);
                cd.push(dsts[i]);
            }
            _ => {
                ps.push(vloc(s, vals[i])?);
                pd.push(dsts[i]);
            }
        }
        i += 1;
    }
    parallel_move(s, &ps, &pd);
    let s0 = s.ri.s0;
    let sp = s.ri.sp;
    let ctx = s.ri.ctx;
    i = 0;
    while i < cb.len() {
        match cd[i] {
            MLoc::Reg(r) => emit_const_bits(s, r, cb[i]),
            MLoc::Slot(o) => {
                emit(s, MachOp::MovRI { dst: s0, imm: cb[i] });
                emit(s, MachOp::Store { src: s0, base: sp, off: o });
            }
            MLoc::Ctx(o) => {
                emit(s, MachOp::MovRI { dst: s0, imm: cb[i] });
                emit(s, MachOp::Store { src: s0, base: ctx, off: o });
            }
            MLoc::XExtra(o) => {
                emit(s, MachOp::MovRI { dst: s0, imm: cb[i] });
                store_x_extra(s, s0, o);
            }
        }
        i += 1;
    }
    Ok(())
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

/// Returns `true` when the target runtime thunk injects `ctx` from the pinned register
/// (`r15` / `x28`) and the encoder's setup outliner does not require an explicit
/// `MovRR args[0], ctx` at the call site.
fn rt_uses_implicit_ctx(target: Target, sym: RtSym, args: &[RtArg]) -> bool {
    match target {
        Target::LinuxX86_64 => match sym {
            // `encode/native/cold_copies.rs` pools `Yield`/`GcAlloc`/`Raise` and
            // `x64_setup.rs` outlines `Prim` (u32 nargs) when `MovRR args[0], ctx` is present.
            RtSym::Yield | RtSym::GcAlloc | RtSym::BifCmp | RtSym::Raise => false,
            RtSym::Prim => !matches!(args.get(2), Some(RtArg::Imm(n)) if *n <= u32::MAX as u64),
            _ => true,
        },
        Target::LinuxAArch64 | Target::MacOSAArch64 => !matches!(
            sym,
            RtSym::Yield | RtSym::GcAlloc | RtSym::BifCmp | RtSym::Raise | RtSym::Prim
        ),
    }
}

fn call_rt(s: &mut Sel, sym: RtSym, args: &[RtArg], safepoint: u32) -> Result<(), CompileError> {
    if sym == RtSym::ApplyMfa {
        if let [RtArg::Ctx, RtArg::Imm(m), RtArg::Imm(f), RtArg::Imm(a)] = args {
            if (*m & crate::abi::TAG_IMMED2_MASK) == crate::abi::TAG_ATOM
                && (*f & crate::abi::TAG_IMMED2_MASK) == crate::abi::TAG_ATOM
            {
                let mid = *m >> crate::abi::IMMED2_SHIFT;
                let fid = *f >> crate::abi::IMMED2_SHIFT;
                if mid <= 0xFFFF && fid <= 0xFFFF && *a <= 0xFFFF {
                    let packed = mid | (fid << 16) | (*a << 32);
                    emit(
                        s,
                        MachOp::MovRI {
                            dst: s.ri.args[1],
                            imm: packed,
                        },
                    );
                    emit(
                        s,
                        MachOp::CallFunc {
                            func: crate::abi_names::native_thunk::NativeThunk::ApplyMfaPacked
                                .func_id(),
                            safepoint,
                        },
                    );
                    return Ok(());
                }
            }
        }
    }
    let skip_ctx = rt_uses_implicit_ctx(s.target, sym, args);
    prepare_rt_args_inner(s, args, skip_ctx)?;
    emit(s, MachOp::CallRt { sym, safepoint });
    Ok(())
}

fn prepare_rt_args_inner(s: &mut Sel, args: &[RtArg], skip_ctx: bool) -> Result<(), CompileError> {
    let ri = s.ri;
    if args.len() > ri.args.len() {
        return Err(err("too many runtime helper arguments"));
    }
    const MAX_ARGS: usize = if X86_ARGS.len() > A64_ARGS.len() { X86_ARGS.len() } else { A64_ARGS.len() };
    let mut srcs = [MLoc::Reg(0); MAX_ARGS];
    let mut dsts = [MLoc::Reg(0); MAX_ARGS];
    let mut n = 0;
    for (i, arg) in args.iter().enumerate() {
        if let RtArg::Val(v) = *arg {
            if !(s.plan.skip_def[v.0 as usize] && s.plan.consts[v.0 as usize].is_some()) {
                srcs[n] = vloc(s, v)?;
                dsts[n] = MLoc::Reg(ri.args[i]);
                n += 1;
            }
        }
    }
    parallel_move(s, &srcs[..n], &dsts[..n]);
    let mut i = 0;
    while i < args.len() {
        match args[i] {
            RtArg::Val(v) if s.plan.skip_def[v.0 as usize] => {
                if let Some(x) = s.plan.consts[v.0 as usize] {
                    emit(
                        s,
                        MachOp::MovRI {
                            dst: ri.args[i],
                            imm: x,
                        },
                    );
                }
            }
            RtArg::Imm(x) => emit(
                s,
                MachOp::MovRI {
                    dst: ri.args[i],
                    imm: x,
                },
            ),
            RtArg::Ctx => {
                if !(skip_ctx && i == 0) {
                    emit(
                        s,
                        MachOp::MovRR {
                            dst: ri.args[i],
                            src: ri.ctx,
                        },
                    );
                }
            }
            RtArg::Sym(r) => emit(
                s,
                MachOp::LeaSym {
                    dst: ri.args[i],
                    sym: r,
                },
            ),
            RtArg::Desc(l) => emit(
                s,
                MachOp::PrimDesc {
                    dst: ri.args[i],
                    local: l,
                },
            ),
            RtArg::FrameAddr(off) => emit(
                s,
                MachOp::Lea {
                    dst: ri.args[i],
                    base: ri.sp,
                    off,
                },
            ),
            RtArg::XReg(x) => emit(
                s,
                MachOp::Load {
                    dst: ri.args[i],
                    base: ri.ctx,
                    off: CTX_OFF_X_REGS + 8 * (x as i32),
                },
            ),
            RtArg::Reg(r) => emit(
                s,
                MachOp::MovRR {
                    dst: ri.args[i],
                    src: r,
                },
            ),
            RtArg::Val(_) => {}
        }
        i += 1;
    }
    Ok(())
}

/// Registers holding values live across the current (cold) safepoint,
/// sorted by frame save-slot offset so cold-copy pooling and AArch64 `stp`/`ldp`
/// pairing see canonical, adjacent slot order.
fn cold_live_regs(s: &Sel) -> Vec<u8> {
    let across = across_set(s.f, &s.det, s.cur_b, s.cur_k);
    let mut regs = Vec::new();
    let mut i = 0;
    while i < across.len() {
        if let Some(PhysLoc::Reg(r)) = s.locs[across[i].0 as usize] {
            regs.push(r);
        }
        i += 1;
    }
    // Insertion sort by `save_off[r]` (tiny vector, Aeneas-subset friendly).
    let mut a = 1;
    while a < regs.len() {
        let key = regs[a];
        let key_off = s.save_off[key as usize];
        let mut b = a;
        while b > 0 && s.save_off[regs[b - 1] as usize] > key_off {
            regs[b] = regs[b - 1];
            b -= 1;
        }
        regs[b] = key;
        a += 1;
    }
    regs
}

/// Registers holding values live across a `BifCmp` call that `beamrt_bif_cmp_thunk`
/// does not preserve: only its 4 argument registers and C return register.
/// All other allocatable GP and FP registers are preserved by the thunk.
fn cold_live_bif_cmp_regs(s: &Sel) -> Vec<u8> {
    let clobbered = [
        s.ri.args[0],
        s.ri.args[1],
        s.ri.args[2],
        s.ri.args[3],
        s.ri.cret,
    ];
    let all = cold_live_regs(s);
    let mut regs = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let r = all[i];
        if r == clobbered[0]
            || r == clobbered[1]
            || r == clobbered[2]
            || r == clobbered[3]
            || r == clobbered[4]
        {
            regs.push(r);
        }
        i += 1;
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

fn regs_contains(regs: &[u8], r: u8) -> bool {
    let mut i = 0;
    while i < regs.len() {
        if regs[i] == r {
            return true;
        }
        i += 1;
    }
    false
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

/// After a call: branch on a raised exception (`THE_NON_VALUE` in `nonvalue_reg`, or a non-zero
/// `ctx.exc_class` for unboxed callees) to the handler, or propagate to our caller.
fn exc_check(s: &mut Sel, nonvalue_reg: Option<u8>, exc: Option<BlockId>) {
    let target = exc_target(s, exc);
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
    if bs_test_ctx(&s.webs, ins).0 != u32::MAX {
        if let SsaInstr::Prim { op, args, .. } = ins {
            return bs_emit_test(s, op, args[0]);
        }
    }
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    if let SsaInstr::Prim {
        op: PrimOp::FloatCmp(c),
        args,
        ..
    } = ins
    {
        require(
            args.len() == 2
                && vtype(s, args[0]) == ValType::F64
                && vtype(s, args[1]) == ValType::F64
                && (*c == CmpOp::Lt || *c == CmpOp::Ge),
            "FloatCmp type mismatch",
        )?;
        let fs0 = s.ri.fs0;
        let fs1 = s.ri.fs1;
        let ra = fget(s, args[0], fs0)?;
        let rb = fget(s, args[1], fs1)?;
        emit(s, MachOp::FloatCmp { a: ra, b: rb });
        return Ok(if *c == CmpOp::Lt { Cond::Ult } else { Cond::Uge });
    }
    let (lt, lhs, rhs) = match ins {
        SsaInstr::CmpEq { lhs, rhs, .. } => (false, *lhs, *rhs),
        SsaInstr::CmpLt { lhs, rhs, .. } => (true, *lhs, *rhs),
        SsaInstr::Prim {
            op: PrimOp::Cmp(c),
            args,
            ..
        } => {
            // Pure `=:=` / `=/=` against an immediate (fused into a branch).
            let r = match folded_operand(s.f, &s.plan.consts, ins) {
                Some((other, imm)) => {
                    let r = get(s, other, s1)?;
                    emit(s, MachOp::CmpRI { a: r, imm });
                    r
                }
                None => return Err(err("internal: impure fused equality")),
            };
            let _ = (r, args);
            return Ok(if *c == CmpOp::NeExact {
                Cond::Ne
            } else {
                Cond::Eq
            });
        }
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
    let (lhs, rhs, ge) = match ins {
        SsaInstr::CmpLt { lhs, rhs, .. } => (*lhs, *rhs, false),
        SsaInstr::Prim {
            op: PrimOp::Cmp(CmpOp::Lt),
            args,
            ..
        } => (args[0], args[1], false),
        SsaInstr::Prim {
            op: PrimOp::Cmp(CmpOp::Ge),
            args,
            ..
        } => (args[0], args[1], true),
        _ => return Err(err("internal: not an ordering comparison")),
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
    let regs = cold_live_bif_cmp_regs(s);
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
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2, RtArg::Imm(0)], sp)?;
    // Compare before restoring (a restored register may alias the C return register);
    // loads leave the flags intact.
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit_restores(s, &regs);
    emit(s, MachOp::Jmp { label: lflags });
    s.in_cold = false;
    Ok(if ge { Cond::Ge } else { Cond::Lt })
}

/// Save `regs`, invoke `call_rt`, preserve `cret` into `s0` if `cret` is in `regs`,
/// restore `regs`, and return the register holding the call result.
fn call_rt_preserving(
    s: &mut Sel,
    sym: RtSym,
    args: &[RtArg],
    sp: u32,
    regs: &[u8],
) -> Result<u8, CompileError> {
    emit_saves(s, regs);
    call_rt(s, sym, args, sp)?;
    let cret = s.ri.cret;
    let res_reg = if regs_contains(regs, cret) {
        let s0 = s.ri.s0;
        emit(s, MachOp::MovRR { dst: s0, src: cret });
        s0
    } else {
        cret
    };
    emit_restores(s, regs);
    Ok(res_reg)
}

/// Emit a compact inline `BifCmp` call (saving `regs` beforehand) and compare its return
/// value against 0; caller emits any `SetCC` and `emit_restores(s, regs)`.
fn call_bif_cmp_compact(
    s: &mut Sel,
    lhs: ValId,
    rhs: ValId,
    mode: TermCmp,
    regs: &[u8],
) -> Result<(), CompileError> {
    let sp = next_safepoint(s);
    let a1 = rt_val(s, lhs);
    let a2 = rt_val(s, rhs);
    let exact = if mode == TermCmp::Exact { 1 } else { 0 };
    emit_saves(s, regs);
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2, RtArg::Imm(exact)], sp)?;
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: 0 });
    Ok(())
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
    if s.compact_cold && overflow.is_none() {
        let sym = match op {
            AluOp::Add => RtSym::BifAdd,
            AluOp::Sub => RtSym::BifSub,
            _ => RtSym::BifMul,
        };
        let sp = next_safepoint(s);
        let regs = cold_live_regs(s);
        let a1 = rt_val(s, lhs);
        let a2 = rt_val(s, rhs);
        let res_reg = call_rt_preserving(s, sym, &[RtArg::Ctx, a1, a2], sp, &regs)?;
        exc_check(s, Some(res_reg), None);
        return put(s, dst, res_reg);
    }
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
        let res_reg = if regs_contains(&regs, cret) {
            emit(s, MachOp::MovRR { dst: s0, src: cret });
            s0
        } else {
            cret
        };
        emit_restores(s, &regs);
        exc_check(s, Some(res_reg), None);
        put(s, dst, res_reg)?;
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
    let lloc = vloc(s, lhs)?;
    match folded {
        Some((_, imm)) => {
            // Unchecked `x +/- imm` into another register: one three-address `lea` (x86-64)
            // / `add|sub #imm` (AArch64) instead of `mov` + ALU op.
            let lea_off = match op {
                AluOp::Add => Some(imm),
                AluOp::Sub => {
                    if imm == i32::MIN {
                        None
                    } else {
                        Some(-imm)
                    }
                }
                _ => None,
            };
            if let (None, Some(off), MLoc::Reg(d), MLoc::Reg(l)) = (overflow, lea_off, dloc, lloc) {
                if d != l && (off > -4096 && off < 4096) {
                    emit(s, MachOp::Lea { dst: d, base: l, off });
                    return Ok(());
                }
            }
            if let MLoc::Reg(d) = dloc {
                work = d;
            }
            get_into(s, lhs, work)?;
            emit(s, MachOp::AluRI { op, dst: work, imm });
        }
        None => {
            let rloc = vloc(s, rhs)?;
            // Commutative `Add` whose destination shares the register of `rhs` (dead after this
            // instruction, also on the overflow exit, or the allocation would be rejected):
            // `dst += lhs` in place.
            let in_place_rhs = match (op, dloc) {
                (AluOp::Add, MLoc::Reg(d)) => rloc == MLoc::Reg(d) && lhs != rhs,
                _ => false,
            };
            if in_place_rhs {
                if let MLoc::Reg(d) = dloc {
                    let lb = get(s, lhs, s0)?;
                    emit(s, MachOp::AluRR { op, dst: d, src: lb });
                    if let Some(bb) = overflow {
                        emit(s, MachOp::Jcc { cond: Cond::Ovf, label: bb.0 });
                    }
                    return Ok(());
                }
            }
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
            let l = fail.0;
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
    let folded = if lt {
        match folded_operand(s.f, &s.plan.consts, ins) {
            Some((_, imm)) => Some(imm),
            None => None,
        }
    } else {
        None
    };
    let mode = if lt { TermCmp::Lt } else { TermCmp::Exact };
    sel_term_cmp(s, mode, false, dst, lhs, rhs, folded)
}

/// Term comparison kinds with an inline fast path and a `beamrt_bif_cmp` slow path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TermCmp {
    /// `=:=`
    Exact,
    /// `==` (numeric equality across integers and floats)
    Arith,
    /// `<` in standard term order
    Lt,
}

/// Route equality checks to the caller's labels before materializing a result.
/// Pairs that require a structural or numeric comparison reach the slow label.
fn equality_tests(
    s: &mut Sel, mode: TermCmp, lhs: ValId, rhs: ValId, ltrue: u32, lfalse: u32, lslow: u32,
) -> Result<(), CompileError> {
    let (s0, s1) = (s.ri.s0, s.ri.s1);
    get_into(s, lhs, s1)?;
    get_into(s, rhs, s0)?;
    emit(s, MachOp::CmpRR { a: s1, b: s0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: ltrue });
    if mode == TermCmp::Exact {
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
            MachOp::Jcc { cond: Cond::Ne, label: lfalse },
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
    } else {
        // `==`: two distinct smalls are unequal; anything else may be a float/bignum.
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
                cond: Cond::Eq,
                label: lfalse,
            },
        );
    }
    emit(s, MachOp::Jmp { label: lslow });
    Ok(())
}

/// `dst = (lhs <mode> rhs) xor negate` for Terms. `folded` is an immediate small `rhs` (Lt only).
/// The slow path is a cold safepoint: `beamrt_bif_cmp(ctx, a, b, exact) -> i64`.
fn sel_term_cmp(
    s: &mut Sel,
    mode: TermCmp,
    negate: bool,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
    folded: Option<i32>,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let cret = s.ri.cret;
    if s.compact_cold {
        let regs = cold_live_bif_cmp_regs(s);
        call_bif_cmp_compact(s, lhs, rhs, mode, &regs)?;
        let cond = match (mode, negate) {
            (TermCmp::Lt, false) => Cond::Lt,
            (TermCmp::Lt, true) => Cond::Ge,
            (_, false) => Cond::Eq,
            (_, true) => Cond::Ne,
        };
        emit(s, MachOp::SetCC { cond, dst: s0 });
        emit_restores(s, &regs);
        return finish_bool(s, dst, s0);
    }
    let lbool = new_label(s);
    let lslow = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_bif_cmp_regs(s);
    let a1 = rt_val(s, lhs);
    let a2 = rt_val(s, rhs);
    let exact = if mode == TermCmp::Exact { 1 } else { 0 };
    if mode == TermCmp::Lt {
        match folded {
            Some(imm) => {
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
        if negate {
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Xor,
                    dst: s0,
                    imm: 1,
                },
            );
        }
        finish_bool(s, dst, s0)?;
        s.in_cold = true;
        emit(s, MachOp::Label(lslow));
        emit_saves(s, &regs);
        call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2, RtArg::Imm(0)], sp)?;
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
        equality_tests(s, mode, lhs, rhs, ltrue, lfalse, lslow)?;
        emit(s, MachOp::Label(ltrue));
        emit(s, MachOp::MovRI { dst: s0, imm: 1 });
        emit(s, MachOp::Jmp { label: lbool });
        emit(s, MachOp::Label(lfalse));
        emit(s, MachOp::MovRI { dst: s0, imm: 0 });
        emit(s, MachOp::Label(lbool));
        if negate {
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Xor,
                    dst: s0,
                    imm: 1,
                },
            );
        }
        finish_bool(s, dst, s0)?;
        s.in_cold = true;
        emit(s, MachOp::Label(lslow));
        emit_saves(s, &regs);
        call_rt(
            s,
            RtSym::BifCmp,
            &[RtArg::Ctx, a1, a2, RtArg::Imm(exact)],
            sp,
        )?;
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

// ---------------------------------------------------------------------------------------------
// Dynamic calls, closures, literals, primitives, switches.
// ---------------------------------------------------------------------------------------------

/// Store call arguments into `ctx.x_regs[0..n]` (dynamic-call / runtime-helper convention).
fn store_xargs(s: &mut Sel, args: &[ValId]) -> Result<(), CompileError> {
    require(
        args.len() <= CTX_X_MAX_ARGS,
        "dynamic call arity exceeds the x register file",
    )?;
    let s0 = s.ri.s0;
    let ctx = s.ri.ctx;
    let mut i = 0;
    while i < args.len() {
        let r = get(s, args[i], s0)?;
        if i < CTX_X_REG_COUNT {
            emit(
                s,
                MachOp::Store {
                    src: r,
                    base: ctx,
                    off: CTX_OFF_X_REGS + 8 * (i as i32),
                },
            );
        } else {
            store_x_extra(s, r, 8 * ((i - CTX_X_REG_COUNT) as i32));
        }
        i += 1;
    }
    Ok(())
}

fn exc_target(s: &Sel, exc: Option<BlockId>) -> u32 {
    match exc {
        Some(bb) => bb.0,
        None => s.propagate,
    }
}

/// Dynamic call: arguments go to `x_regs`, the runtime `resolver` returns the address of an
/// x-entry (`0` = exception pending), which is then called with the BEAM ABI.
/// Two safepoints: the resolver call and the indirect call.
fn sel_dyn_call(
    s: &mut Sel,
    resolver: RtSym,
    rt_args: &[RtArg],
    args: &[ValId],
    exc: Option<BlockId>,
    dst: ValId,
) -> Result<(), CompileError> {
    require(
        vtype(s, dst) == ValType::Term && all_type(s, args, ValType::Term),
        "dynamic call operands must be Term",
    )?;
    store_xargs(s, args)?;
    let sp1 = next_safepoint(s);
    call_rt(s, resolver, rt_args, sp1)?;
    let cret = s.ri.cret;
    let target = exc_target(s, exc);
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: target,
        },
    );
    let sp2 = next_safepoint(s);
    emit(
        s,
        MachOp::CallInd {
            reg: cret,
            safepoint: sp2,
        },
    );
    let r0 = s.ri.rets[0];
    exc_check(s, Some(r0), exc);
    put(s, dst, r0)
}

/// Dynamic tail call: resolve, tear down the frame, jump to the x-entry.
fn sel_dyn_tail(
    s: &mut Sel,
    resolver: RtSym,
    rt_args: &[RtArg],
    args: &[ValId],
) -> Result<(), CompileError> {
    require(
        all_type(s, args, ValType::Term),
        "dynamic tail call operands must be Term",
    )?;
    require(
        s.f.ret_types.len() == 1 && s.f.ret_types[0] == ValType::Term,
        "dynamic tail call from non-Term function",
    )?;
    store_xargs(s, args)?;
    let sp = next_safepoint(s);
    call_rt(s, resolver, rt_args, sp)?;
    let cret = s.ri.cret;
    let p = s.propagate;
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: p,
        },
    );
    let frame = s.frame;
    emit(s, MachOp::FrameExit { frame });
    emit(s, MachOp::TailJmpInd { reg: cret });
    Ok(())
}

fn sel_const_literal(s: &mut Sel, dst: ValId, lit: u32) -> Result<(), CompileError> {
    require(vtype(s, dst) == ValType::Term, "ConstLiteral into non-Term")?;
    require(
        (lit as usize) < s.prog.literals.len(),
        "literal index out of range",
    )?;
    let imm = match &s.prog.literals[lit as usize] {
        LitNode::Small(v) => match encode_small(*v) {
            Some(b) => Some(b),
            None => return Err(err("literal small out of range")),
        },
        LitNode::Atom(a) => Some(encode_atom(*a)),
        LitNode::Nil => Some(TERM_NIL),
        _ => None,
    };
    match imm {
        Some(bits) => sel_const(s, dst, bits),
        None => {
            let s0 = s.ri.s0;
            let d = dst_reg(s, dst, s0)?;
            emit(
                s,
                MachOp::LeaSym {
                    dst: d,
                    sym: SymRef::Literal(lit),
                },
            );
            put(s, dst, d)
        }
    }
}

fn sel_make_fun(
    s: &mut Sel,
    dst: ValId,
    callee: FuncId,
    free: &[ValId],
) -> Result<(), CompileError> {
    let ci = callee.0 as usize;
    require(ci < s.prog.functions.len(), "MakeFun of unknown function")?;
    let total = s.prog.functions[ci].ssa.param_types.len();
    require(
        total >= free.len() && total < CTX_X_MAX_ARGS,
        "MakeFun arity mismatch",
    )?;
    require(
        vtype(s, dst) == ValType::Term && all_type(s, free, ValType::Term),
        "MakeFun operands must be Term",
    )?;
    store_xargs(s, free)?;
    let sp = next_safepoint(s);
    call_rt(
        s,
        RtSym::MakeFun,
        &[
            RtArg::Ctx,
            RtArg::Sym(SymRef::XEntry(callee.0)),
            RtArg::Imm((total - free.len()) as u64),
            RtArg::Imm(free.len() as u64),
        ],
        sp,
    )?;
    let cret = s.ri.cret;
    // `beamrt_make_fun` always returns a freshly boxed closure and never raises.
    put(s, dst, cret)
}

/// Generic primitive: operands in `x_regs`, `beamrt_prim(ctx, desc, nargs)`.
/// Bool-result tests return the boolean; other ops return 1 on success (results in
/// `x_regs[0..]`) or 0 on failure (exception pending -> `fail` or propagate).
fn sel_prim_generic(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    store_xargs(s, args)?;
    let nargs = hot_path::prim_nargs(s, op, args.len(), fail);
    sel_prim_staged(s, dsts, op, nargs, fail)
}

fn sel_prim_staged(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    nargs: u64,
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(dsts.len() <= CTX_X_REG_COUNT, "primitive result count exceeds the x register file")?;
    let local = register_primitive(s, op);
    let sp = next_safepoint(s);
    call_rt(
        s,
        RtSym::Prim,
        &[
            RtArg::Ctx,
            RtArg::Desc(local),
            RtArg::Imm(nargs),
        ],
        sp,
    )?;
    let cret = s.ri.cret;
    if dsts.len() == 1 && vtype(s, dsts[0]) == ValType::Bool {
        return put(s, dsts[0], cret);
    }
    let target = exc_target(s, fail);
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: target,
        },
    );
    let s0 = s.ri.s0;
    let ctx = s.ri.ctx;
    let mut i = 0;
    while i < dsts.len() {
        let d = dst_reg(s, dsts[i], s0)?;
        emit(
            s,
            MachOp::Load {
                dst: d,
                base: ctx,
                off: CTX_OFF_X_REGS + 8 * (i as i32),
            },
        );
        put(s, dsts[i], d)?;
        i += 1;
    }
    Ok(())
}

fn sel_prim_branch_staged(
    s: &mut Sel,
    op: &PrimOp,
    nargs: u64,
    yes: u32,
    no: u32,
) -> Result<(), CompileError> {
    let local = register_primitive(s, op);
    let sp = next_safepoint(s);
    call_rt(
        s,
        RtSym::Prim,
        &[RtArg::Ctx, RtArg::Desc(local), RtArg::Imm(nargs)],
        sp,
    )?;
    let cret = s.ri.cret;
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: yes });
    emit(s, MachOp::Jmp { label: no });
    Ok(())
}

fn emit_prim_branch_slow(
    s: &mut Sel,
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
    slow: u32,
    yes: u32,
    no: u32,
) -> Result<(), CompileError> {
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    store_xargs(s, args)?;
    let nargs = hot_path::prim_nargs(s, op, args.len(), fail);
    sel_prim_branch_staged(s, op, nargs, yes, no)?;
    s.in_cold = was_cold;
    Ok(())
}

fn branch_cond(s: &mut Sel, cond: Cond, yes: u32, no: u32, next: u32) {
    if next == yes {
        emit(s, MachOp::Jcc { cond: negate_cond(cond), label: no });
    } else {
        emit(s, MachOp::Jcc { cond, label: yes });
        if next != no {
            emit(s, MachOp::Jmp { label: no });
        }
    }
}

/// `FloatBox`: bump-allocates `[make_header(HDR_FLOAT, 1), bits]` in the words reserved by the
/// preceding `HeapCheck` (`lower_rt::alloc_words`). No runtime call.
fn sel_float_box(s: &mut Sel, dsts: &[ValId], args: &[ValId]) -> Result<(), CompileError> {
    require(
        dsts.len() == 1
            && args.len() == 1
            && vtype(s, args[0]) == ValType::F64
            && vtype(s, dsts[0]) == ValType::Term,
        "FloatBox type mismatch",
    )?;
    let s0 = s.ri.s0;
    let heap = s.ri.heap;
    // The payload goes straight from its FP register (or GPR / spill reload) to the heap.
    let fs0 = s.ri.fs0;
    let r = fget(s, args[0], fs0)?;
    emit(
        s,
        MachOp::Store {
            src: r,
            base: heap,
            off: 8,
        },
    );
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
    let d = dst_reg(s, dsts[0], s0)?;
    emit(
        s,
        MachOp::Lea {
            dst: d,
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
    put(s, dsts[0], d)
}

/// `FloatUnbox`: inline boxed-float check (primary tag, header subtag exactly as
/// `beamrt`'s `Eterm::is_float`) and load of the bits. Anything else takes a cold call of the
/// generic primitive, which raises `badarith` (`fail` edge, or propagated).
fn sel_float_unbox(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(
        dsts.len() == 1
            && args.len() == 1
            && vtype(s, args[0]) == ValType::Term
            && vtype(s, dsts[0]) == ValType::F64,
        "FloatUnbox type mismatch",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let lslow = new_label(s);
    let ldone = new_label(s);
    let r = get(s, args[0], s1)?;
    emit(s, MachOp::MovRR { dst: s0, src: r });
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: s0,
            imm: 3,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: s0,
            imm: TAG_PRIMARY_BOXED as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: lslow,
        },
    );
    emit(
        s,
        MachOp::Load {
            dst: s0,
            base: r,
            off: -(TAG_PRIMARY_BOXED as i32),
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: s0,
            imm: HDR_SUBTAG_MASK as i32,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: s0,
            imm: HDR_FLOAT as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: lslow,
        },
    );
    // The payload is loaded straight into its FP register (`[ptr + 6]`, 8-byte aligned).
    let fs0 = s.ri.fs0;
    let d = fdst(s, dsts[0], fs0)?;
    emit(
        s,
        MachOp::Load {
            dst: d,
            base: r,
            off: 8 - (TAG_PRIMARY_BOXED as i32),
        },
    );
    put(s, dsts[0], d)?;
    emit(s, MachOp::Label(ldone));
    // Cold: `beamrt_prim` on the operand (raises `badarith` for a non-float).
    let sp = next_safepoint(s);
    let regs = cold_live_regs(s);
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    store_xargs(s, args)?;
    let local = s.prims.len() as u32;
    s.prims.push(op.clone());
    call_rt(
        s,
        RtSym::Prim,
        &[RtArg::Ctx, RtArg::Desc(local), RtArg::Imm(1)],
        sp,
    )?;
    let cret = s.ri.cret;
    emit(s, MachOp::MovRR { dst: s0, src: cret });
    emit_restores(s, &regs);
    let target = exc_target(s, fail);
    emit(s, MachOp::CmpRI { a: s0, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: target,
        },
    );
    let ctx = s.ri.ctx;
    emit(
        s,
        MachOp::Load {
            dst: s0,
            base: ctx,
            off: CTX_OFF_X_REGS,
        },
    );
    put(s, dsts[0], s0)?;
    emit(s, MachOp::Jmp { label: ldone });
    s.in_cold = false;
    Ok(())
}

/// IEEE-754 bits of `1.0` (cold `badarith` raise: `non_finite * 1.0` is non-finite).
const F64_ONE_BITS: u64 = 0x3FF0_0000_0000_0000;

/// Branch to `lslow` when the double in FP register `d` is not finite (`±Inf` or any NaN).
/// `d - d` is `+0.0` for every finite double (`±0.0`, subnormals and `±DBL_MAX` included)
/// and NaN for `±Inf` / NaN, so the unordered self-compare of the difference (`ucomisd` +
/// `jp` / `fcmp` + `b.vs`) catches exactly the non-finite values without any GPR round trip.
/// Clobbers `fs1` (`d` is never `fs1`).
fn jump_if_not_finite(s: &mut Sel, d: u8, lslow: u32) {
    let fs1 = s.ri.fs1;
    emit(
        s,
        MachOp::FloatBin {
            op: FloatBin::Sub,
            dst: fs1,
            lhs: d,
            rhs: d,
        },
    );
    emit(s, MachOp::FloatCmp { a: fs1, b: fs1 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Unord,
            label: lslow,
        },
    );
}

/// `FloatArith`: hardware scalar double arithmetic (`MachOp::FloatBin` / `FloatSqrt` /
/// `FloatNeg`) on FP registers, then an inline finiteness check. A non-finite result (OTP:
/// `badarith` on division by zero, overflow to infinity and NaN, e.g. `sqrt` of a negative
/// number) takes a cold path that raises `badarith` through the generic primitive
/// (`FloatArith(Mul)` of the result and `1.0`, non-finite again) and goes to `fail` or
/// propagates: it never rejoins, so no live register is clobbered on the live path. `Neg`
/// flips the sign bit and cannot fail.
fn sel_float_arith(
    s: &mut Sel,
    dsts: &[ValId],
    fop: FloatOp,
    args: &[ValId],
    fail: Option<BlockId>,
    check: bool,
) -> Result<(), CompileError> {
    let unary = match fop {
        FloatOp::Neg | FloatOp::Sqrt => true,
        _ => false,
    };
    let nargs = if unary { 1 } else { 2 };
    require(
        dsts.len() == 1
            && args.len() == nargs
            && all_type(s, args, ValType::F64)
            && vtype(s, dsts[0]) == ValType::F64,
        "FloatArith type mismatch",
    )?;
    let s0 = s.ri.s0;
    let fs0 = s.ri.fs0;
    let fs1 = s.ri.fs1;
    let bin = match fop {
        FloatOp::Add => FloatBin::Add,
        FloatOp::Sub => FloatBin::Sub,
        FloatOp::Mul => FloatBin::Mul,
        FloatOp::Div => FloatBin::Div,
        FloatOp::Neg => {
            let x = fget(s, args[0], fs0)?;
            let d = fdst(s, dsts[0], fs0)?;
            emit(s, MachOp::FloatNeg { dst: d, src: x });
            return put(s, dsts[0], d);
        }
        FloatOp::Sqrt => FloatBin::Add,
    };
    let a = fget(s, args[0], fs0)?;
    let mut d = fdst(s, dsts[0], fs0)?;
    if unary {
        emit(s, MachOp::FloatSqrt { dst: d, src: a });
    } else {
        let b = fget(s, args[1], fs1)?;
        let commutes = bin == FloatBin::Add || bin == FloatBin::Mul;
        if d == b && d != a && !commutes {
            // Two-address x86 form `d = a; d op= b` would clobber `b`: compute in `fs0`
            // (`b` is `d`'s own register here, never `fs0`).
            d = fs0;
        }
        emit(
            s,
            MachOp::FloatBin {
                op: bin,
                dst: d,
                lhs: a,
                rhs: b,
            },
        );
    }
    if !check {
        // `FloatArithUnchecked`: a later check of the block catches a non-finite result.
        return put(s, dsts[0], d);
    }
    let lslow = new_label(s);
    jump_if_not_finite(s, d, lslow);
    put(s, dsts[0], d)?;
    // Cold: raise `badarith` (never returns normally), then `fail` / propagate.
    let sp = next_safepoint(s);
    let regs = cold_live_regs(s);
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    let ctx = s.ri.ctx;
    emit(
        s,
        MachOp::Store {
            src: d,
            base: ctx,
            off: CTX_OFF_X_REGS,
        },
    );
    emit(
        s,
        MachOp::MovRI {
            dst: s0,
            imm: F64_ONE_BITS,
        },
    );
    emit(
        s,
        MachOp::Store {
            src: s0,
            base: ctx,
            off: CTX_OFF_X_REGS + 8,
        },
    );
    let local = s.prims.len() as u32;
    s.prims.push(PrimOp::FloatArith(FloatOp::Mul));
    call_rt(
        s,
        RtSym::Prim,
        &[RtArg::Ctx, RtArg::Desc(local), RtArg::Imm(2)],
        sp,
    )?;
    emit_restores(s, &regs);
    let target = exc_target(s, fail);
    emit(s, MachOp::Jmp { label: target });
    s.in_cold = false;
    Ok(())
}

/// `dst = (x & mask) == val` test of the Term in `x` through `t`; jumps to `lslow` otherwise.
fn tag_check(s: &mut Sel, x: u8, t: u8, mask: i32, val: i32, lslow: u32) {
    emit(s, MachOp::MovRR { dst: t, src: x });
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: t,
            imm: mask,
        },
    );
    emit(s, MachOp::CmpRI { a: t, imm: val });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: lslow,
        },
    );
}

/// Boxed term in `x` whose header subtag is `subtag` (else `lslow`); clobbers `t`.
fn boxed_subtag_check(s: &mut Sel, x: u8, t: u8, subtag: u64, lslow: u32) {
    tag_check(s, x, t, 3, TAG_PRIMARY_BOXED as i32, lslow);
    emit(
        s,
        MachOp::Load {
            dst: t,
            base: x,
            off: -(TAG_PRIMARY_BOXED as i32),
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: t,
            imm: HDR_SUBTAG_MASK as i32,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: t,
            imm: subtag as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: lslow,
        },
    );
}

/// `FloatFromTerm` (`fconv`): small integer (`IntToFloat` of the untagged value, exact OTP
/// rounding) or boxed float (load of its bits) inline; a bignum or a non-number takes a cold
/// call of the generic primitive (conversion, or `badarith` to `fail` / propagated).
fn sel_float_from_term(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(
        dsts.len() == 1
            && args.len() == 1
            && vtype(s, args[0]) == ValType::Term
            && vtype(s, dsts[0]) == ValType::F64,
        "FloatFromTerm type mismatch",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let lfloat = new_label(s);
    let ljoin = new_label(s);
    let lslow = new_label(s);
    let ldone = new_label(s);
    let r = get(s, args[0], s1)?;
    let fs0 = s.ri.fs0;
    let d = fdst(s, dsts[0], fs0)?;
    // Small integer: `(r >> 4)` converted into the FP destination.
    tag_check(s, r, s0, 0xF, 0xF, lfloat);
    emit(s, MachOp::MovRR { dst: s0, src: r });
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Sar,
            dst: s0,
            amt: 4,
        },
    );
    emit(s, MachOp::IntToFloat { dst: d, src: s0 });
    emit(s, MachOp::Jmp { label: ljoin });
    // Boxed float: its IEEE-754 bits.
    emit(s, MachOp::Label(lfloat));
    boxed_subtag_check(s, r, s0, HDR_FLOAT, lslow);
    emit(
        s,
        MachOp::Load {
            dst: d,
            base: r,
            off: 8 - (TAG_PRIMARY_BOXED as i32),
        },
    );
    emit(s, MachOp::Label(ljoin));
    put(s, dsts[0], d)?;
    emit(s, MachOp::Label(ldone));
    // Cold: `beamrt_prim` (bignum conversion, or `badarith` for a non-number).
    let sp = next_safepoint(s);
    let regs = cold_live_regs(s);
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    store_xargs(s, args)?;
    let local = s.prims.len() as u32;
    s.prims.push(op.clone());
    call_rt(
        s,
        RtSym::Prim,
        &[RtArg::Ctx, RtArg::Desc(local), RtArg::Imm(1)],
        sp,
    )?;
    let cret = s.ri.cret;
    emit(s, MachOp::MovRR { dst: s0, src: cret });
    emit_restores(s, &regs);
    let target = exc_target(s, fail);
    emit(s, MachOp::CmpRI { a: s0, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: target,
        },
    );
    let ctx = s.ri.ctx;
    emit(
        s,
        MachOp::Load {
            dst: s0,
            base: ctx,
            off: CTX_OFF_X_REGS,
        },
    );
    put(s, dsts[0], s0)?;
    emit(s, MachOp::Jmp { label: ldone });
    s.in_cold = false;
    Ok(())
}

/// Inline fast path of an `InlineBif` into `d`, or `false` when the operands do not leave
/// enough registers (the caller then always takes the slow path). Every jump to `lslow`
/// precedes the first write of `d` or of an operand location, so the slow path re-reads
/// the original operands.
fn bif_fast_path(
    s: &mut Sel,
    bif: InlineBif,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<bool, CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let heap = s.ri.heap;
    let ctx = s.ri.ctx;
    match bif {
        InlineBif::Element => {
            // Operands: index `i` (tagged small `16i + 15`) and tuple `t`; temporary `s0`.
            let t = get(s, args[1], s1)?;
            let i = match vloc(s, args[0])? {
                MLoc::Reg(r) => r,
                _ => {
                    // Spilled index: `s1` if the tuple is in a register, else the result's own
                    // register (distinct from both spilled operands).
                    let spare = if t != s1 {
                        s1
                    } else {
                        match vloc(s, dst)? {
                            MLoc::Reg(r) => r,
                            _ => u8::MAX,
                        }
                    };
                    if spare == u8::MAX {
                        return Ok(false);
                    }
                    get_into(s, args[0], spare)?;
                    spare
                }
            };
            tag_check(s, i, s0, 0xF, 0xF, lslow);
            boxed_subtag_check(s, t, s0, HDR_TUPLE, lslow);
            // `1 <= i`: `16i + 15 >= 31` (signed).
            emit(s, MachOp::CmpRI { a: i, imm: 31 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Lt,
                    label: lslow,
                },
            );
            // `i <= arity`: `16i + 15 < 16 * arity + 31` (`header >> 2 == 16 * arity`).
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: t,
                    off: -(TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shr,
                    dst: s0,
                    amt: 2,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Add,
                    dst: s0,
                    imm: 31,
                },
            );
            emit(s, MachOp::CmpRR { a: i, b: s0 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Uge,
                    label: lslow,
                },
            );
            // Element `i` is at `(t - 2) + 8i` = `t + ((16i + 15) >> 1) - 9`.
            emit(s, MachOp::MovRR { dst: s0, src: i });
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shr,
                    dst: s0,
                    amt: 1,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Sub,
                    dst: s0,
                    imm: 9,
                },
            );
            let d = dst_reg(s, dst, s0)?;
            emit(
                s,
                MachOp::LoadIdx {
                    dst: d,
                    base: t,
                    index: s0,
                    size: 8,
                },
            );
            put(s, dst, d)?;
        }
        InlineBif::TupleSize => {
            let t = get(s, args[0], s1)?;
            boxed_subtag_check(s, t, s0, HDR_TUPLE, lslow);
            let d = dst_reg(s, dst, s0)?;
            emit(
                s,
                MachOp::Load {
                    dst: d,
                    base: t,
                    off: -(TAG_PRIMARY_BOXED as i32),
                },
            );
            // `header >> 2 == arity << 4`: tag it as a small.
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shr,
                    dst: d,
                    amt: 2,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Or,
                    dst: d,
                    imm: 0xF,
                },
            );
            put(s, dst, d)?;
        }
        InlineBif::Hd | InlineBif::Tl => {
            let l = get(s, args[0], s1)?;
            tag_check(s, l, s0, 3, TAG_PRIMARY_LIST as i32, lslow);
            let d = dst_reg(s, dst, s0)?;
            let off = match bif {
                InlineBif::Hd => -(TAG_PRIMARY_LIST as i32),
                _ => 8 - (TAG_PRIMARY_LIST as i32),
            };
            emit(s, MachOp::Load { dst: d, base: l, off });
            put(s, dst, d)?;
        }
        InlineBif::ByteSize | InlineBif::BitSize => {
            // `beamrt::binary::parts`: heap / sub binaries hold their size in bits in word 1,
            // refc binaries their size in bytes.
            let b = get(s, args[0], s1)?;
            tag_check(s, b, s0, 3, TAG_PRIMARY_BOXED as i32, lslow);
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: b,
                    off: -(TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::And,
                    dst: s0,
                    imm: HDR_SUBTAG_MASK as i32,
                },
            );
            let lbits = new_label(s);
            let lrefc = new_label(s);
            let ltag = new_label(s);
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: HDR_REFC_BIN as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Eq,
                    label: lrefc,
                },
            );
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: HDR_HEAP_BIN as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Eq,
                    label: lbits,
                },
            );
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: HDR_SUB_BIN as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: lslow,
                },
            );
            let d = dst_reg(s, dst, s0)?;
            let size_off = 8 - (TAG_PRIMARY_BOXED as i32);
            emit(s, MachOp::Label(lbits));
            emit(
                s,
                MachOp::Load {
                    dst: d,
                    base: b,
                    off: size_off,
                },
            );
            if bif == InlineBif::ByteSize {
                // Bytes rounded up (`byte_size(<<1:3>>) == 1`).
                emit(
                    s,
                    MachOp::AluRI {
                        op: AluOp::Add,
                        dst: d,
                        imm: 7,
                    },
                );
                emit(
                    s,
                    MachOp::Shift {
                        op: ShiftOp::Shr,
                        dst: d,
                        amt: 3,
                    },
                );
            }
            emit(s, MachOp::Jmp { label: ltag });
            emit(s, MachOp::Label(lrefc));
            emit(
                s,
                MachOp::Load {
                    dst: d,
                    base: b,
                    off: size_off,
                },
            );
            if bif == InlineBif::BitSize {
                emit(
                    s,
                    MachOp::Shift {
                        op: ShiftOp::Shl,
                        dst: d,
                        amt: 3,
                    },
                );
            }
            emit(s, MachOp::Label(ltag));
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shl,
                    dst: d,
                    amt: 4,
                },
            );
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::Or,
                    dst: d,
                    imm: 0xF,
                },
            );
            put(s, dst, d)?;
        }
        InlineBif::MathSqrt => {
            let x = get(s, args[0], s1)?;
            boxed_subtag_check(s, x, s0, HDR_FLOAT, lslow);
            let fs0 = s.ri.fs0;
            emit(
                s,
                MachOp::Load {
                    dst: fs0,
                    base: x,
                    off: 8 - (TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(s, MachOp::FloatSqrt { dst: fs0, src: fs0 });
            // `x` is not read again (the slow path reloads the operand from its location).
            jump_if_not_finite(s, fs0, lslow);
            // Room for the boxed result: `heap_limit - heap_top >= 16`.
            emit(
                s,
                MachOp::Load {
                    dst: s1,
                    base: ctx,
                    off: CTX_OFF_HEAP_LIMIT,
                },
            );
            emit(
                s,
                MachOp::AluRR {
                    op: AluOp::Sub,
                    dst: s1,
                    src: heap,
                },
            );
            emit(s, MachOp::CmpRI { a: s1, imm: 16 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Lt,
                    label: lslow,
                },
            );
            emit(
                s,
                MachOp::Store {
                    src: fs0,
                    base: heap,
                    off: 8,
                },
            );
            emit(
                s,
                MachOp::MovRI {
                    dst: s1,
                    imm: make_header(HDR_FLOAT, 1),
                },
            );
            emit(
                s,
                MachOp::Store {
                    src: s1,
                    base: heap,
                    off: 0,
                },
            );
            let d = dst_reg(s, dst, s0)?;
            emit(
                s,
                MachOp::Lea {
                    dst: d,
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
            put(s, dst, d)?;
        }
        InlineBif::Trunc => {
            // Small integer: `trunc(I) == I`. Boxed float: truncate in hardware and tag when
            // the result is a fixnum (`emit_trunc_fixnum`). Everything else (bignum, larger
            // float, non-number) calls `erlang:trunc/1` on the slow path.
            let x = get(s, args[0], s1)?;
            let lfloat = new_label(s);
            let lend = new_label(s);
            tag_check(s, x, s0, 0xF, 0xF, lfloat);
            let d = dst_reg(s, dst, s0)?;
            if d != x {
                emit(s, MachOp::MovRR { dst: d, src: x });
            }
            put(s, dst, d)?;
            emit(s, MachOp::Jmp { label: lend });
            emit(s, MachOp::Label(lfloat));
            boxed_subtag_check(s, x, s0, HDR_FLOAT, lslow);
            let fs0 = s.ri.fs0;
            emit(
                s,
                MachOp::Load {
                    dst: fs0,
                    base: x,
                    off: 8 - (TAG_PRIMARY_BOXED as i32),
                },
            );
            // `x` is not read again (the slow path reloads the operand from its location).
            emit_trunc_fixnum(s, fs0, lslow);
            let d2 = dst_reg(s, dst, s0)?;
            if d2 != s0 {
                emit(s, MachOp::MovRR { dst: d2, src: s0 });
            }
            put(s, dst, d2)?;
            emit(s, MachOp::Label(lend));
        }
        InlineBif::Rem | InlineBif::Div => {
            // Both operands small (checked one at a time: only `s0` / `s1` are free), divisor
            // non-zero (and not -1 for `div`, whose `-2^59 div -1` leaves the fixnum range):
            // hardware truncating division of the untagged values; anything else (bignums,
            // non-integers, `badarith`) calls the BIF. Operand locations are never written,
            // so the slow path reloads them unchanged.
            get_into(s, args[0], s0)?;
            tag_check(s, s0, s1, 0xF, 0xF, lslow);
            get_into(s, args[1], s1)?;
            tag_check(s, s1, s0, 0xF, 0xF, lslow);
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Sar,
                    dst: s1,
                    amt: 4,
                },
            );
            emit(s, MachOp::CmpRI { a: s1, imm: 0 });
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Eq,
                    label: lslow,
                },
            );
            if bif == InlineBif::Div {
                emit(s, MachOp::CmpRI { a: s1, imm: -1 });
                emit(
                    s,
                    MachOp::Jcc {
                        cond: Cond::Eq,
                        label: lslow,
                    },
                );
            }
            get_into(s, args[0], s0)?;
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Sar,
                    dst: s0,
                    amt: 4,
                },
            );
            emit(
                s,
                MachOp::DivRem {
                    rem: bif == InlineBif::Rem,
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
                    imm: 0xF,
                },
            );
            let d = dst_reg(s, dst, s0)?;
            if d != s0 {
                emit(s, MachOp::MovRR { dst: d, src: s0 });
            }
            put(s, dst, d)?;
        }
        InlineBif::Band | InlineBif::Bor | InlineBif::Bxor => {
            // Both operands small: the low nibble of `a & b` is the small tag `0xF` iff both
            // tags are. `band` / `bor` of two tagged smalls `16x + 15`, `16y + 15` is the
            // tagged result itself; `bxor` clears the tag, which is or-ed back. Operand
            // locations are never written (the slow path reloads them).
            get_into(s, args[0], s0)?;
            let b = get(s, args[1], s1)?;
            emit(s, MachOp::AluRR { op: AluOp::And, dst: s0, src: b });
            if bif == InlineBif::Band {
                emit(s, MachOp::MovRR { dst: s1, src: s0 });
                emit(s, MachOp::AluRI { op: AluOp::And, dst: s1, imm: 0xF });
                emit(s, MachOp::CmpRI { a: s1, imm: 0xF });
                emit(s, MachOp::Jcc { cond: Cond::Ne, label: lslow });
            } else {
                emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: 0xF });
                emit(s, MachOp::CmpRI { a: s0, imm: 0xF });
                emit(s, MachOp::Jcc { cond: Cond::Ne, label: lslow });
                get_into(s, args[0], s0)?;
                let b2 = get(s, args[1], s1)?;
                let op = match bif {
                    InlineBif::Bor => AluOp::Or,
                    _ => AluOp::Xor,
                };
                emit(s, MachOp::AluRR { op, dst: s0, src: b2 });
                if bif == InlineBif::Bxor {
                    emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 0xF });
                }
            }
            let d = dst_reg(s, dst, s0)?;
            if d != s0 {
                emit(s, MachOp::MovRR { dst: d, src: s0 });
            }
            put(s, dst, d)?;
        }
        InlineBif::Bnot => {
            // Small `16x + 15` xor `!0xF` = `16(-x - 1) + 15`: always a fixnum.
            get_into(s, args[0], s0)?;
            tag_check(s, s0, s1, 0xF, 0xF, lslow);
            emit(s, MachOp::AluRI { op: AluOp::Xor, dst: s0, imm: -16 });
            let d = dst_reg(s, dst, s0)?;
            if d != s0 {
                emit(s, MachOp::MovRR { dst: d, src: s0 });
            }
            put(s, dst, d)?;
        }
        InlineBif::Bsl | InlineBif::Bsr => {
            // Constant small shift amount only (a variable one always takes the BIF).
            let k = match s.plan.consts[args[1].0 as usize] {
                Some(t) => {
                    if (t & 0xF) == 0xF {
                        (t as i64) >> 4
                    } else {
                        return Ok(false);
                    }
                }
                None => return Ok(false),
            };
            // Left shift by `l` (negative: right shift by `-l`).
            let l = if bif == InlineBif::Bsl { k } else { -k };
            if l >= 60 {
                // Every non-zero small overflows the fixnum range: the BIF builds the bignum.
                return Ok(false);
            }
            get_into(s, args[0], s0)?;
            tag_check(s, s0, s1, 0xF, 0xF, lslow);
            if l > 0 {
                // `v << l` is a fixnum iff shifting `16v` left by `l` and back is lossless.
                let a = l as u8;
                emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: -16 });
                emit(s, MachOp::MovRR { dst: s1, src: s0 });
                emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s1, amt: a });
                emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s1, amt: a });
                emit(s, MachOp::CmpRR { a: s1, b: s0 });
                emit(s, MachOp::Jcc { cond: Cond::Ne, label: lslow });
                emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: a });
                emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 0xF });
            } else if l < 0 {
                // `(16v + 15) >> (r + 4) == floor(v / 2^r)` (the tag bits never carry into
                // the quotient); beyond 63 the sign alone is the result (`|v| < 2^59`).
                let r = if l < -59 { 59u8 } else { (-l) as u8 };
                emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s0, amt: r + 4 });
                emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 4 });
                emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 0xF });
            }
            let d = dst_reg(s, dst, s0)?;
            if d != s0 {
                emit(s, MachOp::MovRR { dst: d, src: s0 });
            }
            put(s, dst, d)?;
        }
    }
    Ok(true)
}

/// `S0 =` the small-integer term `trunc(x)` of the finite double in FP register `x`, or a
/// jump to `lslow` when `trunc(x)` is outside the 60-bit fixnum range `[-2^59, 2^59 - 1]`.
/// `i = cvttsd2si(x)` / `fcvtzs(x)` is exact whenever `trunc(x)` fits in 64 bits; otherwise
/// x86-64 yields `i64::MIN` and AArch64 saturates to `i64::MIN` / `i64::MAX` — all outside the
/// fixnum range, as is every exact `i` with `|trunc(x)| >= 2^59`. `i` is a fixnum iff
/// `(i << 4) >> 4 == i` (arithmetic shift), so one sign-extension check rejects exactly the
/// non-fixnum results (`+2^59`, `±2^63`, `±1e308`) and keeps `-2^59` on the fast path.
/// (Erlang floats are finite: a NaN, which `fcvtzs` maps to 0, never reaches this.)
/// Clobbers `S0`, `S1`.
fn emit_trunc_fixnum(s: &mut Sel, x: u8, lslow: u32) {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    emit(s, MachOp::FloatToInt { dst: s0, src: x });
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
            label: lslow,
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
            imm: 0xF,
        },
    );
}

/// `FloatTrunc`: `trunc/1` of the unboxed float in an FP register, tagged inline when the
/// result is a fixnum (`emit_trunc_fixnum`, no GPR round trip of the float). A bignum result
/// (`|x| >= 2^59` but not `-2^59`) takes a cold path: box the float through the generic
/// primitive (`beamrt_prim` `FloatBox`, which may GC) and call `erlang:trunc/1` through the
/// resolver exactly like `sel_bif`'s slow path (three safepoints, registers saved around them).
fn sel_float_trunc(
    s: &mut Sel,
    dsts: &[ValId],
    mod_atom: u32,
    fun_atom: u32,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(
        dsts.len() == 1
            && args.len() == 1
            && vtype(s, args[0]) == ValType::F64
            && vtype(s, dsts[0]) == ValType::Term,
        "FloatTrunc type mismatch",
    )?;
    let s0 = s.ri.s0;
    let fs0 = s.ri.fs0;
    let lslow = new_label(s);
    let ldone = new_label(s);
    // `x` stays intact up to the slow path (`emit_trunc_fixnum` only writes `S0`, `S1`).
    let x = fget(s, args[0], fs0)?;
    emit_trunc_fixnum(s, x, lslow);
    put(s, dsts[0], s0)?;
    emit(s, MachOp::Label(ldone));
    let sp1 = next_safepoint(s);
    let sp2 = next_safepoint(s);
    let sp3 = next_safepoint(s);
    let regs = cold_live_regs(s);
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    let ctx = s.ri.ctx;
    emit(
        s,
        MachOp::Store {
            src: x,
            base: ctx,
            off: CTX_OFF_X_REGS,
        },
    );
    let local = s.prims.len() as u32;
    s.prims.push(PrimOp::FloatBox);
    call_rt(
        s,
        RtSym::Prim,
        &[RtArg::Ctx, RtArg::Desc(local), RtArg::Imm(1)],
        sp1,
    )?;
    let cret = s.ri.cret;
    let target = exc_target(s, fail);
    let lexc = if fail.is_some() && !regs.is_empty() {
        new_label(s)
    } else {
        target
    };
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: lexc,
        },
    );
    // `x0` now holds the boxed float: `erlang:trunc/1` of it.
    call_rt(
        s,
        RtSym::ApplyMfa,
        &[
            RtArg::Ctx,
            RtArg::Imm(encode_atom(mod_atom)),
            RtArg::Imm(encode_atom(fun_atom)),
            RtArg::Imm(1),
        ],
        sp2,
    )?;
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: lexc,
        },
    );
    emit(
        s,
        MachOp::CallInd {
            reg: cret,
            safepoint: sp3,
        },
    );
    let r0 = s.ri.rets[0];
    let res_reg = if regs_contains(&regs, r0) {
        emit(s, MachOp::MovRR { dst: s0, src: r0 });
        s0
    } else {
        r0
    };
    let share_exc_restore = lexc != target && regs.len() >= 2;
    let lrestore = if share_exc_restore {
        let l = new_label(s);
        emit(s, MachOp::Label(l));
        l
    } else {
        0
    };
    emit_restores(s, &regs);
    emit(
        s,
        MachOp::CmpRI {
            a: res_reg,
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
    put(s, dsts[0], res_reg)?;
    emit(s, MachOp::Jmp { label: ldone });
    if lexc != target {
        emit(s, MachOp::Label(lexc));
        if share_exc_restore {
            emit(
                s,
                MachOp::MovRI {
                    dst: res_reg,
                    imm: TERM_THE_NON_VALUE,
                },
            );
            emit(s, MachOp::Jmp { label: lrestore });
        } else {
            emit_restores(s, &regs);
            emit(s, MachOp::Jmp { label: target });
        }
    }
    s.in_cold = false;
    Ok(())
}

/// `PrimOp::Bif`: inline fast path (`bif_fast_path`); every other input calls the BIF itself
/// on a cold path exactly like `CallBif` (`beamrt_apply_mfa` resolver + indirect call, two
/// safepoints), saving and restoring the registers live across it. Its exception (always
/// `badarg` / `badarith` from the BIF) goes to `fail` or propagates.
fn sel_bif(
    s: &mut Sel,
    dsts: &[ValId],
    bif: InlineBif,
    mod_atom: u32,
    fun_atom: u32,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    let arity = match bif {
        InlineBif::Element
        | InlineBif::Rem
        | InlineBif::Div
        | InlineBif::Band
        | InlineBif::Bor
        | InlineBif::Bxor
        | InlineBif::Bsl
        | InlineBif::Bsr => 2,
        _ => 1,
    };
    require(
        dsts.len() == 1
            && args.len() == arity
            && vtype(s, dsts[0]) == ValType::Term
            && all_type(s, args, ValType::Term),
        "inline BIF operands must be Term",
    )?;
    if s.compact_cold && !matches!(bif, InlineBif::MathSqrt) {
        return sel_bif_dynamic(s, mod_atom, fun_atom, args, dsts[0], fail, None);
    }
    let lslow = new_label(s);
    let ldone = new_label(s);
    let inline = bif_fast_path(s, bif, args, dsts[0], lslow)?;
    if !inline {
        emit(s, MachOp::Jmp { label: lslow });
    }
    emit(s, MachOp::Label(ldone));
    // Cold: the BIF through the dynamic resolver (exact OTP results and exceptions).
    sel_bif_dynamic(
        s,
        mod_atom,
        fun_atom,
        args,
        dsts[0],
        fail,
        Some((lslow, ldone)),
    )
}

/// Call a BIF through the dynamic resolver (`ApplyMfa` + `CallInd`).
/// When `cold_labels` is `Some((lslow, ldone))`, emits the call in the function's cold
/// section at `lslow` and jumps back to `ldone`; when `None`, emits it inline for
/// `compact_cold` functions.
fn sel_bif_dynamic(
    s: &mut Sel,
    mod_atom: u32,
    fun_atom: u32,
    args: &[ValId],
    dst: ValId,
    fail: Option<BlockId>,
    cold_labels: Option<(u32, u32)>,
) -> Result<(), CompileError> {
    let sp1 = next_safepoint(s);
    let sp2 = next_safepoint(s);
    let regs = cold_live_regs(s);
    let was_cold = s.in_cold;
    if let Some((lslow, _)) = cold_labels {
        s.in_cold = true;
        emit(s, MachOp::Label(lslow));
    }
    emit_saves(s, &regs);
    store_xargs(s, args)?;
    call_rt(
        s,
        RtSym::ApplyMfa,
        &[
            RtArg::Ctx,
            RtArg::Imm(encode_atom(mod_atom)),
            RtArg::Imm(encode_atom(fun_atom)),
            RtArg::Imm(args.len() as u64),
        ],
        sp1,
    )?;
    let cret = s.ri.cret;
    let target = exc_target(s, fail);
    let lexc = if fail.is_some() && !regs.is_empty() {
        new_label(s)
    } else {
        target
    };
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: lexc,
        },
    );
    emit(
        s,
        MachOp::CallInd {
            reg: cret,
            safepoint: sp2,
        },
    );
    let s0 = s.ri.s0;
    let r0 = s.ri.rets[0];
    let res_reg = if regs_contains(&regs, r0) {
        emit(s, MachOp::MovRR { dst: s0, src: r0 });
        s0
    } else {
        r0
    };
    let share_exc_restore = lexc != target && regs.len() >= 2;
    let lrestore = if share_exc_restore {
        let l = new_label(s);
        emit(s, MachOp::Label(l));
        l
    } else {
        0
    };
    emit_restores(s, &regs);
    emit(
        s,
        MachOp::CmpRI {
            a: res_reg,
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
    put(s, dst, res_reg)?;
    if let Some((_, ldone)) = cold_labels {
        emit(s, MachOp::Jmp { label: ldone });
    }
    if lexc != target {
        s.in_cold = true;
        emit(s, MachOp::Label(lexc));
        if share_exc_restore {
            emit(
                s,
                MachOp::MovRI {
                    dst: res_reg,
                    imm: TERM_THE_NON_VALUE,
                },
            );
            emit(s, MachOp::Jmp { label: lrestore });
        } else {
            emit_restores(s, &regs);
            emit(s, MachOp::Jmp { label: target });
        }
    }
    s.in_cold = was_cold;
    Ok(())
}

fn sel_tuple_tests(s: &mut Sel, op: &PrimOp, v: ValId, dst: ValId) -> Result<(), CompileError> {
    require(vtype(s, v) == ValType::Term, "tuple test on non-Term")?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let r = get(s, v, s1)?;
    match op {
        PrimOp::TestArity(n) => {
            require(*n < (1u32 << 30), "tuple arity too large")?;
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: r,
                    off: -(TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shr,
                    dst: s0,
                    amt: 6,
                },
            );
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: *n as i32,
                },
            );
            emit(
                s,
                MachOp::SetCC {
                    cond: Cond::Eq,
                    dst: s0,
                },
            );
            finish_bool(s, dst, s0)
        }
        PrimOp::IsTaggedTuple { arity, tag_atom } => {
            require(
                *arity < (1u32 << 24) && *tag_atom < (1u32 << 24),
                "tagged tuple test out of range",
            )?;
            let lfalse = new_label(s);
            let lbool = new_label(s);
            emit(s, MachOp::MovRR { dst: s0, src: r });
            emit(
                s,
                MachOp::AluRI {
                    op: AluOp::And,
                    dst: s0,
                    imm: 3,
                },
            );
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: TAG_PRIMARY_BOXED as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: lfalse,
                },
            );
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: r,
                    off: -(TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: make_header(HDR_TUPLE, *arity as u64) as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: lfalse,
                },
            );
            if *arity == 0 {
                emit(s, MachOp::Jmp { label: lfalse });
            }
            emit(
                s,
                MachOp::Load {
                    dst: s0,
                    base: r,
                    off: 8 - (TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(
                s,
                MachOp::CmpRI {
                    a: s0,
                    imm: encode_atom(*tag_atom) as i32,
                },
            );
            emit(
                s,
                MachOp::SetCC {
                    cond: Cond::Eq,
                    dst: s0,
                },
            );
            emit(s, MachOp::Jmp { label: lbool });
            emit(s, MachOp::Label(lfalse));
            emit(s, MachOp::MovRI { dst: s0, imm: 0 });
            emit(s, MachOp::Label(lbool));
            finish_bool(s, dst, s0)
        }
        _ => Err(err("internal: not a tuple test")),
    }
}

fn sel_prim(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    if bs_inline_web(s, op, args, dsts) != BS_WEB_NONE {
        return sel_bs_inline(s, dsts, op, args, fail);
    }
    match op {
        PrimOp::RecvNext => return sel_recv_next(s, dsts, args, fail),
        PrimOp::FloatBox => return sel_float_box(s, dsts, args),
        PrimOp::FloatUnbox => return sel_float_unbox(s, dsts, op, args, fail),
        PrimOp::FloatCmp(_) => {
            // Not fused into a branch: materialize the boolean.
            require(dsts.len() == 1 && fail.is_none(), "FloatCmp shape")?;
            let ins = SsaInstr::Prim {
                dsts: dsts.to_vec(),
                op: op.clone(),
                args: args.to_vec(),
                fail: None,
            };
            let c = emit_compare(s, &ins)?;
            let s0 = s.ri.s0;
            emit(s, MachOp::SetCC { cond: c, dst: s0 });
            return finish_bool(s, dsts[0], s0);
        }
        PrimOp::FloatArith(fop) => return sel_float_arith(s, dsts, *fop, args, fail, true),
        PrimOp::FloatArithUnchecked(fop) => {
            require(fail.is_none(), "FloatArithUnchecked has no exception edge")?;
            return sel_float_arith(s, dsts, *fop, args, None, false);
        }
        PrimOp::FloatFromTerm => return sel_float_from_term(s, dsts, op, args, fail),
        PrimOp::Bif {
            bif,
            mod_atom,
            fun_atom,
        } => return sel_bif(s, dsts, *bif, *mod_atom, *fun_atom, args, fail),
        PrimOp::FloatTrunc { mod_atom, fun_atom } => {
            return sel_float_trunc(s, dsts, *mod_atom, *fun_atom, args, fail)
        }
        _ => {}
    }
    let class = prim_class(&s.plan.consts, op, args);
    if class == PrimClass::Call {
        return hot_path::sel_prim_fallback(s, dsts, op, args, fail);
    }
    require(dsts.len() == 1, "inline primitive must have one result")?;
    match op {
        PrimOp::TypeTest(t) => {
            require(args.len() == 1, "type test arity")?;
            type_guard::select(s, *t, args[0], dsts[0])
        }
        PrimOp::TestArity(_) | PrimOp::IsTaggedTuple { .. } => {
            require(args.len() == 1, "tuple test arity")?;
            sel_tuple_tests(s, op, args[0], dsts[0])
        }
        PrimOp::Cmp(c) => {
            require(args.len() == 2, "comparison arity")?;
            let (a, b) = (args[0], args[1]);
            require(
                vtype(s, a) == ValType::Term && vtype(s, b) == ValType::Term,
                "comparison of non-Terms",
            )?;
            if class == PrimClass::Pure {
                // `=:=` / `=/=` against an immediate constant: plain bit comparison.
                let (other, imm) = match term_immediate(&s.plan.consts, b) {
                    Some(x) => (a, x),
                    None => match term_immediate(&s.plan.consts, a) {
                        Some(x) => (b, x),
                        None => return Err(err("internal: impure equality")),
                    },
                };
                let s0 = s.ri.s0;
                let s1 = s.ri.s1;
                let r = get(s, other, s1)?;
                emit(s, MachOp::CmpRI { a: r, imm });
                let cond = if *c == CmpOp::EqExact {
                    Cond::Eq
                } else {
                    Cond::Ne
                };
                emit(s, MachOp::SetCC { cond, dst: s0 });
                return finish_bool(s, dsts[0], s0);
            }
            match c {
                CmpOp::EqExact => sel_term_cmp(s, TermCmp::Exact, false, dsts[0], a, b, None),
                CmpOp::NeExact => sel_term_cmp(s, TermCmp::Exact, true, dsts[0], a, b, None),
                CmpOp::Eq => sel_term_cmp(s, TermCmp::Arith, false, dsts[0], a, b, None),
                CmpOp::Ne => sel_term_cmp(s, TermCmp::Arith, true, dsts[0], a, b, None),
                CmpOp::Lt | CmpOp::Ge => {
                    let folded = match folded_operand(
                        s.f,
                        &s.plan.consts,
                        &SsaInstr::Prim {
                            dsts: dsts.to_vec(),
                            op: op.clone(),
                            args: args.to_vec(),
                            fail: None,
                        },
                    ) {
                        Some((_, imm)) => Some(imm),
                        None => None,
                    };
                    sel_term_cmp(s, TermCmp::Lt, *c == CmpOp::Ge, dsts[0], a, b, folded)
                }
            }
        }
        _ => Err(err("internal: primitive class mismatch")),
    }
}

// ---------------------------------------------------------------------------------------------
// Inline binary matching (match contexts in frame `BsMatchState` slots, see
// `lower_rt::BsWebs`).
// ---------------------------------------------------------------------------------------------

/// `BsMatchState` field offsets (`beamrt::binary::BsMatchState`, `#[repr(C)]`).
const MS_BIN: i32 = 0;
const MS_BASE: i32 = 8;
const MS_OFFSET: i32 = 16;
const MS_END: i32 = 24;
const ATOM_FALSE_TERM_BITS: u64 = 0x0B;

/// Web of a binary-match primitive selected inline (`BS_WEB_NONE` otherwise).
fn bs_inline_web(s: &Sel, op: &PrimOp, args: &[ValId], dsts: &[ValId]) -> u32 {
    if !crate::lower_rt::is_bs_op(op) {
        return BS_WEB_NONE;
    }
    match op {
        PrimOp::BsStartMatch => {
            if dsts.len() == 1 {
                s.webs.of(dsts[0])
            } else {
                BS_WEB_NONE
            }
        }
        _ => {
            if args.is_empty() {
                BS_WEB_NONE
            } else {
                s.webs.of(args[0])
            }
        }
    }
}

/// `(web, context)` of an inline ensure/test primitive that can feed a branch's flags.
fn bs_test_ctx(webs: &BsWebs, ins: &SsaInstr) -> (u32, ValId) {
    match ins {
        SsaInstr::Prim {
            op, args, dsts, ..
        } => {
            let test = match op {
                PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. }
                | PrimOp::BsTestTail { .. }
                | PrimOp::BsTestUnit { .. } => true,
                _ => false,
            };
            if test && args.len() == 1 && dsts.len() == 1 && webs.of(args[0]) != BS_WEB_NONE {
                (webs.of(args[0]), args[0])
            } else {
                (u32::MAX, ValId(0))
            }
        }
        _ => (u32::MAX, ValId(0)),
    }
}

/// Frame offset of the `BsMatchState` of context `v`.
fn ms_off(s: &Sel, v: ValId) -> i32 {
    (s.web_base + 32 * s.webs.of(v)) as i32
}

fn log2_u64(u: u64) -> u32 {
    let mut k = 0u32;
    while k < 63 && (1u64 << k) < u {
        k += 1;
    }
    k
}

/// Per web: the location shared by all its values (see `Sel::web_loc`).
fn web_locations(webs: &BsWebs, locs: &LocTable, nv: usize) -> Vec<Option<PhysLoc>> {
    let mut out: Vec<Option<PhysLoc>> = Vec::new();
    out.resize(webs.count as usize, None);
    let mut mixed: Vec<bool> = Vec::new();
    mixed.resize(webs.count as usize, false);
    let mut v = 0;
    while v < nv {
        let w = webs.of(ValId(v as u32));
        if w != BS_WEB_NONE {
            let wi = w as usize;
            match locs[v] {
                Some(l) => match out[wi] {
                    None => out[wi] = Some(l),
                    Some(o) => {
                        if o != l {
                            mixed[wi] = true;
                        }
                    }
                },
                None => mixed[wi] = true,
            }
        }
        v += 1;
    }
    let mut w = 0;
    while w < out.len() {
        if mixed[w] {
            out[w] = None;
        }
        w += 1;
    }
    out
}

/// Register holding the current bit offset of context `c` (loaded into `scratch` unless it
/// lives in a register).
fn bs_off_reg(s: &mut Sel, c: ValId, scratch: u8) -> u8 {
    let sp = s.ri.sp;
    let ms = ms_off(s, c);
    match s.web_loc[s.webs.of(c) as usize] {
        Some(PhysLoc::Reg(r)) => r,
        Some(PhysLoc::SpillSlot(o)) => {
            emit(s, MachOp::Load { dst: scratch, base: sp, off: o });
            scratch
        }
        None => {
            emit(s, MachOp::Load { dst: scratch, base: sp, off: ms + MS_OFFSET });
            scratch
        }
    }
}

/// Set the current bit offset of context `c` from register `r`.
fn bs_off_set(s: &mut Sel, c: ValId, r: u8) {
    let sp = s.ri.sp;
    let ms = ms_off(s, c);
    match s.web_loc[s.webs.of(c) as usize] {
        Some(PhysLoc::Reg(x)) => {
            if x != r {
                emit(s, MachOp::MovRR { dst: x, src: r });
            }
        }
        Some(PhysLoc::SpillSlot(o)) => emit(s, MachOp::Store { src: r, base: sp, off: o }),
        None => emit(s, MachOp::Store { src: r, base: sp, off: ms + MS_OFFSET }),
    }
}

/// Before a runtime call on context `c`: write a location-resident offset to the frame
/// `BsMatchState` (uses `s1`).
fn bs_off_sync_out(s: &mut Sel, c: ValId) {
    if s.web_loc[s.webs.of(c) as usize].is_some() {
        let (s1, sp) = (s.ri.s1, s.ri.sp);
        let ms = ms_off(s, c);
        let r = bs_off_reg(s, c, s1);
        emit(s, MachOp::Store { src: r, base: sp, off: ms + MS_OFFSET });
    }
}

/// After a runtime call on context `c`: reload a location-resident offset (uses `s1`).
fn bs_off_sync_in(s: &mut Sel, c: ValId) {
    if s.web_loc[s.webs.of(c) as usize].is_some() {
        let (s1, sp) = (s.ri.s1, s.ri.sp);
        let ms = ms_off(s, c);
        emit(s, MachOp::Load { dst: s1, base: sp, off: ms + MS_OFFSET });
        bs_off_set(s, c, s1);
    }
}

/// `s0 = end - offset` (remaining bits) of context `c`.
fn bs_remaining(s: &mut Sel, c: ValId) {
    let (s0, s1, sp) = (s.ri.s0, s.ri.s1, s.ri.sp);
    let ms = ms_off(s, c);
    let r = bs_off_reg(s, c, s1);
    emit(s, MachOp::Load { dst: s0, base: sp, off: ms + MS_END });
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: s0, src: r });
}

/// Whether block `b` contains a `RecvPeek` instruction.
fn block_has_recv_peek(b: &SsaBlock) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < b.instrs.len() {
        if matches!(b.instrs[i], SsaInstr::RecvPeek { .. }) {
            found = true;
        }
        i += 1;
    }
    found
}

/// True when a `RecvWait` in `start_b` loops back to `start_b` via unconditional jumps without
/// passing any `RecvPeek` (clauseless `receive after T -> ... end` / `timer:sleep/1`).
fn recv_wait_ignores_messages(f: &SsaFunction, start_b: usize) -> bool {
    if block_has_recv_peek(&f.blocks[start_b]) {
        return false;
    }
    let mut cur = start_b;
    let mut steps = 0usize;
    let mut loops_without_peek = false;
    let mut done = false;
    while !done && steps < 16 {
        steps += 1;
        match &f.blocks[cur].term {
            SsaTerm::Jump { target, .. } => {
                let next = target.0 as usize;
                if next == start_b {
                    loops_without_peek = true;
                    done = true;
                } else if next < f.blocks.len() && !block_has_recv_peek(&f.blocks[next]) {
                    cur = next;
                } else {
                    done = true;
                }
            }
            _ => {
                done = true;
            }
        }
    }
    loops_without_peek
}

/// Flags for `s0 (unsigned) <op> imm`, materializing large immediates in `s1`.
fn cmp_s0_imm(s: &mut Sel, imm: u64) {
    let (s0, s1) = (s.ri.s0, s.ri.s1);
    if imm < (1u64 << 31) {
        emit(s, MachOp::CmpRI { a: s0, imm: imm as i32 });
    } else {
        emit(s, MachOp::MovRI { dst: s1, imm });
        emit(s, MachOp::CmpRR { a: s0, b: s1 });
    }
}

/// Inline ensure / test on a context: sets the flags, returns the condition that holds when
/// the test succeeds.
fn bs_emit_test(s: &mut Sel, op: &PrimOp, c: ValId) -> Result<Cond, CompileError> {
    let (s0, s1) = (s.ri.s0, s.ri.s1);
    bs_remaining(s, c);
    match op {
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            let k = log2_u64(*unit as u64);
            if k == 0 {
                cmp_s0_imm(s, *bits);
                Ok(Cond::Uge)
            } else {
                // rem >= bits && (rem - bits) % unit == 0  <=>  ror(rem - bits, k) < (2^61 >> k):
                // with 0 <= rem < 2^61, 0 <= bits < 2^40, and 1 <= k <= 31:
                // - if rem < bits, wrapping_sub sets bits [63..40], rotating into bits [63-k..61-k]
                //   so ror(rem - bits, k) >= (2^61 >> k);
                // - if rem >= bits and (rem - bits) % 2^k != 0, the non-zero remainder rotates into
                //   the top k bits (>= 2^(64-k) > 2^(61-k));
                // - otherwise ror(rem - bits, k) = (rem - bits) >> k < (2^61 >> k).
                if *bits > 0 {
                    if *bits < (1u64 << 31) {
                        emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s0, imm: *bits as i32 });
                    } else {
                        emit(s, MachOp::MovRI { dst: s1, imm: *bits });
                        emit(s, MachOp::AluRR { op: AluOp::Sub, dst: s0, src: s1 });
                    }
                }
                emit(s, MachOp::RorRI { dst: s0, amt: k as u8 });
                cmp_s0_imm(s, (1u64 << 61) >> k);
                Ok(Cond::Ult)
            }
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            cmp_s0_imm(s, *bits);
            Ok(Cond::Eq)
        }
        PrimOp::BsTestUnit { unit } => {
            let m = (*unit as u64).wrapping_sub(1);
            if m < (1u64 << 31) {
                emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: m as i32 });
            } else {
                emit(s, MachOp::MovRI { dst: s1, imm: m });
                emit(s, MachOp::AluRR { op: AluOp::And, dst: s0, src: s1 });
            }
            emit(s, MachOp::CmpRI { a: s0, imm: 0 });
            Ok(Cond::Eq)
        }
        _ => Err(err("internal: not a binary-match test")),
    }
}

/// Call `beamrt_bs_match(ctx, ms, op, size_bits, flags)` with the live registers saved; the
/// result is left in `s0` (THE_NON_VALUE on failure).
fn bs_match_call(
    s: &mut Sel,
    c: ValId,
    code: u32,
    bits: u64,
    flags: u32,
    sp: u32,
) -> Result<(), CompileError> {
    let regs = cold_live_regs(s);
    let ms = ms_off(s, c);
    emit_saves(s, &regs);
    bs_off_sync_out(s, c);
    call_rt(
        s,
        RtSym::BsMatch,
        &[
            RtArg::Ctx,
            RtArg::FrameAddr(ms),
            RtArg::Imm(code as u64),
            RtArg::Imm(bits),
            RtArg::Imm(flags as u64),
        ],
        sp,
    )?;
    let (s0, cret) = (s.ri.s0, s.ri.cret);
    emit(s, MachOp::MovRR { dst: s0, src: cret });
    emit_restores(s, &regs);
    bs_off_sync_in(s, c);
    Ok(())
}

/// `bs_get_tail` on an inline web: `s0 =` the rest of the binary as a term, *without* moving
/// the context. OTP keeps matching on the same context after `bs_get_tail` (e.g.
/// `<<_:2/binary, Bin/binary>> = B0, f(Bin), <<_:3/binary, R/binary>> = Bin` reuses the
/// context of the first match for the second), but `beamrt_bs_match(BSM_GET_TAIL)` advances
/// the frame offset to the end; so the offset is put back afterwards: from its location
/// (`bs_off_sync_out`), or, when it lives only in the frame, from a copy kept tagged as a
/// small in `ctx.x_regs[15]` across the call (a valid term for any GC on the way, and no x
/// register is live between instructions).
fn sel_bs_get_tail(s: &mut Sel, c: ValId, sp_i: u32) -> Result<(), CompileError> {
    let (s0, s1, sp, ctx, cret) = (s.ri.s0, s.ri.s1, s.ri.sp, s.ri.ctx, s.ri.cret);
    let ms = ms_off(s, c);
    let resident = s.web_loc[s.webs.of(c) as usize].is_some();
    let stash = CTX_OFF_X_REGS + 8 * (CTX_X_REG_COUNT as i32 - 1);
    let regs = cold_live_regs(s);
    emit_saves(s, &regs);
    bs_off_sync_out(s, c);
    if !resident {
        emit(s, MachOp::Load { dst: s0, base: sp, off: ms + MS_OFFSET });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 4 });
        emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 0xF });
        emit(s, MachOp::Store { src: s0, base: ctx, off: stash });
    }
    call_rt(
        s,
        RtSym::BsMatch,
        &[
            RtArg::Ctx,
            RtArg::FrameAddr(ms),
            RtArg::Imm(BSM_GET_TAIL as u64),
            RtArg::Imm(0),
            RtArg::Imm(0),
        ],
        sp_i,
    )?;
    emit(s, MachOp::MovRR { dst: s0, src: cret });
    emit_restores(s, &regs);
    if resident {
        // The location still holds the offset before the call: write it back to the frame.
        bs_off_sync_out(s, c);
    } else {
        emit(s, MachOp::Load { dst: s1, base: ctx, off: stash });
        emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s1, amt: 4 });
        emit(s, MachOp::Store { src: s1, base: sp, off: ms + MS_OFFSET });
    }
    Ok(())
}

/// `s0 == THE_NON_VALUE` goes to the primitive's failure target, else store `s0` into `dst`.
fn bs_finish(s: &mut Sel, dst: Option<ValId>, fail: Option<BlockId>) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let target = exc_target(s, fail);
    emit(s, MachOp::CmpRI { a: s0, imm: TERM_THE_NON_VALUE as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: target });
    match dst {
        Some(d) => put(s, d, s0),
        None => Ok(()),
    }
}

fn sel_bs_inline(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    match op {
        PrimOp::BsStartMatch => {
            if s.webs.of(args[0]) != BS_WEB_NONE {
                // Resuming a context of the same web: the identity.
                return Ok(());
            }
            sel_bs_start(s, dsts[0], args[0], fail)
        }
        PrimOp::BsGetPosition => {
            let r = bs_off_reg(s, args[0], s0);
            if s.plan.raw_pos[dsts[0].0 as usize] {
                return put(s, dsts[0], r);
            }
            if r != s0 {
                emit(s, MachOp::MovRR { dst: s0, src: r });
            }
            emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 4 });
            emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 15 });
            put(s, dsts[0], s0)
        }
        PrimOp::BsSetPosition => {
            get_into(s, args[1], s0)?;
            if !s.plan.raw_pos[args[1].0 as usize] {
                emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s0, amt: 4 });
            }
            bs_off_set(s, args[0], s0);
            Ok(())
        }
        PrimOp::BsEnsureAtLeast { .. }
        | PrimOp::BsEnsureExactly { .. }
        | PrimOp::BsTestTail { .. }
        | PrimOp::BsTestUnit { .. } => {
            let cond = bs_emit_test(s, op, args[0])?;
            emit(s, MachOp::SetCC { cond, dst: s0 });
            finish_bool(s, dsts[0], s0)
        }
        PrimOp::BsGetTail => {
            let sp_i = next_safepoint(s);
            sel_bs_get_tail(s, args[0], sp_i)?;
            bs_finish(s, Some(dsts[0]), fail)
        }
        PrimOp::BsGet { kind, flags, .. } | PrimOp::BsSkip { kind, flags, .. } => {
            let code = bs_match_code(op);
            let skip = match op {
                PrimOp::BsSkip { .. } => true,
                _ => false,
            };
            if skip {
                return sel_bs_skip(s, op, args, fail);
            }
            if *kind == crate::ssa::BsKind::Binary {
                return sel_bs_slice(s, dsts[0], op, args, *flags, fail);
            }
            let bits = match kind {
                crate::ssa::BsKind::Utf8 | crate::ssa::BsKind::Utf16 | crate::ssa::BsKind::Utf32 => 0,
                _ => bs_const_bits(&s.plan.consts, op, args),
            };
            require(code != u32::MAX && bits != u64::MAX, "internal: unsupported inline bs_get")?;
            let dst = if skip { None } else { Some(dsts[0]) };
            let read = match_read::Read::for_get(*kind, bits, *flags);
            let sp_i = next_safepoint(s);
            let raw = if skip {
                ValId(u32::MAX)
            } else {
                s.plan.bs_raw_into[dsts[0].0 as usize]
            };
            let Some(read) = read else {
                bs_match_call(s, args[0], code, bits, *flags, sp_i)?;
                if raw.0 != u32::MAX {
                    bs_finish(s, None, fail)?;
                    emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s0, amt: 4 });
                    return put(s, raw, s0);
                }
                return bs_finish(s, dst, fail);
            };
            let lslow = new_label(s);
            let lback = new_label(s);
            let failed = exc_target(s, fail);
            let (result, raw_result) = if raw.0 == u32::MAX { (dsts[0], false) } else { (raw, true) };
            match_read::stack(s, read, args[0], result, raw_result, failed, lslow)?;
            emit(s, MachOp::Label(lback));
            // Cold: unaligned / short -> the runtime (fails without moving the position).
            let was = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(lslow));
            bs_match_call(s, args[0], code, bits, *flags, sp_i)?;
            if raw.0 != u32::MAX {
                bs_finish(s, None, fail)?;
                emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s0, amt: 4 });
                put(s, raw, s0)?;
            } else {
                bs_finish(s, dst, fail)?;
            }
            emit(s, MachOp::Jmp { label: lback });
            s.in_cold = was;
            Ok(())
        }
        _ => Err(err("internal: unsupported inline binary-match primitive")),
    }
}

/// `s1 = size * unit` bits for the run-time `Term` size `size` of a match on context `c`
/// (`unit = 2^k`), when that many bits remain; otherwise a jump to `lfail`: a size that is
/// not a small (OTP fails the match for any other term, the atom `all` included: only a
/// literal `all` in the code means "the rest", and that is a constant size), a negative one,
/// or one with `size * unit > remaining`. That last test is `size > rem >> k`, so no product
/// can overflow. The size is read from its location twice (the `rem` computation may need
/// `s1`). Clobbers `s0`.
fn bs_var_bits(s: &mut Sel, c: ValId, size: ValId, unit: u32, lfail: u32) -> Result<(), CompileError> {
    let (s0, s1) = (s.ri.s0, s.ri.s1);
    let k = log2_u64(unit as u64) as u8;
    get_into(s, size, s1)?;
    tag_check(s, s1, s0, 0xF, 0xF, lfail);
    emit(s, MachOp::CmpRI { a: s1, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Lt, label: lfail });
    stack_remaining(s, c, lfail);
    if k > 0 {
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: s0, amt: k });
    }
    get_into(s, size, s1)?;
    emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s1, amt: 4 });
    emit(s, MachOp::CmpRR { a: s1, b: s0 });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: lfail });
    if k > 0 {
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s1, amt: k });
    }
    Ok(())
}

fn stack_remaining(s: &mut Sel, c: ValId, fail: u32) {
    let (s0, s1, sp) = (s.ri.s0, s.ri.s1, s.ri.sp);
    let offset = bs_off_reg(s, c, s1);
    emit(
        s,
        MachOp::Load {
            dst: s0,
            base: sp,
            off: ms_off(s, c) + MS_END,
        },
    );
    emit(s, MachOp::CmpRR { a: s0, b: offset });
    emit(s, MachOp::Jcc {
        cond: Cond::Ult,
        label: fail,
    });
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: s0, src: offset });
}

fn sel_bs_skip(
    s: &mut Sel,
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    let (s0, s1) = (s.ri.s0, s.ri.s1);
    let failed = exc_target(s, fail);
    let c = args[0];
    let size = match_segment::Size::of(s, op, args)
        .ok_or_else(|| err("unsupported stack skip"))?;
    match size {
        match_segment::Size::Bits(0) => return Ok(()),
        match_segment::Size::Bits(bits) => {
            if !bs_bits_ensured(s, c, bits) {
                stack_remaining(s, c, failed);
                cmp_s0_imm(s, bits);
                emit(s, MachOp::Jcc { cond: Cond::Ult, label: failed });
            }
            emit_const_bits(s, s1, bits);
        }
        // An atom in an SSA size value may be a folded variable. Stack
        // segment operands still obey the dynamic small-integer size rule.
        match_segment::Size::Rest(unit) | match_segment::Size::Variable(unit) => {
            bs_var_bits(s, c, args[1], unit, failed)?;
        }
    }
    let r = bs_off_reg(s, c, s0);
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: r, src: s1 });
    if r == s0 {
        bs_off_set(s, c, r);
    }
    Ok(())
}

/// Direct-root slices share their backing store except for byte-aligned
/// small copies. Changes to the match position commit only after all guards.
fn sel_bs_slice(
    s: &mut Sel,
    dst: ValId,
    op: &PrimOp,
    args: &[ValId],
    flags: u32,
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    use match_segment::{Size, COPY_BITS};
    use crate::abi_names::term_layout::SUB_BIN_WORDS;
    let size = Size::of(s, op, args).ok_or_else(|| err("unsupported stack slice"))?;
    let c = args[0];
    let sp_i = next_safepoint(s);
    if size.always_copies() {
        let Size::Bits(bits) = size else { return Err(err("expected fixed binary slice")); };
        bs_match_call(s, c, BSM_GET_BINARY, bits, flags, sp_i)?;
        return bs_finish(s, Some(dst), fail);
    }
    let (s0, s1, sp) = (s.ri.s0, s.ri.s1, s.ri.sp);
    let failed = exc_target(s, fail);
    let ms = ms_off(s, c);
    let slow = new_label(s);
    let done = new_label(s);
    emit(s, MachOp::Load { dst: s0, base: sp, off: ms + MS_BIN });
    match_segment::direct_origin(s, s0, s1, slow);
    hot_path::check_heap(s, s0, s1, SUB_BIN_WORDS as i32, slow);
    match size {
        Size::Bits(bits) => {
            if !bs_bits_ensured(s, c, bits) {
                stack_remaining(s, c, failed);
                cmp_s0_imm(s, bits);
                emit(s, MachOp::Jcc { cond: Cond::Ult, label: failed });
            }
            emit_const_bits(s, s0, bits);
        }
        // Only the distinct BsGetTail operation guarantees suffix semantics.
        Size::Rest(unit) | Size::Variable(unit) => {
            bs_var_bits(s, c, args[1], unit, failed)?;
            emit(s, MachOp::MovRR { dst: s0, src: s1 });
        }
    }
    if !matches!(size, Size::Bits(_)) {
        let large = new_label(s);
        emit(s, MachOp::CmpRI { a: s0, imm: COPY_BITS as i32 });
        emit(s, MachOp::Jcc { cond: Cond::Ugt, label: large });
        let r = bs_off_reg(s, c, s1);
        if r != s1 {
            emit(s, MachOp::MovRR { dst: s1, src: r });
        }
        emit(s, MachOp::AluRR { op: AluOp::Or, dst: s1, src: s0 });
        emit(s, MachOp::AluRI { op: AluOp::And, dst: s1, imm: 7 });
        emit(s, MachOp::CmpRI { a: s1, imm: 0 });
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
        emit(s, MachOp::Label(large));
    }
    match_segment::write_size(s, s0);
    let r = bs_off_reg(s, c, s1);
    match_segment::write_offset(s, r);
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: r, src: s0 });
    if r == s1 {
        bs_off_set(s, c, r);
    }
    emit(s, MachOp::Load { dst: s0, base: sp, off: ms + MS_BIN });
    match_segment::write_origin(s, s0);
    match_segment::write_header(s, s0);
    hot_path::finish_sub_binary(s, s0, dst)?;
    emit(s, MachOp::Label(done));

    let was = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    match size {
        Size::Bits(bits) => bs_match_call(s, c, BSM_GET_BINARY, bits, flags, sp_i)?,
        Size::Rest(unit) | Size::Variable(unit) => {
            bs_var_bits(s, c, args[1], unit, failed)?;
            emit(s, MachOp::MovRR { dst: s0, src: s1 });
            bs_call_slice(s, c, flags, sp_i)?;
        }
    }
    bs_finish(s, Some(dst), fail)?;
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was;
    Ok(())
}

/// The count in s0 survives offset sync, which uses s1 before the call.
fn bs_call_slice(s: &mut Sel, c: ValId, flags: u32, sp_i: u32) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let regs = cold_live_regs(s);
    let ms = ms_off(s, c);
    emit_saves(s, &regs);
    bs_off_sync_out(s, c);
    call_rt(
        s,
        RtSym::BsMatch,
        &[
            RtArg::Ctx,
            RtArg::FrameAddr(ms),
            RtArg::Imm(BSM_GET_BINARY as u64),
            RtArg::Reg(s0),
            RtArg::Imm(flags as u64),
        ],
        sp_i,
    )?;
    emit(s, MachOp::MovRR { dst: s0, src: s.ri.cret });
    emit_restores(s, &regs);
    bs_off_sync_in(s, c);
    Ok(())
}

/// Does the context of web `w` change at instruction `ins`?
fn bs_moves_web(webs: &BsWebs, w: u32, ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::Prim {
            op, args, dsts, ..
        } => match op {
            PrimOp::BsGet { .. }
            | PrimOp::BsSkip { .. }
            | PrimOp::BsSetPosition
            | PrimOp::BsGetTail
            | PrimOp::BsMatchString { .. }
            | PrimOp::BsEqual { .. } => !args.is_empty() && webs.of(args[0]) == w,
            PrimOp::BsStartMatch => dsts.len() == 1 && webs.of(dsts[0]) == w,
            _ => false,
        },
        // Calls never see an inline context (webs do not escape).
        _ => false,
    }
}

/// A true `bs_ensure_at_least` leading to this block certifies a lower
/// bound on remaining bits. Each predecessor can supply at most one
/// bound, to its unique then-edge successor.
fn entry_bs_bound(s: &Sel, b: usize) -> Option<(u32, u64)> {
    let pred = s.plan.last_pred[b];
    if s.webs.count == 0 || s.plan.npred[b] != 1 || pred == b {
        return None;
    }
    let block = &s.f.blocks[pred];
    let SsaTerm::Branch { cond, then_bb, else_bb, .. } = block.term else {
        return None;
    };
    if then_bb.0 as usize != b || else_bb.0 as usize == b {
        return None;
    }
    let mut bound = None;
    for ins in &block.instrs {
        if let Some((web, _)) = bound {
            if bs_moves_web(&s.webs, web, ins) {
                bound = None;
            }
        }
        if let SsaInstr::Prim { op: PrimOp::BsEnsureAtLeast { bits, .. }, args, dsts, .. } = ins {
            if dsts == &[cond] && args.len() == 1 {
                let web = s.webs.of(args[0]);
                if web != BS_WEB_NONE {
                    bound = Some((web, *bits));
                }
            }
        }
    }
    bound
}

fn bs_bits_ensured(s: &Sel, c: ValId, bits: u64) -> bool {
    s.bs_bound.is_some_and(|(web, remaining)| web == s.webs.of(c) && bits <= remaining)
}

fn update_bs_bound(s: &mut Sel, ins: &SsaInstr) {
    let Some((web, bits)) = s.bs_bound else { return };
    if !bs_moves_web(&s.webs, web, ins) {
        return;
    }
    s.bs_bound = match ins {
        SsaInstr::Prim { op: op @ (PrimOp::BsGet { kind: crate::ssa::BsKind::Integer, .. }
            | PrimOp::BsSkip { kind: crate::ssa::BsKind::Integer, .. }), args, .. } =>
        {
            let used = bs_const_bits(&s.plan.consts, op, args);
            bits.checked_sub(used).map(|left| (web, left))
        }
        _ => None,
    };
}

/// Start a new inline context: `beamrt_bs_start_match` into the web's frame state. A
/// runtime match context (from code using the generic primitives) is converted through the
/// generic runtime: start (resume) it, take its tail, start on the tail.
fn sel_bs_start(s: &mut Sel, ctx_v: ValId, bin: ValId, fail: Option<BlockId>) -> Result<(), CompileError> {
    let (cret, ctx) = (s.ri.cret, s.ri.ctx);
    let ms = ms_off(s, ctx_v);
    let fail_l = exc_target(s, fail);
    let regs = cold_live_regs(s);
    // The operand is kept in x0 for the cold conversion path (it may be dead afterwards).
    store_xargs(s, &[bin])?;
    emit_saves(s, &regs);
    let sp0 = next_safepoint(s);
    let sp1 = next_safepoint(s);
    let sp2 = next_safepoint(s);
    let sp3 = next_safepoint(s);
    call_rt(
        s,
        RtSym::BsStartMatch,
        &[RtArg::Ctx, RtArg::FrameAddr(ms), RtArg::XReg(0)],
        sp0,
    )?;
    let lslow = new_label(s);
    let lrestore = new_label(s);
    emit(s, MachOp::CmpRI { a: cret, imm: ATOM_TRUE_TERM as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: lslow });
    emit(s, MachOp::Label(lrestore));
    emit_restores(s, &regs);
    bs_off_sync_in(s, ctx_v);
    let was = s.in_cold;
    s.in_cold = true;
    let lfail = if fail.is_some() && !regs.is_empty() {
        new_label(s)
    } else {
        fail_l
    };
    emit(s, MachOp::Label(lslow));
    let start_desc = register_primitive(s, &PrimOp::BsStartMatch);
    let nargs = hot_path::prim_nargs(s, &PrimOp::BsStartMatch, 1, fail);
    call_rt(s, RtSym::Prim, &[RtArg::Ctx, RtArg::Desc(start_desc), RtArg::Imm(nargs)], sp1)?;
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: lfail });
    let tail_desc = s.prims.len() as u32;
    s.prims.push(PrimOp::BsGetTail);
    call_rt(s, RtSym::Prim, &[RtArg::Ctx, RtArg::Desc(tail_desc), RtArg::Imm(1)], sp2)?;
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: lfail });
    call_rt(
        s,
        RtSym::BsStartMatch,
        &[RtArg::Ctx, RtArg::FrameAddr(ms), RtArg::XReg(0)],
        sp3,
    )?;
    emit(s, MachOp::CmpRI { a: cret, imm: ATOM_TRUE_TERM as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: lfail });
    emit(s, MachOp::Jmp { label: lrestore });
    if lfail != fail_l {
        emit(s, MachOp::Label(lfail));
        emit_restores(s, &regs);
        emit(s, MachOp::Jmp { label: fail_l });
    }
    s.in_cold = was;
    let _ = (ctx, ATOM_FALSE_TERM_BITS, MS_BIN);
    Ok(())
}

fn switch_key_bits(kind: SwitchKind, key: SwitchKey) -> Result<u64, CompileError> {
    match (kind, key) {
        (SwitchKind::Exact, SwitchKey::Small(v)) => match encode_small(v) {
            Some(b) => Ok(b),
            None => Err(err("switch key out of fixnum range")),
        },
        (SwitchKind::Exact, SwitchKey::Atom(a)) => Ok(encode_atom(a)),
        (SwitchKind::TupleArity, SwitchKey::Small(v)) => {
            if v < 0 {
                Err(err("negative tuple arity key"))
            } else {
                Ok(v as u64)
            }
        }
        (SwitchKind::TupleArity, SwitchKey::Atom(_)) => Err(err("atom key in tuple-arity switch")),
    }
}

fn sel_switch(
    s: &mut Sel,
    val: ValId,
    kind: SwitchKind,
    cases: &[SwitchCase],
    default: BlockId,
    default_args: &[ValId],
) -> Result<(), CompileError> {
    require(vtype(s, val) == ValType::Term, "switch on non-Term")?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let r = get(s, val, s1)?;
    let key_reg = match kind {
        SwitchKind::Exact => r,
        SwitchKind::TupleArity => {
            emit(
                s,
                MachOp::Load {
                    dst: s1,
                    base: r,
                    off: -(TAG_PRIMARY_BOXED as i32),
                },
            );
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shr,
                    dst: s1,
                    amt: 6,
                },
            );
            s1
        }
    };
    if switch_opt::select(s, key_reg, kind, cases, default, default_args)? {
        return Ok(());
    }
    let mut c = 0;
    while c < cases.len() {
        let bits = switch_key_bits(kind, cases[c].key)?;
        match imm32(Some(bits)) {
            Some(x) => emit(s, MachOp::CmpRI { a: key_reg, imm: x }),
            None => {
                emit(s, MachOp::MovRI { dst: s0, imm: bits });
                emit(s, MachOp::CmpRR { a: key_reg, b: s0 });
            }
        }
        let label = switch_opt::switch_edge(s, cases[c].target, &cases[c].args)?;
        emit(s, MachOp::Jcc { cond: Cond::Eq, label });
        c += 1;
    }
    edge_moves(s, default, default_args)?;
    emit(s, MachOp::Jmp { label: default.0 });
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
    if !s.plan.small[src.0 as usize] {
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
    }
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
    emit_const_bits(s, d, bits);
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
    let mut mask: u64 = 0;
    let mut i = 0;
    while i < regs.len() {
        mask |= 1u64 << (regs[i] & 63);
        i += 1;
    }
    s.rejoin.push((lback, mask));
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
        SsaInstr::UnboxI64 { dst, src, fail } => {
            if s.plan.unbox_noop[dst.0 as usize] {
                Ok(())
            } else {
                sel_unbox(s, *dst, *src, *fail)
            }
        }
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
            let nothrow = ci < s.nothrow.len() && s.nothrow[ci];
            if !ret_term && !nothrow {
                // Exceptions of non-Term callees are signalled through `exc_class` alone.
                emit(s, MachOp::MovRI { dst: s0, imm: 0 });
                emit(
                    s,
                    MachOp::Store {
                        src: s0,
                        base: ctx,
                        off: CTX_OFF_EXC_CLASS,
                    },
                );
            }
            let mut dl = Vec::with_capacity(args.len());
            let mut i = 0;
            while i < args.len() {
                dl.push(arg_loc(&s.ri, i)?);
                i += 1;
            }
            move_vals(s, args, &dl)?;
            let sp = next_safepoint(s);
            emit(
                s,
                MachOp::CallFunc {
                    func: callee.0,
                    safepoint: sp,
                },
            );
            let r0 = s.ri.rets[0];
            if !nothrow {
                exc_check(s, if ret_term { Some(r0) } else { None }, *exc);
            }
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
            // Static MFAs can take a direct BIF path. The fallback retains the
            // ordinary resolver and its exception and suspension protocol.
            // Keep the two safepoints reserved by lowering for BIF calls.
            inline_bif::sel_call_bif(
                s,
                *dst,
                *mod_atom,
                *fun_atom,
                args,
                *exc,
            )
        }
        SsaInstr::CallApply {
            dst,
            mod_val,
            fun_val,
            args,
            exc,
        } => {
            require(
                vtype(s, *mod_val) == ValType::Term && vtype(s, *fun_val) == ValType::Term,
                "apply operands must be Term",
            )?;
            let m = rt_val(s, *mod_val);
            let fv = rt_val(s, *fun_val);
            sel_dyn_call(
                s,
                RtSym::ApplyMfa,
                &[RtArg::Ctx, m, fv, RtArg::Imm(args.len() as u64)],
                args,
                *exc,
                *dst,
            )
        }
        SsaInstr::CallFun {
            dst,
            fun_val,
            args,
            exc,
        } => {
            require(
                vtype(s, *fun_val) == ValType::Term,
                "fun value must be Term",
            )?;
            let fv = rt_val(s, *fun_val);
            sel_dyn_call(
                s,
                RtSym::ApplyFun,
                &[RtArg::Ctx, fv, RtArg::Imm(args.len() as u64)],
                args,
                *exc,
                *dst,
            )
        }
        SsaInstr::ConstLiteral { dst, lit } => sel_const_literal(s, *dst, *lit),
        SsaInstr::MakeFun { dst, callee, free } => sel_make_fun(s, *dst, *callee, free),
        SsaInstr::Prim {
            dsts,
            op,
            args,
            fail,
        } => sel_prim(s, dsts, op, args, *fail),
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
            let cret = branch_fusion::recv_peek_message(s, *dst)?;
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
            let ignore_msgs = if recv_wait_ignores_messages(s.f, s.cur_b) { 1 } else { 0 };
            call_rt(
                s,
                RtSym::RecvWait,
                &[RtArg::Ctx, targ, RtArg::Imm(ignore_msgs)],
                sp,
            )?;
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
    let dsts = vals_locs(s, params)?;
    move_vals(s, args, &dsts)
}

fn sel_term(s: &mut Sel, t: &SsaTerm) -> Result<(), CompileError> {
    match t {
        SsaTerm::Return(vals) => {
            require(
                types_match(s, vals, &s.f.ret_types),
                "return count/type mismatch",
            )?;
            let mut dsts = Vec::with_capacity(vals.len());
            let mut i = 0;
            while i < vals.len() {
                dsts.push(ret_loc(&s.ri, i)?);
                i += 1;
            }
            move_vals(s, vals, &dsts)?;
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
            if s.cur_b == 0 && s.leaf_skip != u32::MAX {
                // Block 0 behind the leaf fast path: the leaf condition is known false here.
                if then_bb.0 == s.leaf_skip {
                    edge_moves(s, *else_bb, else_args)?;
                    emit(s, MachOp::Jmp { label: else_bb.0 });
                } else {
                    edge_moves(s, *then_bb, then_args)?;
                    emit(s, MachOp::Jmp { label: then_bb.0 });
                }
                let _ = cond;
                return Ok(());
            }
            let s0 = s.ri.s0;
            let fk = s.plan.fused[s.cur_b];
            let ct = if fk != usize::MAX {
                let f = s.f;
                let ins = &f.blocks[s.cur_b].instrs[fk];
                if let Some((test, val)) = type_guard::candidate(ins) {
                    if let Some((b_arity, arity)) =
                        type_guard::fused_tuple_arity(f, &s.plan.fused, s.cur_b)
                    {
                        if let SsaTerm::Branch {
                            then_bb: c_bb,
                            then_args: c_args,
                            else_bb: d_bb,
                            else_args: d_args,
                            ..
                        } = &f.blocks[b_arity].term
                        {
                            let yes = switch_opt::switch_edge(s, *c_bb, c_args)?;
                            let no_non_tuple = switch_opt::switch_edge(s, *else_bb, else_args)?;
                            let no_wrong_arity = if *d_bb == *else_bb && d_args == else_args {
                                no_non_tuple
                            } else {
                                switch_opt::switch_edge(s, *d_bb, d_args)?
                            };
                            return type_guard::tuple_arity_fused_branches(
                                s,
                                val,
                                arity,
                                yes,
                                no_non_tuple,
                                no_wrong_arity,
                                s.next_block,
                            );
                        }
                    }
                    let yes = switch_opt::switch_edge(s, *then_bb, then_args)?;
                    let no = switch_opt::switch_edge(s, *else_bb, else_args)?;
                    return type_guard::guard_branches(s, test, val, yes, no, s.next_block);
                }
                let term_lt = match ins {
                    SsaInstr::CmpLt { lhs, .. } => vtype(s, *lhs) == ValType::Term,
                    SsaInstr::Prim {
                        op: PrimOp::Cmp(c), ..
                    } => *c == CmpOp::Lt || *c == CmpOp::Ge,
                    _ => false,
                };
                if let SsaInstr::RecvPeek { dst, .. } = ins {
                    let cret = branch_fusion::recv_peek_message(s, *dst)?;
                    emit(s, MachOp::CmpRI { a: cret, imm: TERM_THE_NON_VALUE as i32 });
                    Cond::Ne
                } else if let Some((lhs, rhs, mode, negate)) =
                    branch_fusion::dynamic_eq(f, &s.plan.consts, ins)
                {
                    let yes = switch_opt::switch_edge(s, *then_bb, then_args)?;
                    let no = switch_opt::switch_edge(s, *else_bb, else_args)?;
                    let (equal, unequal) = if negate { (no, yes) } else { (yes, no) };
                    s.cur_k = fk;
                    return branch_fusion::eq_branches(s, mode, lhs, rhs, equal, unequal, s.next_block);
                } else if bs_test_ctx(&s.webs, ins).0 == u32::MAX
                    && branch_fusion::prim_branch_candidate(f, ins, *cond)
                {
                    let SsaInstr::Prim { op, args, fail, .. } = ins else {
                        return Err(err("internal: fused primitive branch mismatch"));
                    };
                    let yes = switch_opt::switch_edge(s, *then_bb, then_args)?;
                    let no = switch_opt::switch_edge(s, *else_bb, else_args)?;
                    s.cur_k = fk;
                    return hot_path::sel_prim_branch(s, op, args, *fail, yes, no, s.next_block);
                } else if term_lt {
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
            } else if then_args.is_empty() && else_args.is_empty() && else_bb.0 == next {
                emit(
                    s,
                    MachOp::Jcc {
                        cond: ct,
                        label: then_bb.0,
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
            let entry = &s.f.blocks[0].instrs;
            let entry_charged = if entry.is_empty() {
                false
            } else {
                match &entry[0] {
                    SsaInstr::RedsCheck { cost } => *cost > 0,
                    _ => false,
                }
            };
            if callee.0 == s.f.id.0 && entry_charged {
                // Self tail call -> loop back to the entry block (keeps the frame; the entry
                // block's leading RedsCheck still charges every iteration).
                require(
                    types_match(s, args, &s.f.param_types),
                    "self tail call argument mismatch",
                )?;
                let dsts = vals_locs(s, &s.f.blocks[0].params)?;
                move_vals(s, args, &dsts)?;
                emit(s, MachOp::Jmp { label: 0 });
                return Ok(());
            }
            let cf = &s.prog.functions[ci].ssa;
            require(
                types_match(s, args, &cf.param_types),
                "tail call argument count/type mismatch",
            )?;
            require(
                cf.ret_types == s.f.ret_types,
                "tail call return types differ from caller",
            )?;
            let mut dsts = Vec::with_capacity(args.len());
            let mut i = 0;
            while i < args.len() {
                dsts.push(arg_loc(&s.ri, i)?);
                i += 1;
            }
            move_vals(s, args, &dsts)?;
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
        SsaTerm::Switch {
            val,
            kind,
            cases,
            default,
            default_args,
        } => sel_switch(s, *val, *kind, cases, *default, default_args),
        SsaTerm::TailCallApply {
            mod_val,
            fun_val,
            args,
        } => {
            require(
                vtype(s, *mod_val) == ValType::Term && vtype(s, *fun_val) == ValType::Term,
                "apply operands must be Term",
            )?;
            let m = rt_val(s, *mod_val);
            let fv = rt_val(s, *fun_val);
            sel_dyn_tail(
                s,
                RtSym::ApplyMfa,
                &[RtArg::Ctx, m, fv, RtArg::Imm(args.len() as u64)],
                args,
            )
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            require(
                vtype(s, *fun_val) == ValType::Term,
                "fun value must be Term",
            )?;
            let fv = rt_val(s, *fun_val);
            sel_dyn_tail(
                s,
                RtSym::ApplyFun,
                &[RtArg::Ctx, fv, RtArg::Imm(args.len() as u64)],
                args,
            )
        }
        SsaTerm::TailCallBif {
            mod_atom,
            fun_atom,
            args,
        } => inline_bif::sel_tail_bif(
            s,
            *mod_atom,
            *fun_atom,
            args,
        ),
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

/// Registers written by `op`: `Some(r)` for exactly one, `None` for none; `all` is set when the
/// op may write any register or moves the stack pointer (calls, frame changes, labels).
fn op_writes(op: &MachOp, all: &mut bool) -> Option<u8> {
    match op {
        MachOp::MovRR { dst, .. }
        | MachOp::MovRI { dst, .. }
        | MachOp::Load { dst, .. }
        | MachOp::Lea { dst, .. }
        | MachOp::AluRR { dst, .. }
        | MachOp::AluRI { dst, .. }
        | MachOp::MulOvf { dst, .. }
        | MachOp::Shift { dst, .. }
        | MachOp::SetCC { dst, .. }
        | MachOp::LeaSym { dst, .. }
        | MachOp::PrimDesc { dst, .. }
        | MachOp::LoadIdx { dst, .. }
        | MachOp::Bswap { dst, .. }
        | MachOp::RorRI { dst, .. }
        | MachOp::FloatBin { dst, .. }
        | MachOp::FloatSqrt { dst, .. }
        | MachOp::FloatNeg { dst, .. }
        | MachOp::IntToFloat { dst, .. }
        | MachOp::FloatToInt { dst, .. } => Some(*dst),
        MachOp::FloatCmp { .. } => None,
        MachOp::Store { .. } | MachOp::CmpRR { .. } | MachOp::CmpRI { .. } | MachOp::Jcc { .. } => None,
        _ => {
            *all = true;
            None
        }
    }
}

const NO_SLOT: i64 = i64::MIN;
const NO_RESTORE: usize = usize::MAX;

struct SpillRestore {
    reg: u8,
    offset: i32,
    previous: usize,
    used: bool,
}

fn forget_slot(held: &mut [i64], off: i32) {
    for offset in held {
        if *offset > (off as i64) - 8 && *offset < (off as i64) + 8 {
            *offset = NO_SLOT;
        }
    }
}

/// When a load uses a carried copy, every cold continuation on its chain
/// must restore it. Each restore is marked at most once.
fn require_copy(mut previous: usize, restores: &mut [SpillRestore]) {
    while previous != NO_RESTORE && !restores[previous].used {
        let r = &mut restores[previous];
        r.used = true;
        previous = r.previous;
    }
}

/// Forward a stack-slot load from a register that holds the same value in
/// straight-line code. Calls, stack changes and joins forget the copies.
/// A fall-through continuation of a cold GC or yield can keep a copy
/// by reloading the slot before the cold jump. Only copies used for later
/// forwarded loads need this repair. Registers used by the continuation
/// itself are saved and restored independently by the selector.
fn forward_spill_loads(
    ops: &[MachOp],
    ri: &RegInfo,
    rejoin: &[(u32, u64)],
    num_labels: u32,
    jump_tables: &[JumpTable],
) -> Vec<MachOp> {
    let sp = ri.sp;
    let rj_of = rejoin_table(rejoin);
    // Never reload a pinned register or fs1, which encoder expansions can clobber.
    let mut trackable = [false; REG_LIMIT as usize];
    for (i, track) in trackable.iter_mut().enumerate() {
        let r = i as u8;
        *track = reg_allowed(ri, r) || r == ri.s0 || r == ri.s1 || freg_allowed(ri, r) || r == ri.fs0;
    }
    let mut held = [NO_SLOT; REG_LIMIT as usize];
    // A stale link is ignored when its register has no copy.
    let mut previous = [NO_RESTORE; REG_LIMIT as usize];
    let mut restores: Vec<SpillRestore> = Vec::new();
    // A rejoin is eligible if the only branch to it is its cold jump.
    let mut ranges = alloc::vec![None; rejoin.len()];
    let mut poisoned = alloc::vec![false; rejoin.len()];
    let mut jmps = alloc::vec![0u32; rejoin.len()];
    let mut targeted = alloc::vec![false; num_labels as usize];
    for table in jump_tables {
        for &label in &table.targets {
            targeted[label as usize] = true;
            let i = rejoin_lookup(&rj_of, label);
            if i != usize::MAX {
                poisoned[i] = true;
            }
        }
    }
    for op in ops {
        match op {
            MachOp::Jmp { label } => {
                targeted[*label as usize] = true;
                let i = rejoin_lookup(&rj_of, *label);
                if i != usize::MAX {
                    jmps[i] += 1;
                }
            }
            MachOp::Jcc { label, .. } => {
                targeted[*label as usize] = true;
                let i = rejoin_lookup(&rj_of, *label);
                if i != usize::MAX {
                    poisoned[i] = true;
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::with_capacity(ops.len());
    for op in ops {
        let mut emitted = false;
        match op {
            MachOp::Load { dst, base, off } if *base == sp => {
                if let Some(src) = held.iter().position(|&offset| offset == *off as i64) {
                    require_copy(previous[src], &mut restores);
                    if src != *dst as usize {
                        out.push(MachOp::MovRR { dst: *dst, src: src as u8 });
                    }
                    emitted = true;
                }
                let dst = (*dst & 63) as usize;
                held[dst] = if trackable[dst] { *off as i64 } else { NO_SLOT };
                previous[dst] = NO_RESTORE;
            }
            MachOp::Store { src, base, off } if *base == sp => {
                let src = (*src & 63) as usize;
                emitted = held[src] == *off as i64 && previous[src] == NO_RESTORE;
                if !emitted {
                    forget_slot(&mut held, *off);
                    if trackable[src] {
                        held[src] = *off as i64;
                        previous[src] = NO_RESTORE;
                    }
                }
            }
            MachOp::MovRR { dst, src } => {
                let d = (*dst & 63) as usize;
                let s = (*src & 63) as usize;
                if d == s {
                    emitted = true;
                } else if trackable[d] && (*dst < FPR_BASE) == (*src < FPR_BASE) {
                    held[d] = held[s];
                    previous[d] = previous[s];
                } else {
                    held[d] = NO_SLOT;
                    previous[d] = NO_RESTORE;
                }
            }
            MachOp::Label(label) => {
                let i = rejoin_lookup(&rj_of, *label);
                if i != usize::MAX && !poisoned[i] && jmps[i] == 1 && ranges[i].is_none() {
                    let first = restores.len();
                    let mask = rejoin[i].1;
                    for (reg, offset) in held.iter_mut().enumerate() {
                        if mask & (1u64 << reg) != 0 {
                            *offset = NO_SLOT;
                        } else if *offset != NO_SLOT {
                            restores.push(SpillRestore {
                                reg: reg as u8,
                                offset: *offset as i32,
                                previous: previous[reg],
                                used: false,
                            });
                            previous[reg] = restores.len() - 1;
                        }
                    }
                    ranges[i] = Some((first, restores.len()));
                } else if targeted[*label as usize] || i != usize::MAX {
                    held.fill(NO_SLOT);
                }
            }
            MachOp::Jmp { label } => {
                let i = rejoin_lookup(&rj_of, *label);
                if i != usize::MAX {
                    if let Some((first, end)) = ranges[i] {
                        for restore in &restores[first..end] {
                            if restore.used {
                                out.push(MachOp::Load {
                                    dst: restore.reg, base: sp, off: restore.offset,
                                });
                            }
                        }
                    } else {
                        poisoned[i] = true;
                    }
                }
                held.fill(NO_SLOT);
            }
            _ => {
                let mut all = false;
                if let Some(d) = op_writes(op, &mut all) {
                    held[(d & 63) as usize] = NO_SLOT;
                }
                if all {
                    held.fill(NO_SLOT);
                }
            }
        }
        if !emitted {
            out.push(op.clone());
        }
    }
    out
}

/// Label -> index of its (last) `rejoin` entry, dense by label (`usize::MAX` = none). Built
/// once: a scan of `rejoin` per jump was O(ops × cold rejoins) on large functions.
fn rejoin_table(rejoin: &[(u32, u64)]) -> Vec<usize> {
    let mut maxl = 0usize;
    let mut k = 0;
    while k < rejoin.len() {
        if rejoin[k].0 as usize + 1 > maxl {
            maxl = rejoin[k].0 as usize + 1;
        }
        k += 1;
    }
    let mut t: Vec<usize> = Vec::new();
    t.resize(maxl, usize::MAX);
    k = 0;
    while k < rejoin.len() {
        t[rejoin[k].0 as usize] = k;
        k += 1;
    }
    t
}

fn rejoin_lookup(table: &[usize], l: u32) -> usize {
    if (l as usize) < table.len() {
        table[l as usize]
    } else {
        usize::MAX
    }
}

/// Locates the start of the out-of-line cold section in `ops` without requiring `MachOp::GrowStack`.
/// Never classifies any hot block as cold. Shared by x86-64 SLS barrier pruning, x86-64 cold copy
/// outlining, and AArch64 cold-only `STP` pairing.
pub(crate) fn find_cold_start(ops: &[MachOp], ret0: u8, has_trailing_trap: bool) -> usize {
    if let Some(g) = ops.iter().position(|op| matches!(op, MachOp::GrowStack { .. })) {
        return g;
    }
    let mut first_cold = ops.len();
    for (idx, op) in ops.iter().enumerate() {
        if matches!(
            op,
            MachOp::CallRt {
                sym: RtSym::Yield
                    | RtSym::GcAlloc
                    | RtSym::BifAdd
                    | RtSym::BifSub
                    | RtSym::BifMul
                    | RtSym::BifCmp,
                ..
            }
        ) {
            first_cold = idx;
            break;
        }
    }
    let mut propagate_label: Option<u32> = None;
    let tail_end = if has_trailing_trap && matches!(ops.last(), Some(MachOp::Trap)) {
        ops.len() - 1
    } else {
        ops.len()
    };
    if tail_end >= 4 {
        let p_idx = tail_end - 4;
        if let [
            MachOp::Label(p),
            MachOp::MovRI { dst, imm },
            MachOp::FrameExit { .. },
            MachOp::Ret,
        ] = &ops[p_idx..tail_end]
        {
            if *dst == ret0 && *imm == TERM_THE_NON_VALUE {
                propagate_label = Some(*p);
                first_cold = first_cold.min(p_idx);
            }
        }
    }
    if first_cold >= ops.len() {
        return ops.len();
    }
    let is_uncond = |op: &MachOp| {
        matches!(
            op,
            MachOp::Ret
                | MachOp::Jmp { .. }
                | MachOp::TailJmpFunc { .. }
                | MachOp::TailJmpInd { .. }
                | MachOp::Trap
        )
    };
    let block_start = |mut idx: usize| -> Option<usize> {
        loop {
            if matches!(ops[idx], MachOp::Label(_)) {
                return Some(idx);
            }
            if idx == 0 {
                return None;
            }
            idx -= 1;
            if is_uncond(&ops[idx]) || matches!(ops[idx], MachOp::FrameEnter { .. }) {
                return None;
            }
        }
    };
    let Some(mut start) = block_start(first_cold) else {
        return ops.len();
    };
    if start == 0 || !is_uncond(&ops[start - 1]) {
        return ops.len();
    }
    if let Some(p) = propagate_label {
        while start > 1 && is_uncond(&ops[start - 1]) {
            let Some(prev_start) = block_start(start - 1) else {
                break;
            };
            if prev_start == 0 || !is_uncond(&ops[prev_start - 1]) {
                break;
            }
            let slice = &ops[prev_start..start];
            let ends_raise_to_p = match slice {
                [.., MachOp::Jmp { label }] if *label == p => true,
                [.., MachOp::Jmp { label }, MachOp::Trap] if has_trailing_trap && *label == p => true,
                _ => false,
            };
            let is_cold_stub = (matches!(slice.first(), Some(MachOp::Label(l)) if *l > p)
                || (ends_raise_to_p
                    && slice
                        .iter()
                        .any(|op| matches!(op, MachOp::CallRt { sym: RtSym::Raise, .. }))))
                && !slice.iter().any(|op| {
                    matches!(
                        op,
                        MachOp::FrameEnter { .. }
                            | MachOp::Ret
                            | MachOp::TailJmpFunc { .. }
                            | MachOp::TailJmpInd { .. }
                    )
                })
                && slice.iter().any(|op| matches!(op, MachOp::CallRt { .. }));
            if is_cold_stub {
                start = prev_start;
            } else {
                break;
            }
        }
    }
    start
}

/// Straight-line-speculation barrier (x86-64): a trap after every hot `ret`, `tail_jmp_func`,
/// `tail_jmp_ind`, hot-to-cold `jmp` (or `jmp` immediately before a `call`/`ret`/`grow_stack`),
/// and cold `tail_jmp_ind` / non-final `ret`. Hot-to-hot direct `jmp` and cold-tail function-end
/// `ret` (`propagate`) do not need a 2-byte `ud2` tail barrier.
/// AMD cores speculatively execute the bytes after an unconditional transfer before it
/// resolves; with the next block being a cold path (another `ret`, a stack switch and a runtime
/// `call`), that wrong-path code pops / pushes the return stack buffer and costs return
/// mispredictions on call-heavy code (measured: `fib(38)` 175 -> 152 ms in isolation).
fn sls_barriers(ops: &[MachOp]) -> Vec<MachOp> {
    let cold_start = find_cold_start(ops, X86_REGS.rets[0], false);
    let mut out = Vec::with_capacity(ops.len() + ops.len() / 8);
    let mut i = 0;
    while i < ops.len() {
        out.push(ops[i].clone());
        let mut next = i + 1;
        while matches!(ops.get(next), Some(MachOp::Label(_))) {
            next += 1;
        }
        let next_trap = matches!(ops.get(next), Some(MachOp::Trap));
        let need_barrier = if next_trap {
            false
        } else if i >= cold_start {
            // In cold code, only guard indirect tail-jumps or non-final `ret`s.
            matches!(&ops[i], MachOp::TailJmpInd { .. })
                || (matches!(&ops[i], MachOp::Ret) && next < ops.len())
        } else {
            // In hot code, always guard `ret` / tail-jumps (RSB & SLS protection on AMD cores),
            // and guard direct `jmp` only when straight-line speculation would fall into the
            // cold tail or an immediate call/ret/grow_stack.
            match &ops[i] {
                MachOp::Ret | MachOp::TailJmpInd { .. } | MachOp::TailJmpFunc { .. } => true,
                MachOp::Jmp { .. } => {
                    next >= cold_start
                        || matches!(
                            ops.get(next),
                            Some(
                                MachOp::Ret
                                    | MachOp::CallFunc { .. }
                                    | MachOp::CallInd { .. }
                                    | MachOp::CallRt { .. }
                                    | MachOp::GrowStack { .. }
                            )
                        )
                }
                _ => false,
            }
        };
        if need_barrier {
            out.push(MachOp::Trap);
        }
        i += 1;
    }
    out
}

/// Blocks ending in `Raise` / `Unreachable` (other than the entry) are laid out last.
fn is_cold_block(f: &SsaFunction, b: usize) -> bool {
    match &f.blocks[b].term {
        SsaTerm::Raise { .. } | SsaTerm::Unreachable => b != 0,
        _ => false,
    }
}

/// Preferred fall-through successor of `b` among unplaced, non-cold blocks: a `Jump` target,
/// or the `Branch` arm of the deeper loop nest (ties: `else`), so a loop body directly
/// follows its header and the only taken branch of an iteration is the back edge.
fn layout_next(f: &SsaFunction, depth: &[u32], placed: &[bool], b: usize) -> usize {
    let ok = |t: usize| t < f.blocks.len() && !placed[t] && !is_cold_block(f, t);
    match &f.blocks[b].term {
        SsaTerm::Jump { target, .. } => {
            let t = target.0 as usize;
            if ok(t) {
                t
            } else {
                usize::MAX
            }
        }
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            let (t, e) = (then_bb.0 as usize, else_bb.0 as usize);
            if ok(t) && ok(e) {
                if depth[t] > depth[e] {
                    t
                } else {
                    e
                }
            } else if ok(e) {
                e
            } else if ok(t) {
                t
            } else {
                usize::MAX
            }
        }
        _ => usize::MAX,
    }
}

/// Block order: greedy fall-through chains starting at the entry (then at the remaining
/// blocks in index order), cold blocks (ending in `Raise` / `Unreachable`) last.
fn block_layout(f: &SsaFunction, extra_cold: u32, elide: bool) -> Vec<usize> {
    let nb = f.blocks.len();
    let g = crate::opt::cfg::build(f);
    let loops = crate::opt::cfg::natural_loops(f, &g);
    let mut depth: Vec<u32> = Vec::new();
    depth.resize(nb, 0);
    let mut b = 0;
    while b < nb && b < loops.depth.len() {
        depth[b] = loops.depth[b];
        b += 1;
    }
    let mut placed: Vec<bool> = Vec::new();
    placed.resize(nb, false);
    // A leaf block behind a leaf fast path is (nearly) dead: keep it out of the hot chains.
    if (extra_cold as usize) < nb && extra_cold != 0 {
        placed[extra_cold as usize] = true;
    }
    let mut order: Vec<usize> = Vec::with_capacity(nb);
    let mut start = 0;
    while start < nb {
        if !placed[start] && !is_cold_block(f, start) {
            let mut cur = start;
            while cur != usize::MAX {
                placed[cur] = true;
                order.push(cur);
                cur = layout_next(f, &depth, &placed, cur);
            }
        }
        start += 1;
    }
    b = 0;
    while b < nb {
        if !placed[b] || (!elide && b as u32 == extra_cold) {
            placed[b] = true;
            order.push(b);
        }
        b += 1;
    }
    order
}

// ---------------------------------------------------------------------------------------------
// Register targeting (validated recoloring).
// ---------------------------------------------------------------------------------------------

/// Largest function (values) whose allocation is refined by `recolor`.
const RECOLOR_MAX_VALUES: usize = 1024;
/// Most recoloring attempts per function (each one re-runs the validator).
const RECOLOR_MAX_TRIES: usize = 160;

fn push_hint(hints: &mut Vec<(ValId, u8)>, v: ValId, r: u8) {
    hints.push((v, r));
}

/// Register hints: call arguments / results and returned values want their ABI registers, the
/// result of a two-address ALU op wants its left (for `Add` also its right) operand's register.
fn collect_hints(f: &SsaFunction, ri: &RegInfo, locs: &LocTable) -> Vec<(ValId, u8)> {
    let mut hints: Vec<(ValId, u8)> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::CallDirect { dsts, args, .. } => {
                    let mut i = 0;
                    while i < args.len() && i < ri.args.len() {
                        push_hint(&mut hints, args[i], ri.args[i]);
                        i += 1;
                    }
                    i = 0;
                    while i < dsts.len() && i < ri.rets.len() {
                        push_hint(&mut hints, dsts[i], ri.rets[i]);
                        i += 1;
                    }
                }
                SsaInstr::Add { dst, lhs, rhs, .. } | SsaInstr::Sub { dst, lhs, rhs, .. } | SsaInstr::Mul { dst, lhs, rhs, .. } => {
                    if let Some(PhysLoc::Reg(r)) = locs[lhs.0 as usize] {
                        push_hint(&mut hints, *dst, r);
                    }
                    if let SsaInstr::Add { .. } = &blk.instrs[k] {
                        if let Some(PhysLoc::Reg(r)) = locs[rhs.0 as usize] {
                            push_hint(&mut hints, *dst, r);
                        }
                    }
                }
                _ => {}
            }
            k += 1;
        }
        match &blk.term {
            SsaTerm::Return(vals) | SsaTerm::TailCallDirect { args: vals, .. } => {
                let regs = match &blk.term {
                    SsaTerm::Return(_) => ri.rets,
                    _ => ri.args,
                };
                let mut i = 0;
                while i < vals.len() && i < regs.len() {
                    push_hint(&mut hints, vals[i], regs[i]);
                    i += 1;
                }
            }
            _ => {}
        }
        b += 1;
    }
    hints
}

/// Values whose location is never read or written: constants used only as immediates and the
/// results of compares fused into their block's `Branch`.
fn phantom_values(f: &SsaFunction, plan: &Plan) -> Vec<bool> {
    let mut ph: Vec<bool> = Vec::new();
    ph.resize(f.val_types.len(), false);
    let mut v = 0;
    while v < ph.len() {
        if plan.skip_def[v] && plan.consts[v].is_some() {
            ph[v] = true;
        }
        v += 1;
    }
    let mut b = 0;
    while b < f.blocks.len() {
        let fk = plan.fused[b];
        if fk != usize::MAX {
            if let SsaTerm::Branch { cond, .. } = &f.blocks[b].term {
                ph[cond.0 as usize] = true;
            }
        }
        b += 1;
    }
    ph
}

fn witness_of(f: &SsaFunction, frame_size: u32, locs: &LocTable) -> FuncRegAllocWitness {
    let mut assignments: Vec<(ValId, PhysLoc)> = Vec::new();
    let mut v = 0;
    while v < locs.len() {
        if let Some(l) = locs[v] {
            assignments.push((ValId(v as u32), l));
        }
        v += 1;
    }
    FuncRegAllocWitness { func: f.id, frame_size, assignments }
}

/// Refine a validated allocation towards the register hints (`collect_hints`): move a value
/// from one register to the hinted one when the CompCert-style checker (`validate_regalloc`)
/// still accepts the whole allocation. Every accepted step is a validated allocation, so the
/// result is exactly as trustworthy as the input; it only removes copies around calls, returns
/// and two-address ALU ops (e.g. `fib`'s `n - 1` computed straight into the argument register).
/// After a failed move of `v` to `r` (in `l2`): relocate one phantom value occupying `r` to
/// another register so that the whole allocation validates.
#[allow(clippy::too_many_arguments)]
fn evict_phantom(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
    ri: &RegInfo,
    l2: &LocTable,
    phantom: &[bool],
    v: ValId,
    r: u8,
    frame: u32,
    tries: &mut usize,
) -> Option<(FuncRegAllocWitness, LocTable)> {
    let mut found: Option<(FuncRegAllocWitness, LocTable)> = None;
    let mut p = 0;
    while p < l2.len() && found.is_none() && *tries < RECOLOR_MAX_TRIES {
        if p != v.0 as usize && p < phantom.len() && phantom[p] && l2[p] == Some(PhysLoc::Reg(r)) {
            let mut a = 0;
            while a < ri.alloc.len() && found.is_none() && *tries < RECOLOR_MAX_TRIES {
                let x = ri.alloc[a];
                if x != r {
                    *tries += 1;
                    let mut l4 = l2.clone();
                    l4[p] = Some(PhysLoc::Reg(x));
                    let w4 = witness_of(f, frame, &l4);
                    if let Ok(l5) = validate_regalloc_w(f, lv, webs, target, &w4) {
                        found = Some((w4, l5));
                    }
                }
                a += 1;
            }
        }
        p += 1;
    }
    found
}


fn recolor(f: &SsaFunction, lv: &Liveness, webs: &BsWebs, target: Target, wit: FuncRegAllocWitness, locs: LocTable, phantom: &[bool]) -> (FuncRegAllocWitness, LocTable) {
    // Only unboxed / specialized functions (the hot ones): plain `Term` code keeps the
    // witness as is, at zero compile-time cost.
    let mut unboxed = false;
    let mut t = 0;
    while t < f.val_types.len() {
        if f.val_types[t] == ValType::I64 || f.val_types[t] == ValType::F64 {
            unboxed = true;
        }
        t += 1;
    }
    if !unboxed || f.val_types.len() > RECOLOR_MAX_VALUES {
        return (wit, locs);
    }
    let ri = reg_info(target);
    let hints = collect_hints(f, &ri, &locs);
    let mut cur_w = wit;
    let mut cur_l = locs;
    let mut tries = 0;
    let mut h = 0;
    // Two rounds: a later move can free the register an earlier hint wanted.
    while h < 2 * hints.len() && tries < RECOLOR_MAX_TRIES {
        let (v, r) = hints[h % hints.len()];
        let vi = v.0 as usize;
        let movable = match cur_l[vi] {
            // Hints are GPRs: an `F64` value in an FP register stays in its class.
            Some(PhysLoc::Reg(x)) => x != r && !is_fpr(x) && reg_allowed(&ri, r),
            _ => false,
        };
        if movable {
            tries += 1;
            let mut l2 = cur_l.clone();
            l2[vi] = Some(PhysLoc::Reg(r));
            let w2 = witness_of(f, cur_w.frame_size, &l2);
            match validate_regalloc_w(f, lv, webs, target, &w2) {
                Ok(l3) => {
                    cur_w = w2;
                    cur_l = l3;
                }
                Err(_) => {
                    // A never-materialized value (fused compare result, immediate-only
                    // constant) holding `r` only blocks it on paper: move it elsewhere.
                    if let Some((w3, l3)) = evict_phantom(f, lv, webs, target, &ri, &l2, phantom, v, r, cur_w.frame_size, &mut tries) {
                        cur_w = w3;
                        cur_l = l3;
                    }
                }
            }
        }
        h += 1;
    }
    (cur_w, cur_l)
}

/// Index of the regalloc witness `select_function` uses for function `id` (the backend cache
/// keys on the same choice).
pub fn find_witness(ws: &[FuncRegAllocWitness], id: FuncId) -> Option<usize> {
    // The oracle emits one witness per function in `FuncId` order: O(1) in the usual case
    // (a linear probe per function was O(functions²) on 27k-function programs). Any other
    // layout falls back to the scan; either way the witness is validated, never trusted.
    let at = id.0 as usize;
    if at < ws.len() && ws[at].func == id {
        return Some(at);
    }
    let mut i = 0;
    while i < ws.len() {
        if ws[i].func == id {
            break;
        }
        i += 1;
    }
    if i < ws.len() { Some(i) } else { None }
}

/// Record the first occurrence of each inline match state in a safepoint.
fn record_match_root(
    roots: &mut Vec<StackMapRoot>,
    web_seen: &mut [bool],
    web_base: u32,
    web: u32,
) {
    if web == BS_WEB_NONE {
        return;
    }
    let seen = web_seen[web as usize];
    web_seen[web as usize] = true;
    if !seen {
        roots.push(StackMapRoot {
            loc_kind: GcLocKind::StackSlot,
            root_kind: GcRootKind::BinaryMatchBase,
            reg_or_slot: (web_base + 32 * web) as i16,
        });
    }
}

fn skip_raw_root(raw_pos: &[bool], i: usize, web: u32) -> bool {
    web != BS_WEB_NONE || raw_pos[i]
}

fn record_value_root(
    roots: &mut Vec<StackMapRoot>,
    locs: &[Option<PhysLoc>],
    save_off: &[i32],
    i: usize,
    kind: GcRootKind,
    skip: bool,
    cold: bool,
) -> bool {
    if skip {
        return true;
    }
    let location = locs[i];
    let offset = match location {
        Some(PhysLoc::SpillSlot(offset)) => offset,
        Some(PhysLoc::Reg(reg)) => {
            let offset = save_off[(reg & 63) as usize];
            if !cold || offset < 0 {
                return false;
            }
            offset
        }
        None => return false,
    };
    roots.push(StackMapRoot {
        loc_kind: GcLocKind::StackSlot,
        root_kind: kind,
        reg_or_slot: offset as i16,
    });
    true
}

/// Is the instruction at `(b, k)` a cold safepoint (register-saving slow path)?
fn is_cold_safepoint(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    b: usize,
    k: usize,
) -> bool {
    let blk = &f.blocks[b];
    if k >= blk.instrs.len() {
        false
    } else if instr_is_safepoint_w(f, consts, webs, &blk.instrs[k]) {
        !instr_forces_spill_w(f, webs, &blk.instrs[k])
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
    webs: &BsWebs,
    locs: &LocTable,
    base: u32,
) -> (Vec<i32>, u32) {
    let nregs = REG_LIMIT as usize;
    let mut used: Vec<bool> = Vec::new();
    used.resize(nregs, false);
    let mut b = 0;
    while b < f.blocks.len() {
        let det = block_live_detail(f, lv, b);
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            if is_cold_safepoint(f, consts, webs, b, k) {
                let across = across_set(f, &det, b, k);
                let mut i = 0;
                while i < across.len() {
                    if let Some(PhysLoc::Reg(r)) = locs[across[i].0 as usize] {
                        used[(r & 63) as usize] = true;
                    }
                    i += 1;
                }
            }
            k += 1;
        }
        b += 1;
    }
    let mut off: Vec<i32> = Vec::new();
    off.resize(nregs, -1);
    let mut n = 0u32;
    let mut r = 0;
    while r < nregs {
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
    raw_pos: &[bool],
    webs: &BsWebs,
    web_base: u32,
    locs: &LocTable,
    save_off: &[i32],
    frame: u32,
) -> Result<Vec<MachSafepoint>, CompileError> {
    let f = &low.ssa;
    let mut out = Vec::with_capacity(low.safepoints.len());
    let mut i = 0;
    let mut ok = true;
    let mut web_seen: Vec<bool> = Vec::new();
    web_seen.resize(webs.count as usize, false);
    while i < low.safepoints.len() {
        let sp = &low.safepoints[i];
        let cold = is_cold_safepoint(f, consts, webs, sp.block as usize, sp.instr as usize);
        let mut roots = Vec::with_capacity(sp.roots.len());
        let mut wi = 0;
        while wi < web_seen.len() {
            web_seen[wi] = false;
            wi += 1;
        }
        let mut r = 0;
        while r < sp.roots.len() {
            let (v, kind) = sp.roots[r];
            let w = webs.of(v);
            // The GC relocates `bin` and rebases `base` in the frame's `BsMatchState`.
            record_match_root(&mut roots, &mut web_seen, web_base, w);
            // Constants are immediates (never heap pointers) and may never be materialized.
            let index = v.0 as usize;
            let not_root = skip_raw_root(raw_pos, index, w);
            let skip = consts[index].is_some() | not_root;
            ok &= record_value_root(&mut roots, locs, save_off, index, kind, skip, cold);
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

/// Returns `true` if `ops` contains any non-tail call to a BEAM function (direct or indirect).
/// Reserved `NativeThunk` calls run on the OS stack or bounded leaf helpers and never re-enter
/// BEAM code on the process stack.
fn has_nontail_beam_call(ops: &[MachOp]) -> bool {
    let mut i = 0;
    while i < ops.len() {
        match ops[i] {
            MachOp::CallInd { .. } => return true,
            MachOp::CallFunc { func, .. } => {
                if crate::abi_names::native_thunk::native_thunk_symbol(func).is_none() {
                    return true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Select and validate function `fi` (one step of `select_and_validate`; reads `prog` only,
/// so the driver can run it per function on all cores).
pub fn select_function(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
    nothrow: &[bool],
    compact_cold: bool,
) -> Result<PhysMachFunction, CompileError> {
    let low = &prog.functions[fi];
    let f = &low.ssa;
    let lv = compute_liveness(f);
    let webs = bs_webs_lv(f, &lv);
    let mut source = RegAllocSource::Baseline;
    let mut chosen: Option<(FuncRegAllocWitness, LocTable)> = None;
    if let Some(wi) = find_witness(regalloc, f.id) {
        match validate_regalloc_w(f, &lv, &webs, target, &regalloc[wi]) {
            Ok(locs) => {
                source = RegAllocSource::Witness;
                chosen = Some(compact_witness_spills(f, &lv, &webs, target, &regalloc[wi], locs));
            }
            Err(_) => source = RegAllocSource::BaselineAfterRejectedWitness,
        }
    }
    let (wit, locs) = match chosen {
        Some(c) => c,
        None => {
            // Exact-interference spill slots; the hull slots of plain linear scan only if
            // that colouring were ever rejected (both are validated, neither is trusted).
            let w = baseline_regalloc_w(f, &lv, &webs, target, true);
            match validate_regalloc_w(f, &lv, &webs, target, &w) {
                Ok(locs) => (w, locs),
                Err(_) => {
                    let w2 = baseline_regalloc_w(f, &lv, &webs, target, false);
                    let locs = validate_regalloc_w(f, &lv, &webs, target, &w2)?;
                    (w2, locs)
                }
            }
        }
    };
    let plan = make_plan(f, &webs, &locs, target);
    let phantom = phantom_values(f, &plan);
    let (wit, locs) = recolor(f, &lv, &webs, target, wit, locs, &phantom);
    let spill = wit.frame_size;
    let (save_off, save_bytes) = plan_save_area(f, &lv, &plan.consts, &webs, &locs, spill);
    let stack_base = spill + save_bytes;
    // Frame: spill slots | register save area | stack-allocated tuples | match states.
    let web_base = stack_base.saturating_add(stack_alloc_bytes(f));
    let content = web_base.saturating_add(32 * webs.count);
    let frame = frame_size_for(target, content);
    require(frame <= MAX_FRAME_BYTES, "stack frame too large")?;
    let mut safepoints = map_safepoints(
        low,
        &plan.consts,
        &plan.raw_pos,
        &webs,
        web_base,
        &locs,
        &save_off,
        frame,
    )?;
    let web_loc = web_locations(&webs, &locs, f.val_types.len());
    let ri = reg_info(target);
    let nb = f.blocks.len() as u32;
    let mut s = Sel {
        prog,
        f,
        target,
        ri,
        locs,
        plan,
        use_counts: Vec::new(),
        ops: Vec::new(),
        cold: Vec::new(),
        in_cold: false,
        next_label: nb,
        frame,
        stack_base,
        stack_cursor: 0,
        propagate: 0,
        propagate_used: false,
        sp_next: 0,
        skipped_safepoints: Vec::new(),
        save_off,
        det: BlockLive::empty(),
        cur_b: 0,
        cur_k: 0,
        next_block: u32::MAX,
        prims: Vec::new(),
        jump_tables: Vec::new(),
        webs,
        web_base,
        web_loc,
        bs_bound: None,
        heap_context: None,
        nothrow,
        leaf_skip: u32::MAX,
        elide_leaf: false,
        rejoin: Vec::new(),
        compact_cold,
    };
    s.propagate = new_label(&mut s);
    if !s.compact_cold {
        emit_entry_fast_return(&mut s);
    }
    // Prologue: stack-limit check before touching the frame.
    let grow_hot_start = s.ops.len();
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
    // Layout: entry first, fall-through chains (see `block_layout`), cold blocks last.
    let order = block_layout(f, s.leaf_skip, s.elide_leaf);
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
    // Elide single-predecessor `TestArity` blocks that were folded into a predecessor's
    // `TypeTest::Tuple` branch so they emit no dead code and fall-through targets match.
    let mut elided: Vec<bool> = Vec::new();
    elided.resize(f.blocks.len(), false);
    let mut ei = 0;
    while ei < order.len() {
        let a = order[ei];
        if a != 0 || s.leaf_skip == u32::MAX {
            if let Some((b_arity, _)) = type_guard::fused_tuple_arity(f, &s.plan.fused, a) {
                if s.plan.npred[b_arity] == 1
                    && b_arity as u32 != s.leaf_skip
                    && sp_base[b_arity] == sp_base[b_arity + 1]
                {
                    elided[b_arity] = true;
                }
            }
        }
        ei += 1;
    }
    let mut filtered_order: Vec<usize> = Vec::with_capacity(order.len());
    let mut fi = 0;
    while fi < order.len() {
        let b = order[fi];
        if !elided[b] {
            filtered_order.push(b);
        }
        fi += 1;
    }
    let order = filtered_order;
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
        s.det = block_live_detail(f, &lv, b);
        select_block(&mut s, b)?;
        if s.sp_next != sp_base[b + 1] {
            sp_ok = false;
        }
        oi += 1;
    }
    if !sp_ok || sp_base[f.blocks.len()] as usize != safepoints.len() {
        return Err(err("internal: safepoint numbering mismatch"));
    }
    let omit_grow = frame <= crate::abi_names::native_thunk::LEAF_MAX_FRAME_NO_GROW
        && !has_nontail_beam_call(&s.ops)
        && !has_nontail_beam_call(&s.cold);
    let mut all = if omit_grow {
        let mut v = Vec::with_capacity(s.ops.len() + s.cold.len() - 8);
        let mut k = 0;
        while k < grow_hot_start {
            v.push(s.ops[k].clone());
            k += 1;
        }
        let mut k = grow_hot_start + 5;
        while k < s.ops.len() {
            v.push(s.ops[k].clone());
            k += 1;
        }
        let mut k = 3;
        while k < s.cold.len() {
            v.push(s.cold[k].clone());
            k += 1;
        }
        v
    } else {
        let mut v = s.ops;
        v.append(&mut s.cold);
        v
    };
    if s.propagate_used {
        all.push(MachOp::Label(s.propagate));
        all.push(MachOp::MovRI {
            dst: ri.rets[0],
            imm: TERM_THE_NON_VALUE,
        });
        all.push(MachOp::FrameExit { frame });
        all.push(MachOp::Ret);
    }
    if !s.skipped_safepoints.is_empty() {
        omit_safepoints(&mut all, &mut safepoints, &s.skipped_safepoints);
    }
    let pre = peephole::elide_fallthrough_jmps(&all);
    let mut ops = forward_spill_loads(&pre, &ri, &s.rejoin, s.next_label, &s.jump_tables);
    ops = peephole::run(&ops, &mut s.jump_tables, &mut s.next_label, &ri, target);
    if target == Target::LinuxX86_64 {
        ops = sls_barriers(&ops);
    }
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
        jump_tables: s.jump_tables,
        safepoints,
        regalloc: wit,
        regalloc_source: source,
        prims: s.prims,
    })
}

// Shrink-wrap the frame around an entry guard's non-leaf path.
#[derive(Clone, Copy)]
enum EntryValue {
    Arg(u8),
    Imm(u64),
}

#[derive(Clone, Copy)]
enum EntryGuard {
    Compare(EntryValue, EntryValue, Cond),
    Guard(type_guard::GuardTest, u8),
}

/// Only registers and immediate constants are available before the frame and parameter moves.
fn entry_value(s: &Sel, v: ValId) -> Option<EntryValue> {
    let params = &s.f.blocks[0].params;
    if let Some(i) = params.iter().position(|p| *p == v) {
        return s.ri.args.get(i).copied().map(EntryValue::Arg);
    }
    s.plan.consts[v.0 as usize].map(EntryValue::Imm)
}

fn entry_guard(s: &Sel, ins: &SsaInstr) -> Option<EntryGuard> {
    if let Some((test, v)) = type_guard::candidate(ins) {
        let supported = match test {
            type_guard::GuardTest::Type(_) => true,
            type_guard::GuardTest::TaggedTuple { arity, tag_atom } => {
                arity < (1u32 << 24) && tag_atom < (1u32 << 24)
            }
            type_guard::GuardTest::TupleArity(_) => false,
        };
        if supported {
            if let EntryValue::Arg(reg) = entry_value(s, v)? {
                return Some(EntryGuard::Guard(test, reg));
            }
        }
        return None;
    }
    let (a, b, cmp) = match ins {
        SsaInstr::CmpEq { lhs, rhs, .. } => (*lhs, *rhs, Cond::Eq),
        SsaInstr::CmpLt { lhs, rhs, .. } if vtype(s, *lhs) == ValType::I64 => (*lhs, *rhs, Cond::Lt),
        SsaInstr::Prim { op: PrimOp::Cmp(CmpOp::EqExact | CmpOp::NeExact), args, fail: None, .. }
            if args.len() == 2 =>
        {
            let cmp = if matches!(ins, SsaInstr::Prim { op: PrimOp::Cmp(CmpOp::NeExact), .. }) {
                Cond::Ne
            } else {
                Cond::Eq
            };
            (args[0], args[1], cmp)
        }
        _ => return None,
    };
    if !matches!(vtype(s, a), ValType::I64 | ValType::Term) || vtype(s, a) != vtype(s, b) {
        return None;
    }
    if vtype(s, a) == ValType::Term && folded_operand(s.f, &s.plan.consts, ins).is_none() {
        return None;
    }
    let lhs = entry_value(s, a)?;
    let rhs = entry_value(s, b)?;
    if matches!((lhs, rhs), (EntryValue::Imm(_), EntryValue::Imm(_))) {
        return None;
    }
    Some(EntryGuard::Compare(lhs, rhs, cmp))
}

fn entry_constant(ins: &SsaInstr, consts: &[Option<u64>]) -> bool {
    match ins {
        SsaInstr::Line { .. } => true,
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstLiteral { dst, .. } => consts[dst.0 as usize].is_some(),
        _ => false,
    }
}

/// A return block with no stack/heap effects. Its arguments may be passed
/// through a block parameter, resolved here back to their incoming values.
fn entry_leaf(s: &Sel, bb: BlockId, args: &[ValId]) -> Option<Vec<EntryValue>> {
    if bb.0 == 0 {
        return None;
    }
    let block = s.f.blocks.get(bb.0 as usize)?;
    let SsaTerm::Return(vals) = &block.term else { return None };
    if vals.len() > s.ri.rets.len() || !block.instrs.iter().all(|ins| entry_constant(ins, &s.plan.consts)) {
        return None;
    }
    vals.iter().map(|&v| {
        match block.params.iter().position(|p| *p == v) {
            Some(i) => entry_value(s, *args.get(i)?),
            None => entry_value(s, v),
        }
    }).collect()
}

fn emit_entry_guard(s: &mut Sel, guard: EntryGuard, taken: bool, full: u32) {
    match guard {
        EntryGuard::Guard(test, reg) => {
            let leaf = new_label(s);
            let (yes, no) = if taken { (leaf, full) } else { (full, leaf) };
            type_guard::guard_branches_reg(s, test, reg, yes, no, leaf);
            emit(s, MachOp::Label(leaf));
        }
        EntryGuard::Compare(a, b, cond) => {
            let mut fail = if taken { negate_cond(cond) } else { cond };
            match (a, b) {
                (EntryValue::Arg(a), EntryValue::Arg(b)) => emit(s, MachOp::CmpRR { a, b }),
                (EntryValue::Arg(reg), EntryValue::Imm(bits)) =>
                    emit_entry_immediate(s, reg, bits),
                (EntryValue::Imm(bits), EntryValue::Arg(reg)) => {
                    emit_entry_immediate(s, reg, bits);
                    fail = match fail {
                        Cond::Lt => Cond::Gt,
                        Cond::Ge => Cond::Le,
                        eq => eq,
                    };
                }
                // Two constants never form an entry guard.
                (EntryValue::Imm(_), EntryValue::Imm(_)) => {}
            }
            emit(s, MachOp::Jcc { cond: fail, label: full });
        }
    }
}

fn emit_entry_immediate(s: &mut Sel, reg: u8, bits: u64) {
    if let Some(imm) = imm32(Some(bits)) {
        emit(s, MachOp::CmpRI { a: reg, imm });
    } else {
        let tmp = s.ri.s0;
        emit_const_bits(s, tmp, bits);
        emit(s, MachOp::CmpRR { a: reg, b: tmp });
    }
}

/// Move arguments in parallel before materializing constants, since some
/// argument and return registers overlap.
fn emit_entry_return(s: &mut Sel, vals: &[EntryValue]) {
    let mut srcs = Vec::new();
    let mut dsts = Vec::new();
    for (i, &value) in vals.iter().enumerate() {
        if let EntryValue::Arg(reg) = value {
            srcs.push(MLoc::Reg(reg));
            dsts.push(MLoc::Reg(s.ri.rets[i]));
        }
    }
    parallel_move(s, &srcs, &dsts);
    for (i, &value) in vals.iter().enumerate() {
        if let EntryValue::Imm(bits) = value {
            emit_const_bits(s, s.ri.rets[i], bits);
        }
    }
    emit(s, MachOp::Ret);
}

/// Before entering the frame, run a pure entry test and its leaf return.
/// The non-leaf path retains the regular entry reduction charge. The leaf
/// executes straight-line, allocation-free code and cannot close a cycle.
fn emit_entry_fast_return(s: &mut Sel) {
    let entry = &s.f.blocks[0];
    let test = s.plan.fused[0];
    if test == usize::MAX || test == 0
        || !matches!(entry.instrs[0], SsaInstr::RedsCheck { cost: 1..=4095 })
        || !entry.instrs[1..test].iter().all(|ins| entry_constant(ins, &s.plan.consts))
    {
        return;
    }
    let Some(guard) = entry_guard(s, &entry.instrs[test]) else {
        return;
    };
    let SsaTerm::Branch {
        then_bb,
        then_args,
        else_bb,
        else_args,
        ..
    } = &entry.term else {
        return;
    };
    if then_bb == else_bb { return; }
    let (leaf, taken, vals) = if let Some(vals) = entry_leaf(s, *then_bb, then_args) {
        (*then_bb, true, vals)
    } else if let Some(vals) = entry_leaf(s, *else_bb, else_args) {
        (*else_bb, false, vals)
    } else {
        return;
    };
    let full = new_label(s);
    emit_entry_guard(s, guard, taken, full);
    emit_entry_return(s, &vals);
    emit(s, MachOp::Label(full));

    // The framed test is dead when only the prologue can enter block 0.
    // The predecessor counts already include exceptional control-flow edges.
    let self_tail_call = s.f.blocks.iter().any(|b| {
        matches!(b.term, SsaTerm::TailCallDirect { callee, .. } if callee == s.f.id)
    });
    if s.plan.npred[0] == 0 && !self_tail_call {
        s.leaf_skip = leaf.0;
        s.elide_leaf = s.plan.npred[leaf.0 as usize] == 1;
    }
}
// ---------------------------------------------------------------------------------------------
// Exception-free functions.
// ---------------------------------------------------------------------------------------------

/// Instructions that can never raise (or call code that raises): constants, unboxed / checked
/// arithmetic (overflow leaves through a side exit), compares, reduction / heap checks (a yield
/// or GC never raises into compiled code: beamrt kills a process instead of resuming it with
/// an exception, and stack exhaustion ends the process), boxing, tuples, direct calls to
/// exception-free functions.
fn instr_nothrow(nf: usize, nt: &[bool], f: &SsaFunction, i: &SsaInstr) -> bool {
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::UnboxI64 { .. }
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::MakeCons { .. } => true,
        SsaInstr::Add { dst, .. } | SsaInstr::Sub { dst, .. } | SsaInstr::Mul { dst, .. } => {
            is_i64(&f.val_types[dst.0 as usize])
        }
        SsaInstr::CmpEq { lhs, .. } | SsaInstr::CmpLt { lhs, .. } => is_i64(&f.val_types[lhs.0 as usize]),
        SsaInstr::CallDirect { callee, .. } => {
            let c = callee.0 as usize;
            c < nf && nt[c]
        }
        _ => false,
    }
}

/// `t == ValType::I64` (a `match`, so the extracted model needs no `PartialEq` instance).
fn is_i64(t: &ValType) -> bool {
    matches!(t, ValType::I64)
}

fn term_nothrow(nf: usize, nt: &[bool], t: &SsaTerm) -> bool {
    match t {
        SsaTerm::Return(_) | SsaTerm::Jump { .. } | SsaTerm::Branch { .. } | SsaTerm::Unreachable => true,
        SsaTerm::TailCallDirect { callee, .. } => {
            let c = callee.0 as usize;
            c < nf && nt[c]
        }
        _ => false,
    }
}

/// `function_nothrow` of one block (its instructions and terminator).
fn block_nothrow(nf: usize, nt: &[bool], f: &SsaFunction, blk: &SsaBlock) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < blk.instrs.len() {
        if !instr_nothrow(nf, nt, f, &blk.instrs[k]) {
            ok = false;
        }
        k += 1;
    }
    if !term_nothrow(nf, nt, &blk.term) {
        ok = false;
    }
    ok
}

fn function_nothrow(nf: usize, nt: &[bool], f: &SsaFunction) -> bool {
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        if !block_nothrow(nf, nt, f, &f.blocks[b]) {
            ok = false;
        }
        b += 1;
    }
    ok
}

/// Greatest fixpoint of `function_nothrow` over the call graph (a recursive function whose
/// own code cannot raise cannot raise: every exception starts at a raising instruction).
pub fn compute_nothrow(prog: &LowProgram) -> Vec<bool> {
    compute_nothrow_in(prog)
}

/// Read access to the functions of a program, for `compute_nothrow_in` (keeps the verified
/// fixpoint independent of the lowered-program layout).
pub trait FuncTable {
    fn func_count(&self) -> usize;
    fn func(&self, i: usize) -> &SsaFunction;
}

impl FuncTable for LowProgram {
    fn func_count(&self) -> usize {
        self.functions.len()
    }
    fn func(&self, i: usize) -> &SsaFunction {
        &self.functions[i].ssa
    }
}

/// `compute_nothrow` over any function table (`fs.func(i)` = function `i`).
pub fn compute_nothrow_in<T: FuncTable>(fs: &T) -> Vec<bool> {
    let n = fs.func_count();
    let mut nt: Vec<bool> = Vec::new();
    nt.resize(n, true);
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds <= n {
        changed = false;
        let mut i = 0;
        while i < n {
            if nt[i] && !function_nothrow(n, &nt, fs.func(i)) {
                nt[i] = false;
                changed = true;
            }
            i += 1;
        }
        rounds += 1;
    }
    nt
}

/// What `function_nothrow` reads of one lowered function, independent of the other
/// functions: whether its own code can raise whatever its callees do (`local = false`), and
/// the direct callees (`CallDirect` / `TailCallDirect`, in code order, with repeats) whose
/// `nt` bit it reads. Lets a cached backend compute `compute_nothrow` without the bodies of
/// unchanged functions (`compute_nothrow_from_summaries`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NothrowSummary {
    pub local: bool,
    pub callees: Vec<u32>,
}

/// `NothrowSummary` of `f` (same per-instruction rules as `instr_nothrow` / `term_nothrow`).
pub fn nothrow_summary(f: &SsaFunction) -> NothrowSummary {
    let mut local = true;
    let mut callees: Vec<u32> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        if !block_summary(f, &f.blocks[b], &mut callees) {
            local = false;
        }
        b += 1;
    }
    NothrowSummary { local, callees }
}

/// `nothrow_summary` of one block: appends its direct callees (in code order) to `callees`
/// and returns whether its own code cannot raise.
fn block_summary(f: &SsaFunction, blk: &SsaBlock, callees: &mut Vec<u32>) -> bool {
    let mut local = true;
    let mut k = 0;
    while k < blk.instrs.len() {
        match &blk.instrs[k] {
            SsaInstr::CallDirect { callee, .. } => callees.push(callee.0),
            ins => {
                if !instr_nothrow_local(f, ins) {
                    local = false;
                }
            }
        }
        k += 1;
    }
    match &blk.term {
        SsaTerm::TailCallDirect { callee, .. } => callees.push(callee.0),
        SsaTerm::Return(_) | SsaTerm::Jump { .. } | SsaTerm::Branch { .. } | SsaTerm::Unreachable => {}
        _ => local = false,
    }
    local
}

/// `instr_nothrow` of an instruction that is not a `CallDirect` (no `nt` read).
fn instr_nothrow_local(f: &SsaFunction, i: &SsaInstr) -> bool {
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::UnboxI64 { .. }
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::MakeCons { .. } => true,
        SsaInstr::Add { dst, .. } | SsaInstr::Sub { dst, .. } | SsaInstr::Mul { dst, .. } => {
            is_i64(&f.val_types[dst.0 as usize])
        }
        SsaInstr::CmpEq { lhs, .. } | SsaInstr::CmpLt { lhs, .. } => is_i64(&f.val_types[lhs.0 as usize]),
        _ => false,
    }
}

/// `compute_nothrow` from the summaries of every function (`sums[i]` of function `i`): the
/// same greatest fixpoint, as the complement of what reaches a raising function. A function
/// raises iff its own code can raise, it calls a function outside the program, or it calls a
/// function that raises.
pub fn compute_nothrow_from_summaries(sums: &[NothrowSummary]) -> Vec<bool> {
    let n = sums.len();
    // Reverse call graph in CSR form (callers of each callee inside the program).
    let mut deg: Vec<u32> = Vec::new();
    deg.resize(n + 1, 0);
    let mut i = 0;
    while i < n {
        let cs = &sums[i].callees;
        let mut k = 0;
        while k < cs.len() {
            let c = cs[k] as usize;
            if c < n {
                deg[c + 1] += 1;
            }
            k += 1;
        }
        i += 1;
    }
    let mut c = 0;
    while c < n {
        deg[c + 1] += deg[c];
        c += 1;
    }
    let mut fill: Vec<u32> = Vec::new();
    fill.resize(n, 0);
    let mut callers: Vec<u32> = Vec::new();
    callers.resize(deg[n] as usize, 0);
    i = 0;
    while i < n {
        let cs = &sums[i].callees;
        let mut k = 0;
        while k < cs.len() {
            let c = cs[k] as usize;
            if c < n {
                callers[(deg[c] + fill[c]) as usize] = i as u32;
                fill[c] += 1;
            }
            k += 1;
        }
        i += 1;
    }
    // Seeds: functions that raise on their own (or call outside the program).
    let mut nt: Vec<bool> = Vec::new();
    nt.resize(n, true);
    let mut work: Vec<u32> = Vec::new();
    i = 0;
    while i < n {
        let mut raises = !sums[i].local;
        let cs = &sums[i].callees;
        let mut k = 0;
        while k < cs.len() {
            if cs[k] as usize >= n {
                raises = true;
            }
            k += 1;
        }
        if raises {
            nt[i] = false;
            work.push(i as u32);
        }
        i += 1;
    }
    // Propagate to callers (each function enters the worklist at most once).
    let mut at = 0;
    while at < work.len() {
        let f = work[at] as usize;
        let mut k = deg[f] as usize;
        while k < deg[f + 1] as usize {
            let g = callers[k] as usize;
            if nt[g] {
                nt[g] = false;
                work.push(g as u32);
            }
            k += 1;
        }
        at += 1;
    }
    nt
}

/// Small functions (`<= COMPACT_COLD_MIN_INSTRS` SSA instructions + terminators) stay
/// fast-pathed even when cold, protecting thin hot wrappers without module-name heuristics.
pub const COMPACT_COLD_MIN_INSTRS: usize = 16;

/// Per-function summary used by `compute_compact_cold_from_summaries` so a cached backend
/// can compute whole-program coldness without loading unchanged function bodies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompactColdSummary {
    pub small: bool,
    pub has_loop: bool,
    pub callees: Vec<u32>,
    pub make_funs: Vec<u32>,
}

/// Extract `CompactColdSummary` for one lowered SSA function.
pub fn compact_cold_summary(f: &SsaFunction) -> CompactColdSummary {
    let mut ninstr: usize = 0;
    let mut callees: Vec<u32> = Vec::new();
    let mut make_funs: Vec<u32> = Vec::new();
    let mut b = 0usize;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        ninstr += blk.instrs.len() + 1;
        let mut k = 0usize;
        while k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::CallDirect { callee, .. } => callees.push(callee.0),
                SsaInstr::MakeFun { callee, .. } => make_funs.push(callee.0),
                _ => {}
            }
            k += 1;
        }
        if let SsaTerm::TailCallDirect { callee, .. } = &blk.term {
            callees.push(callee.0);
        }
        b += 1;
    }
    let g = crate::opt::cfg::build(f);
    let loops = crate::opt::cfg::natural_loops(f, &g);
    let mut has_loop = false;
    let mut lb = 0usize;
    while lb < loops.depth.len() {
        if loops.depth[lb] > 0 {
            has_loop = true;
        }
        lb += 1;
    }
    CompactColdSummary {
        small: ninstr <= COMPACT_COLD_MIN_INSTRS,
        has_loop,
        callees,
        make_funs,
    }
}

/// Whole-program O(V + E) call-graph coldness analysis from per-function summaries.
///
/// Marks a function as a **hot seed** if it has a natural loop, self-recursion, or lies on a
/// mutual-recursion cycle (`|SCC| > 1`, computed with iterative Tarjan SCC). Propagates
/// hotness 1 hop along direct calls from hot seeds, and marks `MakeFun` closure bodies hot
/// when constructed by a hot function or by any direct caller of a hot seed (e.g. a wrapper
/// passing a closure to `lists:map` / `lists:foldl`). Remaining functions with
/// `ninstr > COMPACT_COLD_MIN_INSTRS` are marked `compact_cold = true`.
pub fn compute_compact_cold_from_summaries(sums: &[CompactColdSummary]) -> Vec<bool> {
    let n = sums.len();
    let none = u32::MAX;
    let mut index: Vec<u32> = Vec::new();
    index.resize(n, none);
    let mut low: Vec<u32> = Vec::new();
    low.resize(n, 0);
    let mut on_stack = crate::opt::util::BitSet::new(n);
    let mut scc_stack: crate::opt::util::Stack<u32> = crate::opt::util::Stack::new();
    let mut hot_seed = crate::opt::util::BitSet::new(n);
    let mut counter: u32 = 0;

    // 1. Mark natural-loop seeds and run iterative Tarjan SCC for self/mutual recursion.
    let mut root = 0usize;
    while root < n {
        if sums[root].has_loop {
            hot_seed.insert(root);
        }
        if index[root] == none {
            let mut work: crate::opt::util::Stack<(u32, u32)> = crate::opt::util::Stack::new();
            work.push((root as u32, 0));
            index[root] = counter;
            low[root] = counter;
            counter += 1;
            scc_stack.push(root as u32);
            on_stack.insert(root);
            while !work.is_empty() {
                let top = work.top_mut();
                let (v, k) = *top;
                let vu = v as usize;
                let cs = &sums[vu].callees;
                if (k as usize) < cs.len() {
                    top.1 = k + 1;
                    let w = cs[k as usize] as usize;
                    if w < n {
                        if w == vu {
                            hot_seed.insert(vu);
                        }
                        if index[w] == none {
                            index[w] = counter;
                            low[w] = counter;
                            counter += 1;
                            scc_stack.push(w as u32);
                            on_stack.insert(w);
                            work.push((w as u32, 0));
                        } else if on_stack.contains(w) && index[w] < low[vu] {
                            low[vu] = index[w];
                        }
                    }
                } else {
                    work.take();
                    if !work.is_empty() {
                        let parent = work.top_mut().0 as usize;
                        if low[vu] < low[parent] {
                            low[parent] = low[vu];
                        }
                    }
                    if low[vu] == index[vu] {
                        let mut members: Vec<u32> = Vec::new();
                        let mut done = false;
                        while !done {
                            let x = scc_stack.take();
                            on_stack.clear_bit(x as usize);
                            members.push(x);
                            if x as usize == vu {
                                done = true;
                            }
                        }
                        if members.len() > 1 {
                            let mut m = 0usize;
                            while m < members.len() {
                                hot_seed.insert(members[m] as usize);
                                m += 1;
                            }
                        }
                    }
                }
            }
        }
        root += 1;
    }

    // 2. Propagate 1 hop along direct calls from hot seeds, and protect MakeFun closure
    //    bodies created by hot functions or by direct callers of hot seeds.
    let mut hot = crate::opt::util::BitSet::new(n);
    let mut u = 0usize;
    while u < n {
        let is_seed = hot_seed.contains(u);
        if is_seed {
            hot.insert(u);
        }
        let cs = &sums[u].callees;
        let mut calls_seed = false;
        let mut k = 0usize;
        while k < cs.len() {
            let c = cs[k] as usize;
            if c < n {
                if is_seed {
                    hot.insert(c);
                }
                if hot_seed.contains(c) {
                    calls_seed = true;
                }
            }
            k += 1;
        }
        if is_seed || calls_seed {
            let mfs = &sums[u].make_funs;
            let mut m = 0usize;
            while m < mfs.len() {
                let mf = mfs[m] as usize;
                if mf < n {
                    hot.insert(mf);
                }
                m += 1;
            }
        }
        u += 1;
    }

    // 3. Large non-hot functions use compact cold codegen.
    let mut cold: Vec<bool> = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        cold.push(!hot.contains(i) && !sums[i].small);
        i += 1;
    }
    cold
}

/// Whole-program O(V + E) call-graph coldness analysis over `prog`.
pub fn compute_compact_cold(prog: &LowProgram) -> Vec<bool> {
    let n = prog.functions.len();
    let mut sums: Vec<CompactColdSummary> = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        sums.push(compact_cold_summary(&prog.functions[i].ssa));
        i += 1;
    }
    compute_compact_cold_from_summaries(&sums)
}

pub fn select_and_validate(
    prog: &LowProgram,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
) -> Result<PhysMachProgram, CompileError> {
    let mut functions = Vec::with_capacity(prog.functions.len());
    let nothrow = compute_nothrow(prog);
    let compact_cold = compute_compact_cold(prog);
    let mut i = 0;
    while i < prog.functions.len() {
        functions.push(select_function(
            prog,
            i,
            target,
            regalloc,
            &nothrow,
            compact_cold[i],
        )?);
        i += 1;
    }
    Ok(PhysMachProgram {
        atom_table: prog.atom_table.clone(),
        functions,
        exports: prog.exports.clone(),
        literals: prog.literals.clone(),
        on_load: prog.on_load.clone(),
        records: prog.records.clone(),
    })
}

/// Bit test helper re-exported for tests of the validator.
pub fn live_in_contains(lv: &Liveness, b: usize, v: ValId) -> bool {
    lv.contains(b, v)
}

mod binary_part;
mod flatmap;
mod byte_scan;
mod heap_match;
mod hot_path;
mod inline_bif;
mod match_read;
mod match_segment;
mod switch_opt;
mod type_guard;

fn register_primitive(s: &mut Sel, op: &PrimOp) -> u32 {
    let local = s.prims.len() as u32;
    s.prims.push(op.clone());
    local
}

/// Select one block (instructions, then terminator). Kept separate so no `?` sits inside a
/// nested loop (Charon/Aeneas restriction).
fn select_block(s: &mut Sel, b: usize) -> Result<(), CompileError> {
    s.cur_b = b;
    let f = s.f;
    let blk = &f.blocks[b];
    let fused = s.plan.fused[b];
    s.bs_bound = entry_bs_bound(s, b);
    s.heap_context = None;
    if !s.compact_cold {
        byte_scan::select(s, b)?;
    }
    let mut k = 0;
    while k < blk.instrs.len() {
        s.cur_k = k;
        if k != fused {
            sel_instr(s, &blk.instrs[k])?;
            update_bs_bound(s, &blk.instrs[k]);
        }
        k += 1;
    }
    s.cur_k = blk.instrs.len();
    sel_term(s, &blk.term)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JumpTable {
    /// Label of the indirect dispatch, with its index in the first scratch register.
    pub dispatch: u32,
    /// Labels indexed by the checked selector value.
    pub targets: Vec<u32>,
}

fn skip_safepoint(s: &mut Sel) {
    let index = next_safepoint(s);
    s.skipped_safepoints.push(index);
}

/// Register allocation keeps the original safepoint numbering. Once selection
/// proves a slow call unreachable, compact its maps and rewrite call indices.
fn omit_safepoints(ops: &mut [MachOp], safepoints: &mut Vec<MachSafepoint>, skipped: &[u32]) {
    let mut remap = alloc::vec![0; safepoints.len()];
    for &index in skipped {
        remap[index as usize] = NO_SAFEPOINT;
    }
    let original = core::mem::take(safepoints);
    safepoints.reserve_exact(original.len() - skipped.len());
    for (index, map) in original.into_iter().enumerate() {
        if remap[index] != NO_SAFEPOINT {
            remap[index] = safepoints.len() as u32;
            safepoints.push(map);
        }
    }
    for op in ops {
        match op {
            MachOp::CallFunc { safepoint, .. }
            | MachOp::CallRt { safepoint, .. }
            | MachOp::CallInd { safepoint, .. } if *safepoint != NO_SAFEPOINT => {
                *safepoint = remap[*safepoint as usize];
            }
            _ => {}
        }
    }
}

fn sel_recv_next(s: &mut Sel, dsts: &[ValId], args: &[ValId], fail: Option<BlockId>) -> Result<(), CompileError> {
    require(dsts.is_empty() && args.is_empty() && fail.is_none(), "RecvNext shape")?;
    let safepoint = next_safepoint(s);
    emit(s, MachOp::CallFunc {
        func: crate::abi_names::native_thunk::NativeThunk::RecvNext.func_id(),
        safepoint,
    });
    Ok(())
}
/// Keep the oracle's register choices. Large spill frames can come from
/// overlapping linear live ranges even when most values are on disjoint
/// paths. Reuse the baseline CFG slot coloring for those frames and verify
/// the new assignment with the same checker used for the incoming witness.
fn compact_witness_spills(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
    witness: &FuncRegAllocWitness,
    locs: LocTable,
) -> (FuncRegAllocWitness, LocTable) {
    // Limit the extra coloring pass to functions with substantial spill
    // storage. Small frames already fit the normal process stack budget.
    if witness.frame_size < 256 * 8 {
        return (witness.clone(), locs);
    }
    let kinds: Vec<u8> = locs
        .iter()
        .map(|loc| u8::from(matches!(loc, Some(PhysLoc::SpillSlot(_)))) * 2)
        .collect();
    let (slots, count) = color_spill_slots(f, lv, &kinds);
    if count >= witness.frame_size / 8 {
        return (witness.clone(), locs);
    }
    let assignments = witness
        .assignments
        .iter()
        .map(|&(value, loc)| {
            let compact = match loc {
                PhysLoc::SpillSlot(_) => PhysLoc::SpillSlot((slots[value.0 as usize] * 8) as i32),
                PhysLoc::Reg(_) => loc,
            };
            (value, compact)
        })
        .collect();
    let compact = FuncRegAllocWitness {
        func: witness.func,
        frame_size: count * 8,
        assignments,
    };
    if let Ok(compact_locs) = validate_regalloc_w(f, lv, webs, target, &compact) {
        (compact, compact_locs)
    } else {
        (witness.clone(), locs)
    }
}

mod branch_fusion;
mod peephole;

#[cfg(test)]
mod sls_cold_tests {
    use super::*;

    #[test]
    fn sls_barriers_and_find_cold_start_agree_on_raise_propagate_tail() {
        let ret0 = X86_REGS.rets[0];
        // Hot body with hot->hot Jmp, hot Ret, hot TailJmpFunc, hot TailJmpInd,
        // hot->cold Jmp, followed by cold raise stub + propagate tail.
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 24 },
            MachOp::Jmp { label: 1 }, // hot -> hot (next is MovRR)
            MachOp::Label(1),
            MachOp::MovRR { dst: ret0, src: X86_REGS.args[0] },
            MachOp::Ret, // hot Ret -> keeps Trap
            MachOp::Label(2),
            MachOp::TailJmpFunc { func: 7 }, // hot TailJmpFunc -> keeps Trap
            MachOp::Label(3),
            MachOp::TailJmpInd { reg: X86_REGS.args[0] }, // hot TailJmpInd -> keeps Trap
            MachOp::Label(4),
            MachOp::Jmp { label: 1 }, // hot -> cold boundary -> keeps Trap
            // Cold raise stub jumping to propagate label 5
            MachOp::Label(6),
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::Jmp { label: 5 },
            // Cold propagate tail at end of function
            MachOp::Label(5),
            MachOp::MovRI { dst: ret0, imm: TERM_THE_NON_VALUE },
            MachOp::FrameExit { frame: 24 },
            MachOp::Ret, // cold final Ret -> omits Trap
        ];

        let before_cold = find_cold_start(&ops, ret0, false);
        assert_eq!(ops[before_cold], MachOp::Label(6));

        let with_sls = sls_barriers(&ops);
        let after_cold = find_cold_start(&with_sls, ret0, true);
        assert_eq!(with_sls[after_cold], MachOp::Label(6));

        // Hot -> hot Jmp does NOT get a Trap.
        assert_eq!(with_sls[1], MachOp::Jmp { label: 1 });
        assert_eq!(with_sls[2], MachOp::Label(1));

        // Hot Ret, TailJmpFunc, TailJmpInd, and hot->cold Jmp DO get a Trap.
        let ret_pos = with_sls.iter().position(|op| matches!(op, MachOp::Ret)).unwrap();
        assert_eq!(with_sls[ret_pos + 1], MachOp::Trap);
        let tjf_pos = with_sls.iter().position(|op| matches!(op, MachOp::TailJmpFunc { .. })).unwrap();
        assert_eq!(with_sls[tjf_pos + 1], MachOp::Trap);
        let tji_pos = with_sls.iter().position(|op| matches!(op, MachOp::TailJmpInd { .. })).unwrap();
        assert_eq!(with_sls[tji_pos + 1], MachOp::Trap);
        assert_eq!(with_sls[after_cold - 1], MachOp::Trap);

        // Cold final Ret omits trailing Trap.
        assert_eq!(with_sls.last(), Some(&MachOp::Ret));
    }

    #[test]
    fn spilled_compact_constants_rematerialize_and_switch_args_fold() {
        // Policy thresholds: single-use always remats; multi-use remats 32-bit imms on x86-64
        // and 16-bit (or 2-use 32-bit) imms on AArch64.
        assert!(spilled_const_remat_ok(Target::LinuxX86_64, 0x1_0000_0000_0000, 1));
        assert!(!spilled_const_remat_ok(Target::LinuxX86_64, 0x1_0000_0000_0000, 2));
        assert!(spilled_const_remat_ok(Target::LinuxX86_64, 0xFFFF_FFFF, 5));
        assert!(spilled_const_remat_ok(Target::LinuxX86_64, (-16i64) as u64, 5));
        assert!(spilled_const_remat_ok(Target::LinuxAArch64, 0xFFFF, 5));
        assert!(spilled_const_remat_ok(Target::LinuxAArch64, 0x1_0000, 2));
        assert!(!spilled_const_remat_ok(Target::LinuxAArch64, 0x1_0000, 3));

        // Build a minimal SSA function with:
        // - v0: param (discriminant)
        // - v1: ConstSmall(42) spilled, used twice in Switch cases -> skip_def = true
        // - v2: ConstSmall(7) in a register, used only in Switch default_args -> folded, skip_def = true
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: crate::ssa::CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
            blocks: alloc::vec![
                SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0)],
                    instrs: alloc::vec![
                        SsaInstr::ConstSmall { dst: ValId(1), val: 42 },
                        SsaInstr::ConstSmall { dst: ValId(2), val: 7 },
                    ],
                    term: SsaTerm::Switch {
                        val: ValId(0),
                        kind: crate::ssa::SwitchKind::Exact,
                        cases: alloc::vec![
                            crate::ssa::SwitchCase {
                                key: crate::ssa::SwitchKey::Small(1),
                                target: BlockId(1),
                                args: alloc::vec![ValId(1)],
                            },
                            crate::ssa::SwitchCase {
                                key: crate::ssa::SwitchKey::Small(2),
                                target: BlockId(1),
                                args: alloc::vec![ValId(1)],
                            },
                        ],
                        default: BlockId(1),
                        default_args: alloc::vec![ValId(2)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: alloc::vec![ValId(3)],
                    instrs: alloc::vec![],
                    term: SsaTerm::Return(alloc::vec![ValId(3)]),
                },
            ],
        };
        let webs = BsWebs::empty();
        let locs = alloc::vec![
            Some(PhysLoc::Reg(X86_REGS.args[0])),
            Some(PhysLoc::SpillSlot(0)),
            Some(PhysLoc::Reg(X86_REGS.alloc[0])),
            Some(PhysLoc::Reg(X86_REGS.rets[0])),
        ];
        let plan = make_plan(&f, &webs, &locs, Target::LinuxX86_64);
        assert!(plan.skip_def[1], "spilled compact constant should rematerialize");
        assert!(plan.skip_def[2], "Switch default_args constant should fold");
    }

    #[test]
    fn compact_cold_sel_arith_term_emits_direct_rt_call() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::Add {
                    dst: ValId(2),
                    lhs: ValId(0),
                    rhs: ValId(1),
                    overflow: None,
                }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            }],
        };
        verify_function(&f).expect("valid SSA");
        let prog = LowProgram {
            atom_table: alloc::vec![],
            functions: alloc::vec![lower_function(&f).expect("lower")],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let hot = select_function(&prog, 0, target, &[], &[false], false)
                .expect("hot")
                .ops;
            let cold = select_function(&prog, 0, target, &[], &[false], true)
                .expect("cold")
                .ops;
            assert!(
                cold.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifAdd, .. })),
                "compact_cold Term Add must call BifAdd on {target:?}"
            );
            assert!(
                cold.len() < hot.len(),
                "compact_cold Term Add ({}) should be shorter than hot ({}) on {target:?}",
                cold.len(),
                hot.len()
            );
        }
    }

    #[test]
    fn compact_cold_sel_term_cmp_handles_lt_and_negation() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, BlockId, CallConv, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        let mk_prog = |instr: SsaInstr| {
            let f = SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: 2,
                conv: CallConv::Boxed,
                param_types: alloc::vec![ValType::Term, ValType::Term],
                ret_types: alloc::vec![ValType::Bool],
                val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Bool],
                blocks: alloc::vec![SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![instr],
                    term: SsaTerm::Return(alloc::vec![ValId(2)]),
                }],
            };
            verify_function(&f).expect("valid SSA");
            LowProgram {
                atom_table: alloc::vec![],
                functions: alloc::vec![lower_function(&f).expect("lower")],
                exports: alloc::vec![],
                literals: alloc::vec![],
                on_load: alloc::vec![],
                records: alloc::vec![],
            }
        };
        let p_lt = mk_prog(SsaInstr::CmpLt {
            dst: ValId(2),
            lhs: ValId(0),
            rhs: ValId(1),
        });
        let p_ge = mk_prog(SsaInstr::Prim {
            dsts: alloc::vec![ValId(2)],
            op: PrimOp::Cmp(crate::ssa::CmpOp::Ge),
            args: alloc::vec![ValId(0), ValId(1)],
            fail: None,
        });
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ops_lt = select_function(&p_lt, 0, target, &[], &[false], true)
                .expect("cold lt")
                .ops;
            assert!(ops_lt.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })));
            assert!(
                ops_lt.iter().any(|op| matches!(op, MachOp::SetCC { cond: Cond::Lt, .. })),
                "compact_cold CmpLt must emit SetCC(Lt) on {target:?}"
            );
            let ops_ge = select_function(&p_ge, 0, target, &[], &[false], true)
                .expect("cold ge")
                .ops;
            assert!(ops_ge.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })));
            assert!(
                ops_ge.iter().any(|op| matches!(op, MachOp::SetCC { cond: Cond::Ge, .. })),
                "compact_cold TermGe (negated Lt) must emit SetCC(Ge) on {target:?}"
            );
        }
    }

    #[test]
    fn compact_cold_sel_bif_with_fail_and_live_regs_restores_on_exception() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, BlockId, CallConv, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        // Two live params (ValId(0), ValId(1)) survive across a failing BIF into the `fail` block.
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
            blocks: alloc::vec![
                SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![SsaInstr::Prim {
                        dsts: alloc::vec![ValId(2)],
                        op: PrimOp::Bif {
                            mod_atom: 0,
                            fun_atom: 1,
                            bif: crate::ssa::InlineBif::ByteSize,
                        },
                        args: alloc::vec![ValId(0)],
                        fail: Some(BlockId(1)),
                    }],
                    term: SsaTerm::Return(alloc::vec![ValId(2)]),
                },
                SsaBlock {
                    id: BlockId(1),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::Add {
                        dst: ValId(3),
                        lhs: ValId(0),
                        rhs: ValId(1),
                        overflow: None,
                    }],
                    term: SsaTerm::Return(alloc::vec![ValId(3)]),
                },
            ],
        };
        verify_function(&f).expect("valid SSA");
        let prog = LowProgram {
            atom_table: alloc::vec![alloc::string::String::from("erlang"), alloc::string::String::from("length")],
            functions: alloc::vec![lower_function(&f).expect("lower")],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let hot = select_function(&prog, 0, target, &[], &[false], false)
                .expect("hot bif with fail")
                .ops;
            let ops = select_function(&prog, 0, target, &[], &[false], true)
                .expect("cold bif with fail")
                .ops;
            let apply_thunk =
                crate::abi_names::native_thunk::NativeThunk::ApplyMfaPacked.func_id();
            assert!(
                ops.iter().any(|op| {
                    matches!(op, MachOp::CallRt { sym: RtSym::ApplyMfa, .. })
                        || matches!(op, MachOp::CallFunc { func, .. } if *func == apply_thunk)
                }),
                "compact_cold sel_bif must resolve via ApplyMfa/ApplyMfaPacked on {target:?}"
            );
            assert!(
                ops.iter().any(|op| matches!(op, MachOp::CallInd { .. })),
                "compact_cold sel_bif must invoke resolved BIF via CallInd on {target:?}"
            );
            assert!(
                ops.iter().any(|op| matches!(op, MachOp::Jcc { cond: Cond::Eq, label: 1 })),
                "compact_cold sel_bif must branch to fail block 1 on exception on {target:?}"
            );
            assert!(
                ops.len() < hot.len(),
                "compact_cold sel_bif ({}) should be shorter than hot ({}) on {target:?}",
                ops.len(),
                hot.len()
            );
        }
    }

    #[test]
    fn compute_compact_cold_protects_mutual_rec_hot_callees_and_make_funs() {
        // 0 <-> 1: mutual recursion SCC (both large -> hot seeds)
        // 2: large 1-hop callee of 0 -> hot
        // 3: large MakeFun closure constructed by 4 (which calls hot seed 0) -> hot
        // 4: large non-looping wrapper calling hot seed 0 -> compact_cold (not a seed or 1-hop callee)
        // 5: small cold function -> NOT compact_cold
        // 6: large truly-cold function -> compact_cold
        let sums = alloc::vec![
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![1, 2], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![0], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![0], make_funs: alloc::vec![3] },
            CompactColdSummary { small: true, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![5], make_funs: alloc::vec![] },
        ];
        let cold = compute_compact_cold_from_summaries(&sums);
        assert_eq!(cold, alloc::vec![false, false, false, false, true, false, true]);
    }
}
