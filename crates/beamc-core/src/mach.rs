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

// Explicit loops, matches, comparisons and `Vec::resize` keep this subset extractable.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::question_mark,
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
    instr_is_safepoint_w, instr_side_exit, instr_uses, prim_class, term_eq_is_pure, term_immediate,
    term_non_numeric_immediate, term_uses, BlockLive, BsWebs, Liveness, LowFunction, LowProgram, PrimClass, BSM_GET_BINARY,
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
    /// Indirect tail jump (frame already torn down). After a dense jump table's dispatch
    /// label it also reads `s0` as the table index: see [`reg_effect`].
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
    /// Bitmask of canonical callee-saved GPRs saved by this function's prologue and restored by
    /// every `FrameExit` (x86-64: bits 0..3 = rbx/rbp/r12; AArch64: bits 0..7 = x19..x25).
    pub saved_csr_mask: u8,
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
/// Canonical x86-64 callee-saved GPRs: bit 0 = rbx (3), bit 1 = rbp (5), bit 2 = r12 (12).
/// Matches `beamrt::gc::CSR_COUNT` and `Process::cs_regs[0..3]`.
pub const X86_CSR: [u8; 3] = [3, 5, 12];
/// x86-64 allocatable GPRs ordered caller-saved first (`0..7`), then callee-saved (`7..10`).
pub const X86_ALLOC_ORDERED: [u8; 10] = [0, 1, 2, 6, 7, 8, 9, 3, 5, 12];
pub const X86_ARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];
pub const X86_RETS: [u8; 6] = [0, 2, 1, 6, 7, 8];
pub const A64_ALLOC: [u8; 22] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25,
];
/// Canonical AArch64 callee-saved GPRs: bits 0..7 = x19..x25.
/// Matches `beamrt::gc::CSR_COUNT` and `Process::cs_regs[0..7]`.
pub const A64_CSR: [u8; 7] = [19, 20, 21, 22, 23, 24, 25];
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
    stack_slack: 32,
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
    stack_slack: 32,
    falloc: &A64_FALLOC,
    fs0: 62,
    fs1: 63,
};

/// What one Mach op does to register `r`: see [`reg_effect`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegEffect {
    /// Leaves `r` as it was.
    Pass,
    /// May read `r` (before any write of its own).
    Read,
    /// Overwrites or clobbers `r` without reading it: its old value is dead here.
    Write,
    /// May read and write `r`: no fact either way.
    Opaque,
}

/// The register table of the Mach ops: what `op` does to GPR or FPR `r`, through its operand
/// fields and through the registers its encoding (`encode/x86_64.rs`, `encode/aarch64.rs`,
/// `encode/native`) reads or clobbers implicitly. Every scratch-liveness check
/// (`peephole::op_reads_reg` and `scratch_dead_*`, the encoder's all-paths search
/// `encode::native::flow`) derives its register facts from here; the walkers only
/// add control flow (labels, branches, where a path ends). `s0`/`s1` are the target's scratch
/// GPRs (`RegInfo`).
///
/// Exact for the scratch GPRs `s0`/`s1`; for any other register an op whose encoding touches
/// registers beyond its operands is `Opaque`. Implicit effects:
/// - `TailJmpInd`: a dense jump-table dispatch (`switch_opt::jump_table`: `Label(dispatch);
///   TailJmpInd`) loads `table[s0]` (`emit_jump_table`), so it reads `s0`; a Value / BSearch
///   table site reads the key in `reg` (`s1`) and writes `s0` on its way to the target, which
///   starts at a label. Any other scratch register is left as it was: the dense stub
///   (`emit_jump_table`) touches only `reg` (the table base) and `s0`.
/// - `DivRem`: reads `s0` / `s1`, writes `s0` (x86 saves and restores rax/rdx around it).
/// - `CallFunc`, `CallInd`, `CallRt`, `GrowStack`: clobber every caller-saved register,
///   `s0` / `s1` included (`CallRt` stores `saved_pc` through x86 `s1`); the registers they read
///   (`args`, the C-ABI argument registers, `heap` / `reds` / `ctx`) never include `s0` / `s1`
///   (`SCRATCH_OUTSIDE_ABI`).
/// - `Ret`: reads `rets`, disjoint from `s0` / `s1` likewise.
/// - `TailJmpFunc`: reads `args` (disjoint from `s0` / `s1`); an AArch64 tail jump out of branch
///   range goes through a veneer (`branch_islands`: `adr x16; ldrsw x17, [x16, #16]; add; br`)
///   that overwrites `s0`, so it writes both scratch registers (it ends the path, so a liveness
///   walk sees the same as a pass).
/// - `FrameEnter`, `FrameExit`: move the stack pointer and save / restore callee-saved
///   registers; a64 `IP0` and the flags are encoder-private and not in the table.
/// - `FloatNeg`, x86 `FloatBin` with `dst == rhs != lhs`: clobber the FP scratch `fs1`;
///   any FPR other than the operands is `Opaque` for them.
pub fn reg_effect(op: &MachOp, r: u8, s0: u8, s1: u8) -> RegEffect {
    let scratch = is_scratch_gpr(r, s0, s1);
    match op {
        MachOp::Label(_) | MachOp::Jmp { .. } | MachOp::Jcc { .. } => RegEffect::Pass,
        MachOp::Ret | MachOp::Trap | MachOp::FrameEnter { .. } | MachOp::FrameExit { .. } => {
            if scratch {
                RegEffect::Pass
            } else {
                RegEffect::Opaque
            }
        }
        MachOp::TailJmpFunc { .. }
        | MachOp::CallFunc { .. }
        | MachOp::CallRt { .. }
        | MachOp::GrowStack { .. } => {
            if scratch {
                RegEffect::Write
            } else {
                RegEffect::Opaque
            }
        }
        MachOp::CallInd { reg, .. } => {
            if *reg == r {
                RegEffect::Read
            } else if scratch {
                RegEffect::Write
            } else {
                RegEffect::Opaque
            }
        }
        MachOp::TailJmpInd { reg } => {
            if *reg == r || r == s0 {
                RegEffect::Read
            } else if scratch {
                RegEffect::Pass
            } else {
                RegEffect::Opaque
            }
        }
        MachOp::DivRem { .. } => {
            if scratch {
                RegEffect::Read
            } else {
                RegEffect::Opaque
            }
        }
        MachOp::MovRR { dst, src }
        | MachOp::FloatSqrt { dst, src }
        | MachOp::IntToFloat { dst, src }
        | MachOp::FloatToInt { dst, src } => {
            if *src == r {
                RegEffect::Read
            } else if *dst == r {
                RegEffect::Write
            } else {
                RegEffect::Pass
            }
        }
        MachOp::FloatNeg { dst, src } => {
            if *src == r {
                RegEffect::Read
            } else if *dst == r {
                RegEffect::Write
            } else if r >= FPR_BASE {
                RegEffect::Opaque
            } else {
                RegEffect::Pass
            }
        }
        MachOp::FloatBin { dst, lhs, rhs, .. } => {
            if *lhs == r || *rhs == r {
                RegEffect::Read
            } else if *dst == r {
                RegEffect::Write
            } else if r >= FPR_BASE {
                RegEffect::Opaque
            } else {
                RegEffect::Pass
            }
        }
        MachOp::MovRI { dst, .. }
        | MachOp::LeaSym { dst, .. }
        | MachOp::PrimDesc { dst, .. }
        | MachOp::SetCC { dst, .. } => {
            if *dst == r {
                RegEffect::Write
            } else {
                RegEffect::Pass
            }
        }
        MachOp::Load { dst, base, .. } | MachOp::Lea { dst, base, .. } => {
            if *base == r {
                RegEffect::Read
            } else if *dst == r {
                RegEffect::Write
            } else {
                RegEffect::Pass
            }
        }
        MachOp::LoadIdx {
            dst, base, index, ..
        } => {
            if *base == r || *index == r {
                RegEffect::Read
            } else if *dst == r {
                RegEffect::Write
            } else {
                RegEffect::Pass
            }
        }
        MachOp::Store { src, base, .. } => {
            if *src == r || *base == r {
                RegEffect::Read
            } else {
                RegEffect::Pass
            }
        }
        MachOp::AluRR { dst, src, .. } | MachOp::MulOvf { dst, src } => {
            if *dst == r || *src == r {
                RegEffect::Read
            } else {
                RegEffect::Pass
            }
        }
        MachOp::AluRI { dst, .. }
        | MachOp::Shift { dst, .. }
        | MachOp::Bswap { dst, .. }
        | MachOp::RorRI { dst, .. } => {
            if *dst == r {
                RegEffect::Read
            } else {
                RegEffect::Pass
            }
        }
        MachOp::CmpRR { a, b } | MachOp::FloatCmp { a, b } => {
            if *a == r || *b == r {
                RegEffect::Read
            } else {
                RegEffect::Pass
            }
        }
        MachOp::CmpRI { a, .. } => {
            if *a == r {
                RegEffect::Read
            } else {
                RegEffect::Pass
            }
        }
    }
}

/// Whether straight-line control ends at `op` (a return, a trap or a tail jump): a register
/// `op` does not read is dead there, given [`reg_effect`] counts what the exit reads.
pub fn ends_path(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::Ret | MachOp::Trap | MachOp::TailJmpFunc { .. } | MachOp::TailJmpInd { .. }
    )
}

/// Whether `op` may read `r` per [`reg_effect`] (`Read` or `Opaque`).
pub fn reg_read(op: &MachOp, r: u8, s0: u8, s1: u8) -> bool {
    match reg_effect(op, r, s0, s1) {
        RegEffect::Read | RegEffect::Opaque => true,
        RegEffect::Pass | RegEffect::Write => false,
    }
}

/// Whether `r` is one of the target's scratch GPRs `s0` / `s1`. A function of its own so the
/// extracted model's `||` has a `Bool` result type (a `let`-bound `||` extracts to a `Prop`).
const fn is_scratch_gpr(r: u8, s0: u8, s1: u8) -> bool {
    r == s0 || r == s1
}

/// Whether the scratch GPRs lie outside every register the ABI reads at a call or return:
/// BEAM `args` / `rets`, the C-ABI argument registers (`X86_ARGS` and `A64_ARGS` are the
/// System V / AAPCS64 integer argument registers) and the pinned `heap` / `reds` / `ctx` / `sp`.
/// [`reg_effect`] relies on it for calls, returns and tail jumps.
const fn scratch_outside_abi(ri: &RegInfo, c_args: &[u8]) -> bool {
    ri.s0 != ri.s1 && scratch_reg_outside_abi(ri.s0, ri, c_args) && scratch_reg_outside_abi(ri.s1, ri, c_args)
}

const fn scratch_reg_outside_abi(x: u8, ri: &RegInfo, c_args: &[u8]) -> bool {
    x != ri.heap
        && x != ri.reds
        && x != ri.ctx
        && x != ri.sp
        && x != ri.cret
        && !reg_listed(x, ri.args)
        && !reg_listed(x, ri.rets)
        && !reg_listed(x, c_args)
}

const fn reg_listed(x: u8, list: &[u8]) -> bool {
    let mut i = 0;
    while i < list.len() {
        if list[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

const SCRATCH_OUTSIDE_ABI: () = assert!(
    scratch_outside_abi(&X86_REGS, &X86_ARGS) && scratch_outside_abi(&A64_REGS, &A64_ARGS)
);
const _: () = SCRATCH_OUTSIDE_ABI;

pub fn reg_info(t: Target) -> RegInfo {
    match t {
        Target::LinuxX86_64 => X86_REGS,
        Target::LinuxAArch64 | Target::MacOSAArch64 => A64_REGS,
    }
}

/// Allocatable GPRs ordered caller-saved first, then canonical callee-saved CSRs.
pub fn alloc_gprs_ordered(t: Target) -> &'static [u8] {
    match t {
        Target::LinuxX86_64 => &X86_ALLOC_ORDERED,
        Target::LinuxAArch64 | Target::MacOSAArch64 => &A64_ALLOC,
    }
}

/// Canonical callee-saved GPRs for `t` in ascending CSR slot order (`0..N`).
pub fn csr_regs(t: Target) -> &'static [u8] {
    match t {
        Target::LinuxX86_64 => &X86_CSR,
        Target::LinuxAArch64 | Target::MacOSAArch64 => &A64_CSR,
    }
}

/// Canonical CSR slot index (`0..3` on x86-64, `0..7` on AArch64) if `reg` is a callee-saved GPR.
pub fn csr_index(t: Target, reg: u8) -> Option<u8> {
    let csrs = csr_regs(t);
    let mut i = 0;
    while i < csrs.len() {
        if csrs[i] == reg {
            return Some(i as u8);
        }
        i += 1;
    }
    None
}

/// Returns `true` if `reg` is a canonical callee-saved GPR for `t`.
pub fn is_csr(t: Target, reg: u8) -> bool {
    csr_index(t, reg).is_some()
}

/// Bitmask of canonical CSRs actually assigned to any value in `locs`.
pub fn saved_csr_mask_for_locs(t: Target, locs: &LocTable) -> u8 {
    let mut mask = 0u8;
    let mut i = 0;
    while i < locs.len() {
        if let Some(PhysLoc::Reg(r)) = locs[i] {
            if let Some(idx) = csr_index(t, r) {
                mask |= 1u8 << idx;
            }
        }
        i += 1;
    }
    mask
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

#[allow(dead_code)] // Entry point of the machine Lean slice.
fn reg_allowed(ri: &RegInfo, r: u8) -> bool {
    register_allowed(ri.alloc, r)
}

/// Is `r` an allocatable FP register of the target?
#[allow(dead_code)] // Entry point of the machine Lean slice.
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
    // Register pool: caller-saved GPRs, then callee-saved GPRs (CSRs), then FPRs (`F64` only).
    let gprs = alloc_gprs_ordered(target);
    let ng = gprs.len();
    let n_caller = ng - csr_regs(target).len();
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
        let fp = f.val_types[v] == ValType::F64;
        let is_web = webs.of(ValId(v as u32)) != BS_WEB_NONE;
        if iv.forced[v] && (fp || is_web) {
            // Unboxed F64 (caller-saved FPRs) and BinaryMatchBase webs must stay in spill slots.
            st.kind[v] = 2;
            if st.track_slots {
                st.idx[v] = pick_slot(&mut st, s);
            }
        } else {
            let (lo, hi) = if fp {
                (ng, npool)
            } else if iv.forced[v] {
                // Cross-call non-web GPR: allocate from canonical CSRs only.
                (n_caller, ng)
            } else {
                // Non-cross-call GPR: caller-saved first (0..n_caller), CSRs only as fallback.
                (0, ng)
            };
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
            let r = if ix < ng { gprs[ix] } else { ri.falloc[ix - ng] };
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

fn has_spilled_params(params: &[ValId], kind: &[u8]) -> bool {
    let mut any = false;
    let mut p = 0;
    while p < params.len() {
        any |= kind[params[p].0 as usize] == 2;
        p += 1;
    }
    any
}

fn assign_spill_slots(
    marks: &mut Vec<u32>,
    slot: &mut [u32],
    values: &[ValId],
    kind: &[u8],
    stamp: u32,
    mut nslots: u32,
) -> u32 {
    let mut i = 0;
    while i < values.len() {
        let v = values[i].0 as usize;
        if kind[v] == 2 && slot[v] == u32::MAX {
            let x = lowest_free_slot(marks, stamp);
            marks[x as usize] = stamp;
            slot[v] = x;
            nslots = nslots.max(x + 1);
        }
        i += 1;
    }
    nslots
}

fn color_spill_params(
    marks: &mut Vec<u32>,
    slot: &mut [u32],
    params: &[ValId],
    live_in: &[ValId],
    kind: &[u8],
    stamp: &mut u32,
    nslots: u32,
) -> u32 {
    if !has_spilled_params(params, kind) {
        return nslots;
    }
    *stamp += 1;
    forbid_slots(marks, slot, live_in, *stamp);
    forbid_slots(marks, slot, params, *stamp);
    assign_spill_slots(marks, slot, params, kind, *stamp, nslots)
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
        nslots = color_spill_params(
            &mut marks, &mut slot, &blk.params, lv.live_in(b), kind, &mut stamp, nslots,
        );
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
                    nslots = assign_spill_slots(&mut marks, &mut slot, &defs, kind, stamp, nslots);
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

fn call_preserved_location(target: Target, webs: &BsWebs, v: ValId, loc: Option<PhysLoc>) -> bool {
    match loc {
        Some(PhysLoc::SpillSlot(_)) => true,
        Some(PhysLoc::Reg(r)) => is_csr(target, r) && webs.of(v) == BS_WEB_NONE,
        None => false,
    }
}

fn all_call_preserved(
    target: Target,
    webs: &BsWebs,
    locs: &LocTable,
    set: &[ValId],
) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < set.len() {
        let v = set[i];
        ok &= call_preserved_location(target, webs, v, locs[v.0 as usize]);
        i += 1;
    }
    ok
}

fn validate_block(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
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
            if !all_call_preserved(target, webs, locs, &across) {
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
        if !validate_block(f, lv, webs, target, &locs, &mut stamp, b) {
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
                ValType::Term => {
                    let constant = consts[rhs.0 as usize];
                    match constant {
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
                    }
                }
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
                let constant = consts[rhs.0 as usize];
                match constant {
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
        SsaInstr::Prim { op: PrimOp::Cmp(c), args, .. } => folded_prim_cmp(consts, *c, args),
        SsaInstr::Prim {
            op:
                PrimOp::IntBitOp(
                    crate::ssa::IntBitOp::Band
                    | crate::ssa::IntBitOp::Bor
                    | crate::ssa::IntBitOp::Bxor,
                ),
            args,
            ..
        } if args.len() == 2 => match imm32(consts[args[1].0 as usize]) {
            Some(x) => Some((args[0], x)),
            None => match imm32(consts[args[0].0 as usize]) {
                Some(x) => Some((args[1], x)),
                None => None,
            },
        },
        _ => None,
    }
}

fn folded_prim_cmp(consts: &[Option<u64>], cmp: CmpOp, args: &[ValId]) -> Option<(ValId, i32)> {
    if args.len() != 2 {
        None
    } else {
        match cmp {
            CmpOp::EqExact | CmpOp::NeExact => match term_immediate(consts, args[1]) {
                Some(x) => Some((args[0], x)),
                None => match term_immediate(consts, args[0]) {
                    Some(x) => Some((args[1], x)),
                    None => None,
                },
            },
            CmpOp::Eq | CmpOp::Ne => match term_non_numeric_immediate(consts, args[1]) {
                Some(x) => Some((args[0], x)),
                None => match term_non_numeric_immediate(consts, args[0]) {
                    Some(x) => Some((args[1], x)),
                    None => None,
                },
            },
            CmpOp::Lt | CmpOp::Ge => {
                let constant = consts[args[1].0 as usize];
                match constant {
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
                }
            }
        }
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
                    CmpOp::Eq | CmpOp::Ne => {
                        term_non_numeric_immediate(consts, args[0]).is_some()
                            || term_non_numeric_immediate(consts, args[1]).is_some()
                    }
                }
            }
        }
        _ => false,
    }
}

/// Per-function selection plan: constant folding, dead constant defs, compare/branch fusion.
struct Plan {
    consts: Vec<Option<u64>>,
    /// Literal-pool root index for values defined by `SsaInstr::ConstLiteral`.
    lit_idx: Vec<Option<u32>>,
    skip_def: Vec<bool>,
    /// Values that are always fixnums (inline `bs_get` integers of at most 56 bits).
    small: Vec<bool>,
    /// Inline `bs_get` result consumed only by the next instruction, an `UnboxI64`: the raw
    /// integer goes straight into that unbox's result (`ValId(u32::MAX)` = none).
    bs_raw_into: Vec<ValId>,
    /// `UnboxI64`s whose work is done by the preceding `bs_get` (see `bs_raw_into`).
    unbox_noop: Vec<bool>,
    /// `BoxI64`s whose boxed `Term` is never needed on the hot path because every use is
    /// `FloatFromTerm` or `InlineBif::Element` index in the same block while `src` stays live.
    box_skip: Vec<bool>,
    /// Subset of `box_skip` whose uses are exclusively `FloatFromTerm` (never allocates a
    /// bignum on any path, including cold paths), so its 2-word `HeapCheck` budget can be dropped.
    box_zero_alloc: Vec<bool>,
    /// Raw `I64` source for each `box_skip`ped `BoxI64` destination (`ValId(u32::MAX)` = none).
    box_src: Vec<ValId>,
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

fn count_instruction_imm_moves(consts: &[Option<u64>], ins: &SsaInstr, folded: &mut [u32]) {
    match ins {
        SsaInstr::CallDirect { args, .. } => count_imm_moves(consts, args, folded),
        SsaInstr::Prim { op: PrimOp::MapGetElements, args, dsts, .. } => {
            if flatmap::immediate_keys(consts, args, dsts.len()) {
                count_imm_moves(consts, &args[1..], folded);
            }
        }
        _ => {}
    }
}

fn small_match_result(
    consts: &[Option<u64>],
    webs: &BsWebs,
    instrs: &[SsaInstr],
    k: usize,
) -> Option<ValId> {
    let SsaInstr::Prim {
        op: op @ PrimOp::BsGet { kind: crate::ssa::BsKind::Integer, .. },
        args,
        dsts,
        ..
    } = &instrs[k] else {
        return None;
    };
    let bits = bs_const_bits(consts, op, args);
    if dsts.len() != 1 || args.is_empty() {
        return None;
    }
    if webs.of(args[0]) == BS_WEB_NONE || bits > 56 {
        return None;
    }
    Some(dsts[0])
}

fn position_result(
    webs: &BsWebs,
    op: &PrimOp,
    args: &[ValId],
    dsts: &[ValId],
) -> Option<(ValId, u32)> {
    let PrimOp::BsGetPosition = op else { return None };
    if dsts.len() != 1 || args.len() != 1 {
        return None;
    }
    let web = webs.of(args[0]);
    if web == BS_WEB_NONE {
        return None;
    }
    Some((dsts[0], web))
}

fn record_position_result(
    webs: &BsWebs,
    op: &PrimOp,
    args: &[ValId],
    dsts: &[ValId],
    pos_ok: &mut [bool],
    pos_web: &mut [u32],
) {
    if let Some((dst, web)) = position_result(webs, op, args, dsts) {
        pos_ok[dst.0 as usize] = true;
        pos_web[dst.0 as usize] = web;
    }
}

fn count_plan_uses(
    f: &SsaFunction,
    consts: &[Option<u64>],
    literals: &[LitNode],
    lit_idx: &[Option<u32>],
    compact_cold: bool,
) -> (Vec<u32>, Vec<u32>) {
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
            if let Some((other, _)) = folded_operand(f, consts, ins) {
                if let Some(c) = folded_const_side(ins, other) {
                    folded[c.0 as usize] += 1;
                }
            } else if let Some(lit_val) =
                folded_const_tuple_lit(f, consts, literals, lit_idx, compact_cold, ins)
            {
                folded[lit_val.0 as usize] += 1;
            }
            count_instruction_imm_moves(consts, ins, &mut folded);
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
            SsaTerm::Return(v) => count_imm_moves(consts, v, &mut folded),
            SsaTerm::Jump { args, .. } | SsaTerm::TailCallDirect { args, .. } => count_imm_moves(consts, args, &mut folded),
            SsaTerm::Branch { then_args, else_args, .. } => {
                count_imm_moves(consts, then_args, &mut folded);
                count_imm_moves(consts, else_args, &mut folded);
            }
            SsaTerm::Switch { cases, default_args, .. } => {
                let mut ci = 0;
                while ci < cases.len() {
                    count_imm_moves(consts, &cases[ci].args, &mut folded);
                    ci += 1;
                }
                count_imm_moves(consts, default_args, &mut folded);
            }
            _ => {}
        }
        b += 1;
    }
    (total, folded)
}

fn plan_skip_defs(
    webs: &BsWebs,
    locs: &LocTable,
    target: Target,
    consts: &[Option<u64>],
    lit_idx: &[Option<u32>],
    total: &[u32],
    folded: &[u32],
) -> Vec<bool> {
    let nv = consts.len();
    let mut skip_def: Vec<bool> = Vec::new();
    skip_def.resize(nv, false);
    let mut v = 0;
    while v < nv {
        // Read the immediate before matching so the const table is no longer borrowed.
        let immediate = consts[v];
        if let Some(bits) = immediate {
            let is_spilled = matches!(locs[v], Some(PhysLoc::SpillSlot(_)));
            if total[v] == folded[v] || (is_spilled && spilled_const_remat_ok(target, bits, total[v])) {
                skip_def[v] = true;
            }
        } else if lit_idx[v].is_some() && total[v] == folded[v] {
            skip_def[v] = true;
        }
        // Inline match contexts live in their frame `BsMatchState`, never in their location.
        if webs.of(ValId(v as u32)) != BS_WEB_NONE {
            skip_def[v] = true;
        }
        v += 1;
    }
    skip_def
}

fn is_line_instr(instr: &SsaInstr) -> bool {
    matches!(instr, SsaInstr::Line { .. })
}

fn last_semantic_instr(instrs: &[SsaInstr]) -> usize {
    let mut last = usize::MAX;
    let mut k = 0;
    while k < instrs.len() {
        if !is_line_instr(&instrs[k]) {
            last = k;
        }
        k += 1;
    }
    last
}

fn single_condition_def(instr: &SsaInstr, cond: ValId) -> bool {
    let mut defs = Vec::new();
    instr_defs(instr, &mut defs);
    defs.len() == 1 && defs[0] == cond
}

fn simple_branch_fusion(
    f: &SsaFunction,
    webs: &BsWebs,
    consts: &[Option<u64>],
    instr: &SsaInstr,
    cond: ValId,
) -> bool {
    if !single_condition_def(instr, cond) {
        return false;
    }
    if is_pure_compare(f, consts, instr) {
        return true;
    }
    if bs_test_ctx(webs, instr).0 != u32::MAX {
        return true;
    }
    type_guard::candidate(instr).is_some()
}

fn fused_block_instr(
    f: &SsaFunction,
    webs: &BsWebs,
    consts: &[Option<u64>],
    total: &[u32],
    block: usize,
) -> usize {
    let blk = &f.blocks[block];
    let last = last_semantic_instr(&blk.instrs);
    if last == usize::MAX {
        return usize::MAX;
    }
    let SsaTerm::Branch { cond, .. } = &blk.term else { return usize::MAX };
    let cond = *cond;
    let ins = &blk.instrs[last];
    let simple = simple_branch_fusion(f, webs, consts, ins, cond);
    if total[cond.0 as usize] != 1 {
        return usize::MAX;
    }
    if simple || branch_fusion::candidate(f, consts, ins, cond) { last } else { usize::MAX }
}

fn plan_fused(f: &SsaFunction, webs: &BsWebs, consts: &[Option<u64>], total: &[u32]) -> Vec<usize> {
    let mut fused: Vec<usize> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        fused.push(fused_block_instr(f, webs, consts, total, b));
        b += 1;
    }
    fused
}

fn plan_small(f: &SsaFunction, webs: &BsWebs, consts: &[Option<u64>]) -> Vec<bool> {
    let nv = f.val_types.len();
    let mut small: Vec<bool> = Vec::new();
    small.resize(nv, false);
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let Some(dst) = small_match_result(consts, webs, &blk.instrs, k) {
                small[dst.0 as usize] = true;
            }
            k += 1;
        }
        b += 1;
    }
    small
}

struct MatchPlan {
    bs_raw_into: Vec<ValId>,
    unbox_noop: Vec<bool>,
    raw_pos: Vec<bool>,
}

fn plan_matches(f: &SsaFunction, webs: &BsWebs, small: &[bool], total: &[u32]) -> MatchPlan {
    let nv = f.val_types.len();
    let mut bs_raw_into: Vec<ValId> = Vec::new();
    bs_raw_into.resize(nv, ValId(u32::MAX));
    let mut unbox_noop: Vec<bool> = Vec::new();
    unbox_noop.resize(nv, false);
    let mut pos_ok: Vec<bool> = Vec::new();
    pos_ok.resize(nv, false);
    let mut pos_web: Vec<u32> = Vec::new();
    pos_web.resize(nv, BS_WEB_NONE);
    let mut b = 0;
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
                record_position_result(webs, op, args, dsts, &mut pos_ok, &mut pos_web);
            }
            k += 1;
        }
        b += 1;
    }
    let raw_pos = plan_raw_positions(f, webs, total, &pos_ok, &pos_web);
    MatchPlan { bs_raw_into, unbox_noop, raw_pos }
}

fn plan_raw_positions(
    f: &SsaFunction,
    webs: &BsWebs,
    total: &[u32],
    pos_ok: &[bool],
    pos_web: &[u32],
) -> Vec<bool> {
    let nv = f.val_types.len();
    // A position stays raw only if every use is the position operand of a `BsSetPosition`
    // on its own web.
    let mut pos_uses: Vec<u32> = Vec::new();
    pos_uses.resize(nv, 0);
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            count_raw_position_use(webs, &blk.instrs[k], pos_ok, pos_web, &mut pos_uses);
            k += 1;
        }
        b += 1;
    }
    let mut raw_pos: Vec<bool> = Vec::new();
    raw_pos.resize(nv, false);
    let mut v = 0;
    while v < nv {
        raw_pos[v] = pos_ok[v] && pos_uses[v] == total[v] && total[v] > 0;
        v += 1;
    }
    raw_pos
}

fn count_raw_position_use(
    webs: &BsWebs,
    instr: &SsaInstr,
    pos_ok: &[bool],
    pos_web: &[u32],
    pos_uses: &mut [u32],
) {
    let SsaInstr::Prim { op: PrimOp::BsSetPosition, args, .. } = instr else { return };
    if args.len() != 2 {
        return;
    }
    let ctx = args[0];
    let pos = args[1];
    let index = pos.0 as usize;
    if pos_ok[index] && webs.of(ctx) == pos_web[index] && ctx != pos {
        pos_uses[index] += 1;
    }
}

fn plan_predecessors(f: &SsaFunction) -> (Vec<u32>, Vec<usize>) {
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
    (npred, last_pred)
}

fn plan_literals(f: &SsaFunction) -> Vec<Option<u32>> {
    let mut lit_idx: Vec<Option<u32>> = Vec::new();
    lit_idx.resize(f.val_types.len(), None);
    let mut b = 0;
    while b < f.blocks.len() {
        let instrs = &f.blocks[b].instrs;
        let mut k = 0;
        while k < instrs.len() {
            if let SsaInstr::ConstLiteral { dst, lit } = &instrs[k] {
                lit_idx[dst.0 as usize] = Some(*lit);
            }
            k += 1;
        }
        b += 1;
    }
    lit_idx
}

fn box_fusion_clobbers(
    ins: &SsaInstr,
    locs: &LocTable,
    src_loc: Option<PhysLoc>,
) -> bool {
    match ins {
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::RecvWait { .. } => return true,
        _ => {}
    }
    let mut ds: Vec<ValId> = Vec::new();
    instr_defs(ins, &mut ds);
    let mut i = 0;
    while i < ds.len() {
        let d = ds[i].0 as usize;
        if d < locs.len() && locs[d] == src_loc {
            return true;
        }
        i += 1;
    }
    false
}

fn partial_box_may_call_rt(ins: &SsaInstr, val_types: &[ValType]) -> bool {
    match ins {
        SsaInstr::HeapCheck { .. }
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::IntDiv { .. }
        | SsaInstr::IntRem { .. } => true,
        SsaInstr::Add { dst, overflow: None, .. }
        | SsaInstr::Sub { dst, overflow: None, .. }
        | SsaInstr::Mul { dst, overflow: None, .. } => {
            (dst.0 as usize) < val_types.len() && val_types[dst.0 as usize] == ValType::Term
        }
        SsaInstr::Prim { op, .. } => !matches!(
            op,
            PrimOp::FloatArithUnchecked(_)
                | PrimOp::FloatUnbox
                | PrimOp::FloatBox
                | PrimOp::FloatCmp(_)
                | PrimOp::TypeTest(_)
                | PrimOp::TestArity(_)
                | PrimOp::IntBitOp(_)
        ),
        _ => false,
    }
}

fn fusible_box_use(ins: &SsaInstr, compact_cold: bool) -> (Option<ValId>, bool) {
    match ins {
        SsaInstr::Prim { op, args, .. } => match op {
            PrimOp::FloatFromTerm => {
                if args.len() == 1 {
                    (Some(args[0]), false)
                } else {
                    (None, false)
                }
            }
            PrimOp::Bif { bif, .. } => match bif {
                InlineBif::Element => {
                    if !compact_cold && args.len() == 2 && args[0] != args[1] {
                        (Some(args[0]), true)
                    } else {
                        (None, false)
                    }
                }
                _ => (None, false),
            },
            _ => (None, false),
        },
        _ => (None, false),
    }
}

fn instr_uses_val(ins: &SsaInstr, target: ValId) -> bool {
    let mut us: Vec<ValId> = Vec::new();
    instr_uses(ins, &mut us);
    let mut u = 0;
    while u < us.len() {
        if us[u] == target {
            return true;
        }
        u += 1;
    }
    false
}

fn count_block_fusible_uses(instrs: &[SsaInstr], compact_cold: bool, fusible_total: &mut [u32]) {
    let nv = fusible_total.len();
    let mut k = 0;
    while k < instrs.len() {
        let (used, _is_elem) = fusible_box_use(&instrs[k], compact_cold);
        if let Some(arg) = used {
            let a = arg.0 as usize;
            if a < nv {
                fusible_total[a] += 1;
            }
        }
        k += 1;
    }
}

fn scan_one_box_fusion(
    f: &SsaFunction,
    instrs: &[SsaInstr],
    k: usize,
    dst: ValId,
    locs: &LocTable,
    src_loc: Option<PhysLoc>,
    need: u32,
    fneed: u32,
    compact_cold: bool,
    d_diff_loc: bool,
) -> (bool, bool, bool) {
    let mut matched: u32 = 0;
    let mut has_elem = false;
    let mut all_ok = true;
    let mut partial_ok = fneed > 0 && d_diff_loc;
    let mut j = k + 1;
    while j < instrs.len() && (all_ok || partial_ok) {
        let ins = &instrs[j];
        let (used, is_elem) = fusible_box_use(ins, compact_cold);
        let fused_use = match used {
            Some(arg) => arg == dst,
            None => false,
        };
        if fused_use {
            matched += 1;
            if is_elem {
                has_elem = true;
            }
        } else if all_ok && instr_uses_val(ins, dst) {
            all_ok = false;
        }
        if all_ok && matched == need {
            break;
        }
        if !all_ok && partial_ok && matched == fneed {
            break;
        }
        if box_fusion_clobbers(ins, locs, src_loc) {
            all_ok = false;
            partial_ok = false;
        } else if partial_ok && !fused_use && partial_box_may_call_rt(ins, &f.val_types) {
            partial_ok = false;
        }
        j += 1;
    }
    let full = all_ok && matched == need;
    let partial = !full && partial_ok && matched == fneed;
    (full, partial, has_elem)
}

fn apply_box_fusion(
    box_skip: &mut [bool],
    box_src: &mut [ValId],
    box_zero_alloc: &mut [bool],
    d: usize,
    src: ValId,
    full: bool,
    partial: bool,
    has_elem: bool,
) {
    if full {
        box_skip[d] = true;
        box_src[d] = src;
        if !has_elem {
            box_zero_alloc[d] = true;
        }
    } else if partial {
        box_src[d] = src;
    }
}

fn scan_instr_box_fusion(
    f: &SsaFunction,
    instrs: &[SsaInstr],
    k: usize,
    locs: &LocTable,
    total: &[u32],
    fusible_total: &[u32],
    compact_cold: bool,
    box_skip: &mut [bool],
    box_src: &mut [ValId],
    box_zero_alloc: &mut [bool],
) {
    if let SsaInstr::BoxI64 { dst, src } = &instrs[k] {
        let d = dst.0 as usize;
        let sv = src.0 as usize;
        let need = if d < total.len() { total[d] } else { 0 };
        if need > 0
            && sv < f.val_types.len()
            && f.val_types[sv] == ValType::I64
            && sv < locs.len()
            && locs[sv].is_some()
        {
            let src_loc = locs[sv];
            let fneed = fusible_total[d];
            let d_diff_loc = d < locs.len() && locs[d] != src_loc;
            let (full, partial, has_elem) = scan_one_box_fusion(
                f,
                instrs,
                k,
                *dst,
                locs,
                src_loc,
                need,
                fneed,
                compact_cold,
                d_diff_loc,
            );
            apply_box_fusion(
                box_skip,
                box_src,
                box_zero_alloc,
                d,
                *src,
                full,
                partial,
                has_elem,
            );
        }
    }
}

fn scan_block_box_fusion(
    f: &SsaFunction,
    blk_idx: usize,
    locs: &LocTable,
    total: &[u32],
    fusible_total: &[u32],
    compact_cold: bool,
    box_skip: &mut [bool],
    box_src: &mut [ValId],
    box_zero_alloc: &mut [bool],
) {
    let instrs = &f.blocks[blk_idx].instrs;
    let mut k = 0;
    while k < instrs.len() {
        scan_instr_box_fusion(
            f,
            instrs,
            k,
            locs,
            total,
            fusible_total,
            compact_cold,
            box_skip,
            box_src,
            box_zero_alloc,
        );
        k += 1;
    }
}

fn plan_box_fusion(
    f: &SsaFunction,
    locs: &LocTable,
    total: &[u32],
    compact_cold: bool,
) -> (Vec<bool>, Vec<ValId>, Vec<bool>) {
    let nv = f.val_types.len();
    let mut box_skip: Vec<bool> = Vec::new();
    box_skip.resize(nv, false);
    let mut box_zero_alloc: Vec<bool> = Vec::new();
    box_zero_alloc.resize(nv, false);
    let mut box_src: Vec<ValId> = Vec::new();
    box_src.resize(nv, ValId(u32::MAX));
    // Count fusible (`FloatFromTerm` / `Element` index) uses of each value across the whole
    // function so partial fusion (`!box_skip[d]`, `box_src[d] = src`) only triggers when
    // every fusible use of `d` lies in the same block before `src_loc` can be clobbered.
    let mut fusible_total: Vec<u32> = Vec::new();
    fusible_total.resize(nv, 0);
    let mut b = 0;
    while b < f.blocks.len() {
        count_block_fusible_uses(&f.blocks[b].instrs, compact_cold, &mut fusible_total);
        b += 1;
    }
    b = 0;
    while b < f.blocks.len() {
        scan_block_box_fusion(
            f,
            b,
            locs,
            total,
            &fusible_total,
            compact_cold,
            &mut box_skip,
            &mut box_src,
            &mut box_zero_alloc,
        );
        b += 1;
    }
    (box_skip, box_src, box_zero_alloc)
}

fn is_heap_run_boundary(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    ins: &SsaInstr,
) -> bool {
    match ins {
        SsaInstr::HeapCheck { .. } => true,
        _ => instr_is_safepoint_w(f, consts, webs, ins),
    }
}

/// Shrinks a `HeapCheck`'s word count by the `BoxI64` allocations (2 words each) in its
/// allocation run that `plan_box_fusion` proved never materialize on any path (`box_zero_alloc`).
/// `Element`-fused `BoxI64`s are excluded because `sel_bif_dynamic -> store_xargs` may still
/// allocate a 2-word bignum on the cold path when the raw index is outside fixnum range.
fn box_zero_alloc_words(ins: &SsaInstr, box_zero_alloc: &[bool]) -> u32 {
    if let SsaInstr::BoxI64 { dst, .. } = ins {
        let d = dst.0 as usize;
        if d < box_zero_alloc.len() && box_zero_alloc[d] {
            return 2;
        }
    }
    0
}

fn effective_heap_check_words(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    box_zero_alloc: &[bool],
    no_tables: bool,
    cur_b: usize,
    cur_k: usize,
    words: u32,
) -> u32 {
    if no_tables || words == 0 {
        return words;
    }
    let instrs = &f.blocks[cur_b].instrs;
    let mut skipped: u32 = 0;
    let mut j = cur_k + 1;
    while j < instrs.len() {
        let ins = &instrs[j];
        if is_heap_run_boundary(f, consts, webs, ins) {
            break;
        }
        skipped = skipped.saturating_add(box_zero_alloc_words(ins, box_zero_alloc));
        j += 1;
    }
    words.saturating_sub(skipped)
}

fn make_plan(
    f: &SsaFunction,
    webs: &BsWebs,
    locs: &LocTable,
    target: Target,
    literals: &[LitNode],
    compact_cold: bool,
) -> Plan {
    let consts = const_table(f);
    let lit_idx = plan_literals(f);
    let (total, folded) = count_plan_uses(f, &consts, literals, &lit_idx, compact_cold);
    let skip_def = plan_skip_defs(webs, locs, target, &consts, &lit_idx, &total, &folded);
    let fused = plan_fused(f, webs, &consts, &total);
    let small = plan_small(f, webs, &consts);
    let MatchPlan { bs_raw_into, unbox_noop, raw_pos } = plan_matches(f, webs, &small, &total);
    let (box_skip, box_src, box_zero_alloc) = plan_box_fusion(f, locs, &total, compact_cold);
    let (npred, last_pred) = plan_predecessors(f);
    Plan {
        consts,
        lit_idx,
        skip_def,
        small,
        bs_raw_into,
        unbox_noop,
        box_skip,
        box_zero_alloc,
        box_src,
        raw_pos,
        fused,
        npred,
        last_pred,
    }
}

#[derive(Clone, Copy)]
struct SelectionInputs<'a> {
    prog: &'a LowProgram,
    f: &'a SsaFunction,
    ri: RegInfo,
    /// Functions proved not to raise by `compute_nothrow`.
    nothrow: &'a [bool],
}

// Define the fields once. Block traversal moves only the owned state between
// iterations and reconstructs the existing selector for the actual emission.
macro_rules! define_selector {
    ($($(#[$doc:meta])* $field:ident: $ty:ty,)*) => {
        struct SelectionState {
            $($(#[$doc])* $field: $ty,)*
        }

        struct Sel<'a> {
            prog: &'a LowProgram,
            f: &'a SsaFunction,
            ri: RegInfo,
            nothrow: &'a [bool],
            $($(#[$doc])* $field: $ty,)*
        }

        impl<'a> Sel<'a> {
            fn into_parts(self) -> (SelectionInputs<'a>, SelectionState) {
                let Self { prog, f, ri, nothrow, $($field,)* } = self;
                (SelectionInputs { prog, f, ri, nothrow }, SelectionState { $($field,)* })
            }

            fn from_parts(inputs: SelectionInputs<'a>, state: SelectionState) -> Self {
                let SelectionInputs { prog, f, ri, nothrow } = inputs;
                let SelectionState { $($field,)* } = state;
                Self { prog, f, ri, nothrow, $($field,)* }
            }

            fn into_state(self) -> SelectionState {
                let Self { $($field,)* .. } = self;
                SelectionState { $($field,)* }
            }
        }
    };
}

define_selector! {
    target: Target,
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
    /// Per safepoint index: the `(block << 32) | instr` whose selection allocated it
    /// (`u64::MAX` = not allocated), checked against `LowFunction::safepoints`.
    sp_owner: Vec<u64>,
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
    /// Bit `k` (`k < 64`) is 1 iff entry parameter `k` is proven by interprocedural analysis
    /// (`compute_match_ctx_params`) to always be a heap `MATCH_CTX`.
    entry_match_ctx: u64,
    /// True when `f` is a provably acyclic zero-call leaf whose entry `RedsCheck` at
    /// `(block 0, instr 0)` cannot participate in any CFG or call-graph cycle and is elided.
    elide_entry_reds: bool,
    /// The certified build (`select_and_validate_certified`): switches never use a jump table
    /// (`switch_opt::select` keeps to compare trees and linear cases), and `erlang:hd/1` and `self/0` are
    /// called, not inlined (`inline_bif::inline_call`).
    no_tables: bool,
}

fn emit(s: &mut Sel, op: MachOp) {
    let propagate = s.propagate;
    if s.in_cold {
        emit_with_propagation(&mut s.cold, op, propagate, &mut s.propagate_used);
    } else {
        emit_with_propagation(&mut s.ops, op, propagate, &mut s.propagate_used);
    }
}

fn emit_with_propagation(ops: &mut Vec<MachOp>, op: MachOp, propagate: u32, used: &mut bool) {
    if matches!(op, MachOp::Jmp { label } | MachOp::Jcc { label, .. } if label == propagate) {
        *used = true;
    }
    ops.push(op);
}

struct MachEmission {
    hot: Vec<MachOp>,
    cold: Vec<MachOp>,
    in_cold: bool,
    next_label: u32,
    propagate: u32,
    propagate_used: bool,
}

#[allow(clippy::mem_replace_with_default)] // Vec::new is modeled by Aeneas.
fn take_emission(s: &mut Sel) -> MachEmission {
    MachEmission {
        hot: core::mem::replace(&mut s.ops, Vec::new()),
        cold: core::mem::replace(&mut s.cold, Vec::new()),
        in_cold: s.in_cold,
        next_label: s.next_label,
        propagate: s.propagate,
        propagate_used: s.propagate_used,
    }
}

fn restore_emission(s: &mut Sel, output: MachEmission) {
    s.ops = output.hot;
    s.cold = output.cold;
    s.next_label = output.next_label;
    s.in_cold = output.in_cold;
    s.propagate_used = output.propagate_used;
}

fn emit_mach_op(output: &mut MachEmission, op: MachOp) {
    if output.in_cold {
        emit_with_propagation(&mut output.cold, op, output.propagate, &mut output.propagate_used);
    } else {
        emit_with_propagation(&mut output.hot, op, output.propagate, &mut output.propagate_used);
    }
}

fn emit_reg_copy_if_needed(s: &mut Sel, src: u8, dst: u8) {
    if src != dst {
        emit(s, MachOp::MovRR { dst, src });
    }
}

fn new_label(s: &mut Sel) -> u32 {
    take_label(&mut s.next_label)
}

fn take_label(next: &mut u32) -> u32 {
    let l = *next;
    *next += 1;
    l
}

fn next_safepoint(s: &mut Sel) -> u32 {
    let i = s.sp_next;
    record_safepoint_owner(s, i);
    s.sp_next += 1;
    i
}

/// `Sel::sp_owner[i]` is the `(block << 32) | instr` whose selection allocated safepoint index
/// `i` (`u64::MAX` = not allocated); `select_function` checks it against
/// `LowFunction::safepoints`.
fn record_safepoint_owner(s: &mut Sel, i: u32) {
    let index = i as usize;
    if index < s.sp_owner.len() {
        s.sp_owner[index] = safepoint_owner(s.cur_b, s.cur_k);
    }
}

/// Re-attribute the safepoint just allocated to instruction `instr` of the current block
/// (for a fused instruction selected together with the terminator).
fn attribute_last_safepoint(s: &mut Sel, instr: usize) {
    if s.sp_next > 0 {
        let index = (s.sp_next - 1) as usize;
        if index < s.sp_owner.len() {
            s.sp_owner[index] = safepoint_owner(s.cur_b, instr);
        }
    }
}

fn safepoint_owner(block: usize, instr: usize) -> u64 {
    ((block as u64) << 32) | (instr as u64)
}

fn safepoint_owner_table(count: usize) -> Vec<u64> {
    let mut owners = Vec::new();
    owners.resize(count, u64::MAX);
    owners
}

/// Every safepoint index was allocated while selecting exactly the Low instruction (or
/// terminator) that `LowFunction::safepoints` assigns it, so its stack map carries that
/// instruction's roots. The block-level count checks alone cannot see an index that moved
/// between two instructions of the same block.
fn safepoint_owners_match(owners: &[u64], safepoints: &[crate::lower_rt::Safepoint]) -> bool {
    if owners.len() != safepoints.len() {
        return false;
    }
    let mut i = 0;
    let mut ok = true;
    while i < owners.len() {
        let sp = &safepoints[i];
        if owners[i] != safepoint_owner(sp.block as usize, sp.instr as usize) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn vloc(s: &Sel, v: ValId) -> Result<MLoc, CompileError> {
    value_loc(&s.locs, v)
}

fn value_loc(locs: &[Option<PhysLoc>], v: ValId) -> Result<MLoc, CompileError> {
    let location = locs[v.0 as usize];
    if let Some(loc) = location {
        Ok(physical_move_loc(loc))
    } else {
        Err(err("value without location"))
    }
}

fn physical_move_loc(loc: PhysLoc) -> MLoc {
    match loc {
        PhysLoc::Reg(reg) => MLoc::Reg(reg),
        PhysLoc::SpillSlot(off) => MLoc::Slot(off),
    }
}

fn vtype(s: &Sel, v: ValId) -> ValType {
    s.f.val_types[v.0 as usize]
}

/// Register holding `v`, loading it into `scratch` if spilled (or rematerializing if skipped).
fn get(s: &mut Sel, v: ValId, scratch: u8) -> Result<u8, CompileError> {
    let regs = (s.ri.sp, s.ri.s0);
    if s.in_cold {
        get_into_ops(&mut s.cold, &s.locs, &s.plan.skip_def, &s.plan.consts, v, scratch, regs)
    } else {
        get_into_ops(&mut s.ops, &s.locs, &s.plan.skip_def, &s.plan.consts, v, scratch, regs)
    }
}

fn get_into_ops(
    ops: &mut Vec<MachOp>,
    locs: &[Option<PhysLoc>],
    skip_def: &[bool],
    consts: &[Option<u64>],
    v: ValId,
    scratch: u8,
    (sp, s0): (u8, u8),
) -> Result<u8, CompileError> {
    if skip_def[v.0 as usize] {
        let constant = consts[v.0 as usize];
        if let Some(bits) = constant {
            emit_const_bits_into(ops, s0, scratch, bits);
            return Ok(scratch);
        }
    }
    match value_loc(locs, v)? {
        MLoc::Reg(r) => Ok(r),
        MLoc::Slot(o) => {
            ops.push(MachOp::Load { dst: scratch, base: sp, off: o });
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
    let loc = vloc(s, v)?;
    let sp = s.ri.sp;
    if s.in_cold {
        put_location_into(&mut s.cold, loc, sp, r)
    } else {
        put_location_into(&mut s.ops, loc, sp, r)
    }
}

fn put_location_into(ops: &mut Vec<MachOp>, loc: MLoc, sp: u8, r: u8) -> Result<(), CompileError> {
    match loc {
        MLoc::Reg(d) => {
            if d != r {
                ops.push(MachOp::MovRR { dst: d, src: r });
            }
            Ok(())
        }
        MLoc::Slot(o) => {
            ops.push(MachOp::Store { src: r, base: sp, off: o });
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
    let s0 = s.ri.s0;
    if s.in_cold {
        emit_const_bits_into(&mut s.cold, s0, d, bits);
    } else {
        emit_const_bits_into(&mut s.ops, s0, d, bits);
    }
}

fn emit_const_bits_into(ops: &mut Vec<MachOp>, s0: u8, d: u8, bits: u64) {
    if is_fpr(d) {
        ops.push(MachOp::MovRI { dst: s0, imm: bits });
        ops.push(MachOp::MovRR { dst: d, src: s0 });
    } else {
        ops.push(MachOp::MovRI { dst: d, imm: bits });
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

fn abi_locs(target: Target, count: usize, returns: bool) -> Result<Vec<MLoc>, CompileError> {
    let mut locations = Vec::with_capacity(count);
    let mut failure = None;
    let mut i = 0;
    while i < count {
        let location = select_abi_loc(target, i, returns);
        match location {
            Ok(location) => locations.push(location),
            Err(error) => {
                failure = Some(error);
                break;
            }
        }
        i += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(locations),
    }
}

fn select_abi_loc(target: Target, index: usize, returns: bool) -> Result<MLoc, CompileError> {
    let ri = reg_info(target);
    if returns {
        ret_loc(&ri, index)
    } else {
        arg_loc(&ri, index)
    }
}

fn vals_locs(locs: &[Option<PhysLoc>], vals: &[ValId]) -> Result<Vec<MLoc>, CompileError> {
    let mut out = Vec::with_capacity(vals.len());
    let mut failure = None;
    let mut i = 0;
    while i < vals.len() {
        match value_loc(locs, vals[i]) {
            Ok(loc) => out.push(loc),
            Err(error) => {
                failure = Some(error);
                break;
            }
        }
        i += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(out),
    }
}

/// Move `vals` into `dsts` (a parallel move); constants whose definition was skipped (see
/// `make_plan`) are materialized as immediates into their destinations afterwards.
fn move_vals(s: &mut Sel, vals: &[ValId], dsts: &[MLoc]) -> Result<(), CompileError> {
    let regs = MoveRegs::new(&s.ri);
    if s.in_cold {
        move_vals_into(&mut s.cold, regs, &s.locs, &s.plan.consts, &s.plan.skip_def, vals, dsts)
    } else {
        move_vals_into(&mut s.ops, regs, &s.locs, &s.plan.consts, &s.plan.skip_def, vals, dsts)
    }
}

fn move_vals_into(
    ops: &mut Vec<MachOp>,
    regs: MoveRegs,
    locs: &[Option<PhysLoc>],
    consts: &[Option<u64>],
    skip_def: &[bool],
    vals: &[ValId],
    dsts: &[MLoc],
) -> Result<(), CompileError> {
    let mut ps: Vec<MLoc> = Vec::with_capacity(vals.len());
    let mut pd: Vec<MLoc> = Vec::with_capacity(vals.len());
    let mut cb: Vec<u64> = Vec::new();
    let mut cd: Vec<MLoc> = Vec::new();
    let mut failure = None;
    let mut i = 0;
    while i < vals.len() {
        let v = vals[i].0 as usize;
        let constant = consts[v];
        match constant {
            Some(bits) if skip_def[v] => {
                cb.push(bits);
                cd.push(dsts[i]);
            }
            _ => match value_loc(locs, vals[i]) {
                Ok(loc) => {
                    ps.push(loc);
                    pd.push(dsts[i]);
                }
                Err(error) => {
                    failure = Some(error);
                    break;
                }
            },
        }
        i += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    parallel_move_into(ops, regs, &ps, &pd);
    materialize_moves(ops, regs, &cd, &cb);
    Ok(())
}

fn materialize_moves(ops: &mut Vec<MachOp>, regs: MoveRegs, dsts: &[MLoc], bits: &[u64]) {
    let mut i = 0;
    while i < bits.len() {
        materialize_move(ops, regs, dsts[i], bits[i]);
        i += 1;
    }
}

fn materialize_move(ops: &mut Vec<MachOp>, regs: MoveRegs, dst: MLoc, bits: u64) {
    let MoveRegs { sp, ctx, s0, s1 } = regs;
    match dst {
        MLoc::Reg(reg) => emit_const_bits_into(ops, s0, reg, bits),
        MLoc::Slot(off) => {
            ops.push(MachOp::MovRI { dst: s0, imm: bits });
            ops.push(MachOp::Store { src: s0, base: sp, off });
        }
        MLoc::Ctx(off) => {
            ops.push(MachOp::MovRI { dst: s0, imm: bits });
            ops.push(MachOp::Store { src: s0, base: ctx, off });
        }
        MLoc::XExtra(off) => {
            ops.push(MachOp::MovRI { dst: s0, imm: bits });
            store_x_extra_into(ops, ctx, s1, s0, off);
        }
    }
}

/// A value as a runtime-call argument (folded constants are passed as immediates).
fn rt_val(s: &Sel, v: ValId) -> RtArg {
    planned_rt_arg(&s.plan.consts, &s.plan.skip_def, v)
}

fn planned_rt_arg(consts: &[Option<u64>], skip_def: &[bool], v: ValId) -> RtArg {
    if skip_def[v.0 as usize] {
        let bits = consts[v.0 as usize];
        match bits {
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
            RtSym::Prim => {
                if args.len() <= 2 {
                    true
                } else {
                    let operand = args[2];
                    match runtime_immediate(operand) {
                        Some(n) => n > u32::MAX as u64,
                        None => true,
                    }
                }
            }
            _ => true,
        },
        Target::LinuxAArch64 | Target::MacOSAArch64 => !matches!(
            sym,
            RtSym::Yield | RtSym::GcAlloc | RtSym::BifCmp | RtSym::Raise | RtSym::Prim
        ),
    }
}

fn runtime_immediate(arg: RtArg) -> Option<u64> {
    match arg {
        RtArg::Imm(word) => Some(word),
        _ => None,
    }
}

fn pack_apply_mfa(args: &[RtArg]) -> Option<u64> {
    if args.len() != 4 || args[0] != RtArg::Ctx {
        return None;
    }
    let Some(module) = runtime_immediate(args[1]) else { return None };
    let Some(function) = runtime_immediate(args[2]) else { return None };
    let Some(arity) = runtime_immediate(args[3]) else { return None };
    if module & crate::abi::TAG_IMMED2_MASK != crate::abi::TAG_ATOM
        || function & crate::abi::TAG_IMMED2_MASK != crate::abi::TAG_ATOM
    {
        return None;
    }
    let mid = module >> crate::abi::IMMED2_SHIFT;
    let fid = function >> crate::abi::IMMED2_SHIFT;
    if mid > 0xFFFF || fid > 0xFFFF || arity > 0xFFFF {
        return None;
    }
    Some(mid | (fid << 16) | (arity << 32))
}

fn call_rt(s: &mut Sel, sym: RtSym, args: &[RtArg], safepoint: u32) -> Result<(), CompileError> {
    if sym == RtSym::ApplyMfa {
        if let Some(packed) = pack_apply_mfa(args) {
            emit(s, MachOp::MovRI { dst: s.ri.args[1], imm: packed });
            emit(
                s,
                MachOp::CallFunc {
                    func: crate::abi_names::native_thunk::NativeThunk::ApplyMfaPacked.func_id(),
                    safepoint,
                },
            );
            return Ok(());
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
    let mut failure = None;
    let mut n = 0;
    let mut arg_index = 0;
    while arg_index < args.len() {
        let i = arg_index;
        let arg = args[i];
        arg_index += 1;
        if let RtArg::Val(v) = arg {
            if !(s.plan.skip_def[v.0 as usize] && s.plan.consts[v.0 as usize].is_some()) {
                match value_loc(&s.locs, v) {
                    Ok(loc) => {
                        srcs[n] = loc;
                        dsts[n] = MLoc::Reg(ri.args[i]);
                        n += 1;
                    }
                    Err(error) => {
                        failure = Some(error);
                        break;
                    }
                }
            }
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    parallel_move(s, &srcs[..n], &dsts[..n]);
    let regs = MoveRegs::new(&ri);
    if s.in_cold {
        emit_rt_args_tail(
            &mut s.cold, args, ri.args, regs, &s.plan.skip_def, &s.plan.consts, skip_ctx,
        );
    } else {
        emit_rt_args_tail(
            &mut s.ops, args, ri.args, regs, &s.plan.skip_def, &s.plan.consts, skip_ctx,
        );
    }
    Ok(())
}

fn emit_rt_args_tail(
    ops: &mut Vec<MachOp>,
    args: &[RtArg],
    registers: &[u8],
    regs: MoveRegs,
    skip_def: &[bool],
    consts: &[Option<u64>],
    skip_ctx: bool,
) {
    let mut i = 0;
    while i < args.len() {
        let arg = args[i];
        let dst = registers[i];
        let op = rt_arg_op(arg, dst, regs, skip_def, consts, skip_ctx && i == 0);
        if let Some(op) = op {
            ops.push(op);
        }
        i += 1;
    }
}

fn rt_arg_op(
    arg: RtArg,
    dst: u8,
    regs: MoveRegs,
    skip_def: &[bool],
    consts: &[Option<u64>],
    implicit_ctx: bool,
) -> Option<MachOp> {
    match arg {
        RtArg::Val(v) => {
            if !skip_def[v.0 as usize] {
                return None;
            }
            let constant = consts[v.0 as usize];
            match constant {
                Some(imm) => Some(MachOp::MovRI { dst, imm }),
                None => None,
            }
        }
        RtArg::Imm(imm) => Some(MachOp::MovRI { dst, imm }),
        RtArg::Ctx => {
            if implicit_ctx { None } else { Some(MachOp::MovRR { dst, src: regs.ctx }) }
        }
        RtArg::Sym(sym) => Some(MachOp::LeaSym { dst, sym }),
        RtArg::Desc(local) => Some(MachOp::PrimDesc { dst, local }),
        RtArg::FrameAddr(off) => Some(MachOp::Lea { dst, base: regs.sp, off }),
        RtArg::XReg(x) => Some(MachOp::Load {
            dst,
            base: regs.ctx,
            off: CTX_OFF_X_REGS + 8 * (x as i32),
        }),
        RtArg::Reg(src) => Some(MachOp::MovRR { dst, src }),
    }
}

/// Registers holding values live across the current (cold) safepoint,
/// sorted by frame save-slot offset so cold-copy pooling and AArch64 `stp`/`ldp`
/// pairing see canonical, adjacent slot order.
fn cold_live_regs(s: &Sel) -> Vec<u8> {
    let across = across_set(s.f, &s.det, s.cur_b, s.cur_k);
    cold_regs_in_frame_order(&across, &s.locs, &s.save_off)
}

fn cold_regs_in_frame_order(across: &[ValId], locs: &[Option<PhysLoc>], save_off: &[i32]) -> Vec<u8> {
    let mut regs = Vec::new();
    let mut i = 0;
    while i < across.len() {
        let loc = locs[across[i].0 as usize];
        if let Some(PhysLoc::Reg(r)) = loc {
            if save_off[(r & 63) as usize] >= 0 {
                regs.push(r);
            }
        }
        i += 1;
    }
    // Insertion sort by `save_off[r]` (tiny vector, Aeneas-subset friendly).
    let mut a = 1;
    while a < regs.len() {
        let key = regs[a];
        let key_off = save_off[key as usize];
        let mut b = a;
        while b > 0 && save_off[regs[b - 1] as usize] > key_off {
            regs[b] = regs[b - 1];
            b -= 1;
        }
        regs[b] = key;
        a += 1;
    }
    regs
}

/// Registers holding values live across a `BifCmp` call. Save the full live
/// set because the cut checker models `BifCmp` as clobbering all caller-saved
/// registers (`CALL-CLOBBERS-ALL-CALLER-SAVED`).
fn cold_live_bif_cmp_regs(s: &Sel) -> Vec<u8> {
    cold_live_regs(s)
}

fn emit_saves(s: &mut Sel, regs: &[u8]) {
    emit_cold_regs(s, regs, true);
}

fn emit_cold_regs(s: &mut Sel, regs: &[u8], save: bool) {
    let sp = s.ri.sp;
    if s.in_cold {
        emit_cold_regs_into(&mut s.cold, regs, &s.save_off, sp, save);
    } else {
        emit_cold_regs_into(&mut s.ops, regs, &s.save_off, sp, save);
    }
}

fn emit_cold_regs_into(ops: &mut Vec<MachOp>, regs: &[u8], save_off: &[i32], sp: u8, save: bool) {
    let mut i = 0;
    while i < regs.len() {
        let reg = regs[i];
        let off = save_off[reg as usize];
        let op = if save {
            MachOp::Store { src: reg, base: sp, off }
        } else {
            MachOp::Load { dst: reg, base: sp, off }
        };
        ops.push(op);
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
    emit_cold_regs(s, regs, false);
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

fn all_type(types: &[ValType], vals: &[ValId], t: ValType) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < vals.len() {
        if types[vals[i].0 as usize] != t {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn unary_value_types(
    types: &[ValType],
    dsts: &[ValId],
    args: &[ValId],
    input: ValType,
    output: ValType,
) -> bool {
    if dsts.len() != 1 || args.len() != 1 {
        return false;
    }
    types[args[0].0 as usize] == input && types[dsts[0].0 as usize] == output
}

fn float_arithmetic_types(types: &[ValType], dsts: &[ValId], args: &[ValId], arity: usize) -> bool {
    if dsts.len() != 1 || args.len() != arity {
        return false;
    }
    all_type(types, args, ValType::F64) && types[dsts[0].0 as usize] == ValType::F64
}

fn inline_bif_types(types: &[ValType], dsts: &[ValId], args: &[ValId], arity: usize) -> bool {
    if dsts.len() != 1 || args.len() != arity {
        return false;
    }
    types[dsts[0].0 as usize] == ValType::Term && all_type(types, args, ValType::Term)
}

fn types_match(types: &[ValType], vals: &[ValId], ts: &[ValType]) -> bool {
    if vals.len() != ts.len() {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while i < vals.len() {
        if types[vals[i].0 as usize] != ts[i] {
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
        return emit_float_cmp_flags(s, *c, args);
    }
    let (lt, lhs, rhs) = match ins {
        SsaInstr::CmpEq { lhs, rhs, .. } => (false, *lhs, *rhs),
        SsaInstr::CmpLt { lhs, rhs, .. } => (true, *lhs, *rhs),
        SsaInstr::Prim {
            op: PrimOp::Cmp(c),
            args,
            ..
        } => {
            // Pure `=:=` / `=/=` against an immediate, or `==` / `/=` against a non-numeric
            // immediate (fused into a branch).
            let r = match folded_operand(s.f, &s.plan.consts, ins) {
                Some((other, imm)) => {
                    let r = get(s, other, s1)?;
                    emit(s, MachOp::CmpRI { a: r, imm });
                    r
                }
                None => return Err(err("internal: impure fused equality")),
            };
            let _ = (r, args);
            return Ok(if *c == CmpOp::NeExact || *c == CmpOp::Ne {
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

fn emit_float_cmp_flags(s: &mut Sel, cmp: CmpOp, args: &[ValId]) -> Result<Cond, CompileError> {
    require(args.len() == 2, "FloatCmp type mismatch")?;
    require(vtype(s, args[0]) == ValType::F64, "FloatCmp type mismatch")?;
    require(vtype(s, args[1]) == ValType::F64, "FloatCmp type mismatch")?;
    let cond = match cmp {
        CmpOp::Lt => Cond::Ult,
        CmpOp::Ge => Cond::Uge,
        _ => return Err(err("FloatCmp type mismatch")),
    };
    let a = fget(s, args[0], s.ri.fs0)?;
    let b = fget(s, args[1], s.ri.fs1)?;
    emit(s, MachOp::FloatCmp { a, b });
    Ok(cond)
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
    require(vtype(s, lhs) == ValType::Term, "comparison of Term with unboxed value")?;
    require(vtype(s, rhs) == ValType::Term, "comparison of Term with unboxed value")?;
    let cret = s.ri.cret;
    let lslow = new_label(s);
    let lflags = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_bif_cmp_regs(s);
    let a1 = rt_val(s, lhs);
    let a2 = rt_val(s, rhs);
    let folded = folded_term_cmp(s.f, &s.plan.consts, ins, true);
    emit_small_term_lt(s, lhs, rhs, folded, lslow)?;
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
    let scratch = s.ri.s0;
    let res_reg = preserve_call_result(s, regs, scratch);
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
    let exact = cmp_exact_flag(mode);
    emit_saves(s, regs);
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2, RtArg::Imm(exact)], sp)?;
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: 0 });
    Ok(())
}

fn cmp_exact_flag(mode: TermCmp) -> u64 {
    match mode {
        TermCmp::Exact => 1,
        _ => 0,
    }
}

fn term_arith_symbol(op: AluOp) -> RtSym {
    match op {
        AluOp::Add => RtSym::BifAdd,
        AluOp::Sub => RtSym::BifSub,
        _ => RtSym::BifMul,
    }
}

fn folded_arith_operand(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
    op: AluOp,
) -> Option<(ValId, i32)> {
    match op {
        AluOp::Mul => None,
        _ => folded_operand(f, consts, ins),
    }
}

fn overflow_label(s: &mut Sel, overflow: Option<BlockId>) -> u32 {
    match overflow {
        Some(block) => block.0,
        None => new_label(s),
    }
}

fn emit_tagged_arith(s: &mut Sel, op: AluOp, s0: u8, s1: u8, slow: u32) -> u8 {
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

fn sel_arith_term(
    s: &mut Sel,
    ins: &SsaInstr,
    op: AluOp,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
    overflow: Option<BlockId>,
) -> Result<(), CompileError> {
    require(vtype(s, lhs) == ValType::Term, "Term arithmetic on non-Term")?;
    require(vtype(s, rhs) == ValType::Term, "Term arithmetic on non-Term")?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    if s.compact_cold && overflow.is_none() {
        let sym = term_arith_symbol(op);
        let sp = next_safepoint(s);
        let regs = cold_live_regs(s);
        let a1 = rt_val(s, lhs);
        let a2 = rt_val(s, rhs);
        let res_reg = call_rt_preserving(s, sym, &[RtArg::Ctx, a1, a2], sp, &regs)?;
        exc_check(s, Some(res_reg), None);
        return put(s, dst, res_reg);
    }
    let slow = overflow_label(s, overflow);
    let folded = folded_arith_operand(s.f, &s.plan.consts, ins, op);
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
            emit_tagged_arith(s, op, s0, s1, slow)
        }
    };
    put(s, dst, res)?;
    if overflow.is_none() {
        let done = new_label(s);
        emit(s, MachOp::Label(done));
        let sym = term_arith_symbol(op);
        let sp = next_safepoint(s);
        let regs = cold_live_regs(s);
        let a1 = rt_val(s, lhs);
        let a2 = rt_val(s, rhs);
        s.in_cold = true;
        emit(s, MachOp::Label(slow));
        emit_saves(s, &regs);
        call_rt(s, sym, &[RtArg::Ctx, a1, a2], sp)?;
        let res_reg = preserve_call_result(s, &regs, s0);
        emit_restores(s, &regs);
        exc_check(s, Some(res_reg), None);
        put(s, dst, res_reg)?;
        emit(s, MachOp::Jmp { label: done });
        s.in_cold = false;
    }
    Ok(())
}

fn preserve_call_result(s: &mut Sel, saved: &[u8], scratch: u8) -> u8 {
    preserve_return_register(s, saved, s.ri.cret, scratch)
}

fn preserve_return_register(s: &mut Sel, saved: &[u8], result: u8, scratch: u8) -> u8 {
    if !regs_contains(saved, result) {
        return result;
    }
    emit(s, MachOp::MovRR { dst: scratch, src: result });
    scratch
}

fn add_in_place_rhs(op: AluOp, dst: MLoc, rhs: MLoc, distinct: bool) -> Option<u8> {
    match (op, dst) {
        (AluOp::Add, MLoc::Reg(reg)) if distinct && rhs == MLoc::Reg(reg) => Some(reg),
        _ => None,
    }
}

fn arithmetic_work_reg(dst: MLoc, rhs: MLoc, same_input: bool, scratch: u8) -> u8 {
    match dst {
        MLoc::Reg(reg) if rhs != MLoc::Reg(reg) || same_input => reg,
        _ => scratch,
    }
}

fn i64_register_arithmetic(op: AluOp, dst: u8, src: u8, checked: bool) -> MachOp {
    match (op, checked) {
        (AluOp::Mul, true) => MachOp::MulOvf { dst, src },
        _ => MachOp::AluRR { op, dst, src },
    }
}

fn location_register_or(location: MLoc, scratch: u8) -> u8 {
    match location {
        MLoc::Reg(reg) => reg,
        _ => scratch,
    }
}

/// An unchecked `x +/- imm` into another register can use one three-address `lea`
/// (x86-64) or `add|sub #imm` (AArch64).
fn i64_immediate_lea(op: AluOp, imm: i32, dst: MLoc, lhs: MLoc, checked: bool) -> Option<MachOp> {
    if checked {
        return None;
    }
    let off = match op {
        AluOp::Add => imm,
        AluOp::Sub if imm != i32::MIN => -imm,
        _ => return None,
    };
    match (dst, lhs) {
        (MLoc::Reg(dst), MLoc::Reg(base)) if dst != base && off > -4096 && off < 4096 => {
            Some(MachOp::Lea { dst, base, off })
        }
        _ => None,
    }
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
    require(vtype(s, lhs) == ValType::I64, "I64 arithmetic on non-I64")?;
    require(vtype(s, rhs) == ValType::I64, "I64 arithmetic on non-I64")?;
    require(vtype(s, dst) == ValType::I64, "I64 arithmetic on non-I64")?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let dloc = vloc(s, dst)?;
    let folded = folded_arith_operand(s.f, &s.plan.consts, ins, op);
    let mut work = s1;
    let lloc = vloc(s, lhs)?;
    match folded {
        Some((_, imm)) => {
            if let Some(lea) = i64_immediate_lea(op, imm, dloc, lloc, overflow.is_some()) {
                emit(s, lea);
                return Ok(());
            }
            work = location_register_or(dloc, work);
            get_into(s, lhs, work)?;
            emit(s, MachOp::AluRI { op, dst: work, imm });
        }
        None => {
            let rloc = vloc(s, rhs)?;
            // Commutative `Add` whose destination shares the register of `rhs` (dead after this
            // instruction, also on the overflow exit, or the allocation would be rejected):
            // `dst += lhs` in place.
            if let Some(d) = add_in_place_rhs(op, dloc, rloc, lhs != rhs) {
                let lb = get(s, lhs, s0)?;
                emit(s, MachOp::AluRR { op, dst: d, src: lb });
                emit_i64_overflow(s, op, overflow);
                return Ok(());
            }
            work = arithmetic_work_reg(dloc, rloc, lhs == rhs, work);
            get_into(s, lhs, work)?;
            let rb = get(s, rhs, s0)?;
            emit(s, i64_register_arithmetic(op, work, rb, overflow.is_some()));
        }
    }
    emit_i64_overflow(s, op, overflow);
    put(s, dst, work)
}

fn i64_overflow_cond(op: AluOp) -> Cond {
    match op {
        AluOp::Mul => Cond::MulOvf,
        _ => Cond::Ovf,
    }
}

fn emit_i64_overflow(s: &mut Sel, op: AluOp, overflow: Option<BlockId>) {
    if let Some(bb) = overflow {
        emit(s, MachOp::Jcc { cond: i64_overflow_cond(op), label: bb.0 });
    }
}

fn term_divrem_symbol(rem: bool) -> RtSym {
    if rem { RtSym::BifRem } else { RtSym::BifDiv }
}

fn emit_div_minus_one(s: &mut Sel, rem: bool, s0: u8, s1: u8, fail: BlockId) {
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
}

fn is_safe_divrem_const(opt_c: Option<u64>) -> bool {
    match opt_c {
        Some(c) => {
            if c == 0 {
                false
            } else {
                c != u64::MAX
            }
        }
        None => false,
    }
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
            require(vtype(s, lhs) == ValType::I64, "I64 division on non-I64")?;
            require(vtype(s, rhs) == ValType::I64, "I64 division on non-I64")?;
            get_into(s, lhs, s0)?;
            get_into(s, rhs, s1)?;
            if is_safe_divrem_const(s.plan.consts[rhs.0 as usize]) {
                emit(s, MachOp::DivRem { rem });
                return put(s, dst, s0);
            }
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
            emit_div_minus_one(s, rem, s0, s1, fail);
            emit(s, MachOp::Jmp { label: ldone });
            emit(s, MachOp::Label(ldiv));
            emit(s, MachOp::DivRem { rem });
            emit(s, MachOp::Label(ldone));
            put(s, dst, s0)
        }
        ValType::Term => {
            require(
                vtype(s, lhs) == ValType::Term,
                "Term division on non-Term",
            )?;
            require(vtype(s, rhs) == ValType::Term, "Term division on non-Term")?;
            let sp = next_safepoint(s);
            let sym = term_divrem_symbol(rem);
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

fn emit_bool_cmp(s: &mut Sel, ins: &SsaInstr, dst: ValId) -> Result<(), CompileError> {
    let scratch = s.ri.s0;
    let cond = emit_compare(s, ins)?;
    emit(s, MachOp::SetCC { cond, dst: scratch });
    finish_bool(s, dst, scratch)
}

fn folded_term_cmp(
    f: &SsaFunction, consts: &[Option<u64>], ins: &SsaInstr, lt: bool,
) -> Option<i32> {
    if !lt {
        return None;
    }
    match folded_operand(f, consts, ins) {
        Some((_, imm)) => Some(imm),
        None => None,
    }
}

fn term_cmp_mode(lt: bool) -> TermCmp {
    if lt { TermCmp::Lt } else { TermCmp::Exact }
}

fn sel_cmp(
    s: &mut Sel,
    ins: &SsaInstr,
    lt: bool,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
) -> Result<(), CompileError> {
    let tl = vtype(s, lhs);
    let tr = vtype(s, rhs);
    if tl == ValType::F64 || tr == ValType::F64 {
        return Err(err(
            "unboxed float comparison is not supported by the backend",
        ));
    }
    let lhs_is_term = tl == ValType::Term;
    let rhs_is_term = tr == ValType::Term;
    if !lhs_is_term && !rhs_is_term {
        return emit_bool_cmp(s, ins, dst);
    }
    if lhs_is_term != rhs_is_term {
        return Err(err("comparison of Term with unboxed value"));
    }
    if !lt && term_eq_is_pure(s.f, &s.plan.consts, ins) {
        return emit_bool_cmp(s, ins, dst);
    }
    let folded = folded_term_cmp(s.f, &s.plan.consts, ins, lt);
    let mode = term_cmp_mode(lt);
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
        // `==`: floats and bignums are boxed (primary tag 2), so two distinct immediates
        // (smalls, atoms, nil, local pids/ports — primary tag 3) are never numerically equal.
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
                imm: 3,
            },
        );
        emit(s, MachOp::CmpRI { a: s0, imm: 3 });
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

/// Maximum arity of a constant literal immediate-tuple matched inline without `BifCmp`.
const INLINE_CONST_TUPLE_MAX_ARITY: usize = 4;

fn lit_immed_elem(literals: &[LitNode], idx: u32, allow_small: bool) -> Option<i32> {
    let idx = idx as usize;
    if idx >= literals.len() {
        return None;
    }
    match &literals[idx] {
        LitNode::Atom(id) => imm32(Some(encode_atom(*id))),
        LitNode::Nil => imm32(Some(TERM_NIL)),
        LitNode::Small(n) => {
            if allow_small {
                imm32(encode_small(*n))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lit_tuple_immed_elems(
    literals: &[LitNode],
    idx: u32,
    allow_small: bool,
) -> Option<Vec<i32>> {
    let idx = idx as usize;
    if idx >= literals.len() {
        return None;
    }
    let LitNode::Tuple(children) = &literals[idx] else {
        return None;
    };
    if children.is_empty() || children.len() > INLINE_CONST_TUPLE_MAX_ARITY {
        return None;
    }
    let mut elems: Vec<i32> = Vec::new();
    let mut i = 0;
    while i < children.len() {
        match lit_immed_elem(literals, children[i], allow_small) {
            Some(imm) => {
                elems.push(imm);
                i += 1;
            }
            None => break,
        }
    }
    if i == children.len() {
        Some(elems)
    } else {
        None
    }
}

fn try_const_immed_tuple_side(
    literals: &[LitNode],
    lit_idx: &[Option<u32>],
    compact_cold: bool,
    allow_small: bool,
    candidate: ValId,
) -> Option<Vec<i32>> {
    let idx = lit_idx[candidate.0 as usize]?;
    let elems = lit_tuple_immed_elems(literals, idx, allow_small)?;
    if !compact_cold || elems.len() <= 2 {
        Some(elems)
    } else {
        None
    }
}

/// If one operand of an `Exact`/`Arith` equality is a small constant literal tuple of
/// immediates (atoms/nil, plus smalls for `Exact`), return `(other_operand, lit_operand, elem_imms)`.
fn const_immed_tuple_eq_in(
    literals: &[LitNode],
    lit_idx: &[Option<u32>],
    compact_cold: bool,
    mode: TermCmp,
    lhs: ValId,
    rhs: ValId,
) -> Option<(ValId, ValId, Vec<i32>)> {
    let allow_small = match mode {
        TermCmp::Exact => true,
        TermCmp::Arith => false,
        TermCmp::Lt => return None,
    };
    if let Some(elems) = try_const_immed_tuple_side(literals, lit_idx, compact_cold, allow_small, rhs) {
        return Some((lhs, rhs, elems));
    }
    if let Some(elems) = try_const_immed_tuple_side(literals, lit_idx, compact_cold, allow_small, lhs) {
        return Some((rhs, lhs, elems));
    }
    None
}

fn folded_const_tuple_lit(
    f: &SsaFunction,
    consts: &[Option<u64>],
    literals: &[LitNode],
    lit_idx: &[Option<u32>],
    compact_cold: bool,
    ins: &SsaInstr,
) -> Option<ValId> {
    // If the other operand is an immediate constant folded by `folded_operand`,
    // selection lowers this compare via the pure immediate word-compare path and
    // still reads the `ConstLiteral` operand — never skip its definition.
    if folded_operand(f, consts, ins).is_some() {
        return None;
    }
    let (mode, lhs, rhs) = match ins {
        SsaInstr::CmpEq { lhs, rhs, .. } => {
            if f.val_types[lhs.0 as usize] == ValType::Term {
                (TermCmp::Exact, *lhs, *rhs)
            } else {
                return None;
            }
        }
        SsaInstr::Prim { op: PrimOp::Cmp(c), args, fail: None, .. } => {
            if args.len() != 2 {
                return None;
            }
            let mode = match c {
                CmpOp::EqExact | CmpOp::NeExact => TermCmp::Exact,
                CmpOp::Eq | CmpOp::Ne => TermCmp::Arith,
                CmpOp::Lt | CmpOp::Ge => return None,
            };
            (mode, args[0], args[1])
        }
        _ => return None,
    };
    match const_immed_tuple_eq_in(literals, lit_idx, compact_cold, mode, lhs, rhs) {
        Some((_, lit_val, _)) => Some(lit_val),
        None => None,
    }
}

/// If one operand of an `Exact`/`Arith` equality is a small constant literal tuple of
/// immediates (atoms/nil, plus smalls for `Exact`), return `(other_operand, elem_imms)`.
/// Comparing against such a tuple can be lowered inline with zero `BifCmp` call.
fn const_immed_tuple_eq(
    s: &Sel,
    mode: TermCmp,
    lhs: ValId,
    rhs: ValId,
) -> Option<(ValId, Vec<i32>)> {
    match const_immed_tuple_eq_in(
        &s.prog.literals,
        &s.plan.lit_idx,
        s.compact_cold,
        mode,
        lhs,
        rhs,
    ) {
        Some((other, _, elems)) => Some((other, elems)),
        None => None,
    }
}

fn emit_const_immed_tuple_elems(
    ops: &mut Vec<MachOp>,
    propagate: u32,
    propagate_used: &mut bool,
    s0: u8,
    s1: u8,
    elems: &[i32],
    lfalse: u32,
) {
    let mut i = 0;
    while i < elems.len() {
        let elem = elems[i];
        let off = ((i + 1) as i32) * 8 - (TAG_PRIMARY_BOXED as i32);
        emit_with_propagation(
            ops,
            MachOp::Load { dst: s0, base: s1, off },
            propagate,
            propagate_used,
        );
        emit_with_propagation(
            ops,
            MachOp::CmpRI { a: s0, imm: elem },
            propagate,
            propagate_used,
        );
        emit_with_propagation(
            ops,
            MachOp::Jcc { cond: Cond::Ne, label: lfalse },
            propagate,
            propagate_used,
        );
        i += 1;
    }
}

/// Emit inline checks that `val` is a boxed tuple with header `(HDR_TUPLE, elems.len())`
/// whose elements equal `elems[0..]` word-for-word. Jumps to `lfalse` on any mismatch,
/// otherwise falls through (matched).
fn emit_const_immed_tuple_eq(
    s: &mut Sel,
    val: ValId,
    elems: &[i32],
    lfalse: u32,
) -> Result<(), CompileError> {
    let (s0, s1) = (s.ri.s0, s.ri.s1);
    get_into(s, val, s1)?;
    emit(s, MachOp::MovRR { dst: s0, src: s1 });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: crate::abi::TAG_PRIMARY_MASK as i32 });
    emit(s, MachOp::CmpRI { a: s0, imm: TAG_PRIMARY_BOXED as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: lfalse });
    emit(s, MachOp::Load { dst: s0, base: s1, off: -(TAG_PRIMARY_BOXED as i32) });
    let hdr = make_header(HDR_TUPLE, elems.len() as u64) as i32;
    emit(s, MachOp::CmpRI { a: s0, imm: hdr });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: lfalse });
    let propagate = s.propagate;
    if s.in_cold {
        emit_const_immed_tuple_elems(
            &mut s.cold,
            propagate,
            &mut s.propagate_used,
            s0,
            s1,
            elems,
            lfalse,
        );
    } else {
        emit_const_immed_tuple_elems(
            &mut s.ops,
            propagate,
            &mut s.propagate_used,
            s0,
            s1,
            elems,
            lfalse,
        );
    }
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
    if let Some((other, elems)) = const_immed_tuple_eq(s, mode, lhs, rhs) {
        skip_safepoint(s);
        let s0 = s.ri.s0;
        let lfalse = new_label(s);
        let lbool = new_label(s);
        emit_const_immed_tuple_eq(s, other, &elems, lfalse)?;
        emit(s, MachOp::MovRI { dst: s0, imm: if negate { 0 } else { 1 } });
        emit(s, MachOp::Jmp { label: lbool });
        emit(s, MachOp::Label(lfalse));
        emit(s, MachOp::MovRI { dst: s0, imm: if negate { 1 } else { 0 } });
        emit(s, MachOp::Label(lbool));
        return finish_bool(s, dst, s0);
    }
    if s.compact_cold {
        return sel_compact_term_cmp(s, mode, negate, dst, lhs, rhs);
    }
    let s0 = s.ri.s0;
    let cret = s.ri.cret;
    let lbool = new_label(s);
    let lslow = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_bif_cmp_regs(s);
    let a1 = rt_val(s, lhs);
    let a2 = rt_val(s, rhs);
    let cond = match mode {
        TermCmp::Lt => {
            emit_small_term_lt(s, lhs, rhs, folded, lslow)?;
            emit(s, MachOp::SetCC { cond: Cond::Lt, dst: s0 });
            Cond::Lt
        }
        _ => {
            let ltrue = new_label(s);
            let lfalse = new_label(s);
            equality_tests(s, mode, lhs, rhs, ltrue, lfalse, lslow)?;
            emit(s, MachOp::Label(ltrue));
            emit(s, MachOp::MovRI { dst: s0, imm: 1 });
            emit(s, MachOp::Jmp { label: lbool });
            emit(s, MachOp::Label(lfalse));
            emit(s, MachOp::MovRI { dst: s0, imm: 0 });
            Cond::Eq
        }
    };
    emit(s, MachOp::Label(lbool));
    emit_term_cmp_negation(s, s0, negate);
    finish_bool(s, dst, s0)?;
    s.in_cold = true;
    emit(s, MachOp::Label(lslow));
    emit_saves(s, &regs);
    let exact = cmp_exact_flag(mode);
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a1, a2, RtArg::Imm(exact)], sp)?;
    emit(s, MachOp::CmpRI { a: cret, imm: 0 });
    emit(s, MachOp::SetCC { cond, dst: s0 });
    emit_restores(s, &regs);
    emit(s, MachOp::Jmp { label: lbool });
    s.in_cold = false;
    Ok(())
}

fn emit_term_cmp_negation(s: &mut Sel, dst: u8, negate: bool) {
    if negate {
        emit(s, MachOp::AluRI { op: AluOp::Xor, dst, imm: 1 });
    }
}

fn emit_small_term_lt(
    s: &mut Sel,
    lhs: ValId,
    rhs: ValId,
    folded: Option<i32>,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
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
    Ok(())
}

fn sel_compact_term_cmp(
    s: &mut Sel,
    mode: TermCmp,
    negate: bool,
    dst: ValId,
    lhs: ValId,
    rhs: ValId,
) -> Result<(), CompileError> {
    let cond = match (mode, negate) {
        (TermCmp::Lt, false) => Cond::Lt,
        (TermCmp::Lt, true) => Cond::Ge,
        (_, false) => Cond::Eq,
        (_, true) => Cond::Ne,
    };
    let regs = cold_live_bif_cmp_regs(s);
    call_bif_cmp_compact(s, lhs, rhs, mode, &regs)?;
    let scratch = s.ri.s0;
    emit(s, MachOp::SetCC { cond, dst: scratch });
    emit_restores(s, &regs);
    finish_bool(s, dst, scratch)
}

// ---------------------------------------------------------------------------------------------
// Dynamic calls, closures, literals, primitives, switches.
// ---------------------------------------------------------------------------------------------

/// Store call arguments into `ctx.x_regs[0..n]` (dynamic-call / runtime-helper convention).
fn emit_box_raw_into_ops(
    ops: &mut Vec<MachOp>,
    next_label: &mut u32,
    locs: &[Option<PhysLoc>],
    skip_def: &[bool],
    consts: &[Option<u64>],
    raw: ValId,
    regs: MoveRegs,
    heap: u8,
) -> Result<(), CompileError> {
    let MoveRegs { sp, s0, s1, .. } = regs;
    let lbig = *next_label;
    *next_label += 1;
    let lneg = *next_label;
    *next_label += 1;
    let lst = *next_label;
    *next_label += 1;
    let ldone = *next_label;
    *next_label += 1;
    let src = get_into_ops(ops, locs, skip_def, consts, raw, s0, (sp, s0))?;
    if src != s0 {
        ops.push(MachOp::MovRR { dst: s0, src });
    }
    ops.push(MachOp::MovRR { dst: s1, src: s0 });
    ops.push(MachOp::Shift { op: ShiftOp::Shl, dst: s1, amt: 4 });
    ops.push(MachOp::Shift { op: ShiftOp::Sar, dst: s1, amt: 4 });
    ops.push(MachOp::CmpRR { a: s1, b: s0 });
    ops.push(MachOp::Jcc { cond: Cond::Ne, label: lbig });
    ops.push(MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 4 });
    ops.push(MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 15 });
    ops.push(MachOp::Jmp { label: ldone });
    ops.push(MachOp::Label(lbig));
    ops.push(MachOp::CmpRI { a: s0, imm: 0 });
    ops.push(MachOp::Jcc { cond: Cond::Lt, label: lneg });
    ops.push(MachOp::MovRI { dst: s1, imm: make_header(HDR_BIGNUM_POS, 1) });
    ops.push(MachOp::Jmp { label: lst });
    ops.push(MachOp::Label(lneg));
    ops.push(MachOp::MovRI { dst: s1, imm: 0 });
    ops.push(MachOp::AluRR { op: AluOp::Sub, dst: s1, src: s0 });
    ops.push(MachOp::MovRR { dst: s0, src: s1 });
    ops.push(MachOp::MovRI { dst: s1, imm: make_header(HDR_BIGNUM_NEG, 1) });
    ops.push(MachOp::Label(lst));
    ops.push(MachOp::Store { src: s1, base: heap, off: 0 });
    ops.push(MachOp::Store { src: s0, base: heap, off: 8 });
    ops.push(MachOp::Lea { dst: s0, base: heap, off: TAG_PRIMARY_BOXED as i32 });
    ops.push(MachOp::AluRI { op: AluOp::Add, dst: heap, imm: 16 });
    ops.push(MachOp::Label(ldone));
    Ok(())
}

fn any_box_skipped(box_skip: &[bool], args: &[ValId]) -> bool {
    let mut k = 0;
    while k < args.len() {
        let ai = args[k].0 as usize;
        if ai < box_skip.len() && box_skip[ai] {
            return true;
        }
        k += 1;
    }
    false
}

fn store_xargs_boxed_into(
    ops: &mut Vec<MachOp>,
    next_label: &mut u32,
    locs: &[Option<PhysLoc>],
    skip_def: &[bool],
    consts: &[Option<u64>],
    box_skip: &[bool],
    box_src: &[ValId],
    args: &[ValId],
    regs: MoveRegs,
    heap: u8,
) -> Result<(), CompileError> {
    let MoveRegs { sp, ctx, s0, s1 } = regs;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i];
        let ai = arg.0 as usize;
        let src = if ai < box_skip.len() && box_skip[ai] {
            emit_box_raw_into_ops(ops, next_label, locs, skip_def, consts, box_src[ai], regs, heap)?;
            s0
        } else {
            get_into_ops(ops, locs, skip_def, consts, arg, s0, (sp, s0))?
        };
        store_xarg_at(ops, ctx, s1, src, i);
        i += 1;
    }
    Ok(())
}

fn store_xargs(s: &mut Sel, args: &[ValId]) -> Result<(), CompileError> {
    require(
        args.len() <= CTX_X_MAX_ARGS,
        "dynamic call arity exceeds the x register file",
    )?;
    let regs = MoveRegs::new(&s.ri);
    if any_box_skipped(&s.plan.box_skip, args) {
        let heap = s.ri.heap;
        if s.in_cold {
            return store_xargs_boxed_into(
                &mut s.cold,
                &mut s.next_label,
                &s.locs,
                &s.plan.skip_def,
                &s.plan.consts,
                &s.plan.box_skip,
                &s.plan.box_src,
                args,
                regs,
                heap,
            );
        } else {
            return store_xargs_boxed_into(
                &mut s.ops,
                &mut s.next_label,
                &s.locs,
                &s.plan.skip_def,
                &s.plan.consts,
                &s.plan.box_skip,
                &s.plan.box_src,
                args,
                regs,
                heap,
            );
        }
    }
    if s.in_cold {
        store_xargs_into(&mut s.cold, &s.locs, &s.plan.skip_def, &s.plan.consts, args, regs)
    } else {
        store_xargs_into(&mut s.ops, &s.locs, &s.plan.skip_def, &s.plan.consts, args, regs)
    }
}

fn store_xargs_into(
    ops: &mut Vec<MachOp>,
    locs: &[Option<PhysLoc>],
    skip_def: &[bool],
    consts: &[Option<u64>],
    args: &[ValId],
    regs: MoveRegs,
) -> Result<(), CompileError> {
    let MoveRegs { sp, ctx, s0, s1 } = regs;
    let mut i = 0;
    while i < args.len() {
        let src = get_into_ops(ops, locs, skip_def, consts, args[i], s0, (sp, s0))?;
        store_xarg_at(ops, ctx, s1, src, i);
        i += 1;
    }
    Ok(())
}

fn store_xarg_at(ops: &mut Vec<MachOp>, ctx: u8, s1: u8, src: u8, index: usize) {
    if index < CTX_X_REG_COUNT {
        ops.push(MachOp::Store { src, base: ctx, off: CTX_OFF_X_REGS + 8 * (index as i32) });
    } else {
        store_x_extra_into(ops, ctx, s1, src, 8 * ((index - CTX_X_REG_COUNT) as i32));
    }
}

fn exc_target(s: &Sel, exc: Option<BlockId>) -> u32 {
    match exc {
        Some(bb) => bb.0,
        None => s.propagate,
    }
}

fn exception_restore_label(s: &mut Sel, target: u32, needs_restore: bool) -> u32 {
    if needs_restore { new_label(s) } else { target }
}

fn emit_shared_restore_label(s: &mut Sel, exception: u32, target: u32, saved: usize) -> Option<u32> {
    if exception == target || saved < 2 {
        return None;
    }
    let label = new_label(s);
    emit(s, MachOp::Label(label));
    Some(label)
}

fn emit_bif_exception_restore(
    s: &mut Sel,
    exception: u32,
    target: u32,
    shared: Option<u32>,
    saved: &[u8],
    result: u8,
) {
    if exception == target {
        return;
    }
    s.in_cold = true;
    emit(s, MachOp::Label(exception));
    if let Some(label) = shared {
        emit(s, MachOp::MovRI { dst: result, imm: TERM_THE_NON_VALUE });
        emit(s, MachOp::Jmp { label });
    } else {
        emit_restores(s, saved);
        emit(s, MachOp::Jmp { label: target });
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
    require(vtype(s, dst) == ValType::Term, "dynamic call operands must be Term")?;
    require(all_type(&s.f.val_types, args, ValType::Term), "dynamic call operands must be Term")?;
    store_xargs(s, args)?;
    let sp1 = next_safepoint(s);
    call_rt(s, resolver, rt_args, sp1)?;
    let cret = s.ri.cret;
    let r0 = s.ri.rets[0];
    if resolver == RtSym::ApplyMfa && exc.is_some() {
        let l_rerr = new_label(s);
        let l_chk = new_label(s);
        emit(s, MachOp::CmpRI { a: cret, imm: 0 });
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: l_rerr });
        let sp2 = next_safepoint(s);
        emit(s, MachOp::CallInd { reg: cret, safepoint: sp2 });
        emit(s, MachOp::Label(l_chk));
        let prev = s.in_cold;
        s.in_cold = true;
        emit(s, MachOp::Label(l_rerr));
        emit(s, MachOp::MovRI { dst: r0, imm: TERM_THE_NON_VALUE });
        emit(s, MachOp::Jmp { label: l_chk });
        s.in_cold = prev;
        exc_check(s, Some(r0), exc);
        return put(s, dst, r0);
    }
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
        all_type(&s.f.val_types, args, ValType::Term),
        "dynamic tail call operands must be Term",
    )?;
    require(s.f.ret_types.len() == 1, "dynamic tail call from non-Term function")?;
    require(first_return_is_term(&s.f.ret_types), "dynamic tail call from non-Term function")?;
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
    if s.plan.skip_def[dst.0 as usize] {
        return Ok(());
    }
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
    require(vtype(s, dst) == ValType::Term, "MakeFun operands must be Term")?;
    require(all_type(&s.f.val_types, free, ValType::Term), "MakeFun operands must be Term")?;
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
    load_prim_results(s, dsts, s.ri.s0, s.ri.ctx, None)
}

fn load_prim_results(
    s: &mut Sel,
    dsts: &[ValId],
    scratch: u8,
    ctx: u8,
    skip: Option<usize>,
) -> Result<(), CompileError> {
    let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
    load_prim_results_into(ops, &s.locs, dsts, (scratch, ctx, s.ri.sp), skip)
}

fn load_prim_results_into(
    ops: &mut Vec<MachOp>,
    locs: &[Option<PhysLoc>],
    dsts: &[ValId],
    registers: (u8, u8, u8),
    skip: Option<usize>,
) -> Result<(), CompileError> {
    let mut failure = None;
    let mut i = 0;
    while i < dsts.len() {
        if skip == Some(i) {
            i += 1;
            continue;
        }
        let off = CTX_OFF_X_REGS + 8 * i as i32;
        let loc = locs[dsts[i].0 as usize];
        if let Err(error) = load_prim_result_into(ops, loc, registers, off) {
            failure = Some(error);
            break;
        }
        i += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn load_prim_result_into(
    ops: &mut Vec<MachOp>,
    loc: Option<PhysLoc>,
    (scratch, ctx, sp): (u8, u8, u8),
    off: i32,
) -> Result<(), CompileError> {
    match loc {
        Some(PhysLoc::Reg(reg)) => {
            ops.push(MachOp::Load { dst: reg, base: ctx, off });
        }
        Some(PhysLoc::SpillSlot(slot)) => {
            ops.push(MachOp::Load { dst: scratch, base: ctx, off });
            ops.push(MachOp::Store { src: scratch, base: sp, off: slot });
        }
        None => return Err(err("value without location")),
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
        unary_value_types(&s.f.val_types, dsts, args, ValType::F64, ValType::Term),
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

/// Is `v` guaranteed to hold a boxed float at `(s.cur_b, s.cur_k)` by an earlier
/// `FloatBox` / `FloatUnbox` / float literal in this block or a strictly dominating
/// single-predecessor `TypeTest::Float` guard?
fn instr_proves_float(literals: &[LitNode], ins: &SsaInstr, v: ValId) -> bool {
    match ins {
        SsaInstr::ConstLiteral { dst, lit } => {
            if *dst == v {
                let idx = *lit as usize;
                if idx < literals.len() {
                    matches!(literals[idx], LitNode::FloatBits(_))
                } else {
                    false
                }
            } else {
                false
            }
        }
        SsaInstr::Prim { dsts, op, args, .. } => match op {
            PrimOp::FloatBox => dsts.len() == 1 && dsts[0] == v,
            PrimOp::FloatUnbox => args.len() == 1 && args[0] == v,
            _ => false,
        },
        _ => false,
    }
}

fn block_proves_float(literals: &[LitNode], instrs: &[SsaInstr], limit: usize, v: ValId) -> bool {
    let mut i = 0;
    while i < limit && i < instrs.len() {
        if instr_proves_float(literals, &instrs[i], v) {
            return true;
        }
        i += 1;
    }
    false
}

fn find_param_index(params: &[ValId], v: ValId) -> Option<usize> {
    let mut pi = 0;
    while pi < params.len() {
        if params[pi] == v {
            return Some(pi);
        }
        pi += 1;
    }
    None
}

fn remap_from_arm(args: &[ValId], param_idx: Option<usize>, cur_v: ValId) -> (bool, ValId) {
    match param_idx {
        Some(pi) => {
            if pi < args.len() {
                (true, args[pi])
            } else {
                (false, cur_v)
            }
        }
        None => (true, cur_v),
    }
}

fn pred_arm_remap(
    term: &SsaTerm,
    target: usize,
    param_idx: Option<usize>,
    cur_v: ValId,
) -> (bool, ValId, Option<ValId>) {
    match term {
        SsaTerm::Jump { target: tb, args } => {
            if tb.0 as usize == target {
                let (ok, nv) = remap_from_arm(args, param_idx, cur_v);
                (ok, nv, None)
            } else {
                (false, cur_v, None)
            }
        }
        SsaTerm::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            if then_bb.0 as usize == target {
                let (ok, nv) = remap_from_arm(then_args, param_idx, cur_v);
                (ok, nv, Some(*cond))
            } else if else_bb.0 as usize == target {
                let (ok, nv) = remap_from_arm(else_args, param_idx, cur_v);
                (ok, nv, None)
            } else {
                (false, cur_v, None)
            }
        }
        SsaTerm::Switch {
            cases,
            default,
            default_args,
            ..
        } => {
            let mut c = 0;
            while c < cases.len() {
                if cases[c].target.0 as usize == target {
                    let (ok, nv) = remap_from_arm(&cases[c].args, param_idx, cur_v);
                    return (ok, nv, None);
                }
                c += 1;
            }
            if default.0 as usize == target {
                let (ok, nv) = remap_from_arm(default_args, param_idx, cur_v);
                (ok, nv, None)
            } else {
                (false, cur_v, None)
            }
        }
        _ => (false, cur_v, None),
    }
}

fn block_tests_float(instrs: &[SsaInstr], cond: ValId, v: ValId) -> bool {
    let mut k = 0;
    while k < instrs.len() {
        if let SsaInstr::Prim {
            dsts,
            op: PrimOp::TypeTest(crate::ssa::TypeTest::Float),
            args,
            ..
        } = &instrs[k]
        {
            if dsts.len() == 1 && dsts[0] == cond && args.len() == 1 && args[0] == v {
                return true;
            }
        }
        k += 1;
    }
    false
}

fn is_known_float_here(
    blocks: &[SsaBlock],
    literals: &[LitNode],
    npred: &[u32],
    last_pred: &[usize],
    cur_b: usize,
    cur_k: usize,
    v: ValId,
) -> bool {
    if block_proves_float(literals, &blocks[cur_b].instrs, cur_k, v) {
        return true;
    }
    let mut cur = cur_b;
    let mut cur_v = v;
    let mut steps = 0;
    // Block 0 is also entered by every call of the function.
    while steps < 32 && cur != 0 && cur < npred.len() && npred[cur] == 1 {
        let pred = last_pred[cur];
        if pred >= blocks.len() || pred == cur {
            break;
        }
        let param_idx = find_param_index(&blocks[cur].params, cur_v);
        let (ok, next_v, then_cond) =
            pred_arm_remap(&blocks[pred].term, cur, param_idx, cur_v);
        if !ok {
            break;
        }
        cur_v = next_v;
        if let Some(cond) = then_cond {
            if block_tests_float(&blocks[pred].instrs, cond, cur_v) {
                return true;
            }
        }
        if block_proves_float(literals, &blocks[pred].instrs, blocks[pred].instrs.len(), cur_v) {
            return true;
        }
        cur = pred;
        steps += 1;
    }
    false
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
        unary_value_types(&s.f.val_types, dsts, args, ValType::Term, ValType::F64),
        "FloatUnbox type mismatch",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let r = get(s, args[0], s1)?;
    if is_known_float_here(
        &s.f.blocks,
        &s.prog.literals,
        &s.plan.npred,
        &s.plan.last_pred,
        s.cur_b,
        s.cur_k,
        args[0],
    ) {
        skip_safepoint(s);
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
        return put(s, dsts[0], d);
    }
    let lslow = new_label(s);
    let ldone = new_label(s);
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
        MachOp::CmpRI {
            a: s0,
            imm: make_header(HDR_FLOAT, 1) as i32,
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

fn float_bin_destination(bin: FloatBin, dst: u8, lhs: u8, rhs: u8, scratch: u8) -> u8 {
    // Two-address x86 form `dst = lhs; dst op= rhs` would clobber `rhs`.
    match bin {
        FloatBin::Add | FloatBin::Mul => dst,
        _ if dst == rhs && dst != lhs => scratch,
        _ => dst,
    }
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
        float_arithmetic_types(&s.f.val_types, dsts, args, nargs),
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
        d = float_bin_destination(bin, d, a, b, fs0);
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
    if s.in_cold {
        tag_check_into(&mut s.cold, x, t, mask, val, lslow);
    } else {
        tag_check_into(&mut s.ops, x, t, mask, val, lslow);
    }
}

fn tag_check_into(ops: &mut Vec<MachOp>, x: u8, t: u8, mask: i32, val: i32, lslow: u32) {
    ops.push(MachOp::MovRR { dst: t, src: x });
    ops.push(MachOp::AluRI { op: AluOp::And, dst: t, imm: mask });
    ops.push(MachOp::CmpRI { a: t, imm: val });
    ops.push(MachOp::Jcc { cond: Cond::Ne, label: lslow });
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
    if subtag == HDR_FLOAT {
        emit(
            s,
            MachOp::CmpRI {
                a: t,
                imm: make_header(HDR_FLOAT, 1) as i32,
            },
        );
    } else {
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
    }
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
        unary_value_types(&s.f.val_types, dsts, args, ValType::Term, ValType::F64),
        "FloatFromTerm type mismatch",
    )?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let fs0 = s.ri.fs0;
    let raw = s.plan.box_src[args[0].0 as usize];
    if raw != ValId(u32::MAX) {
        skip_safepoint(s);
        let r = get(s, raw, s0)?;
        let d = fdst(s, dsts[0], fs0)?;
        emit(s, MachOp::IntToFloat { dst: d, src: r });
        return put(s, dsts[0], d);
    }
    let lfloat = new_label(s);
    let ljoin = new_label(s);
    let lslow = new_label(s);
    let ldone = new_label(s);
    let r = get(s, args[0], s1)?;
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

fn element_index_scratch(s: &Sel, dst: ValId, tuple: u8, scratch: u8) -> Result<u8, CompileError> {
    if tuple != scratch {
        return Ok(scratch);
    }
    Ok(location_register_or(vloc(s, dst)?, u8::MAX))
}

fn emit_size_in_bytes(s: &mut Sel, convert: bool, dst: u8) {
    if convert {
        // Bytes rounded up (`byte_size(<<1:3>>) == 1`).
        emit(s, MachOp::AluRI { op: AluOp::Add, dst, imm: 7 });
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst, amt: 3 });
    }
}

fn emit_size_in_bits(s: &mut Sel, convert: bool, dst: u8) {
    if convert {
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst, amt: 3 });
    }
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
    match bif {
        InlineBif::Element => return emit_bif_element(s, args, dst, lslow),
        InlineBif::TupleSize => emit_bif_tuple_size(s, args, dst, lslow)?,
        InlineBif::Hd => emit_bif_list_access(s, args, dst, lslow, -(TAG_PRIMARY_LIST as i32))?,
        InlineBif::Tl => emit_bif_list_access(s, args, dst, lslow, 8 - (TAG_PRIMARY_LIST as i32))?,
        InlineBif::ByteSize | InlineBif::BitSize => emit_bif_size(s, bif, args, dst, lslow)?,
        InlineBif::MathSqrt => emit_bif_math_sqrt(s, args, dst, lslow)?,
        InlineBif::Trunc => emit_bif_trunc(s, args, dst, lslow)?,
        InlineBif::Rem | InlineBif::Div => emit_bif_div_rem(s, bif, args, dst, lslow)?,
        InlineBif::Band | InlineBif::Bor | InlineBif::Bxor => emit_bif_bitwise(s, bif, args, dst, lslow)?,
        InlineBif::Bnot => emit_bif_bitwise_not(s, args, dst, lslow)?,
        InlineBif::Bsl | InlineBif::Bsr => return emit_bif_bit_shift(s, bif, args, dst, lslow),
    }
    Ok(true)
}

fn emit_bif_element(
    s: &mut Sel,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<bool, CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let t = get(s, args[1], s1)?;
    let raw_idx = s.plan.box_src[args[0].0 as usize];
    if raw_idx != ValId(u32::MAX) {
        let i = match vloc(s, raw_idx)? {
            MLoc::Reg(r) => r,
            _ => {
                let spare = element_index_scratch(s, dst, t, s1)?;
                if spare == u8::MAX {
                    return Ok(false);
                }
                get_into(s, raw_idx, spare)?;
                spare
            }
        };
        // `1 <= i` (signed).
        emit(s, MachOp::CmpRI { a: i, imm: 1 });
        emit(s, MachOp::Jcc { cond: Cond::Lt, label: lslow });
        boxed_subtag_check(s, t, s0, HDR_TUPLE, lslow);
        // `i <= arity`: `header >> 6 == arity`.
        emit(
            s,
            MachOp::Load {
                dst: s0,
                base: t,
                off: -(TAG_PRIMARY_BOXED as i32),
            },
        );
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: s0, amt: 6 });
        emit(s, MachOp::CmpRR { a: i, b: s0 });
        emit(s, MachOp::Jcc { cond: Cond::Gt, label: lslow });
        // Element `i` is at `(t - 2) + 8*i` = `t + (i << 3) - 2`.
        emit(s, MachOp::MovRR { dst: s0, src: i });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 3 });
        emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s0, imm: 2 });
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
        return Ok(true);
    }
    // Operands: index `i` (tagged small `16i + 15`) and tuple `t`; temporary `s0`.
    let i = match vloc(s, args[0])? {
        MLoc::Reg(r) => r,
        _ => {
            // Spilled index: `s1` if the tuple is in a register, else the result's own
            // register (distinct from both spilled operands).
            let spare = element_index_scratch(s, dst, t, s1)?;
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
    Ok(true)
}

fn emit_bif_tuple_size(
    s: &mut Sel,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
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
    Ok(())
}

fn emit_bif_list_access(
    s: &mut Sel,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
    off: i32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let l = get(s, args[0], s1)?;
    tag_check(s, l, s0, 3, TAG_PRIMARY_LIST as i32, lslow);
    let d = dst_reg(s, dst, s0)?;
    emit(s, MachOp::Load { dst: d, base: l, off });
    put(s, dst, d)?;
    Ok(())
}

fn emit_bif_size(
    s: &mut Sel,
    bif: InlineBif,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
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
    emit_size_in_bytes(s, bif == InlineBif::ByteSize, d);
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
    emit_size_in_bits(s, bif == InlineBif::BitSize, d);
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
    Ok(())
}

fn emit_bif_math_sqrt(
    s: &mut Sel,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let heap = s.ri.heap;
    let ctx = s.ri.ctx;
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
    Ok(())
}

fn emit_bif_trunc(
    s: &mut Sel,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    // Small integer: `trunc(I) == I`. Boxed float: truncate in hardware and tag when
    // the result is a fixnum (`emit_trunc_fixnum`). Everything else (bignum, larger
    // float, non-number) calls `erlang:trunc/1` on the slow path.
    let x = get(s, args[0], s1)?;
    let lfloat = new_label(s);
    let lend = new_label(s);
    tag_check(s, x, s0, 0xF, 0xF, lfloat);
    let d = dst_reg(s, dst, s0)?;
    emit_reg_copy_if_needed(s, x, d);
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
    emit_reg_copy_if_needed(s, s0, d2);
    put(s, dst, d2)?;
    emit(s, MachOp::Label(lend));
    Ok(())
}

fn emit_bif_div_rem(
    s: &mut Sel,
    bif: InlineBif,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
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
    emit_bif_divisor_checks(s, s1, bif == InlineBif::Div, lslow);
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
    emit_reg_copy_if_needed(s, s0, d);
    put(s, dst, d)?;
    Ok(())
}

fn emit_bif_bitwise(
    s: &mut Sel,
    bif: InlineBif,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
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
        emit_bif_xor_tag(s, s0, bif == InlineBif::Bxor);
    }
    let d = dst_reg(s, dst, s0)?;
    emit_reg_copy_if_needed(s, s0, d);
    put(s, dst, d)?;
    Ok(())
}

fn emit_bif_bitwise_not(
    s: &mut Sel,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    // Small `16x + 15` xor `!0xF` = `16(-x - 1) + 15`: always a fixnum.
    get_into(s, args[0], s0)?;
    tag_check(s, s0, s1, 0xF, 0xF, lslow);
    emit(s, MachOp::AluRI { op: AluOp::Xor, dst: s0, imm: -16 });
    let d = dst_reg(s, dst, s0)?;
    emit_reg_copy_if_needed(s, s0, d);
    put(s, dst, d)?;
    Ok(())
}

fn sel_int_bitop(
    s: &mut Sel,
    dsts: &[ValId],
    bop: crate::ssa::IntBitOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(fail.is_none(), "IntBitOp has no exception edge")?;
    require(dsts.len() == 1, "IntBitOp result arity")?;
    let dst = dsts[0];
    require(vtype(s, dst) == ValType::I64, "IntBitOp result must be I64")?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    match bop {
        crate::ssa::IntBitOp::Band
        | crate::ssa::IntBitOp::Bor
        | crate::ssa::IntBitOp::Bxor => {
            require(args.len() == 2, "binary IntBitOp arity")?;
            let (lhs, rhs) = (args[0], args[1]);
            require(vtype(s, lhs) == ValType::I64, "IntBitOp operands must be I64")?;
            require(vtype(s, rhs) == ValType::I64, "IntBitOp operands must be I64")?;
            let alu = match bop {
                crate::ssa::IntBitOp::Band => AluOp::And,
                crate::ssa::IntBitOp::Bor => AluOp::Or,
                _ => AluOp::Xor,
            };
            let dloc = vloc(s, dst)?;
            if let Some(imm) = imm32(s.plan.consts[rhs.0 as usize]) {
                let work = location_register_or(dloc, s1);
                get_into(s, lhs, work)?;
                emit(s, MachOp::AluRI { op: alu, dst: work, imm });
                return put(s, dst, work);
            }
            if let Some(imm) = imm32(s.plan.consts[lhs.0 as usize]) {
                let work = location_register_or(dloc, s1);
                get_into(s, rhs, work)?;
                emit(s, MachOp::AluRI { op: alu, dst: work, imm });
                return put(s, dst, work);
            }
            let rloc = vloc(s, rhs)?;
            if let (MLoc::Reg(d), MLoc::Reg(r)) = (dloc, rloc) {
                if d == r && lhs != rhs {
                    let lb = get(s, lhs, s0)?;
                    emit(s, MachOp::AluRR { op: alu, dst: d, src: lb });
                    return Ok(());
                }
            }
            let work = arithmetic_work_reg(dloc, rloc, lhs == rhs, s1);
            get_into(s, lhs, work)?;
            let rb = get(s, rhs, s0)?;
            emit(s, MachOp::AluRR { op: alu, dst: work, src: rb });
            put(s, dst, work)
        }
        crate::ssa::IntBitOp::Bnot => {
            require(args.len() == 1, "Bnot arity")?;
            require(vtype(s, args[0]) == ValType::I64, "Bnot operand must be I64")?;
            let d = dst_reg(s, dst, s0)?;
            get_into(s, args[0], d)?;
            emit(s, MachOp::AluRI { op: AluOp::Xor, dst: d, imm: -1 });
            put(s, dst, d)
        }
        crate::ssa::IntBitOp::Shl(amt) => sel_int_shift(s, dst, args, ShiftOp::Shl, amt),
        crate::ssa::IntBitOp::Sar(amt) => sel_int_shift(s, dst, args, ShiftOp::Sar, amt),
    }
}

fn sel_int_shift(
    s: &mut Sel,
    dst: ValId,
    args: &[ValId],
    sop: ShiftOp,
    amt: u8,
) -> Result<(), CompileError> {
    require(args.len() == 1, "shift IntBitOp arity")?;
    require(vtype(s, args[0]) == ValType::I64, "shift operand must be I64")?;
    require(amt <= 63, "IntBitOp shift out of range")?;
    let s0 = s.ri.s0;
    let d = dst_reg(s, dst, s0)?;
    get_into(s, args[0], d)?;
    if amt == 0 {
        return put(s, dst, d);
    }
    emit(s, MachOp::Shift { op: sop, dst: d, amt });
    put(s, dst, d)
}

fn emit_bif_bit_shift(
    s: &mut Sel,
    bif: InlineBif,
    args: &[ValId],
    dst: ValId,
    lslow: u32,
) -> Result<bool, CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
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
    emit_bif_small_shift(s, s0, s1, l, lslow);
    let d = dst_reg(s, dst, s0)?;
    emit_reg_copy_if_needed(s, s0, d);
    put(s, dst, d)?;
    Ok(true)
}

fn emit_bif_small_shift(s: &mut Sel, value: u8, temp: u8, shift: i64, slow: u32) {
    if shift > 0 {
        // A small result must survive shifting back to the original value.
        let amount = shift as u8;
        emit(s, MachOp::AluRI { op: AluOp::And, dst: value, imm: -16 });
        emit(s, MachOp::MovRR { dst: temp, src: value });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: temp, amt: amount });
        emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: temp, amt: amount });
        emit(s, MachOp::CmpRR { a: temp, b: value });
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: value, amt: amount });
        emit(s, MachOp::AluRI { op: AluOp::Or, dst: value, imm: 0xF });
        return;
    }
    if shift < 0 {
        // A shift beyond the value width leaves the sign, regardless of the tag.
        let amount = if shift < -59 { 59u8 } else { (-shift) as u8 };
        emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: value, amt: amount + 4 });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: value, amt: 4 });
        emit(s, MachOp::AluRI { op: AluOp::Or, dst: value, imm: 0xF });
    }
}

fn emit_bif_divisor_checks(s: &mut Sel, divisor: u8, division: bool, slow: u32) {
    emit(s, MachOp::CmpRI { a: divisor, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    if division {
        emit(s, MachOp::CmpRI { a: divisor, imm: -1 });
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    }
}

fn emit_bif_xor_tag(s: &mut Sel, dst: u8, xor: bool) {
    if xor {
        emit(s, MachOp::AluRI { op: AluOp::Or, dst, imm: 0xF });
    }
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
        unary_value_types(&s.f.val_types, dsts, args, ValType::F64, ValType::Term),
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
    let lexc = exception_restore_label(s, target, fail.is_some() && !regs.is_empty());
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
    let res_reg = preserve_return_register(s, &regs, r0, s0);
    let lrestore = emit_shared_restore_label(s, lexc, target, regs.len());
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
    emit_bif_exception_restore(s, lexc, target, lrestore, &regs, res_reg);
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
        inline_bif_types(&s.f.val_types, dsts, args, arity),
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

fn open_cold_bif_path(s: &mut Sel, labels: Option<(u32, u32)>) {
    if let Some((slow, _)) = labels {
        s.in_cold = true;
        emit(s, MachOp::Label(slow));
    }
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
    open_cold_bif_path(s, cold_labels);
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
    let lexc = exception_restore_label(s, target, fail.is_some() && !regs.is_empty());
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
    let res_reg = preserve_return_register(s, &regs, r0, s0);
    let lrestore = emit_shared_restore_label(s, lexc, target, regs.len());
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
    emit_dynamic_bif_done_jump(s, cold_labels);
    emit_bif_exception_restore(s, lexc, target, lrestore, &regs, res_reg);
    s.in_cold = was_cold;
    Ok(())
}

fn emit_dynamic_bif_done_jump(s: &mut Sel, cold_labels: Option<(u32, u32)>) {
    if let Some((_, done)) = cold_labels {
        emit(s, MachOp::Jmp { label: done });
    }
}

fn reject_empty_tagged_tuple(s: &mut Sel, arity: u32, lfalse: u32) {
    if arity == 0 {
        emit(s, MachOp::Jmp { label: lfalse });
    }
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
            let arity = *arity;
            let tag_atom = *tag_atom;
            require(arity < (1u32 << 24), "tagged tuple test out of range")?;
            require(tag_atom < (1u32 << 24), "tagged tuple test out of range")?;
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
                    imm: make_header(HDR_TUPLE, arity as u64) as i32,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: lfalse,
                },
            );
            reject_empty_tagged_tuple(s, arity, lfalse);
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
                    imm: encode_atom(tag_atom) as i32,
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

fn emit_pure_term_cmp(
    s: &mut Sel,
    dst: ValId,
    a: ValId,
    b: ValId,
    cmp: CmpOp,
) -> Result<(), CompileError> {
    // `=:=`/`=/=` against any immediate, and `==`/`/=` against a non-numeric immediate,
    // use a plain 64-bit word comparison.
    let (other, imm) = match folded_prim_cmp(&s.plan.consts, cmp, &[a, b]) {
        Some(pair) => pair,
        None => return Err(err("internal: impure equality")),
    };
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let r = get(s, other, s1)?;
    emit(s, MachOp::CmpRI { a: r, imm });
    let cond = match cmp {
        CmpOp::EqExact | CmpOp::Eq => Cond::Eq,
        _ => Cond::Ne,
    };
    emit(s, MachOp::SetCC { cond, dst: s0 });
    finish_bool(s, dst, s0)
}

fn folded_prim_cmp_imm(consts: &[Option<u64>], cmp: CmpOp, args: &[ValId]) -> Option<i32> {
    match folded_prim_cmp(consts, cmp, args) {
        Some((_, imm)) => Some(imm),
        None => None,
    }
}

fn sel_float_cmp(
    s: &mut Sel,
    dsts: &[ValId],
    cmp: CmpOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(dsts.len() == 1, "FloatCmp shape")?;
    require(fail.is_none(), "FloatCmp shape")?;
    let cond = emit_float_cmp_flags(s, cmp, args)?;
    let scratch = s.ri.s0;
    emit(s, MachOp::SetCC { cond, dst: scratch });
    finish_bool(s, dsts[0], scratch)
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
        PrimOp::FloatCmp(c) => return sel_float_cmp(s, dsts, *c, args, fail),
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
        PrimOp::IntBitOp(bop) => return sel_int_bitop(s, dsts, *bop, args, fail),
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
            require(vtype(s, a) == ValType::Term, "comparison of non-Terms")?;
            require(vtype(s, b) == ValType::Term, "comparison of non-Terms")?;
            if class == PrimClass::Pure {
                return emit_pure_term_cmp(s, dsts[0], a, b, *c);
            }
            match c {
                CmpOp::EqExact => sel_term_cmp(s, TermCmp::Exact, false, dsts[0], a, b, None),
                CmpOp::NeExact => sel_term_cmp(s, TermCmp::Exact, true, dsts[0], a, b, None),
                CmpOp::Eq => sel_term_cmp(s, TermCmp::Arith, false, dsts[0], a, b, None),
                CmpOp::Ne => sel_term_cmp(s, TermCmp::Arith, true, dsts[0], a, b, None),
                CmpOp::Lt | CmpOp::Ge => {
                    let folded = folded_prim_cmp_imm(&s.plan.consts, *c, args);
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

fn subtract_match_bits(s: &mut Sel, remaining: u8, scratch: u8, bits: u64) {
    if bits == 0 {
        return;
    }
    if bits < (1u64 << 31) {
        emit(s, MachOp::AluRI { op: AluOp::Sub, dst: remaining, imm: bits as i32 });
    } else {
        emit(s, MachOp::MovRI { dst: scratch, imm: bits });
        emit(s, MachOp::AluRR { op: AluOp::Sub, dst: remaining, src: scratch });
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
                subtract_match_bits(s, s0, s1, *bits);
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

fn stash_bs_tail_offset(s: &mut Sel, resident: bool, frame_offset: i32, stash: i32) {
    if !resident {
        let (s0, sp, ctx) = (s.ri.s0, s.ri.sp, s.ri.ctx);
        emit(s, MachOp::Load { dst: s0, base: sp, off: frame_offset });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 4 });
        emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: 0xF });
        emit(s, MachOp::Store { src: s0, base: ctx, off: stash });
    }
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
    stash_bs_tail_offset(s, resident, ms + MS_OFFSET, stash);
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

fn sel_bs_get_position(s: &mut Sel, dst: ValId, context: ValId, scratch: u8) -> Result<(), CompileError> {
    let offset = bs_off_reg(s, context, scratch);
    if s.plan.raw_pos[dst.0 as usize] {
        return put(s, dst, offset);
    }
    emit_reg_copy_if_needed(s, offset, scratch);
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: scratch, amt: 4 });
    emit(s, MachOp::AluRI { op: AluOp::Or, dst: scratch, imm: 15 });
    put(s, dst, scratch)
}

fn sel_bs_set_position(s: &mut Sel, context: ValId, offset: ValId, scratch: u8) -> Result<(), CompileError> {
    get_into(s, offset, scratch)?;
    untag_bs_position(s, offset, scratch);
    bs_off_set(s, context, scratch);
    Ok(())
}

fn untag_bs_position(s: &mut Sel, offset: ValId, reg: u8) {
    if !s.plan.raw_pos[offset.0 as usize] {
        emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: reg, amt: 4 });
    }
}

fn bs_read_destination(dsts: &[ValId], raw: ValId) -> (ValId, bool) {
    if raw.0 == u32::MAX { (dsts[0], false) } else { (raw, true) }
}

fn finish_bs_get(
    s: &mut Sel, dst: Option<ValId>, raw: ValId, fail: Option<BlockId>,
) -> Result<(), CompileError> {
    if raw.0 == u32::MAX {
        return bs_finish(s, dst, fail);
    }
    bs_finish(s, None, fail)?;
    let reg = s.ri.s0;
    emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: reg, amt: 4 });
    put(s, raw, reg)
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
        PrimOp::BsGetPosition => sel_bs_get_position(s, dsts[0], args[0], s0),
        PrimOp::BsSetPosition => sel_bs_set_position(s, args[0], args[1], s0),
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
                return finish_bs_get(s, dst, raw, fail);
            };
            let lslow = new_label(s);
            let lback = new_label(s);
            let failed = exc_target(s, fail);
            let (result, raw_result) = bs_read_destination(dsts, raw);
            match_read::stack(s, read, args[0], result, raw_result, failed, lslow)?;
            emit(s, MachOp::Label(lback));
            // Cold: unaligned / short -> the runtime (fails without moving the position).
            let was = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(lslow));
            bs_match_call(s, args[0], code, bits, *flags, sp_i)?;
            finish_bs_get(s, dst, raw, fail)?;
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
    shift_by_unit(s, ShiftOp::Shr, s0, k);
    get_into(s, size, s1)?;
    emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s1, amt: 4 });
    emit(s, MachOp::CmpRR { a: s1, b: s0 });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: lfail });
    shift_by_unit(s, ShiftOp::Shl, s1, k);
    Ok(())
}

fn shift_by_unit(s: &mut Sel, op: ShiftOp, dst: u8, amt: u8) {
    if amt > 0 {
        emit(s, MachOp::Shift { op, dst, amt });
    }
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
    let Some(size) = match_segment::Size::of(s, op, args) else {
        return Err(err("unsupported stack skip"));
    };
    match size {
        match_segment::Size::Bits(0) => return Ok(()),
        match_segment::Size::Bits(bits) => {
            verify_stack_match_bits(s, c, bits, failed);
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
    let Some(size) = Size::of(s, op, args) else {
        return Err(err("unsupported stack slice"));
    };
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
            verify_stack_match_bits(s, c, bits, failed);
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
        emit_reg_copy_if_needed(s, r, s1);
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
    bs_off_set(s, c, r);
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
/// bound, to its unique then-edge successor. Block 0 is also entered by every call of the function.
fn entry_bs_bound(s: &Sel, b: usize) -> Option<(u32, u64)> {
    let pred = s.plan.last_pred[b];
    if b == 0 || s.webs.count == 0 || s.plan.npred[b] != 1 || pred == b {
        return None;
    }
    let block = &s.f.blocks[pred];
    let SsaTerm::Branch { cond, then_bb, else_bb, .. } = block.term else {
        return None;
    };
    if then_bb.0 as usize != b || else_bb.0 as usize == b {
        return None;
    }
    predecessor_bs_bound(&s.webs, &block.instrs, cond)
}

fn predecessor_bs_bound(webs: &BsWebs, instrs: &[SsaInstr], cond: ValId) -> Option<(u32, u64)> {
    let mut bound = None;
    let mut instr_index = 0;
    while instr_index < instrs.len() {
        bound = instruction_bs_bound(webs, &instrs[instr_index], cond, bound);
        instr_index += 1;
    }
    bound
}

fn instruction_bs_bound(
    webs: &BsWebs,
    ins: &SsaInstr,
    cond: ValId,
    bound: Option<(u32, u64)>,
) -> Option<(u32, u64)> {
    if let SsaInstr::Prim { op: PrimOp::BsEnsureAtLeast { bits, .. }, args, dsts, .. } = ins {
        if dsts.len() == 1 && dsts[0] == cond && args.len() == 1 {
            let web = webs.of(args[0]);
            if web != BS_WEB_NONE {
                return Some((web, *bits));
            }
        }
    }
    if let Some((web, _)) = bound {
        if bs_moves_web(webs, web, ins) {
            return None;
        }
    }
    bound
}

fn verify_stack_match_bits(s: &mut Sel, context: ValId, bits: u64, failed: u32) {
    if !bs_bits_ensured(s, context, bits) {
        stack_remaining(s, context, failed);
        cmp_s0_imm(s, bits);
        emit(s, MachOp::Jcc { cond: Cond::Ult, label: failed });
    }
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
    // `BsMatchState::start` handles both bitstrings and `MatchCtx` directly (zero alloc/GC),
    // so when `fail.is_some()` a `false` return goes straight to `lfail` with no cold prim path.
    if fail.is_some() {
        store_xargs(s, &[bin])?;
        emit_saves(s, &regs);
        let sp0 = next_safepoint(s);
        call_rt(
            s,
            RtSym::BsStartMatch,
            &[RtArg::Ctx, RtArg::FrameAddr(ms), RtArg::XReg(0)],
            sp0,
        )?;
        let lfail = exception_restore_label(s, fail_l, !regs.is_empty());
        emit(s, MachOp::CmpRI { a: cret, imm: ATOM_TRUE_TERM as i32 });
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: lfail });
        emit_restores(s, &regs);
        bs_off_sync_in(s, ctx_v);
        if lfail != fail_l {
            let ldone = new_label(s);
            emit(s, MachOp::Jmp { label: ldone });
            emit(s, MachOp::Label(lfail));
            emit_restores(s, &regs);
            emit(s, MachOp::Jmp { label: fail_l });
            emit(s, MachOp::Label(ldone));
        }
        return Ok(());
    }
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
    let lfail = exception_restore_label(s, fail_l, fail.is_some() && !regs.is_empty());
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
    if kind == SwitchKind::TupleArity {
        let l_not_tuple = new_label(s);
        let l_ok = new_label(s);
        boxed_subtag_check(s, r, s0, HDR_TUPLE, l_not_tuple);
        emit(s, MachOp::Jmp { label: l_ok });
        emit(s, MachOp::Label(l_not_tuple));
        edge_moves(s, default, default_args)?;
        emit(s, MachOp::Jmp { label: default.0 });
        emit(s, MachOp::Label(l_ok));
    }
    let key_reg = switch_key_register(s, kind, r, s1);
    if switch_opt::select(s, key_reg, kind, cases, default, default_args)? {
        return Ok(());
    }
    switch_opt::emit_linear_cases(s, kind, key_reg, s0, cases)?;
    edge_moves(s, default, default_args)?;
    emit(s, MachOp::Jmp { label: default.0 });
    Ok(())
}

fn switch_key_register(s: &mut Sel, kind: SwitchKind, reg: u8, scratch: u8) -> u8 {
    match kind {
        SwitchKind::Exact => reg,
        SwitchKind::TupleArity => {
            emit(s, MachOp::Load { dst: scratch, base: reg, off: -(TAG_PRIMARY_BOXED as i32) });
            emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: scratch, amt: 6 });
            scratch
        }
    }
}

fn sel_box(s: &mut Sel, dst: ValId, src: ValId) -> Result<(), CompileError> {
    require(vtype(s, src) == ValType::I64, "BoxI64 type mismatch")?;
    require(vtype(s, dst) == ValType::Term, "BoxI64 type mismatch")?;
    if s.plan.box_skip[dst.0 as usize] {
        return Ok(());
    }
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

fn check_small_before_unbox(ops: &mut Vec<MachOp>, needed: bool, src: u8, scratch: u8, fail: u32) {
    if needed {
        tag_check_into(ops, src, scratch, 15, 15, fail);
    }
}

fn emit_unbox_check(s: &mut Sel, needed: bool, src: u8, scratch: u8, fail: u32) {
    if s.in_cold {
        check_small_before_unbox(&mut s.cold, needed, src, scratch, fail);
    } else {
        check_small_before_unbox(&mut s.ops, needed, src, scratch, fail);
    }
}

fn sel_unbox(s: &mut Sel, dst: ValId, src: ValId, fail: BlockId) -> Result<(), CompileError> {
    require(vtype(s, src) == ValType::Term, "UnboxI64 type mismatch")?;
    require(vtype(s, dst) == ValType::I64, "UnboxI64 type mismatch")?;
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    get_into(s, src, s0)?;
    let needs_tag_check = !s.plan.small[src.0 as usize];
    emit_unbox_check(s, needs_tag_check, s0, s1, fail.0);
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

fn tuple_storage(
    stack_alloc: bool,
    (sp, heap): (u8, u8),
    stack_base: u32,
    cursor: u32,
    elements: usize,
) -> (u8, i32, u32) {
    if stack_alloc {
        (sp, (stack_base + cursor) as i32, cursor + 8 * (elements as u32 + 1))
    } else {
        (heap, 0, cursor)
    }
}

fn advance_tuple_heap(s: &mut Sel, stack_alloc: bool, base: u8, elements: usize) {
    if !stack_alloc {
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Add,
                dst: base,
                imm: 8 * (elements as i32 + 1),
            },
        );
    }
}

fn emit_tuple_elements(
    s: &mut Sel,
    elems: &[ValId],
    base: u8,
    off: i32,
    scratch: u8,
) -> Result<(), CompileError> {
    let regs = (s.ri.sp, s.ri.s0, scratch);
    if s.in_cold {
        emit_tuple_elements_into(&mut s.cold, &s.locs, &s.plan.skip_def, &s.plan.consts, elems, (base, off), regs)
    } else {
        emit_tuple_elements_into(&mut s.ops, &s.locs, &s.plan.skip_def, &s.plan.consts, elems, (base, off), regs)
    }
}

fn emit_tuple_elements_into(
    ops: &mut Vec<MachOp>,
    locs: &[Option<PhysLoc>],
    skip_def: &[bool],
    consts: &[Option<u64>],
    elems: &[ValId],
    (base, off): (u8, i32),
    (sp, s0, scratch): (u8, u8, u8),
) -> Result<(), CompileError> {
    let mut i = 0;
    while i < elems.len() {
        let src = get_into_ops(ops, locs, skip_def, consts, elems[i], scratch, (sp, s0))?;
        ops.push(MachOp::Store { src, base, off: off + 8 * (i as i32 + 1) });
        i += 1;
    }
    Ok(())
}

fn sel_make_tuple(
    s: &mut Sel,
    dst: ValId,
    elems: &[ValId],
    stack_alloc: bool,
) -> Result<(), CompileError> {
    require(
        all_type(&s.f.val_types, elems, ValType::Term),
        "tuple elements must be Term",
    )?;
    let tag: i32 = match vtype(s, dst) {
        ValType::Term => TAG_PRIMARY_BOXED as i32,
        ValType::RawHeapPtr => 0,
        _ => return Err(err("tuple result must be Term or RawHeapPtr")),
    };
    let s0 = s.ri.s0;
    let (base, off, next_cursor) = tuple_storage(
        stack_alloc,
        (s.ri.sp, s.ri.heap),
        s.stack_base,
        s.stack_cursor,
        elems.len(),
    );
    s.stack_cursor = next_cursor;
    emit_tuple_elements(s, elems, base, off, s0)?;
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
    advance_tuple_heap(s, stack_alloc, base, elems.len());
    put(s, dst, d)
}

fn saved_register_mask(regs: &[u8]) -> u64 {
    let mut mask = 0u64;
    let mut i = 0;
    while i < regs.len() {
        mask |= 1u64 << (regs[i] & 63);
        i += 1;
    }
    mask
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
    let mask = saved_register_mask(&regs);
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

fn first_return_is_term(types: &[ValType]) -> bool {
    if types.is_empty() {
        return false;
    }
    let first = types[0];
    first == ValType::Term
}

fn callee_proven_nothrow(nothrow: &[bool], index: usize) -> bool {
    index < nothrow.len() && nothrow[index]
}

fn clear_call_exception_class(s: &mut Sel, needed: bool, scratch: u8, ctx: u8) {
    if needed {
        // Exceptions of non-Term callees are signalled through `exc_class` alone.
        emit(s, MachOp::MovRI { dst: scratch, imm: 0 });
        emit(
            s,
            MachOp::Store {
                src: scratch,
                base: ctx,
                off: CTX_OFF_EXC_CLASS,
            },
        );
    }
}

fn sel_direct_call(
    s: &mut Sel,
    callee: FuncId,
    dsts: &[ValId],
    args: &[ValId],
    exc: Option<BlockId>,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let ctx = s.ri.ctx;
    let ci = callee.0 as usize;
    require(ci < s.prog.functions.len(), "call to unknown function")?;
    let cf = &s.prog.functions[ci].ssa;
    require(
        types_match(&s.f.val_types, args, &cf.param_types),
        "call argument count/type mismatch",
    )?;
    require(
        types_match(&s.f.val_types, dsts, &cf.ret_types),
        "call result count/type mismatch",
    )?;
    let ret_term = first_return_is_term(&cf.ret_types);
    let nothrow = callee_proven_nothrow(s.nothrow, ci);
    clear_call_exception_class(s, !ret_term && !nothrow, s0, ctx);
    let dl = abi_locs(s.target, args.len(), false)?;
    move_vals(s, args, &dl)?;
    let sp = next_safepoint(s);
    emit(
        s,
        MachOp::CallFunc {
            func: callee.0,
            safepoint: sp,
        },
    );
    check_direct_call_exception(s, nothrow, ret_term, exc);
    let rs = abi_locs(s.target, dsts.len(), true)?;
    let dd = vals_locs(&s.locs, dsts)?;
    parallel_move(s, &rs, &dd);
    Ok(())
}

fn check_direct_call_exception(s: &mut Sel, nothrow: bool, ret_term: bool, exc: Option<BlockId>) {
    let r0 = s.ri.rets[0];
    match (nothrow, ret_term) {
        (true, _) => {}
        (false, true) => exc_check(s, Some(r0), exc),
        (false, false) => exc_check(s, None, exc),
    }
}

fn sel_send(
    s: &mut Sel,
    dst: ValId,
    pid: ValId,
    msg: ValId,
    move_unique: bool,
) -> Result<(), CompileError> {
    require(all_type(&s.f.val_types, &[dst, pid, msg], ValType::Term), "send operands must be Term")?;
    let sp = next_safepoint(s);
    let mu = if move_unique { 1 } else { 0 };
    let p = rt_val(s, pid);
    let m = rt_val(s, msg);
    call_rt(s, RtSym::Send, &[RtArg::Ctx, p, m, RtArg::Imm(mu)], sp)?;
    let cret = s.ri.cret;
    exc_check(s, Some(cret), None);
    put(s, dst, cret)
}

fn sel_recv_wait(
    s: &mut Sel,
    timeout: Option<ValId>,
    timeout_bb: Option<BlockId>,
) -> Result<(), CompileError> {
    let sp = next_safepoint(s);
    let targ = match timeout {
        Some(t) => {
            require(
                vtype(s, t) == ValType::Term,
                "receive timeout must be Term",
            )?;
            rt_val(s, t)
        }
        None => RtArg::Imm(TERM_THE_NON_VALUE),
    };
    call_rt(s, RtSym::RecvWait, &[RtArg::Ctx, targ], sp)?;
    if let Some(bb) = timeout_bb {
        let cret = s.ri.cret;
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

fn sel_instr(s: &mut Sel, ins: &SsaInstr) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    let heap = s.ri.heap;
    let ctx = s.ri.ctx;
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
            require(vtype(s, *head) == ValType::Term, "MakeCons type mismatch")?;
            require(vtype(s, *tail) == ValType::Term, "MakeCons type mismatch")?;
            require(vtype(s, *dst) == ValType::Term, "MakeCons type mismatch")?;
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
                vtype(s, *list) == ValType::Term,
                "cons access type mismatch",
            )?;
            require(vtype(s, *dst) == ValType::Term, "cons access type mismatch")?;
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
        } => sel_direct_call(s, *callee, dsts, args, *exc),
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
        SsaInstr::CallApply { dst, mod_val, fun_val, args, exc } => {
            let resolver_args = apply_args(s, *mod_val, *fun_val, args.len())?;
            sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, *exc, *dst)
        }
        SsaInstr::CallFun { dst, fun_val, args, exc } => {
            let resolver_args = fun_args(s, *fun_val, args.len())?;
            sel_dyn_call(s, RtSym::ApplyFun, &resolver_args, args, *exc, *dst)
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
        } => sel_send(s, *dst, *pid, *msg, *move_unique),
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
        } => sel_recv_wait(s, *timeout, *timeout_bb),
        SsaInstr::RecvRemove => {
            let sp = next_safepoint(s);
            call_rt(s, RtSym::RecvRemove, &[RtArg::Ctx], sp)
        }
        SsaInstr::RedsCheck { cost } => {
            if s.elide_entry_reds && s.cur_b == 0 && s.cur_k == 0 {
                skip_safepoint(s);
                return Ok(());
            }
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
            let eff = effective_heap_check_words(
                s.f,
                &s.plan.consts,
                &s.webs,
                &s.plan.box_zero_alloc,
                s.no_tables,
                s.cur_b,
                s.cur_k,
                *words,
            );
            if eff == 0 {
                skip_safepoint(s);
                return Ok(());
            }
            let lslow = new_label(s);
            let lback = new_label(s);
            let sp = next_safepoint(s);
            emit(
                s,
                MachOp::Lea {
                    dst: s0,
                    base: heap,
                    off: 8 * (eff as i32),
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
                &[RtArg::Ctx, RtArg::Imm(eff as u64)],
                lslow,
                lback,
                sp,
            )
        }
        SsaInstr::Line { .. } => Ok(()),
    }
}

fn edge_types_match(types: &[ValType], params: &[ValId], args: &[ValId]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < params.len() {
        if types[params[i].0 as usize] != types[args[i].0 as usize] {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn edge_destinations(
    f: &SsaFunction,
    locs: &[Option<PhysLoc>],
    target: BlockId,
    args: &[ValId],
) -> Result<Vec<MLoc>, CompileError> {
    let params = &f.blocks[target.0 as usize].params;
    require(edge_types_match(&f.val_types, params, args), "block argument type mismatch")?;
    vals_locs(locs, params)
}

fn edge_moves(s: &mut Sel, target: BlockId, args: &[ValId]) -> Result<(), CompileError> {
    let dsts = edge_destinations(s.f, &s.locs, target, args)?;
    move_vals(s, args, &dsts)
}

fn is_term_order_test(types: &[ValType], ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::CmpLt { lhs, .. } => types[lhs.0 as usize] == ValType::Term,
        SsaInstr::Prim { op: PrimOp::Cmp(CmpOp::Lt | CmpOp::Ge), .. } => true,
        _ => false,
    }
}

fn eq_destinations(negate: bool, yes: u32, no: u32) -> (u32, u32) {
    if negate { (no, yes) } else { (yes, no) }
}

fn sel_branch(
    s: &mut Sel,
    cond: ValId,
    then_bb: BlockId,
    then_args: &[ValId],
    else_bb: BlockId,
    else_args: &[ValId],
) -> Result<(), CompileError> {
    if s.cur_b == 0 && s.leaf_skip != u32::MAX {
        // Block 0 behind the leaf fast path: the leaf condition is known false here.
        if then_bb.0 == s.leaf_skip {
            edge_moves(s, else_bb, else_args)?;
            emit(s, MachOp::Jmp { label: else_bb.0 });
        } else {
            edge_moves(s, then_bb, then_args)?;
            emit(s, MachOp::Jmp { label: then_bb.0 });
        }
        return Ok(());
    }
    let fk = s.plan.fused[s.cur_b];
    if fk == usize::MAX {
        let ct = emit_branch_test(s, cond)?;
        return emit_branch_edges(s, ct, then_bb, then_args, else_bb, else_args);
    }
    let Some(ct) = emit_fused_branch(s, fk, cond, then_bb, then_args, else_bb, else_args)? else {
        return Ok(());
    };
    emit_branch_edges(s, ct, then_bb, then_args, else_bb, else_args)
}

fn emit_branch_test(s: &mut Sel, cond: ValId) -> Result<Cond, CompileError> {
    let scratch = s.ri.s0;
    let reg = get(s, cond, scratch)?;
    match vtype(s, cond) {
        ValType::Term => {
            emit(s, MachOp::CmpRI { a: reg, imm: ATOM_TRUE_TERM as i32 });
            Ok(Cond::Eq)
        }
        ValType::Bool | ValType::I64 => {
            emit(s, MachOp::CmpRI { a: reg, imm: 0 });
            Ok(Cond::Ne)
        }
        _ => Err(err("branch condition must be Bool or Term")),
    }
}

// A fused predicate can emit both edges itself. A returned condition means
// only the test was emitted and the normal layout logic still emits the edges.
enum FusedBranch {
    Guard(type_guard::GuardTest, ValId),
    RecvPeek(ValId),
    Equality(ValId, ValId, TermCmp, bool),
    Primitive,
    TermOrder,
    Compare,
}

fn fused_branch_kind(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    ins: &SsaInstr,
    cond: ValId,
) -> FusedBranch {
    if let Some((test, value)) = type_guard::candidate(ins) {
        return FusedBranch::Guard(test, value);
    }
    let term_lt = is_term_order_test(&f.val_types, ins);
    if let SsaInstr::RecvPeek { dst, .. } = ins {
        return FusedBranch::RecvPeek(*dst);
    }
    if let Some((lhs, rhs, mode, negate)) = branch_fusion::dynamic_eq(f, consts, ins) {
        return FusedBranch::Equality(lhs, rhs, mode, negate);
    }
    if bs_test_ctx(webs, ins).0 == u32::MAX && branch_fusion::prim_branch_candidate(f, ins, cond) {
        return FusedBranch::Primitive;
    }
    if term_lt { FusedBranch::TermOrder } else { FusedBranch::Compare }
}

fn emit_fused_branch(
    s: &mut Sel,
    fk: usize,
    cond: ValId,
    then_bb: BlockId,
    then_args: &[ValId],
    else_bb: BlockId,
    else_args: &[ValId],
) -> Result<Option<Cond>, CompileError> {
    let f = s.f;
    let ins = &f.blocks[s.cur_b].instrs[fk];
    match fused_branch_kind(f, &s.plan.consts, &s.webs, ins, cond) {
        FusedBranch::Guard(test, value) => {
            emit_type_guard_branch(s, test, value, then_bb, then_args, else_bb, else_args)?;
            Ok(None)
        }
        FusedBranch::RecvPeek(dst) => {
            let cret = branch_fusion::recv_peek_message(s, dst)?;
            // The peek's safepoint belongs to the fused instruction, not the terminator.
            attribute_last_safepoint(s, fk);
            emit(s, MachOp::CmpRI { a: cret, imm: TERM_THE_NON_VALUE as i32 });
            Ok(Some(Cond::Ne))
        }
        FusedBranch::Equality(lhs, rhs, mode, negate) => {
            let yes = switch_opt::switch_edge(s, then_bb, then_args)?;
            let no = switch_opt::switch_edge(s, else_bb, else_args)?;
            let (equal, unequal) = eq_destinations(negate, yes, no);
            s.cur_k = fk;
            branch_fusion::eq_branches(s, mode, lhs, rhs, equal, unequal, s.next_block)?;
            Ok(None)
        }
        FusedBranch::Primitive => {
            emit_fused_primitive_branch(s, fk, ins, then_bb, then_args, else_bb, else_args)?;
            Ok(None)
        }
        FusedBranch::TermOrder => {
            s.cur_k = fk;
            let condition = emit_compare_lt_term(s, ins)?;
            s.cur_k = f.blocks[s.cur_b].instrs.len();
            Ok(Some(condition))
        }
        FusedBranch::Compare => Ok(Some(emit_compare(s, ins)?)),
    }
}

fn emit_fused_primitive_branch(
    s: &mut Sel,
    fk: usize,
    ins: &SsaInstr,
    then_bb: BlockId,
    then_args: &[ValId],
    else_bb: BlockId,
    else_args: &[ValId],
) -> Result<(), CompileError> {
    let SsaInstr::Prim { op, args, fail, .. } = ins else {
        return Err(err("internal: fused primitive branch mismatch"));
    };
    let yes = switch_opt::switch_edge(s, then_bb, then_args)?;
    let no = switch_opt::switch_edge(s, else_bb, else_args)?;
    s.cur_k = fk;
    hot_path::sel_prim_branch(s, op, args, *fail, yes, no, s.next_block)
}

fn emit_type_guard_branch(
    s: &mut Sel,
    test: type_guard::GuardTest,
    value: ValId,
    then_bb: BlockId,
    then_args: &[ValId],
    else_bb: BlockId,
    else_args: &[ValId],
) -> Result<(), CompileError> {
    let f = s.f;
    if let Some((b_arity, arity)) = type_guard::fused_tuple_arity(f, &s.plan.fused, s.cur_b) {
        if let SsaTerm::Branch {
            then_bb: c_bb,
            then_args: c_args,
            else_bb: d_bb,
            else_args: d_args,
            ..
        } = &f.blocks[b_arity].term
        {
            let yes = switch_opt::switch_edge(s, *c_bb, c_args)?;
            let no_non_tuple = switch_opt::switch_edge(s, else_bb, else_args)?;
            let no_wrong_arity = if same_edge(*d_bb, d_args, else_bb, else_args) {
                no_non_tuple
            } else {
                switch_opt::switch_edge(s, *d_bb, d_args)?
            };
            return type_guard::tuple_arity_fused_branches(
                s, value, arity, yes, no_non_tuple, no_wrong_arity, s.next_block,
            );
        }
    }
    let yes = switch_opt::switch_edge(s, then_bb, then_args)?;
    let no = switch_opt::switch_edge(s, else_bb, else_args)?;
    type_guard::guard_branches(s, test, value, yes, no, s.next_block)
}

fn same_edge(lhs: BlockId, lhs_args: &[ValId], rhs: BlockId, rhs_args: &[ValId]) -> bool {
    lhs == rhs && lhs_args == rhs_args
}

fn emit_edge_jump(s: &mut Sel, block: BlockId, args: &[ValId]) -> Result<(), CompileError> {
    edge_moves(s, block, args)?;
    emit(s, MachOp::Jmp { label: block.0 });
    Ok(())
}

fn emit_cold_branch_edge(s: &mut Sel, cond: Cond, block: BlockId, args: &[ValId]) -> Result<(), CompileError> {
    let label = new_label(s);
    emit(s, MachOp::Jcc { cond, label });
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(label));
    emit_edge_jump(s, block, args)?;
    s.in_cold = was_cold;
    Ok(())
}

fn emit_branch_edges(
    s: &mut Sel,
    ct: Cond,
    then_bb: BlockId,
    then_args: &[ValId],
    else_bb: BlockId,
    else_args: &[ValId],
) -> Result<(), CompileError> {
    let next = s.next_block;
    if then_args.is_empty() && else_args.is_empty() && then_bb.0 == next {
        emit(s, MachOp::Jcc { cond: negate_cond(ct), label: else_bb.0 });
    } else if then_args.is_empty() && else_args.is_empty() && else_bb.0 == next {
        emit(s, MachOp::Jcc { cond: ct, label: then_bb.0 });
    } else if else_args.is_empty() && else_bb.0 == next {
        // Fall through into else. The then edge executes its moves out of line.
        return emit_cold_branch_edge(s, ct, then_bb, then_args);
    } else if then_args.is_empty() && then_bb.0 == next {
        return emit_cold_branch_edge(s, negate_cond(ct), else_bb, else_args);
    } else if then_args.is_empty() {
        emit(s, MachOp::Jcc { cond: ct, label: then_bb.0 });
        return emit_edge_jump(s, else_bb, else_args);
    } else if else_args.is_empty() {
        emit(s, MachOp::Jcc { cond: negate_cond(ct), label: else_bb.0 });
        return emit_edge_jump(s, then_bb, then_args);
    } else {
        let lelse = new_label(s);
        emit(s, MachOp::Jcc { cond: negate_cond(ct), label: lelse });
        emit_edge_jump(s, then_bb, then_args)?;
        emit(s, MachOp::Label(lelse));
        return emit_edge_jump(s, else_bb, else_args);
    }
    Ok(())
}

fn apply_args(
    s: &Sel,
    module: ValId,
    function: ValId,
    arity: usize,
) -> Result<[RtArg; 4], CompileError> {
    require(vtype(s, module) == ValType::Term, "apply operands must be Term")?;
    require(vtype(s, function) == ValType::Term, "apply operands must be Term")?;
    let module_arg = rt_val(s, module);
    let function_arg = rt_val(s, function);
    Ok([RtArg::Ctx, module_arg, function_arg, RtArg::Imm(arity as u64)])
}

fn fun_args(s: &Sel, function: ValId, arity: usize) -> Result<[RtArg; 3], CompileError> {
    require(vtype(s, function) == ValType::Term, "fun value must be Term")?;
    let function_arg = rt_val(s, function);
    Ok([RtArg::Ctx, function_arg, RtArg::Imm(arity as u64)])
}

fn sel_term(s: &mut Sel, t: &SsaTerm) -> Result<(), CompileError> {
    match t {
        SsaTerm::Return(vals) => {
            require(
                types_match(&s.f.val_types, vals, &s.f.ret_types),
                "return count/type mismatch",
            )?;
            let dsts = abi_locs(s.target, vals.len(), true)?;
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
        } => sel_branch(s, *cond, *then_bb, then_args, *else_bb, else_args),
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
                    types_match(&s.f.val_types, args, &s.f.param_types),
                    "self tail call argument mismatch",
                )?;
                let dsts = vals_locs(&s.locs, &s.f.blocks[0].params)?;
                move_vals(s, args, &dsts)?;
                emit(s, MachOp::Jmp { label: 0 });
                return Ok(());
            }
            let cf = &s.prog.functions[ci].ssa;
            require(
                types_match(&s.f.val_types, args, &cf.param_types),
                "tail call argument count/type mismatch",
            )?;
            require(
                cf.ret_types == s.f.ret_types,
                "tail call return types differ from caller",
            )?;
            let dsts = abi_locs(s.target, args.len(), false)?;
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
        SsaTerm::TailCallApply { mod_val, fun_val, args } => {
            let resolver_args = apply_args(s, *mod_val, *fun_val, args.len())?;
            sel_dyn_tail(s, RtSym::ApplyMfa, &resolver_args, args)
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            let resolver_args = fun_args(s, *fun_val, args.len())?;
            sel_dyn_tail(s, RtSym::ApplyFun, &resolver_args, args)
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

fn stack_tuple_bytes(ins: &SsaInstr) -> u32 {
    match ins {
        SsaInstr::MakeTuple { elems, stack_alloc: true, .. } => 8 * (elems.len() as u32 + 1),
        _ => 0,
    }
}

fn block_stack_alloc_bytes(instrs: &[SsaInstr], mut total: u32) -> u32 {
    let mut i = 0;
    while i < instrs.len() {
        total = total.saturating_add(stack_tuple_bytes(&instrs[i]));
        i += 1;
    }
    total
}

fn stack_alloc_bytes(f: &SsaFunction) -> u32 {
    let mut total = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        total = block_stack_alloc_bytes(&f.blocks[b].instrs, total);
        b += 1;
    }
    total
}

pub fn frame_size_for(target: Target, content: u32) -> u32 {
    frame_size_for_csr(target, content, 0)
}

/// Compute aligned frame size reserving `8 * saved_csr_mask.count_ones()` bytes at the top of the
/// frame (below return address on x86-64, below saved LR on AArch64) without overlapping `content`.
pub fn frame_size_for_csr(target: Target, content: u32, saved_csr_mask: u8) -> u32 {
    let csr_bytes = saved_csr_mask.count_ones() * 8;
    match target {
        Target::LinuxX86_64 => ((content + csr_bytes + 8 + 15) / 16) * 16 - 8,
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            let extra = if csr_bytes == 0 { 16 } else { csr_bytes + 8 };
            ((content + extra + 15) / 16) * 16
        }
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
    let mut slot_index = 0;
    while slot_index < held.len() {
        let offset = &mut held[slot_index];
        slot_index += 1;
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

fn spill_forwarding_registers(
    alloc: &[u8],
    falloc: &[u8],
    s0: u8,
    s1: u8,
    fs0: u8,
) -> [bool; REG_LIMIT as usize] {
    // Pinned registers and fs1 can be clobbered by encoder expansions.
    let mut trackable = [false; REG_LIMIT as usize];
    let mut i = 0;
    while i < trackable.len() {
        let reg = i as u8;
        if register_allowed(alloc, reg) || register_allowed(falloc, reg)
            || reg == s0 || reg == s1 || reg == fs0
        {
            trackable[i] = true;
        }
        i += 1;
    }
    trackable
}

struct JumpTableUses {
    targeted: Vec<bool>,
    poisoned: Vec<bool>,
}

struct SpillCopies {
    held: [i64; REG_LIMIT as usize],
    // A stale link is ignored when its register has no copy.
    previous: [usize; REG_LIMIT as usize],
    restores: Vec<SpillRestore>,
    ranges: Vec<Option<(usize, usize)>>,
    rejoin_index: Vec<usize>,
    targeted: Vec<bool>,
    poisoned: Vec<bool>,
    jumps: Vec<u32>,
}

fn count_jump_table_uses(
    tables: &[JumpTable],
    rejoin: &[usize],
    label_count: usize,
    rejoin_count: usize,
) -> JumpTableUses {
    let mut uses = JumpTableUses {
        targeted: alloc::vec![false; label_count],
        poisoned: alloc::vec![false; rejoin_count],
    };
    let mut i = 0;
    while i < tables.len() {
        record_jump_table_targets(&mut uses, tables, i, rejoin);
        i += 1;
    }
    uses
}

fn record_jump_table_targets(uses: &mut JumpTableUses, tables: &[JumpTable], index: usize, rejoin: &[usize]) {
    let labels = &tables[index].targets;
    let mut k = 0;
    while k < labels.len() {
        let label = labels[k];
        uses.targeted[label as usize] = true;
        let rejoin_index = rejoin_lookup(rejoin, label);
        if rejoin_index != usize::MAX {
            uses.poisoned[rejoin_index] = true;
        }
        k += 1;
    }
}

fn count_spill_branch_uses(
    op: &MachOp,
    rj_of: &[usize],
    targeted: &mut [bool],
    poisoned: &mut [bool],
    jmps: &mut [u32],
) {
    let (label, unconditional) = match op {
        MachOp::Jmp { label } => (*label, true),
        MachOp::Jcc { label, .. } => (*label, false),
        _ => return,
    };
    targeted[label as usize] = true;
    let i = rejoin_lookup(rj_of, label);
    if i != usize::MAX {
        if unconditional {
            jmps[i] += 1;
        } else {
            poisoned[i] = true;
        }
    }
}

fn count_direct_spill_branches(
    ops: &[MachOp],
    rj_of: &[usize],
    targeted: &mut [bool],
    poisoned: &mut [bool],
    jumps: &mut [u32],
) {
    let mut i = 0;
    while i < ops.len() {
        count_spill_branch_uses(&ops[i], rj_of, targeted, poisoned, jumps);
        i += 1;
    }
}

fn record_rejoin_copies(copies: &mut SpillCopies, index: usize, mask: u64) {
    let first = copies.restores.len();
    let mut reg = 0;
    while reg < copies.held.len() {
        let offset = copies.held[reg];
        if mask & (1u64 << reg) != 0 {
            copies.held[reg] = NO_SLOT;
        } else if offset != NO_SLOT {
            copies.restores.push(SpillRestore {
                reg: reg as u8,
                offset: offset as i32,
                previous: copies.previous[reg],
                used: false,
            });
            copies.previous[reg] = copies.restores.len() - 1;
        }
        reg += 1;
    }
    copies.ranges[index] = Some((first, copies.restores.len()));
}

fn spill_label(copies: &mut SpillCopies, label: u32, rejoin: &[(u32, u64)]) {
    let index = rejoin_lookup(&copies.rejoin_index, label);
    // A rejoin is eligible if the only branch to it is its cold jump.
    if index != usize::MAX && !copies.poisoned[index] && copies.jumps[index] == 1 && copies.ranges[index].is_none() {
        record_rejoin_copies(copies, index, rejoin[index].1);
    } else if copies.targeted[label as usize] || index != usize::MAX {
        copies.held.fill(NO_SLOT);
    }
}

fn spill_jump(copies: &mut SpillCopies, label: u32, sp: u8, out: &mut Vec<MachOp>) {
    let index = rejoin_lookup(&copies.rejoin_index, label);
    if index != usize::MAX {
        let range = copies.ranges[index];
        if let Some((mut next, end)) = range {
            while next < end {
                let restore = &copies.restores[next];
                next += 1;
                if restore.used {
                    out.push(MachOp::Load { dst: restore.reg, base: sp, off: restore.offset });
                }
            }
        } else {
            copies.poisoned[index] = true;
        }
    }
    copies.held.fill(NO_SLOT);
}

fn track_spill_move(copies: &mut SpillCopies, trackable: &[bool], dst: u8, src: u8) -> bool {
    let to = (dst & 63) as usize;
    let from = (src & 63) as usize;
    if to == from {
        return true;
    }
    if trackable[to] && (dst < FPR_BASE) == (src < FPR_BASE) {
        let held = copies.held[from];
        let previous = copies.previous[from];
        copies.held[to] = held;
        copies.previous[to] = previous;
    } else {
        copies.held[to] = NO_SLOT;
        copies.previous[to] = NO_RESTORE;
    }
    false
}

fn track_spill_load(
    copies: &mut SpillCopies,
    trackable: &[bool],
    dst: u8,
    offset: i32,
    out: &mut Vec<MachOp>,
) -> bool {
    let mut src = 0;
    while src < copies.held.len() && copies.held[src] != offset as i64 {
        src += 1;
    }
    let forwarded = src < copies.held.len();
    if forwarded {
        require_copy(copies.previous[src], &mut copies.restores);
        if src != dst as usize {
            out.push(MachOp::MovRR { dst, src: src as u8 });
        }
    }
    let dst = (dst & 63) as usize;
    copies.held[dst] = if trackable[dst] { offset as i64 } else { NO_SLOT };
    copies.previous[dst] = NO_RESTORE;
    forwarded
}

fn track_spill_store(copies: &mut SpillCopies, trackable: &[bool], src: u8, offset: i32) -> bool {
    let src = (src & 63) as usize;
    if copies.held[src] == offset as i64 && copies.previous[src] == NO_RESTORE {
        return true;
    }
    forget_slot(&mut copies.held, offset);
    if trackable[src] {
        copies.held[src] = offset as i64;
        copies.previous[src] = NO_RESTORE;
    }
    false
}

fn forget_overwritten_spill_copies(held: &mut [i64], op: &MachOp) {
    let mut all = false;
    let dst = op_writes(op, &mut all);
    if all {
        held.fill(NO_SLOT);
    } else if let Some(dst) = dst {
        held[(dst & 63) as usize] = NO_SLOT;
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
    let trackable = spill_forwarding_registers(ri.alloc, ri.falloc, ri.s0, ri.s1, ri.fs0);
    forward_spill_loads_with_regs(ops, ri.sp, trackable, rejoin, num_labels, jump_tables)
}

fn forward_spill_loads_with_regs(
    ops: &[MachOp],
    sp: u8,
    trackable: [bool; REG_LIMIT as usize],
    rejoin: &[(u32, u64)],
    num_labels: u32,
    jump_tables: &[JumpTable],
) -> Vec<MachOp> {
    let rejoin_index = rejoin_table(rejoin);
    let mut jumps = alloc::vec![0u32; rejoin.len()];
    let JumpTableUses { mut targeted, mut poisoned } =
        count_jump_table_uses(jump_tables, &rejoin_index, num_labels as usize, rejoin.len());
    count_direct_spill_branches(ops, &rejoin_index, &mut targeted, &mut poisoned, &mut jumps);
    let mut copies = SpillCopies {
        held: [NO_SLOT; REG_LIMIT as usize],
        previous: [NO_RESTORE; REG_LIMIT as usize],
        restores: Vec::new(),
        ranges: alloc::vec![None; rejoin.len()],
        rejoin_index,
        targeted,
        poisoned,
        jumps,
    };
    let mut out = Vec::with_capacity(ops.len());
    let mut op_index = 0;
    while op_index < ops.len() {
        let op = &ops[op_index];
        op_index += 1;
        if !track_spill_op(&mut copies, op, sp, &trackable, rejoin, &mut out) {
            out.push(op.clone());
        }
    }
    out
}

fn track_spill_op(
    copies: &mut SpillCopies,
    op: &MachOp,
    sp: u8,
    trackable: &[bool],
    rejoin: &[(u32, u64)],
    out: &mut Vec<MachOp>,
) -> bool {
    match op {
        MachOp::Load { dst, base, off } if *base == sp => {
            track_spill_load(copies, trackable, *dst, *off, out)
        }
        MachOp::Store { src, base, off } if *base == sp => {
            track_spill_store(copies, trackable, *src, *off)
        }
        MachOp::MovRR { dst, src } => track_spill_move(copies, trackable, *dst, *src),
        MachOp::Label(label) => {
            spill_label(copies, *label, rejoin);
            false
        }
        MachOp::Jmp { label } => {
            spill_jump(copies, *label, sp, out);
            false
        }
        _ => {
            forget_overwritten_spill_copies(&mut copies.held, op);
            false
        }
    }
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

fn cold_unconditional(op: &MachOp) -> bool {
    matches!(op, MachOp::Ret | MachOp::Jmp { .. } | MachOp::TailJmpFunc { .. }
        | MachOp::TailJmpInd { .. } | MachOp::Trap)
}

fn cold_block_start(ops: &[MachOp], mut idx: usize) -> Option<usize> {
    while !matches!(ops[idx], MachOp::Label(_)) {
        if idx == 0 || cold_unconditional(&ops[idx - 1])
            || matches!(ops[idx - 1], MachOp::FrameEnter { .. })
        {
            break;
        }
        idx -= 1;
    }
    if matches!(ops[idx], MachOp::Label(_)) { Some(idx) } else { None }
}

fn is_propagation_return_value(op: &MachOp, ret: u8) -> bool {
    match op {
        MachOp::MovRI { dst, imm } => *dst == ret && *imm == TERM_THE_NON_VALUE,
        _ => false,
    }
}

fn propagation_tail_label(ops: &[MachOp], i: usize, ret: u8) -> Option<u32> {
    let MachOp::Label(label) = &ops[i] else { return None };
    let label = *label;
    if !is_propagation_return_value(&ops[i + 1], ret) {
        return None;
    }
    if matches!(&ops[i + 2], MachOp::FrameExit { .. }) && matches!(&ops[i + 3], MachOp::Ret) {
        Some(label)
    } else {
        None
    }
}

fn ends_with_propagation_jump(ops: &[MachOp], first: usize, end: usize, label: u32, trap: bool) -> bool {
    if first == end {
        return false;
    }
    let last = end - 1;
    if let MachOp::Jmp { label: dest } = &ops[last] {
        return *dest == label;
    }
    if trap && first < last && is_trap(&ops[last]) {
        return matches!(&ops[last - 1], MachOp::Jmp { label: dest } if *dest == label);
    }
    false
}

fn label_after(op: &MachOp, label: u32) -> bool {
    match op {
        MachOp::Label(candidate) => *candidate > label,
        _ => false,
    }
}

/// Locates the start of the out-of-line cold section in `ops` without requiring `MachOp::GrowStack`.
/// Never classifies any hot block as cold. Shared by x86-64 SLS barrier pruning, x86-64 cold copy
/// outlining, and AArch64 cold-only `STP` pairing.
pub(crate) fn find_cold_start(ops: &[MachOp], ret0: u8, has_trailing_trap: bool) -> usize {
    let mut grow = 0;
    while grow < ops.len() && !matches!(ops[grow], MachOp::GrowStack { .. }) {
        grow += 1;
    }
    if grow < ops.len() {
        return grow;
    }
    let mut first_cold = ops.len();
    let mut op_index = 0;
    while op_index < ops.len() {
        let idx = op_index;
        let op = &ops[idx];
        op_index += 1;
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
    let tail_end = if has_trailing_trap && !ops.is_empty() && is_trap(&ops[ops.len() - 1]) {
        ops.len() - 1
    } else {
        ops.len()
    };
    if tail_end >= 4 {
        let p_idx = tail_end - 4;
        propagate_label = propagation_tail_label(ops, p_idx, ret0);
        if propagate_label.is_some() {
            first_cold = first_cold.min(p_idx);
        }
    }
    if first_cold >= ops.len() {
        return ops.len();
    }
    let Some(mut start) = cold_block_start(ops, first_cold) else {
        return ops.len();
    };
    if start == 0 || !cold_unconditional(&ops[start - 1]) {
        return ops.len();
    }
    if let Some(p) = propagate_label {
        while start > 1 && cold_unconditional(&ops[start - 1]) {
            let Some(prev_start) = cold_block_start(ops, start - 1) else {
                break;
            };
            if prev_start == 0 || !cold_unconditional(&ops[prev_start - 1]) {
                break;
            }
            let ends_raise_to_p = ends_with_propagation_jump(ops, prev_start, start, p, has_trailing_trap);
            let mut has_raise = false;
            let mut has_call = false;
            let mut has_exit = false;
            let mut idx = prev_start;
            while idx < start {
                match &ops[idx] {
                    MachOp::CallRt { sym, .. } => {
                        has_call = true;
                        has_raise |= *sym == RtSym::Raise;
                    }
                    MachOp::FrameEnter { .. } | MachOp::Ret | MachOp::TailJmpFunc { .. }
                    | MachOp::TailJmpInd { .. } => has_exit = true,
                    _ => {}
                }
                idx += 1;
            }
            let is_cold_stub = (label_after(&ops[prev_start], p)
                || (ends_raise_to_p && has_raise))
                && !has_exit
                && has_call;
            if is_cold_stub {
                start = prev_start;
            } else {
                break;
            }
        }
    }
    start
}

fn is_label(op: &MachOp) -> bool {
    matches!(op, MachOp::Label(_))
}

fn is_trap(op: &MachOp) -> bool {
    matches!(op, MachOp::Trap)
}

fn skip_labels(ops: &[MachOp], mut i: usize) -> usize {
    while i < ops.len() {
        if !is_label(&ops[i]) {
            break;
        }
        i += 1;
    }
    i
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
    sls_barriers_from(ops, cold_start)
}

fn sls_barriers_from(ops: &[MachOp], cold_start: usize) -> Vec<MachOp> {
    let mut out = Vec::with_capacity(ops.len() + ops.len() / 8);
    let mut i = 0;
    while i < ops.len() {
        append_sls_op(ops, i, cold_start, &mut out);
        i += 1;
    }
    out
}

fn append_sls_op(ops: &[MachOp], i: usize, cold_start: usize, out: &mut Vec<MachOp>) {
    out.push(ops[i].clone());
    if sls_barrier_needed(ops, i, cold_start) {
        out.push(MachOp::Trap);
    }
}

fn sls_barrier_needed(ops: &[MachOp], i: usize, cold_start: usize) -> bool {
    let next = skip_labels(ops, i + 1);
    let next_trap = next < ops.len() && is_trap(&ops[next]);
    if next_trap {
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
                    || (next < ops.len()
                        && matches!(
                            &ops[next],
                            MachOp::Ret
                                | MachOp::CallFunc { .. }
                                | MachOp::CallInd { .. }
                                | MachOp::CallRt { .. }
                                | MachOp::GrowStack { .. }
                        ))
            }
            _ => false,
        }
    }
}

fn target_barriers(target: Target, ops: Vec<MachOp>) -> Vec<MachOp> {
    if target == Target::LinuxX86_64 {
        sls_barriers(&ops)
    } else {
        ops
    }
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

fn push_abi_hints(hints: &mut Vec<(ValId, u8)>, vals: &[ValId], regs: &[u8]) {
    let mut i = 0;
    while i < vals.len() && i < regs.len() {
        push_hint(hints, vals[i], regs[i]);
        i += 1;
    }
}

fn push_operand_hint(hints: &mut Vec<(ValId, u8)>, locs: &LocTable, dst: ValId, src: ValId) {
    let location = locs[src.0 as usize];
    if let Some(PhysLoc::Reg(reg)) = location {
        push_hint(hints, dst, reg);
    }
}

fn collect_instruction_hints(
    instr: &SsaInstr,
    locs: &LocTable,
    arg_regs: &[u8],
    ret_regs: &[u8],
    hints: &mut Vec<(ValId, u8)>,
) {
    match instr {
        SsaInstr::CallDirect { dsts, args, .. } => {
            push_abi_hints(hints, args, arg_regs);
            push_abi_hints(hints, dsts, ret_regs);
        }
        SsaInstr::Add { dst, lhs, rhs, .. } => {
            push_operand_hint(hints, locs, *dst, *lhs);
            push_operand_hint(hints, locs, *dst, *rhs);
        }
        SsaInstr::Sub { dst, lhs, .. } | SsaInstr::Mul { dst, lhs, .. } => {
            push_operand_hint(hints, locs, *dst, *lhs);
        }
        _ => {}
    }
}

fn collect_block_hints(
    block: &SsaBlock,
    locs: &LocTable,
    arg_regs: &[u8],
    ret_regs: &[u8],
    hints: &mut Vec<(ValId, u8)>,
) {
    let mut index = 0;
    while index < block.instrs.len() {
        collect_instruction_hints(&block.instrs[index], locs, arg_regs, ret_regs, hints);
        index += 1;
    }
    match &block.term {
        SsaTerm::Return(vals) => push_abi_hints(hints, vals, ret_regs),
        SsaTerm::TailCallDirect { args, .. } => push_abi_hints(hints, args, arg_regs),
        _ => {}
    }
}

/// Register hints: call arguments / results and returned values want their ABI registers, the
/// result of a two-address ALU op wants its left (for `Add` also its right) operand's register.
fn collect_hints(f: &SsaFunction, locs: &LocTable, arg_regs: &[u8], ret_regs: &[u8]) -> Vec<(ValId, u8)> {
    let mut hints: Vec<(ValId, u8)> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        collect_block_hints(&f.blocks[b], locs, arg_regs, ret_regs, &mut hints);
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
        if plan.skip_def[v] && (plan.consts[v].is_some() || plan.lit_idx[v].is_some()) {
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
    registers: &[u8],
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
            while a < registers.len() && found.is_none() && *tries < RECOLOR_MAX_TRIES {
                let x = registers[a];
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


fn can_recolor(alloc: &[u8], location: Option<PhysLoc>, wanted: u8) -> bool {
    match location {
        Some(PhysLoc::Reg(current)) => {
            current != wanted && !is_fpr(current) && register_allowed(alloc, wanted)
        }
        _ => false,
    }
}

fn try_recolor(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
    ri: &RegInfo,
    locs: LocTable,
    phantom: &[bool],
    value: ValId,
    register: u8,
    frame: u32,
    tries: &mut usize,
) -> Option<(FuncRegAllocWitness, LocTable)> {
    let witness = witness_of(f, frame, &locs);
    match validate_regalloc_w(f, lv, webs, target, &witness) {
        Ok(validated) => Some((witness, validated)),
        // A fused comparison or immediate-only constant can occupy a register
        // on paper without being materialized in the selected program.
        Err(_) => evict_phantom(f, lv, webs, target, ri.alloc, &locs, phantom, value, register, frame, tries),
    }
}

struct RecolorState {
    witness: FuncRegAllocWitness,
    locations: LocTable,
    tries: usize,
}

fn consider_recolor_hint(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
    state: RecolorState,
    phantom: &[bool],
    (value, reg): (ValId, u8),
) -> RecolorState {
    let ri = reg_info(target);
    let index = value.0 as usize;
    // Hints are GPRs: an F64 value in an FP register stays in its class.
    if !can_recolor(ri.alloc, state.locations[index], reg) {
        return state;
    }
    let RecolorState { witness: wit, locations: locs, mut tries } = state;
    let mut next_locs = locs.clone();
    next_locs[index] = Some(PhysLoc::Reg(reg));
    tries += 1;
    let (witness, locations) = match try_recolor(f, lv, webs, target, &ri, next_locs, phantom, value, reg, wit.frame_size, &mut tries) {
        Some(candidate) => candidate,
        None => (wit, locs),
    };
    RecolorState { witness, locations, tries }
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
    let hints = collect_hints(f, &locs, ri.args, ri.rets);
    let mut state = RecolorState { witness: wit, locations: locs, tries: 0 };
    let mut h = 0;
    // Two rounds: a later move can free the register an earlier hint wanted.
    while h < 2 * hints.len() && state.tries < RECOLOR_MAX_TRIES {
        let hint = hints[h % hints.len()];
        state = consider_recolor_hint(f, lv, webs, target, state, phantom, hint);
        h += 1;
    }
    (state.witness, state.locations)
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
    target: Target,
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
    match location {
        Some(PhysLoc::SpillSlot(offset)) => {
            roots.push(StackMapRoot {
                loc_kind: GcLocKind::StackSlot,
                root_kind: kind,
                reg_or_slot: offset as i16,
            });
            true
        }
        Some(PhysLoc::Reg(reg)) => {
            if let Some(csr_idx) = csr_index(target, reg) {
                // `beamrt` rejects `BinaryMatchBase` in `PhysReg`; webs must always use StackSlot.
                if kind == GcRootKind::BinaryMatchBase {
                    return false;
                }
                roots.push(StackMapRoot {
                    loc_kind: GcLocKind::PhysReg,
                    root_kind: kind,
                    reg_or_slot: csr_idx as i16,
                });
                return true;
            }
            let offset = save_off[(reg & 63) as usize];
            if !cold || offset < 0 {
                return false;
            }
            roots.push(StackMapRoot {
                loc_kind: GcLocKind::StackSlot,
                root_kind: kind,
                reg_or_slot: offset as i16,
            });
            true
        }
        None => false,
    }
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
    target: Target,
    locs: &LocTable,
    base: u32,
    elide_entry_reds: bool,
) -> (Vec<i32>, u32) {
    let nregs = REG_LIMIT as usize;
    let mut used: Vec<bool> = Vec::new();
    used.resize(nregs, false);
    let mut b = 0;
    while b < f.blocks.len() {
        let det = block_live_detail(f, lv, b);
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            let skipped = elide_entry_reds && b == 0 && k == 0;
            if !skipped && is_cold_safepoint(f, consts, webs, b, k) {
                let across = across_set(f, &det, b, k);
                let mut i = 0;
                while i < across.len() {
                    if let Some(PhysLoc::Reg(r)) = locs[across[i].0 as usize] {
                        // Callee-saved GPRs are preserved by `beamrt` across cold RT calls
                        // and scanned via `GcLocKind::PhysReg`, so they need no save slot.
                        if !is_csr(target, r) {
                            used[(r & 63) as usize] = true;
                        }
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

fn safepoint_roots(len: usize, saved_csr_mask: u8) -> Vec<StackMapRoot> {
    if saved_csr_mask == 0 {
        return Vec::with_capacity(len);
    }
    let mut roots = Vec::with_capacity(len + 1);
    roots.push(StackMapRoot {
        loc_kind: GcLocKind::SavedCsrMask,
        root_kind: GcRootKind::TaggedTerm,
        reg_or_slot: saved_csr_mask as i16,
    });
    roots
}

fn map_safepoints(
    low: &LowFunction,
    target: Target,
    consts: &[Option<u64>],
    raw_pos: &[bool],
    phantom: &[bool],
    webs: &BsWebs,
    web_base: u32,
    locs: &LocTable,
    save_off: &[i32],
    frame: u32,
    saved_csr_mask: u8,
    elide_entry_reds: bool,
) -> Result<Vec<MachSafepoint>, CompileError> {
    let f = &low.ssa;
    let mut out = Vec::with_capacity(low.safepoints.len());
    let mut i = 0;
    let mut ok = true;
    let mut web_seen: Vec<bool> = Vec::new();
    web_seen.resize(webs.count as usize, false);
    while i < low.safepoints.len() {
        let sp = &low.safepoints[i];
        if elide_entry_reds && sp.block == 0 && sp.instr == 0 {
            out.push(MachSafepoint {
                line: sp.line,
                roots: Vec::new(),
            });
            i += 1;
            continue;
        }
        let cold = is_cold_safepoint(f, consts, webs, sp.block as usize, sp.instr as usize);
        let mut roots = safepoint_roots(sp.roots.len(), saved_csr_mask);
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
            // Phantom values (skipped constant / literal definitions, fused branch conditions)
            // are never written to their location, and `recolor` lets other values share it:
            // rooting it would hand the GC whatever an earlier frame left there.
            let index = v.0 as usize;
            let not_root = skip_raw_root(raw_pos, index, w);
            let skip = consts[index].is_some() | phantom[index] | not_root;
            ok &= record_value_root(&mut roots, target, locs, save_off, index, kind, skip, cold);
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
        if is_beam_call(&ops[i]) {
            break;
        }
        i += 1;
    }
    i < ops.len()
}

fn is_beam_call(op: &MachOp) -> bool {
    match op {
        MachOp::CallInd { .. } => true,
        MachOp::CallFunc { func, .. } =>
            !crate::abi_names::native_thunk::NativeThunk::is_reserved(*func),
        _ => false,
    }
}

/// Returns `true` if `sym` can run safely from an x86-64 `frame_size == 0` caller:
/// fast paths (e.g. `RecvPeek`, `BifCmp`) execute on the process stack without requiring
/// 16-byte `rsp` alignment, while slow paths switch to `ctx.sched_os_sp` (`and rsp, -16`)
/// and `next_frame(sp, 0)` reads the return address directly at `*(sp + 0)`.
fn x64_rt_allows_zero_frame(sym: RtSym) -> bool {
    match sym {
        RtSym::Yield
        | RtSym::GcAlloc
        | RtSym::Raise
        | RtSym::Send
        | RtSym::RecvPeek
        | RtSym::RecvWait
        | RtSym::RecvRemove
        | RtSym::BifAdd
        | RtSym::BifSub
        | RtSym::BifMul
        | RtSym::BifDiv
        | RtSym::BifRem
        | RtSym::BifCmp
        | RtSym::Prim
        | RtSym::BsStartMatch
        | RtSym::BsMatch => true,
        RtSym::GrowStack | RtSym::ApplyMfa | RtSym::ApplyFun | RtSym::MakeFun => false,
    }
}

/// Returns `true` if `op` requires a non-zero stack frame on `target`:
/// - AArch64: any call (`CallFunc`/`CallInd`/`CallRt`/`GrowStack`) clobbers `LR` or
///   records a stackmap/trace anchor needing `*(sp + frame - 8)`.
/// - x86-64: any BEAM call, indirect call, `GrowStack`, or process-stack helper needing
///   16-byte `rsp` alignment requires a frame; `x64_rt_allows_zero_frame` helpers do not.
pub(crate) fn op_needs_frame(target: Target, op: &MachOp) -> bool {
    match target {
        Target::LinuxAArch64 | Target::MacOSAArch64 => match op {
            MachOp::CallFunc { .. }
            | MachOp::CallInd { .. }
            | MachOp::CallRt { .. }
            | MachOp::GrowStack { .. } => true,
            _ => false,
        },
        Target::LinuxX86_64 => match op {
            MachOp::CallFunc { .. }
            | MachOp::CallInd { .. }
            | MachOp::GrowStack { .. } => true,
            MachOp::CallRt { sym, .. } => !x64_rt_allows_zero_frame(*sym),
            _ => false,
        },
    }
}

fn can_elide_zero_frame(
    target: Target,
    content: u32,
    saved_csr_mask: u8,
    ops: &[MachOp],
) -> bool {
    let mut ok = content == 0 && saved_csr_mask == 0;
    let mut i = 0;
    while ok && i < ops.len() {
        if op_needs_frame(target, &ops[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Returns `true` if `op` is a strictly O(1) bounded primitive that neither dispatches
/// dynamically (`ApplyMfa`/`CallInd`) nor performs unbounded structural term traversal.
/// Floating-point operations can take a cold path (except for negation) while remaining
/// eligible for entry-check elision.
fn prim_is_bounded_leaf(consts: &[Option<u64>], op: &PrimOp, args: &[ValId]) -> bool {
    match op {
        PrimOp::FloatUnbox | PrimOp::FloatFromTerm | PrimOp::FloatArith(_) => true,
        _ => matches!(prim_class(consts, op, args), PrimClass::Pure),
    }
}

fn instr_blocks_acyclic_leaf(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
    block: usize,
) -> bool {
    // Reuse `lower_rt::instr_side_exit` as SSOT so every mid-block failure/overflow/exc
    // edge (including `UnboxI64.fail`, `IntDiv.fail`, `IntRem.fail`) is checked for back-edges.
    if let Some(target) = instr_side_exit(ins) {
        if (target.0 as usize) <= block {
            return true;
        }
    }
    match ins {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::UnboxI64 { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::TupleGet { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. }
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => false,
        SsaInstr::Add { lhs, .. }
        | SsaInstr::Sub { lhs, .. }
        | SsaInstr::Mul { lhs, .. }
        | SsaInstr::IntDiv { lhs, .. }
        | SsaInstr::IntRem { lhs, .. } => f.val_types[lhs.0 as usize] != ValType::I64,
        SsaInstr::CmpEq { lhs, .. } => {
            f.val_types[lhs.0 as usize] == ValType::Term && !term_eq_is_pure(f, consts, ins)
        }
        SsaInstr::CmpLt { lhs, .. } => f.val_types[lhs.0 as usize] == ValType::Term,
        SsaInstr::Prim { op, args, .. } => !prim_is_bounded_leaf(consts, op, args),
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove => true,
    }
}

fn term_blocks_acyclic_leaf(term: &SsaTerm, block: usize) -> bool {
    match term {
        SsaTerm::Return(_) | SsaTerm::Raise { .. } | SsaTerm::Unreachable => false,
        SsaTerm::Jump { target, .. } => (target.0 as usize) <= block,
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => (then_bb.0 as usize) <= block || (else_bb.0 as usize) <= block,
        SsaTerm::Switch { cases, default, .. } => {
            let mut blocked = (default.0 as usize) <= block;
            let mut ci = 0;
            while !blocked && ci < cases.len() {
                if (cases[ci].target.0 as usize) <= block {
                    blocked = true;
                }
                ci += 1;
            }
            blocked
        }
        SsaTerm::TailCallDirect { .. }
        | SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => true,
    }
}

/// Returns `true` when `f` is a strictly acyclic (all CFG edges forward in block order)
/// zero-call bounded-work leaf with a single-unit entry `RedsCheck { cost: 1 }` at
/// `(block 0, instr 0)`. Such a function executes a bounded DAG and cannot close any CFG
/// or call-graph cycle, so its entry reduction check (and the register save area / frame
/// it would otherwise force) can be safely elided while preserving soft real-time
/// preemption on every cycle and every coalesced `cost > 1` charge.
pub fn can_elide_entry_reds(f: &SsaFunction, consts: &[Option<u64>]) -> bool {
    let has_entry_reds = if !f.blocks.is_empty() && !f.blocks[0].instrs.is_empty() {
        matches!(f.blocks[0].instrs[0], SsaInstr::RedsCheck { cost: 1 })
    } else {
        false
    };
    let mut ok = has_entry_reds;
    let mut b = 0;
    while ok && b < f.blocks.len() {
        ok = block_allows_entry_reds_elision(f, consts, b);
        b += 1;
    }
    ok
}

fn block_allows_entry_reds_elision(f: &SsaFunction, consts: &[Option<u64>], b: usize) -> bool {
    let blk = &f.blocks[b];
    let mut ok = true;
    let mut k = 0;
    while ok && k < blk.instrs.len() {
        ok = !instr_blocks_acyclic_leaf(f, consts, &blk.instrs[k], b);
        k += 1;
    }
    if !ok {
        return false;
    }
    !term_blocks_acyclic_leaf(&blk.term, b)
}

fn strip_frame_ops(mut ops: Vec<MachOp>) -> Vec<MachOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        let skip = match &ops[i] {
            MachOp::FrameEnter { .. } | MachOp::FrameExit { .. } => true,
            _ => false,
        };
        if !skip {
            let op = core::mem::replace(&mut ops[i], MachOp::Label(0));
            out.push(op);
        }
        i += 1;
    }
    out
}

fn finish_frame_ops(
    target: Target,
    content: u32,
    saved_csr_mask: u8,
    frame: u32,
    ops: Vec<MachOp>,
) -> (u32, Vec<MachOp>) {
    if can_elide_zero_frame(target, content, saved_csr_mask, &ops) {
        return (0, strip_frame_ops(ops));
    }
    (frame, ops)
}

fn safepoint_block_offsets(num_blocks: usize, safepoints: &[crate::lower_rt::Safepoint]) -> Vec<u32> {
    let mut offsets = Vec::new();
    offsets.resize(num_blocks + 1, 0);
    let mut i = 0;
    while i < safepoints.len() {
        let block = safepoints[i].block as usize;
        offsets[block + 1] += 1;
        i += 1;
    }
    let mut block = 0;
    while block < num_blocks {
        offsets[block + 1] += offsets[block];
        block += 1;
    }
    offsets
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
    select_function_with_match_ctx(prog, fi, target, regalloc, nothrow, compact_cold, 0)
}

/// Like `select_function`, also providing interprocedural proven heap-match-context entry
/// parameter bitmask (`compute_match_ctx_params`).
pub fn select_function_with_match_ctx(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
    nothrow: &[bool],
    compact_cold: bool,
    entry_match_ctx: u64,
) -> Result<PhysMachFunction, CompileError> {
    select_function_mode(prog, fi, target, regalloc, nothrow, compact_cold, entry_match_ctx, false)
}

/// `select_function_with_match_ctx`, with no jump tables when `no_tables` (the certified build).
#[allow(clippy::too_many_arguments)]
pub fn select_function_mode(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
    nothrow: &[bool],
    compact_cold: bool,
    entry_match_ctx: u64,
    no_tables: bool,
) -> Result<PhysMachFunction, CompileError> {
    let low = &prog.functions[fi];
    let f = &low.ssa;
    let lv = compute_liveness(f);
    let webs = bs_webs_lv(f, &lv);
    let (wit, locs, source) = select_regalloc(f, &lv, &webs, target, regalloc)?;
    let plan = make_plan(f, &webs, &locs, target, &prog.literals, compact_cold);
    let phantom = phantom_values(f, &plan);
    let (wit, locs) = recolor(f, &lv, &webs, target, wit, locs, &phantom);
    let spill = wit.frame_size;
    let saved_csr_mask = saved_csr_mask_for_locs(target, &locs);
    let elide_entry_reds = can_elide_entry_reds(f, &plan.consts);
    let (save_off, save_bytes) = plan_save_area(
        f,
        &lv,
        &plan.consts,
        &webs,
        target,
        &locs,
        spill,
        elide_entry_reds,
    );
    let stack_base = spill + save_bytes;
    // Frame: spill slots | register save area | stack-allocated tuples | match states | CSRs | (LR).
    let web_base = stack_base.saturating_add(stack_alloc_bytes(f));
    let content = web_base.saturating_add(32 * webs.count);
    let frame = frame_size_for_csr(target, content, saved_csr_mask);
    require(frame <= MAX_FRAME_BYTES, "stack frame too large")?;
    let mut safepoints = map_safepoints(
        low,
        target,
        &plan.consts,
        &plan.raw_pos,
        &phantom,
        &webs,
        web_base,
        &locs,
        &save_off,
        frame,
        saved_csr_mask,
        elide_entry_reds,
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
        sp_owner: safepoint_owner_table(low.safepoints.len()),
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
        entry_match_ctx,
        elide_entry_reds,
        no_tables,
    };
    let grow_hot_start = emit_function_prologue(&mut s)?;
    // Safepoint indices follow (block, instr) order of `low.safepoints`, independent of layout.
    let sp_base = safepoint_block_offsets(f.blocks.len(), &low.safepoints);
    let mut s = select_function_blocks(s, &lv, &sp_base, safepoints.len())?;
    if !safepoint_owners_match(&s.sp_owner, &low.safepoints) {
        return Err(err("internal: safepoint owner mismatch"));
    }
    let mut all = merge_function_ops(frame, grow_hot_start, s.ops, s.cold);
    append_propagation(&mut all, s.propagate_used, s.propagate, ri.rets[0], frame);
    omit_safepoints(&mut all, &mut safepoints, &s.skipped_safepoints);
    let (frame, all) = finish_frame_ops(target, content, saved_csr_mask, frame, all);
    let pre = peephole::elide_fallthrough_jmps(&all);
    let mut ops = forward_spill_loads(&pre, &ri, &s.rejoin, s.next_label, &s.jump_tables);
    ops = peephole::run(&ops, &mut s.jump_tables, &mut s.next_label, &ri, target);
    let ops = direct_checks(ops, no_tables, &mut s.next_label, ri.rets[0]);
    let ops = target_barriers(target, ops);
    Ok(PhysMachFunction {
        id: f.id,
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: f.arity,
        nparams: f.param_types.len() as u32,
        nrets: f.ret_types.len() as u32,
        frame_size: frame,
        saved_csr_mask,
        num_labels: s.next_label,
        ops,
        jump_tables: s.jump_tables,
        safepoints,
        regalloc: wit,
        regalloc_source: source,
        prims: s.prims,
    })
}

fn select_regalloc(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
) -> Result<(FuncRegAllocWitness, LocTable, RegAllocSource), CompileError> {
    let mut source = RegAllocSource::Baseline;
    if let Some(index) = find_witness(regalloc, f.id) {
        let witness = &regalloc[index];
        if let Ok(locs) = validate_regalloc_w(f, lv, webs, target, witness) {
            let (witness, locs) = compact_witness_spills(f, lv, webs, target, witness, locs);
            return Ok((witness, locs, RegAllocSource::Witness));
        }
        source = RegAllocSource::BaselineAfterRejectedWitness;
    }
    // Try exact-interference spill slots first. The linear-scan hull slots
    // also pass through validation when the tighter coloring is rejected.
    let witness = baseline_regalloc_w(f, lv, webs, target, true);
    if let Ok(locs) = validate_regalloc_w(f, lv, webs, target, &witness) {
        return Ok((witness, locs, source));
    }
    let fallback = baseline_regalloc_w(f, lv, webs, target, false);
    let locs = validate_regalloc_w(f, lv, webs, target, &fallback)?;
    Ok((fallback, locs, source))
}

fn emit_function_prologue(s: &mut Sel) -> Result<usize, CompileError> {
    let f = s.f;
    let ri = s.ri;
    let frame = s.frame;
    let target = s.target;
    s.propagate = new_label(s);
    emit_entry_fast_return(s);
    // Prologue: stack-limit check before touching the frame.
    let grow_hot_start = s.ops.len();
    let lgrow = new_label(s);
    let lgrow_back = new_label(s);
    emit(
        s,
        MachOp::Lea {
            dst: ri.s0,
            base: ri.sp,
            off: -((frame as i32) + ri.stack_slack),
        },
    );
    emit(
        s,
        MachOp::Load {
            dst: ri.s1,
            base: ri.ctx,
            off: CTX_OFF_STACK_LIMIT,
        },
    );
    emit(s, MachOp::CmpRR { a: ri.s0, b: ri.s1 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ult,
            label: lgrow,
        },
    );
    emit(s, MachOp::Label(lgrow_back));
    emit(s, MachOp::FrameEnter { frame });
    let params = &f.blocks[0].params;
    let asrc = abi_locs(target, params.len(), false)?;
    let pdst = vals_locs(&s.locs, params)?;
    parallel_move(s, &asrc, &pdst);
    s.cold.push(MachOp::Label(lgrow));
    s.cold.push(MachOp::GrowStack { frame });
    s.cold.push(MachOp::Jmp { label: lgrow_back });
    Ok(grow_hot_start)
}

fn select_function_blocks<'a>(
    s: Sel<'a>,
    lv: &Liveness,
    sp_base: &[u32],
    safepoint_count: usize,
) -> Result<Sel<'a>, CompileError> {
    // Layout: entry first, fall-through chains (see `block_layout`), cold blocks last.
    let f = s.f;
    let block_count = f.blocks.len();
    let order = block_layout(f, s.leaf_skip, s.elide_leaf);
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
    let (inputs, state) = s.into_parts();
    let (state, result) = emit_ordered_blocks(
        inputs.prog, inputs.f, inputs.nothrow, state, lv, &filtered_order, sp_base,
    );
    if !result? || sp_base[block_count] as usize != safepoint_count {
        return Err(err("internal: safepoint numbering mismatch"));
    }
    Ok(Sel::from_parts(inputs, state))
}

fn emit_ordered_blocks(
    prog: &LowProgram,
    f: &SsaFunction,
    nothrow: &[bool],
    mut state: SelectionState,
    lv: &Liveness,
    order: &[usize],
    sp_base: &[u32],
) -> (SelectionState, Result<bool, CompileError>) {
    let mut numbering_matches = true;
    let mut oi = 0;
    while oi < order.len() {
        let b = order[oi];
        let next = next_layout_block(order, oi);
        let first = sp_base[b];
        let end = sp_base[b + 1];
        let (next_state, block_result) = emit_selection_block(prog, f, nothrow, state, lv, b, next, first, end);
        state = next_state;
        match block_result {
            Ok(block_numbering_matches) => numbering_matches &= block_numbering_matches,
            Err(error) => return (state, Err(error)),
        }
        oi += 1;
    }
    (state, Ok(numbering_matches))
}

fn next_layout_block(order: &[usize], index: usize) -> u32 {
    if index + 1 < order.len() {
        order[index + 1] as u32
    } else {
        u32::MAX
    }
}

fn emit_selection_block(
    prog: &LowProgram,
    f: &SsaFunction,
    nothrow: &[bool],
    state: SelectionState,
    lv: &Liveness,
    block: usize,
    next: u32,
    first_safepoint: u32,
    end_safepoint: u32,
) -> (SelectionState, Result<bool, CompileError>) {
    // Compute the same target register description as select_function, without
    // carrying its static register slices through the block loop.
    let inputs = SelectionInputs { prog, f, ri: reg_info(state.target), nothrow };
    let mut s = Sel::from_parts(inputs, state);
    s.sp_next = first_safepoint;
    s.next_block = next;
    emit(&mut s, MachOp::Label(block as u32));
    s.det = block_live_detail(f, lv, block);
    let (state, selected) = select_block(s, block, &f.blocks[block]);
    let result = match selected {
        Ok(()) => Ok(state.sp_next == end_safepoint),
        Err(error) => Err(error),
    };
    (state, result)
}

fn merge_function_ops(
    frame: u32,
    grow_hot_start: usize,
    ops: Vec<MachOp>,
    mut cold: Vec<MachOp>,
) -> Vec<MachOp> {
    let omit_grow = frame <= crate::abi_names::native_thunk::LEAF_MAX_FRAME_NO_GROW
        && !has_nontail_beam_call(&ops)
        && !has_nontail_beam_call(&cold);
    if omit_grow {
        let mut v = Vec::with_capacity(ops.len() + cold.len() - 8);
        let mut k = 0;
        while k < grow_hot_start {
            v.push(ops[k].clone());
            k += 1;
        }
        let mut k = grow_hot_start + 5;
        while k < ops.len() {
            v.push(ops[k].clone());
            k += 1;
        }
        let mut k = 3;
        while k < cold.len() {
            v.push(cold[k].clone());
            k += 1;
        }
        v
    } else {
        let mut v = ops;
        let mut i = 0;
        while i < cold.len() {
            // Move each instruction out of the cold buffer in emission order.
            let op = core::mem::replace(&mut cold[i], MachOp::Label(0));
            v.push(op);
            i += 1;
        }
        v
    }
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

fn value_index(values: &[ValId], value: ValId) -> Option<usize> {
    let mut i = 0;
    while i < values.len() && values[i] != value {
        i += 1;
    }
    if i < values.len() { Some(i) } else { None }
}

fn uses_register(locs: &[Option<PhysLoc>], vals: &[ValId], reg: u8) -> bool {
    let mut i = 0;
    while i < vals.len() && locs[vals[i].0 as usize] != Some(PhysLoc::Reg(reg)) {
        i += 1;
    }
    i < vals.len()
}

/// Only registers and immediate constants are available before the frame and parameter moves.
fn entry_value(s: &Sel, v: ValId) -> Option<EntryValue> {
    resolve_entry_value(&s.f.blocks[0].params, s.ri.args, &s.plan.consts, v)
}

fn resolve_entry_value(params: &[ValId], regs: &[u8], consts: &[Option<u64>], v: ValId) -> Option<EntryValue> {
    if let Some(i) = value_index(params, v) {
        return if i < regs.len() { Some(EntryValue::Arg(regs[i])) } else { None };
    }
    let constant = consts[v.0 as usize];
    match constant {
        Some(bits) => Some(EntryValue::Imm(bits)),
        None => None,
    }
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
            if let Some(EntryValue::Arg(reg)) = entry_value(s, v) {
                return Some(EntryGuard::Guard(test, reg));
            }
        }
        return None;
    }
    let (a, b, cmp) = match ins {
        SsaInstr::CmpEq { lhs, rhs, .. } => (*lhs, *rhs, Cond::Eq),
        SsaInstr::CmpLt { lhs, rhs, .. } if vtype(s, *lhs) == ValType::I64 => (*lhs, *rhs, Cond::Lt),
        SsaInstr::Prim {
            op: PrimOp::Cmp(CmpOp::EqExact | CmpOp::NeExact | CmpOp::Eq | CmpOp::Ne),
            args,
            fail: None,
            ..
        } if args.len() == 2 => {
            let cmp = if matches!(
                ins,
                SsaInstr::Prim { op: PrimOp::Cmp(CmpOp::NeExact | CmpOp::Ne), .. }
            ) {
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
    let Some(lhs) = entry_value(s, a) else { return None };
    let Some(rhs) = entry_value(s, b) else { return None };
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

fn entry_constants(instrs: &[SsaInstr], consts: &[Option<u64>]) -> bool {
    let mut i = 0;
    while i < instrs.len() && entry_constant(&instrs[i], consts) {
        i += 1;
    }
    i == instrs.len()
}

/// A return block with no stack/heap effects. Its arguments may be passed
/// through a block parameter, resolved here back to their incoming values.
fn entry_leaf(s: &Sel, bb: BlockId, args: &[ValId]) -> Option<Vec<EntryValue>> {
    if bb.0 == 0 {
        return None;
    }
    let Some(block) = s.f.blocks.get(bb.0 as usize) else { return None };
    let SsaTerm::Return(vals) = &block.term else { return None };
    if vals.len() > s.ri.rets.len() || !entry_constants(&block.instrs, &s.plan.consts) {
        return None;
    }
    resolve_entry_returns(
        vals, &block.params, args, &s.f.blocks[0].params, s.ri.args, &s.plan.consts,
    )
}

fn resolve_entry_returns(
    vals: &[ValId],
    params: &[ValId],
    args: &[ValId],
    entry_params: &[ValId],
    regs: &[u8],
    consts: &[Option<u64>],
) -> Option<Vec<EntryValue>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < vals.len() {
        let mut v = vals[i];
        if let Some(parameter) = value_index(params, v) {
            if parameter >= args.len() {
                break;
            }
            v = args[parameter];
        }
        let Some(value) = resolve_entry_value(entry_params, regs, consts, v) else {
            break;
        };
        out.push(value);
        i += 1;
    }
    if i == vals.len() { Some(out) } else { None }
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
            let fail = if taken { negate_cond(cond) } else { cond };
            let s0 = s.ri.s0;
            if s.in_cold {
                emit_entry_compare(&mut s.cold, s0, a, b, fail, full);
            } else {
                emit_entry_compare(&mut s.ops, s0, a, b, fail, full);
            }
        }
    }
}

fn emit_entry_compare(ops: &mut Vec<MachOp>, s0: u8, a: EntryValue, b: EntryValue, fail: Cond, full: u32) {
    let cond = match (a, b) {
        (EntryValue::Arg(a), EntryValue::Arg(b)) => {
            ops.push(MachOp::CmpRR { a, b });
            fail
        }
        (EntryValue::Arg(reg), EntryValue::Imm(bits)) => {
            emit_entry_immediate(ops, s0, reg, bits);
            fail
        }
        (EntryValue::Imm(bits), EntryValue::Arg(reg)) => {
            emit_entry_immediate(ops, s0, reg, bits);
            match fail {
                Cond::Lt => Cond::Gt,
                Cond::Ge => Cond::Le,
                eq => eq,
            }
        }
        // Two constants never form an entry guard.
        (EntryValue::Imm(_), EntryValue::Imm(_)) => fail,
    };
    ops.push(MachOp::Jcc { cond, label: full });
}

fn emit_entry_immediate(ops: &mut Vec<MachOp>, s0: u8, reg: u8, bits: u64) {
    if let Some(imm) = imm32(Some(bits)) {
        ops.push(MachOp::CmpRI { a: reg, imm });
    } else {
        emit_const_bits_into(ops, s0, s0, bits);
        ops.push(MachOp::CmpRR { a: reg, b: s0 });
    }
}

/// Move arguments in parallel before materializing constants, since some
/// argument and return registers overlap.
fn emit_entry_return(s: &mut Sel, vals: &[EntryValue]) {
    let regs = MoveRegs::new(&s.ri);
    let rets = s.ri.rets;
    if s.in_cold {
        emit_entry_return_into(&mut s.cold, regs, rets, vals);
    } else {
        emit_entry_return_into(&mut s.ops, regs, rets, vals);
    }
}

fn emit_entry_return_into(ops: &mut Vec<MachOp>, regs: MoveRegs, rets: &[u8], vals: &[EntryValue]) {
    let mut srcs = Vec::new();
    let mut dsts = Vec::new();
    let mut i = 0;
    while i < vals.len() {
        let value = vals[i];
        if let EntryValue::Arg(reg) = value {
            srcs.push(MLoc::Reg(reg));
            dsts.push(MLoc::Reg(rets[i]));
        }
        i += 1;
    }
    parallel_move_into(ops, regs, &srcs, &dsts);
    i = 0;
    while i < vals.len() {
        let value = vals[i];
        if let EntryValue::Imm(bits) = value {
            emit_const_bits_into(ops, regs.s0, rets[i], bits);
        }
        i += 1;
    }
    ops.push(MachOp::Ret);
}

/// Before entering the frame, try the bounded builder or a pure entry test.
/// A failed guard preserves the incoming state and falls through to the
/// original framed path. Each frameless fragment has no safepoint or cycle.
fn emit_entry_fast_return(s: &mut Sel) {
    if s.compact_cold || s.elide_entry_reds {
        return;
    }
    short_binary::select(s);
    let entry = &s.f.blocks[0];
    let test = s.plan.fused[0];
    if test == usize::MAX || test == 0
        || !matches!(entry.instrs[0], SsaInstr::RedsCheck { cost: 1..=4095 })
        || !entry_constants(&entry.instrs[1..test], &s.plan.consts)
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
    if s.plan.npred[0] == 0 && !has_self_tail_call(s.f) {
        s.leaf_skip = leaf.0;
        s.elide_leaf = s.plan.npred[leaf.0 as usize] == 1;
    }
}
fn has_self_tail_call(f: &SsaFunction) -> bool {
    let mut block = 0;
    let mut found = false;
    while block < f.blocks.len() {
        if let SsaTerm::TailCallDirect { callee, .. } = &f.blocks[block].term {
            if *callee == f.id {
                found = true;
                break;
            }
        }
        block += 1;
    }
    found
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
        SsaInstr::CallDirect { callee, .. } => {
            let c = callee.0 as usize;
            c < nf && nt[c]
        }
        _ => instr_nothrow_local(f, i),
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
pub fn instr_nothrow_local(f: &SsaFunction, i: &SsaInstr) -> bool {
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
        SsaInstr::Prim {
            op: PrimOp::IntBitOp(_),
            fail: None,
            ..
        } => true,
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

/// Small/medium functions (`<= COMPACT_COLD_MIN_INSTRS` SSA instructions + terminators) stay
/// fast-pathed even when cold, protecting thin and medium hot wrappers (such as web/JSON
/// request-pipeline helpers) without module-name heuristics.
pub const COMPACT_COLD_MIN_INSTRS: usize = 64;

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
    let mut b = 0usize;
    while b < f.blocks.len() {
        ninstr += f.blocks[b].instrs.len() + 1;
        b += 1;
    }
    let mut callees: Vec<u32> = Vec::new();
    let mut make_funs: Vec<u32> = Vec::new();
    crate::ssa::function_func_refs(f, &mut callees, &mut make_funs);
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

struct CompactColdGraph<'a>(&'a [CompactColdSummary]);

impl crate::opt::callgraph::CallGraph for CompactColdGraph<'_> {
    fn node_count(&self) -> usize {
        self.0.len()
    }
    fn edge_count(&self, node: usize) -> usize {
        self.0[node].callees.len()
    }
    fn edge_target(&self, node: usize, edge: usize) -> usize {
        self.0[node].callees[edge] as usize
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

    // 1. Run iterative Tarjan SCC for self/mutual recursion and mark natural-loop seeds.
    let mut hot_seed = crate::opt::callgraph::recursive_nodes(&CompactColdGraph(sums));
    let mut root = 0usize;
    while root < n {
        if sums[root].has_loop {
            hot_seed.insert(root);
        }
        root += 1;
    }

    // 2. Propagate 2 hops along direct calls from hot seeds, and protect MakeFun closure
    //    bodies created by hot functions or by direct callers of hot seeds.
    let mut hop1 = crate::opt::util::BitSet::new(n);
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
                    hop1.insert(c);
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
    let mut h1 = 0usize;
    while h1 < n {
        if hop1.contains(h1) {
            let cs = &sums[h1].callees;
            let mut k = 0usize;
            while k < cs.len() {
                let c = cs[k] as usize;
                if c < n {
                    hot.insert(c);
                }
                k += 1;
            }
            let mfs = &sums[h1].make_funs;
            let mut m = 0usize;
            while m < mfs.len() {
                let mf = mfs[m] as usize;
                if mf < n {
                    hot.insert(mf);
                }
                m += 1;
            }
        }
        h1 += 1;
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
    select_and_validate_with_external(prog, target, regalloc, &[])
}

pub fn select_and_validate_with_external(
    prog: &LowProgram,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
    extra_external: &[FuncId],
) -> Result<PhysMachProgram, CompileError> {
    select_and_validate_mode(prog, target, regalloc, extra_external, false)
}

/// `select_and_validate_with_external`, with no jump tables when `no_tables` (the certified
/// build, `compile_program_with` in `build_mode::CERTIFIED_BUILD`: every switch is a compare
/// tree or linear cases, so the encoding has no `STEP_TABLE` step).
pub fn select_and_validate_mode(
    prog: &LowProgram,
    target: Target,
    regalloc: &[FuncRegAllocWitness],
    extra_external: &[FuncId],
    no_tables: bool,
) -> Result<PhysMachProgram, CompileError> {
    let mut functions = Vec::with_capacity(prog.functions.len());
    let nothrow = compute_nothrow(prog);
    let compact_cold = compute_compact_cold(prog);
    let match_ctx_params = compute_match_ctx_params_with_external(prog, extra_external);
    let mut failure = None;
    let mut i = 0;
    while i < prog.functions.len() {
        match select_function_mode(
            prog,
            i,
            target,
            regalloc,
            &nothrow,
            compact_cold[i],
            match_ctx_params[i],
            no_tables,
        ) {
            Ok(function) => functions.push(function),
            Err(error) => {
                failure = Some(error);
                break;
            }
        }
        i += 1;
    }
    if let Some(error) = failure {
        return Err(error);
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
mod short_binary;
mod heap_match;
mod hot_path;
pub use hot_path::{prim_branch_only, prim_call_nargs};
mod inline_bif;
mod match_read;
pub use match_read::facts::{
    compute_match_ctx_params, compute_match_ctx_params_from_summaries,
    compute_match_ctx_params_with_external, match_ctx_summary, MatchCtxCallArg, MatchCtxSummary,
};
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
fn select_block(mut s: Sel, b: usize, blk: &SsaBlock) -> (SelectionState, Result<(), CompileError>) {
    s.cur_b = b;
    let fused = s.plan.fused[b];
    s.bs_bound = entry_bs_bound(&s, b);
    s.heap_context = None;
    if !s.compact_cold {
        if let Err(error) = byte_scan::select(&mut s, b) {
            return (s.into_state(), Err(error));
        }
    }
    let (inputs, state) = s.into_parts();
    let (state, result) = select_block_instructions(
        inputs.prog, inputs.f, inputs.nothrow, state, &blk.instrs, fused,
    );
    if let Err(error) = result {
        return (state, Err(error));
    }
    let mut s = Sel::from_parts(inputs, state);
    s.cur_k = blk.instrs.len();
    let result = sel_term(&mut s, &blk.term);
    (s.into_state(), result)
}

fn select_block_instructions(
    prog: &LowProgram,
    f: &SsaFunction,
    nothrow: &[bool],
    mut state: SelectionState,
    instrs: &[SsaInstr],
    fused: usize,
) -> (SelectionState, Result<(), CompileError>) {
    let mut k = 0;
    while k < instrs.len() {
        if k != fused {
            let (next, selected) = select_instruction_with_state(prog, f, nothrow, state, instrs, k);
            state = next;
            if let Err(error) = selected {
                return (state, Err(error));
            }
        }
        k += 1;
    }
    (state, Ok(()))
}

fn select_instruction_with_state(
    prog: &LowProgram,
    f: &SsaFunction,
    nothrow: &[bool],
    state: SelectionState,
    instrs: &[SsaInstr],
    index: usize,
) -> (SelectionState, Result<(), CompileError>) {
    let inputs = SelectionInputs { prog, f, ri: reg_info(state.target), nothrow };
    let mut s = Sel::from_parts(inputs, state);
    s.cur_k = index;
    let result = select_one_instruction(&mut s, &instrs[index]);
    (s.into_state(), result)
}

fn select_one_instruction(s: &mut Sel, ins: &SsaInstr) -> Result<(), CompileError> {
    sel_instr(s, ins)?;
    update_bs_bound(s, ins);
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SwitchValKind {
    /// 32-bit unsigned value (zero-extended to `u64`), 8 bytes/entry `(u32 key, u32 val)`.
    U32,
    /// 32-bit signed value (sign-extended to `i64`/`u64`), 8 bytes/entry `(u32 key, i32 val)`.
    I32,
    /// Full 64-bit value, 12 bytes/entry `(u32 key, u64 val)`.
    U64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SwitchTableKind {
    /// Dense `0..N-1` index in `s0`; `targets` has `N` labels (`keys`/`values` empty).
    Dense,
    /// Sorted `u32` (or `i32` when `signed == true`) keys in `keys` (`N` entries);
    /// search key in `s1`; `targets` has `N + 1` labels (`targets[0..N]` are case
    /// targets, `targets[N]` is the `default` label).
    BSearch { signed: bool },
    /// Sorted `u32` (or `i32` when `signed == true`) keys in `keys` (`N` entries)
    /// mapped to `values` (`N` entries, encoded per `val_kind`); search key in `s1`;
    /// `targets` has 2 labels: `[hit_label, default_label]`. On hit, the mapped value
    /// is placed in `s0` before jumping to `hit_label`.
    Value { signed: bool, val_kind: SwitchValKind },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JumpTable {
    /// Label of the indirect dispatch.
    pub dispatch: u32,
    /// Table encoding kind (dense jump table, sorted binary-search jump table, or
    /// sorted binary-search constant-value lookup table).
    pub kind: SwitchTableKind,
    /// Sorted 32-bit keys for `BSearch` / `Value` tables (empty for `Dense`).
    pub keys: Vec<u32>,
    /// Mapped constant values for `Value` tables (empty for `Dense` / `BSearch`).
    pub values: Vec<u64>,
    /// Jump target labels referenced by this table.
    pub targets: Vec<u32>,
}

impl JumpTable {
    pub fn dense(dispatch: u32, targets: Vec<u32>) -> Self {
        Self {
            dispatch,
            kind: SwitchTableKind::Dense,
            keys: Vec::new(),
            values: Vec::new(),
            targets,
        }
    }
}

fn skip_safepoint(s: &mut Sel) {
    let index = next_safepoint(s);
    s.skipped_safepoints.push(index);
}

fn append_propagation(ops: &mut Vec<MachOp>, needed: bool, label: u32, ret: u8, frame: u32) {
    if needed {
        ops.push(MachOp::Label(label));
        ops.push(MachOp::MovRI { dst: ret, imm: TERM_THE_NON_VALUE });
        ops.push(MachOp::FrameExit { frame });
        ops.push(MachOp::Ret);
    }
}

/// The certified build's exception checks branch to the propagation block, the one form the checker folds
/// (`segprod` T11): where the branch was turned over the block that follows it (`peephole::rewrite_cfg_op`),
/// `CmpRI r, THE_NON_VALUE; Jcc Ne past` becomes `CmpRI ..; Jcc Eq block; Jmp past`.
fn direct_checks(ops: Vec<MachOp>, enabled: bool, next_label: &mut u32, ret: u8) -> Vec<MachOp> {
    if !enabled {
        return ops;
    }
    let mut out: Vec<MachOp> = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        let past = turned_check(&ops, i, ret);
        if past == u32::MAX {
            out.push(ops[i].clone());
        } else {
            let block = label_at_op(&ops, i + 1);
            let to = if block == u32::MAX { *next_label } else { block };
            out.push(MachOp::Jcc { cond: Cond::Eq, label: to });
            out.push(MachOp::Jmp { label: past });
            if block == u32::MAX {
                out.push(MachOp::Label(to));
                *next_label += 1;
            }
        }
        i += 1;
    }
    out
}

/// The label `ops[at]` binds; `u32::MAX` where it binds none.
fn label_at_op(ops: &[MachOp], at: usize) -> u32 {
    if at < ops.len() {
        if let MachOp::Label(l) = &ops[at] {
            return *l;
        }
    }
    u32::MAX
}

/// Where `ops[at]` goes when it is an exception check's `Jcc Ne` over the propagation block; `u32::MAX` for
/// every other op.
fn turned_check(ops: &[MachOp], at: usize, ret: u8) -> u32 {
    if at == 0 {
        return u32::MAX;
    }
    let past = match (&ops[at - 1], &ops[at]) {
        (MachOp::CmpRI { imm, .. }, MachOp::Jcc { cond: Cond::Ne, label }) if *imm == TERM_THE_NON_VALUE as i32 => *label,
        _ => return u32::MAX,
    };
    let mut i = at + 1;
    while i < ops.len() && label_at_op(ops, i) != u32::MAX {
        i += 1;
    }
    if i < ops.len() {
        if let MachOp::MovRI { dst, imm } = &ops[i] {
            if *dst == ret && *imm == TERM_THE_NON_VALUE {
                return past;
            }
        }
    }
    u32::MAX
}

/// Register allocation keeps the original safepoint numbering. Once selection
/// proves a slow call unreachable, compact its maps and rewrite call indices.
fn omit_safepoints(ops: &mut [MachOp], safepoints: &mut Vec<MachSafepoint>, skipped: &[u32]) {
    if skipped.is_empty() {
        return;
    }
    let mut remap = alloc::vec![0; safepoints.len()];
    let mut skip_index = 0;
    while skip_index < skipped.len() {
        let index = skipped[skip_index];
        skip_index += 1;
        remap[index as usize] = NO_SAFEPOINT;
    }
    let mut index = 0;
    let mut retained = 0;
    while index < safepoints.len() {
        if remap[index] != NO_SAFEPOINT {
            remap[index] = retained as u32;
            safepoints.swap(retained, index);
            retained += 1;
        }
        index += 1;
    }
    safepoints.resize(retained, MachSafepoint { line: 0, roots: Vec::new() });
    let mut op_index = 0;
    while op_index < ops.len() {
        let call = remapped_safepoint_call(&ops[op_index], &remap);
        if let Some(call) = call {
            ops[op_index] = call;
        }
        op_index += 1;
    }
}

fn remapped_safepoint_call(op: &MachOp, remap: &[u32]) -> Option<MachOp> {
    match op {
        MachOp::CallFunc { func, safepoint } if *safepoint != NO_SAFEPOINT => {
            Some(MachOp::CallFunc { func: *func, safepoint: remap[*safepoint as usize] })
        }
        MachOp::CallRt { sym, safepoint } if *safepoint != NO_SAFEPOINT => {
            Some(MachOp::CallRt { sym: *sym, safepoint: remap[*safepoint as usize] })
        }
        MachOp::CallInd { reg, safepoint } if *safepoint != NO_SAFEPOINT => {
            Some(MachOp::CallInd { reg: *reg, safepoint: remap[*safepoint as usize] })
        }
        _ => None,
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
    let mut kinds = Vec::with_capacity(locs.len());
    let mut i = 0;
    while i < locs.len() {
        kinds.push(if matches!(locs[i], Some(PhysLoc::SpillSlot(_))) { 2 } else { 0 });
        i += 1;
    }
    let (slots, count) = color_spill_slots(f, lv, &kinds);
    if count >= witness.frame_size / 8 {
        return (witness.clone(), locs);
    }
    let mut assignments = Vec::with_capacity(witness.assignments.len());
    let mut i = 0;
    while i < witness.assignments.len() {
        let (value, loc) = witness.assignments[i];
        let compact = match loc {
            PhysLoc::SpillSlot(_) => PhysLoc::SpillSlot((slots[value.0 as usize] * 8) as i32),
            PhysLoc::Reg(_) => loc,
        };
        assignments.push((value, compact));
        i += 1;
    }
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
mod reg_effect_tests {
    use super::*;

    #[test]
    fn implicit_scratch_effects_match_the_encoders() {
        for ri in [X86_REGS, A64_REGS] {
            let (s0, s1) = (ri.s0, ri.s1);
            let e = |op: &MachOp, r: u8| reg_effect(op, r, s0, s1);
            let other = ri.alloc[0];
            // `emit_jump_table` indexes the table with `s0`.
            let jump = MachOp::TailJmpInd { reg: s1 };
            assert_eq!(e(&jump, s0), RegEffect::Read);
            assert_eq!(e(&jump, s1), RegEffect::Read);
            assert_eq!(e(&MachOp::TailJmpInd { reg: other }, s1), RegEffect::Pass);
            assert_eq!(e(&jump, other), RegEffect::Opaque);
            // `DivRem` divides `s0` by `s1` into `s0`.
            assert_eq!(e(&MachOp::DivRem { rem: false }, s0), RegEffect::Read);
            assert_eq!(e(&MachOp::DivRem { rem: true }, s1), RegEffect::Read);
            // Calls clobber both scratch registers; `CallInd` reads its target first.
            for op in [
                MachOp::CallFunc { func: 0, safepoint: 0 },
                MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
                MachOp::GrowStack { frame: 16 },
            ] {
                assert_eq!(e(&op, s0), RegEffect::Write);
                assert_eq!(e(&op, s1), RegEffect::Write);
                assert_eq!(e(&op, other), RegEffect::Opaque);
            }
            assert_eq!(e(&MachOp::CallInd { reg: s1, safepoint: 0 }, s1), RegEffect::Read);
            assert_eq!(e(&MachOp::CallInd { reg: s1, safepoint: 0 }, s0), RegEffect::Write);
            // Returns and tail calls read `rets` / `args`, never the scratch registers; an a64
            // tail call's veneer may overwrite them.
            assert_eq!(e(&MachOp::Ret, s0), RegEffect::Pass);
            assert_eq!(e(&MachOp::Ret, ri.rets[0]), RegEffect::Opaque);
            assert_eq!(e(&MachOp::TailJmpFunc { func: 0 }, s0), RegEffect::Write);
            assert_eq!(e(&MachOp::TailJmpFunc { func: 0 }, s1), RegEffect::Write);
            assert_eq!(e(&MachOp::TailJmpFunc { func: 0 }, ri.args[0]), RegEffect::Opaque);
            // `FloatNeg` may clobber the FP scratch `fs1`.
            let neg = MachOp::FloatNeg { dst: ri.falloc[0], src: ri.falloc[1] };
            assert_eq!(e(&neg, ri.fs1), RegEffect::Opaque);
            assert_eq!(e(&neg, s0), RegEffect::Pass);
            assert!(reg_read(&MachOp::MovRR { dst: s0, src: other }, other, s0, s1));
            assert!(!reg_read(&MachOp::MovRR { dst: other, src: s1 }, s0, s0, s1));
        }
    }
}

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
        let plan = make_plan(&f, &webs, &locs, Target::LinuxX86_64, &[], false);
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

    #[test]
    fn compute_compact_cold_handles_self_loop_multi_edges_oob_and_chains() {
        // 0: self-loop with duplicate edges + out-of-bounds callee -> hot seed
        // 1: 1-hop callee of 0 -> hot
        // 2: 2-hop callee of 0 -> hot
        // 3: 3-hop callee of 0 -> compact_cold
        // 4: acyclic chain calling 0 and out-of-bounds target -> compact_cold (caller of seed, not callee)
        let sums = alloc::vec![
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![0, 0, 1, 99, u32::MAX], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![2, 2], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![3, 77], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![0, 88], make_funs: alloc::vec![] },
        ];
        let cold = compute_compact_cold_from_summaries(&sums);
        assert_eq!(cold, alloc::vec![false, false, false, true, true]);
    }

    #[test]
    fn compute_compact_cold_propagates_two_hops_and_hop1_make_funs() {
        // 0: hot seed (loop) -> calls 1
        // 1: 1-hop callee -> calls 2 and creates MakeFun 3
        // 2: 2-hop callee -> hot, calls 4
        // 3: MakeFun created by 1-hop callee -> hot
        // 4: 3-hop callee -> compact_cold
        let sums = alloc::vec![
            CompactColdSummary { small: false, has_loop: true, callees: alloc::vec![1], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![2], make_funs: alloc::vec![3] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![4], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
        ];
        let cold = compute_compact_cold_from_summaries(&sums);
        assert_eq!(cold, alloc::vec![false, false, false, false, true]);

        // Order-independence: hop1 index (1) < seed index (5), and seed (3) is also a callee of seed (5).
        // 0: 3-hop callee of 5 (via 1 -> 2 -> 0) -> compact_cold
        // 1: 1-hop callee of 5 (index < seed 5) -> hot, calls 2 and creates MakeFun 4
        // 2: 2-hop callee of 5 -> hot, calls 0
        // 3: hot seed (loop) that is also a direct callee of seed 5 -> hot, calls 6
        // 4: MakeFun created by hop1 node 1 -> hot
        // 5: hot seed (loop) -> calls 1 and 3
        // 6: 1-hop callee of seed 3 -> hot, calls 7
        // 7: 2-hop callee of seed 3 (via seed 5 -> seed 3 -> 6 -> 7) -> hot
        // 8: 3-hop callee of seed 3 (via 6 -> 7 -> 8) -> compact_cold
        let rev_sums = alloc::vec![
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![2], make_funs: alloc::vec![4] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![0], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: true, callees: alloc::vec![6], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: true, callees: alloc::vec![1, 3], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![7], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![8], make_funs: alloc::vec![] },
            CompactColdSummary { small: false, has_loop: false, callees: alloc::vec![], make_funs: alloc::vec![] },
        ];
        let rev_cold = compute_compact_cold_from_summaries(&rev_sums);
        assert_eq!(rev_cold, alloc::vec![true, false, false, false, false, false, false, false, true]);
    }

    #[test]
    fn zero_frame_elides_leaf_frames_on_both_arches_and_os_only_rt_on_x64() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, CallConv};
        // Function 0: pure zero-call leaf (returns arg0) -> frame_size == 0 on x86-64 & AArch64.
        let leaf = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![],
                term: SsaTerm::Return(alloc::vec![ValId(0)]),
            }],
        };
        // Function 1: leaf with a cold Raise (function_clause) -> frame_size == 0 on x86-64
        // (pure @os thunk, next_frame(sp, 0) reads *(sp+0)), frame_size == 16 on AArch64 (LR).
        let leaf_raise = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::ConstAtom {
                    dst: ValId(1),
                    atom_id: crate::abi::ATOM_FUNCTION_CLAUSE,
                }],
                term: SsaTerm::Raise {
                    class: crate::abi::EXC_ERROR,
                    reason: ValId(1),
                },
            }],
        };
        // Function 2: non-leaf calling Function 0 -> keeps non-zero alignment/LR frame on both.
        let caller = SsaFunction {
            id: FuncId(2),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::CallDirect {
                    dsts: alloc::vec![ValId(1)],
                    callee: FuncId(0),
                    args: alloc::vec![ValId(0)],
                    exc: None,
                }],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            }],
        };
        verify_function(&leaf).expect("valid leaf");
        verify_function(&leaf_raise).expect("valid leaf_raise");
        verify_function(&caller).expect("valid caller");
        let prog = LowProgram {
            atom_table: alloc::vec![alloc::string::String::from("m"), alloc::string::String::from("f")],
            functions: alloc::vec![
                lower_function(&leaf).expect("lower leaf"),
                lower_function(&leaf_raise).expect("lower leaf_raise"),
                lower_function(&caller).expect("lower caller"),
            ],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        let nothrow = [true, false, true];
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let m_leaf = select_function(&prog, 0, target, &[], &nothrow, false).expect("leaf");
            assert_eq!(m_leaf.frame_size, 0, "pure leaf must have zero frame on {target:?}");
            assert!(
                !m_leaf.ops.iter().any(|op| matches!(op, MachOp::FrameEnter { .. } | MachOp::FrameExit { .. })),
                "pure leaf must emit no FrameEnter/FrameExit on {target:?}"
            );

            let m_raise = select_function(&prog, 1, target, &[], &nothrow, false).expect("raise");
            match target {
                Target::LinuxX86_64 => {
                    assert_eq!(m_raise.frame_size, 0, "x86-64 @os-only Raise leaf must have zero frame");
                    assert!(
                        !m_raise.ops.iter().any(|op| matches!(op, MachOp::FrameEnter { .. } | MachOp::FrameExit { .. })),
                        "x86-64 @os-only Raise leaf must emit no FrameEnter/FrameExit"
                    );
                }
                Target::LinuxAArch64 | Target::MacOSAArch64 => {
                    assert_eq!(m_raise.frame_size, 16, "AArch64 Raise must keep 16B LR frame on {target:?}");
                }
            }

            let m_caller = select_function(&prog, 2, target, &[], &nothrow, false).expect("caller");
            assert!(
                m_caller.frame_size > 0,
                "non-leaf caller must keep non-zero frame on {target:?}"
            );
        }
    }

    #[test]
    fn entry_reds_retained_on_unbox_div_rem_back_edges() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, CallConv};

        // Case 1: UnboxI64.fail loops back to BlockId(0) (zero block params).
        let unbox_loop = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: alloc::vec![],
            ret_types: alloc::vec![ValType::I64],
            val_types: alloc::vec![ValType::Term, ValType::I64],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![],
                instrs: alloc::vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstAtom {
                        dst: ValId(0),
                        atom_id: crate::abi::ATOM_OK,
                    },
                    SsaInstr::UnboxI64 {
                        dst: ValId(1),
                        src: ValId(0),
                        fail: BlockId(0),
                    },
                ],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            }],
        };

        // Case 2: IntDiv.fail loops back to BlockId(0).
        let div_loop = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: alloc::vec![],
            ret_types: alloc::vec![ValType::I64],
            val_types: alloc::vec![ValType::I64, ValType::I64, ValType::I64],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![],
                instrs: alloc::vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstSmall {
                        dst: ValId(0),
                        val: 10,
                    },
                    SsaInstr::ConstSmall {
                        dst: ValId(1),
                        val: 0,
                    },
                    SsaInstr::IntDiv {
                        dst: ValId(2),
                        lhs: ValId(0),
                        rhs: ValId(1),
                        fail: BlockId(0),
                    },
                ],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            }],
        };

        // Case 3: IntRem.fail loops back to BlockId(0).
        let rem_loop = SsaFunction {
            id: FuncId(2),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: alloc::vec![],
            ret_types: alloc::vec![ValType::I64],
            val_types: alloc::vec![ValType::I64, ValType::I64, ValType::I64],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![],
                instrs: alloc::vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstSmall {
                        dst: ValId(0),
                        val: 10,
                    },
                    SsaInstr::ConstSmall {
                        dst: ValId(1),
                        val: 0,
                    },
                    SsaInstr::IntRem {
                        dst: ValId(2),
                        lhs: ValId(0),
                        rhs: ValId(1),
                        fail: BlockId(0),
                    },
                ],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            }],
        };

        for f in [&unbox_loop, &div_loop, &rem_loop] {
            verify_function(f).expect("valid SSA");
        }
        let prog = LowProgram {
            atom_table: alloc::vec![alloc::string::String::from("m"), alloc::string::String::from("f")],
            functions: alloc::vec![
                lower_function(&unbox_loop).expect("lower unbox_loop"),
                lower_function(&div_loop).expect("lower div_loop"),
                lower_function(&rem_loop).expect("lower rem_loop"),
            ],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        let nothrow = [true, true, true];
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            for (fi, name) in [(0, "UnboxI64"), (1, "IntDiv"), (2, "IntRem")] {
                let m = select_function(&prog, fi, target, &[], &nothrow, false).expect(name);
                assert!(
                    m.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::Yield, .. })),
                    "{name} back-edge must retain RtSym::Yield on {target:?}"
                );
            }
        }
    }

    #[test]
    fn entry_reds_retained_on_hidden_calls_unbounded_cmp_and_coalesced_cost() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, CallConv};

        // Case 1: PrimOp::Bif (cold path emits ApplyMfa + CallInd).
        let prim_bif = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim {
                    dsts: alloc::vec![ValId(1)],
                    op: PrimOp::Bif {
                        bif: InlineBif::TupleSize,
                        mod_atom: 0,
                        fun_atom: 1,
                    },
                    args: alloc::vec![ValId(0)],
                    fail: None,
                }],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            }],
        };

        // Case 2: PrimOp::FloatTrunc (cold bignum path emits ApplyMfa + CallInd).
        let prim_trunc = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::F64],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::F64, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim {
                    dsts: alloc::vec![ValId(1)],
                    op: PrimOp::FloatTrunc {
                        mod_atom: 0,
                        fun_atom: 1,
                    },
                    args: alloc::vec![ValId(0)],
                    fail: None,
                }],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            }],
        };

        // Case 3: CmpEq on two non-immediate Term operands (unbounded structural BifCmp).
        let term_cmp = SsaFunction {
            id: FuncId(2),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Bool],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Bool],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::CmpEq {
                    dst: ValId(2),
                    lhs: ValId(0),
                    rhs: ValId(1),
                }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            }],
        };

        // Case 4: Coalesced entry RedsCheck { cost: 2 } must not be elided.
        let cost2_leaf = SsaFunction {
            id: FuncId(3),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::RedsCheck { cost: 2 }],
                term: SsaTerm::Return(alloc::vec![ValId(0)]),
            }],
        };

        // Case 5: Boxed Term arithmetic (Mul) can enter bignum::mul_terms without yielding.
        let term_mul = SsaFunction {
            id: FuncId(4),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::Mul {
                    dst: ValId(2),
                    lhs: ValId(0),
                    rhs: ValId(1),
                    overflow: None,
                }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            }],
        };

        for f in [&prim_bif, &prim_trunc, &term_cmp, &cost2_leaf, &term_mul] {
            verify_function(f).expect("valid SSA");
        }
        let prog = LowProgram {
            atom_table: alloc::vec![
                alloc::string::String::from("erlang"),
                alloc::string::String::from("length"),
            ],
            functions: alloc::vec![
                lower_function(&prim_bif).expect("lower prim_bif"),
                lower_function(&prim_trunc).expect("lower prim_trunc"),
                lower_function(&term_cmp).expect("lower term_cmp"),
                lower_function(&cost2_leaf).expect("lower cost2_leaf"),
                lower_function(&term_mul).expect("lower term_mul"),
            ],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        let nothrow = [false, false, true, true, false];
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            for (fi, name) in [
                (0, "PrimOp::Bif"),
                (1, "PrimOp::FloatTrunc"),
                (2, "Term CmpEq"),
                (3, "RedsCheck cost=2"),
                (4, "Term Mul"),
            ] {
                let m = select_function(&prog, fi, target, &[], &nothrow, false).expect(name);
                assert!(
                    m.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::Yield, .. })),
                    "{name} must retain RtSym::Yield on {target:?}"
                );
            }
        }
    }

    #[test]
    fn csr_frame_sizing_and_zero_frame_invariants() {
        // x86-64: frame_size = align16(content + 8*N + 8) - 8, non-overlapping with content.
        for mask in 0u8..8 {
            let n = mask.count_ones() * 8;
            for content in [0u32, 8, 16, 24, 32] {
                let fs = frame_size_for_csr(Target::LinuxX86_64, content, mask);
                assert_eq!((fs + 8) % 16, 0, "x86-64 RSP alignment for content={content} mask={mask}");
                assert!(fs >= content + n, "x86-64 CSR save area overlaps content");
                if mask != 0 {
                    assert!(
                        !can_elide_zero_frame(Target::LinuxX86_64, content, mask, &[]),
                        "nonzero CSR mask must never elide frame"
                    );
                }
            }
        }
        // AArch64: frame_size = align16(content + 8*N + 8), non-overlapping with content + LR.
        for mask in [0u8, 0x01, 0x03, 0x07, 0x7f] {
            let n = mask.count_ones() * 8;
            for content in [0u32, 8, 16, 24, 32] {
                let fs = frame_size_for_csr(Target::LinuxAArch64, content, mask);
                assert_eq!(fs % 16, 0, "AArch64 SP alignment for content={content} mask={mask}");
                assert!(fs >= content + n + 8, "AArch64 CSR+LR save area overlaps content");
                if mask != 0 {
                    assert!(
                        !can_elide_zero_frame(Target::LinuxAArch64, content, mask, &[]),
                        "nonzero CSR mask must never elide frame"
                    );
                }
            }
        }
        // Leaf zero-frame still eligible when saved_csr_mask == 0 and content == 0.
        assert!(can_elide_zero_frame(Target::LinuxX86_64, 0, 0, &[]));
        assert!(can_elide_zero_frame(Target::LinuxAArch64, 0, 0, &[]));
    }

    #[test]
    fn csr_metadata_emits_mask_and_phys_reg_for_cross_call_roots() {
        use crate::lower_rt::lower_function;
        use crate::ssa::CallConv;
        // f(x, y): call helper(x), return {y, res} -> y is live across a call and allocated to CSR.
        let helper = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![],
                term: SsaTerm::Return(alloc::vec![ValId(0)]),
            }],
        };
        let caller = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 2,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![
                    SsaInstr::CallDirect {
                        dsts: alloc::vec![ValId(2)],
                        callee: FuncId(0),
                        args: alloc::vec![ValId(0)],
                        exc: None,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(3),
                        elems: alloc::vec![ValId(1), ValId(2)],
                        stack_alloc: false,
                    },
                ],
                term: SsaTerm::Return(alloc::vec![ValId(3)]),
            }],
        };
        let prog = LowProgram {
            atom_table: alloc::vec![
                alloc::string::String::from("m"),
                alloc::string::String::from("h"),
                alloc::string::String::from("c"),
            ],
            functions: alloc::vec![
                lower_function(&helper).unwrap(),
                lower_function(&caller).unwrap(),
            ],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let m = select_function(&prog, 1, target, &[], &[false, false], false).unwrap();
            assert_ne!(m.saved_csr_mask, 0, "{target:?}: expected CSR allocated for cross-call y");
            let has_mask = m.safepoints.iter().any(|sp| {
                sp.roots.iter().any(|r| {
                    r.loc_kind == GcLocKind::SavedCsrMask && r.reg_or_slot == m.saved_csr_mask as i16
                })
            });
            let has_phys = m
                .safepoints
                .iter()
                .any(|sp| sp.roots.iter().any(|r| r.loc_kind == GcLocKind::PhysReg));
            assert!(has_mask, "{target:?}: missing SavedCsrMask root");
            assert!(has_phys, "{target:?}: missing PhysReg root");
        }
    }

    #[test]
    fn arith_eq_non_numeric_immed_is_pure_and_small_stays_cold() {
        use crate::lower_rt::lower_function;
        use crate::ssa::CallConv;
        let make_cmp_fn = |cmp: CmpOp, rhs_instr: SsaInstr| SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Bool, ValType::Term, ValType::Term],
            blocks: alloc::vec![
                SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0)],
                    instrs: alloc::vec![
                        rhs_instr,
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(2)],
                            op: PrimOp::Cmp(cmp),
                            args: alloc::vec![ValId(0), ValId(1)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(2),
                        then_bb: BlockId(1),
                        then_args: alloc::vec![],
                        else_bb: BlockId(2),
                        else_args: alloc::vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(3), atom_id: 1 }],
                    term: SsaTerm::Return(alloc::vec![ValId(3)]),
                },
                SsaBlock {
                    id: BlockId(2),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(4), atom_id: 0 }],
                    term: SsaTerm::Return(alloc::vec![ValId(4)]),
                },
            ],
        };

        let dynamic_eq = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Bool, ValType::Term, ValType::Term],
            blocks: alloc::vec![
                SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![SsaInstr::Prim {
                        dsts: alloc::vec![ValId(2)],
                        op: PrimOp::Cmp(CmpOp::Eq),
                        args: alloc::vec![ValId(0), ValId(1)],
                        fail: None,
                    }],
                    term: SsaTerm::Branch {
                        cond: ValId(2),
                        then_bb: BlockId(1),
                        then_args: alloc::vec![],
                        else_bb: BlockId(2),
                        else_args: alloc::vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(3), atom_id: 1 }],
                    term: SsaTerm::Return(alloc::vec![ValId(3)]),
                },
                SsaBlock {
                    id: BlockId(2),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(4), atom_id: 0 }],
                    term: SsaTerm::Return(alloc::vec![ValId(4)]),
                },
            ],
        };

        let select_ops = |f: &SsaFunction, target: Target, compact_cold: bool| {
            let prog = LowProgram {
                atom_table: alloc::vec![
                    alloc::string::String::from("false"),
                    alloc::string::String::from("true"),
                    alloc::string::String::from("ok"),
                ],
                functions: alloc::vec![lower_function(f).unwrap()],
                exports: alloc::vec![],
                literals: alloc::vec![],
                on_load: alloc::vec![],
                records: alloc::vec![],
            };
            select_function(&prog, 0, target, &[], &[false], compact_cold).unwrap()
        };

        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            // Non-numeric immediates (atom and []) in `==` / `/=` must lower purely with zero BifCmp.
            for cmp in [CmpOp::Eq, CmpOp::Ne] {
                for rhs in [
                    SsaInstr::ConstAtom { dst: ValId(1), atom_id: 2 },
                    SsaInstr::ConstNil { dst: ValId(1) },
                ] {
                    let f = make_cmp_fn(cmp, rhs);
                    for compact_cold in [false, true] {
                        let m = select_ops(&f, target, compact_cold);
                        assert!(
                            !m.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })),
                            "{target:?} {cmp:?} compact={compact_cold}: non-numeric immediate must not call BifCmp"
                        );
                        assert!(
                            m.safepoints.is_empty(),
                            "{target:?} {cmp:?} compact={compact_cold}: non-numeric immediate must have zero safepoints"
                        );
                    }
                }
                // Small int in `==` / `/=` MUST keep the BifCmp slow path so `1 == 1.0` holds.
                let f_small = make_cmp_fn(cmp, SsaInstr::ConstSmall { dst: ValId(1), val: 1 });
                let m_small = select_ops(&f_small, target, false);
                assert!(
                    m_small.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })),
                    "{target:?} {cmp:?}: small int arithmetic equality must keep BifCmp slow path"
                );
            }

            // Dynamic `==` rejects any two distinct immediates via `(a & b & 3) == 3`.
            let m_dyn = select_ops(&dynamic_eq, target, false);
            assert!(
                m_dyn.ops.iter().any(|op| matches!(op, MachOp::AluRI { op: AluOp::And, imm: 3, .. })),
                "{target:?}: dynamic TermCmp::Arith must check primary immediate mask 3"
            );
            assert!(
                m_dyn.ops.iter().any(|op| matches!(op, MachOp::CmpRI { imm: 3, .. })),
                "{target:?}: dynamic TermCmp::Arith must compare immediate tag 3"
            );
        }
    }

    #[test]
    fn skipped_literal_definition_is_never_a_gc_root() {
        // `v1 = {plug_conn, sent}` is only compared with `=:=` after a call, so its load is
        // skipped (#610) and its location is never written. It is live across the call; the
        // call's safepoint must not root that location, which holds whatever an earlier frame
        // left there.
        use crate::lower_rt::lower_function;
        use crate::ssa::CallConv;
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            val_types: alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![
                    SsaInstr::ConstLiteral { dst: ValId(1), lit: 3 },
                    SsaInstr::CallDirect {
                        dsts: alloc::vec![ValId(2)],
                        callee: FuncId(0),
                        args: alloc::vec![ValId(0)],
                        exc: None,
                    },
                    SsaInstr::Prim {
                        dsts: alloc::vec![ValId(3)],
                        op: PrimOp::Cmp(CmpOp::EqExact),
                        args: alloc::vec![ValId(2), ValId(1)],
                        fail: None,
                    },
                ],
                term: SsaTerm::Return(alloc::vec![ValId(3)]),
            }],
        };
        let low = lower_function(&f).unwrap();
        assert!(
            low.safepoints.iter().any(|sp| sp.roots.iter().any(|&(v, _)| v == ValId(1))),
            "the literal must be live across the call for this test to mean anything"
        );
        let prog = LowProgram {
            atom_table: alloc::vec![
                alloc::string::String::from("false"),
                alloc::string::String::from("true"),
                alloc::string::String::from("plug_conn"),
                alloc::string::String::from("sent"),
            ],
            functions: alloc::vec![low],
            exports: alloc::vec![],
            literals: alloc::vec![
                LitNode::Atom(2),
                LitNode::Atom(3),
                LitNode::Small(1),
                LitNode::Tuple(alloc::vec![0, 1]),
            ],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            for compact_cold in [false, true] {
                let m = select_function(&prog, 0, target, &[], &[false], compact_cold).unwrap();
                assert!(
                    !m.ops.iter().any(|op| matches!(op, MachOp::LeaSym { sym: SymRef::Literal(_), .. })),
                    "{target:?} compact={compact_cold}: the literal load must be skipped"
                );
                // Only the literal is live across the call (`v0` is its argument, `v2` its result).
                let call_sp = m
                    .ops
                    .iter()
                    .find_map(|op| match op {
                        MachOp::CallFunc { safepoint, .. } => Some(*safepoint as usize),
                        _ => None,
                    })
                    .unwrap();
                let roots = &m.safepoints[call_sp].roots;
                assert!(
                    roots.iter().all(|r| r.loc_kind == GcLocKind::SavedCsrMask),
                    "{target:?} compact={compact_cold}: the skipped literal is rooted at the call: {roots:?}"
                );
            }
        }
    }

    #[test]
    fn const_immed_tuple_eq_inlines_exact_and_preserves_small_arith() {
        use crate::lower_rt::lower_function;
        use crate::ssa::CallConv;
        let make_fn = |cmp: CmpOp, lit_idx: u32, fused: bool| {
            let mut instrs = alloc::vec![
                SsaInstr::ConstLiteral { dst: ValId(1), lit: lit_idx },
                SsaInstr::Prim {
                    dsts: alloc::vec![ValId(2)],
                    op: PrimOp::Cmp(cmp),
                    args: alloc::vec![ValId(0), ValId(1)],
                    fail: None,
                },
            ];
            let (val_types, blocks) = if fused {
                (
                    alloc::vec![ValType::Term, ValType::Term, ValType::Bool, ValType::Term, ValType::Term],
                    alloc::vec![
                        SsaBlock {
                            id: BlockId(0),
                            params: alloc::vec![ValId(0)],
                            instrs,
                            term: SsaTerm::Branch {
                                cond: ValId(2),
                                then_bb: BlockId(1),
                                then_args: alloc::vec![],
                                else_bb: BlockId(2),
                                else_args: alloc::vec![],
                            },
                        },
                        SsaBlock {
                            id: BlockId(1),
                            params: alloc::vec![],
                            instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(3), atom_id: 1 }],
                            term: SsaTerm::Return(alloc::vec![ValId(3)]),
                        },
                        SsaBlock {
                            id: BlockId(2),
                            params: alloc::vec![],
                            instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(4), atom_id: 0 }],
                            term: SsaTerm::Return(alloc::vec![ValId(4)]),
                        },
                    ],
                )
            } else {
                instrs.push(SsaInstr::ConstAtom { dst: ValId(3), atom_id: 1 });
                (
                    alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
                    alloc::vec![SsaBlock {
                        id: BlockId(0),
                        params: alloc::vec![ValId(0)],
                        instrs,
                        term: SsaTerm::Return(alloc::vec![ValId(2)]),
                    }],
                )
            };
            SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 1,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: alloc::vec![ValType::Term],
                ret_types: alloc::vec![ValType::Term],
                val_types,
                blocks,
            }
        };

        // literals:
        //   0: Atom(2) (:plug_conn)
        //   1: Atom(3) (:sent)
        //   2: Small(1)
        //   3: Tuple([0, 1])  -> {:plug_conn, :sent}
        //   4: Tuple([0, 2])  -> {:plug_conn, 1}
        let literals = alloc::vec![
            LitNode::Atom(2),
            LitNode::Atom(3),
            LitNode::Small(1),
            LitNode::Tuple(alloc::vec![0, 1]),
            LitNode::Tuple(alloc::vec![0, 2]),
        ];

        let run_sel = |cmp: CmpOp, lit_idx: u32, fused: bool, target: Target, compact_cold: bool| {
            let f = make_fn(cmp, lit_idx, fused);
            let prog = LowProgram {
                atom_table: alloc::vec![
                    alloc::string::String::from("false"),
                    alloc::string::String::from("true"),
                    alloc::string::String::from("plug_conn"),
                    alloc::string::String::from("sent"),
                ],
                functions: alloc::vec![lower_function(&f).unwrap()],
                exports: alloc::vec![],
                literals: literals.clone(),
                on_load: alloc::vec![],
                records: alloc::vec![],
            };
            select_function(&prog, 0, target, &[], &[false], compact_cold).unwrap()
        };

        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            // {:plug_conn, :sent} inlines for both EqExact and Eq, fused and non-fused, hot and compact_cold.
            for cmp in [CmpOp::EqExact, CmpOp::Eq] {
                for fused in [true, false] {
                    for compact_cold in [false, true] {
                        let m = run_sel(cmp, 3, fused, target, compact_cold);
                        assert!(
                            !m.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })),
                            "{target:?} {cmp:?} fused={fused} compact={compact_cold}: atom-tuple must inline without BifCmp"
                        );
                        assert!(
                            !m.ops.iter().any(|op| matches!(op, MachOp::LeaSym { sym: SymRef::Literal(_), .. })),
                            "{target:?} {cmp:?} fused={fused} compact={compact_cold}: dead ConstLiteral load must be skipped"
                        );
                        assert!(
                            m.ops.iter().any(|op| matches!(op, MachOp::Load { off: 6, .. }))
                                && m.ops.iter().any(|op| matches!(op, MachOp::Load { off: 14, .. })),
                            "{target:?} {cmp:?} fused={fused}: expected inline tuple element loads at +6 and +14"
                        );
                    }
                }
            }

            // {:plug_conn, 1}: EqExact inlines, but Eq (`==`) MUST keep BifCmp so `{a, 1} == {a, 1.0}` holds.
            let m_exact = run_sel(CmpOp::EqExact, 4, true, target, false);
            assert!(
                !m_exact.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })),
                "{target:?}: small-tuple EqExact must inline"
            );
            assert!(
                !m_exact.ops.iter().any(|op| matches!(op, MachOp::LeaSym { sym: SymRef::Literal(_), .. })),
                "{target:?}: small-tuple EqExact must skip dead ConstLiteral load"
            );
            let m_arith = run_sel(CmpOp::Eq, 4, true, target, false);
            assert!(
                m_arith.ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })),
                "{target:?}: small-tuple Arith Eq must preserve BifCmp slow path"
            );
            assert!(
                m_arith.ops.iter().any(|op| matches!(op, MachOp::LeaSym { sym: SymRef::Literal(_), .. })),
                "{target:?}: small-tuple Arith Eq must keep ConstLiteral load for BifCmp"
            );

            // Regression: comparing ConstLiteral({:plug_conn, :sent}) against an immediate
            // ConstAtom takes the pure immediate word-compare path, so the ConstLiteral must
            // NOT be marked skip_def / phantom (both fused Bool and non-fused Term results).
            for cmp in [CmpOp::EqExact, CmpOp::Eq] {
                for fused in [true, false] {
                    let instrs = alloc::vec![
                        SsaInstr::ConstLiteral { dst: ValId(0), lit: 3 },
                        SsaInstr::ConstAtom { dst: ValId(1), atom_id: 2 },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(2)],
                            op: PrimOp::Cmp(cmp),
                            args: alloc::vec![ValId(0), ValId(1)],
                            fail: None,
                        },
                    ];
                    let (val_types, blocks) = if fused {
                        (
                            alloc::vec![ValType::Term, ValType::Term, ValType::Bool, ValType::Term, ValType::Term],
                            alloc::vec![
                                SsaBlock {
                                    id: BlockId(0),
                                    params: alloc::vec![],
                                    instrs,
                                    term: SsaTerm::Branch {
                                        cond: ValId(2),
                                        then_bb: BlockId(1),
                                        then_args: alloc::vec![],
                                        else_bb: BlockId(2),
                                        else_args: alloc::vec![],
                                    },
                                },
                                SsaBlock {
                                    id: BlockId(1),
                                    params: alloc::vec![],
                                    instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(3), atom_id: 1 }],
                                    term: SsaTerm::Return(alloc::vec![ValId(3)]),
                                },
                                SsaBlock {
                                    id: BlockId(2),
                                    params: alloc::vec![],
                                    instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(4), atom_id: 0 }],
                                    term: SsaTerm::Return(alloc::vec![ValId(4)]),
                                },
                            ],
                        )
                    } else {
                        (
                            alloc::vec![ValType::Term, ValType::Term, ValType::Term],
                            alloc::vec![SsaBlock {
                                id: BlockId(0),
                                params: alloc::vec![],
                                instrs,
                                term: SsaTerm::Return(alloc::vec![ValId(2)]),
                            }],
                        )
                    };
                    let f_lit_atom = SsaFunction {
                        id: FuncId(0),
                        mod_atom: 0,
                        fun_atom: 1,
                        arity: 0,
                        conv: CallConv::Boxed,
                        param_types: alloc::vec![],
                        ret_types: alloc::vec![ValType::Term],
                        val_types,
                        blocks,
                    };
                    let prog = LowProgram {
                        atom_table: alloc::vec![
                            alloc::string::String::from("false"),
                            alloc::string::String::from("true"),
                            alloc::string::String::from("plug_conn"),
                            alloc::string::String::from("sent"),
                        ],
                        functions: alloc::vec![lower_function(&f_lit_atom).unwrap()],
                        exports: alloc::vec![],
                        literals: literals.clone(),
                        on_load: alloc::vec![],
                        records: alloc::vec![],
                    };
                    let m_la = select_function(&prog, 0, target, &[], &[false], false).unwrap();
                    assert!(
                        m_la.ops.iter().any(|op| matches!(op, MachOp::LeaSym { sym: SymRef::Literal(3), .. })),
                        "{target:?} {cmp:?} fused={fused}: ConstLiteral vs ConstAtom must keep LeaSym(Literal(3))"
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod backend_predicate_tests {
    use super::*;
    use crate::abi_names::PRIM_BRANCH_ONLY;
    use crate::opt::regcheck;
    use crate::ssa::{BsKind, CallConv};
    use crate::witness::{FuncRegAllocWitness, PhysLoc};

    fn test_block(id: u32, params: Vec<ValId>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
        SsaBlock { id: BlockId(id), params, instrs, term }
    }

    fn test_func(val_types: Vec<ValType>, blocks: Vec<SsaBlock>) -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: alloc::vec![val_types[0]],
            ret_types: alloc::vec![val_types[0]],
            val_types,
            blocks,
        }
    }

    #[test]
    fn prim_call_nargs_sets_branch_only_for_four_ops_only() {
        let f = test_func(
            alloc::vec![ValType::Term; 3],
            alloc::vec![
                test_block(
                    0,
                    alloc::vec![ValId(0)],
                    alloc::vec![SsaInstr::RedsCheck { cost: 1 }],
                    SsaTerm::Jump { target: BlockId(1), args: alloc::vec![] },
                ),
                test_block(
                    1,
                    alloc::vec![],
                    alloc::vec![SsaInstr::Prim {
                        dsts: alloc::vec![ValId(1)],
                        op: PrimOp::GetException,
                        args: alloc::vec![],
                        fail: None,
                    }],
                    SsaTerm::Return(alloc::vec![ValId(1)]),
                ),
                test_block(
                    2,
                    alloc::vec![],
                    alloc::vec![SsaInstr::ConstNil { dst: ValId(2) }],
                    SsaTerm::Return(alloc::vec![ValId(2)]),
                ),
            ],
        );
        assert!(!prim_branch_only(&f, None));
        assert!(!prim_branch_only(&f, Some(BlockId(0))));
        assert!(!prim_branch_only(&f, Some(BlockId(1))));
        assert!(prim_branch_only(&f, Some(BlockId(2))));

        for op in [
            PrimOp::MapGetElements,
            PrimOp::BsStartMatch,
            PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 },
            PrimOp::BsSkip { kind: BsKind::Integer, unit: 1, flags: 0 },
        ] {
            assert_eq!(prim_call_nargs(&f, &op, 2, Some(BlockId(2))), 2 | PRIM_BRANCH_ONLY, "{op:?}");
            assert_eq!(prim_call_nargs(&f, &op, 2, Some(BlockId(0))), 2, "{op:?}");
            assert_eq!(prim_call_nargs(&f, &op, 2, None), 2, "{op:?}");
        }
        for op in [PrimOp::TestArity(1), PrimOp::FloatUnbox, PrimOp::MapPutExact] {
            assert_eq!(prim_call_nargs(&f, &op, 2, Some(BlockId(2))), 2, "{op:?}");
        }
    }

    #[test]
    fn instr_nothrow_local_matches_non_call_and_direct_call_uses_table() {
        let f = test_func(
            alloc::vec![ValType::Term; 3],
            alloc::vec![test_block(0, alloc::vec![ValId(0)], alloc::vec![], SsaTerm::Return(alloc::vec![ValId(0)]))],
        );
        let call = SsaInstr::CallDirect {
            dsts: alloc::vec![ValId(1)],
            callee: FuncId(0),
            args: alloc::vec![ValId(0)],
            exc: None,
        };
        assert!(!instr_nothrow_local(&f, &call));
        assert!(instr_nothrow(1, &[true], &f, &call));
        assert!(!instr_nothrow(1, &[false], &f, &call));

        let nil = SsaInstr::ConstNil { dst: ValId(2) };
        assert!(instr_nothrow_local(&f, &nil));
        assert_eq!(instr_nothrow(1, &[false], &f, &nil), instr_nothrow_local(&f, &nil));
    }

    #[test]
    fn can_elide_entry_reds_accepts_unit_leaf_and_rejects_back_edge_or_multi_cost() {
        let consts = [None, None];
        let unit_leaf = test_func(
            alloc::vec![ValType::Term; 2],
            alloc::vec![test_block(
                0,
                alloc::vec![ValId(0)],
                alloc::vec![SsaInstr::RedsCheck { cost: 1 }, SsaInstr::ConstNil { dst: ValId(1) }],
                SsaTerm::Return(alloc::vec![ValId(1)]),
            )],
        );
        assert!(can_elide_entry_reds(&unit_leaf, &consts));

        let self_loop = test_func(
            alloc::vec![ValType::Term; 2],
            alloc::vec![test_block(
                0,
                alloc::vec![ValId(0)],
                alloc::vec![SsaInstr::RedsCheck { cost: 1 }],
                SsaTerm::Jump { target: BlockId(0), args: alloc::vec![ValId(0)] },
            )],
        );
        assert!(!can_elide_entry_reds(&self_loop, &consts));

        let multi_cost = test_func(
            alloc::vec![ValType::Term; 2],
            alloc::vec![test_block(
                0,
                alloc::vec![ValId(0)],
                alloc::vec![SsaInstr::RedsCheck { cost: 2 }, SsaInstr::ConstNil { dst: ValId(1) }],
                SsaTerm::Return(alloc::vec![ValId(1)]),
            )],
        );
        assert!(!can_elide_entry_reds(&multi_cost, &consts));

        let unbounded_prim = test_func(
            alloc::vec![ValType::Term; 2],
            alloc::vec![test_block(
                0,
                alloc::vec![ValId(0)],
                alloc::vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::Prim {
                        dsts: alloc::vec![ValId(1)],
                        op: PrimOp::GetException,
                        args: alloc::vec![],
                        fail: None,
                    },
                ],
                SsaTerm::Return(alloc::vec![ValId(1)]),
            )],
        );
        assert!(!can_elide_entry_reds(&unbounded_prim, &consts));
    }

    #[test]
    fn regcheck_allocatable_matches_reg_info_and_keeps_f64_contracts() {
        let f_f64 = test_func(
            alloc::vec![ValType::Term, ValType::F64, ValType::Term],
            alloc::vec![test_block(
                0,
                alloc::vec![ValId(0)],
                alloc::vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstFloatBits { dst: ValId(1), bits: 0x3ff0000000000000 },
                    SsaInstr::Prim {
                        dsts: alloc::vec![ValId(2)],
                        op: PrimOp::FloatBox,
                        args: alloc::vec![ValId(1)],
                        fail: None,
                    },
                ],
                SsaTerm::Return(alloc::vec![ValId(2)]),
            )],
        );
        let lv = crate::lower_rt::compute_liveness(&f_f64);
        for t in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            assert_eq!(regcheck::allocatable(t, false), reg_info(t).alloc);
            assert_eq!(regcheck::allocatable(t, true), reg_info(t).falloc);
            for (r, rc_ok, mach_ok) in [(1u8, false, true), (32u8, true, true)] {
                let w = FuncRegAllocWitness {
                    func: FuncId(0),
                    frame_size: 0,
                    assignments: alloc::vec![
                        (ValId(0), PhysLoc::Reg(0)),
                        (ValId(1), PhysLoc::Reg(r)),
                        (ValId(2), PhysLoc::Reg(2)),
                    ],
                };
                assert_eq!(regcheck::validate_function(&f_f64, &w, t).is_ok(), rc_ok);
                assert_eq!(validate_regalloc(&f_f64, &lv, t, &w).is_ok(), mach_ok);
            }
        }
    }
}

#[cfg(test)]
mod entry_block_tests {
    use super::*;

    /// A block that tests its parameter for a float and goes to `then_bb` with it.
    fn tested(id: u32, v: u32, then_bb: u32, else_bb: u32) -> SsaBlock {
        SsaBlock {
            id: BlockId(id),
            params: alloc::vec![ValId(v)],
            instrs: alloc::vec![SsaInstr::Prim {
                dsts: alloc::vec![ValId(v + 1)],
                op: PrimOp::TypeTest(crate::ssa::TypeTest::Float),
                args: alloc::vec![ValId(v)],
                fail: None,
            }],
            term: SsaTerm::Branch {
                cond: ValId(v + 1),
                then_bb: BlockId(then_bb),
                then_args: alloc::vec![ValId(v)],
                else_bb: BlockId(else_bb),
                else_args: alloc::vec![],
            },
        }
    }

    fn leaf(id: u32, v: u32) -> SsaBlock {
        SsaBlock { id: BlockId(id), params: alloc::vec![ValId(v)], instrs: alloc::vec![], term: SsaTerm::Return(alloc::vec![ValId(v)]) }
    }

    /// The one edge into a block says what its parameter is, but not of the function's arguments.
    #[test]
    fn an_edge_says_nothing_of_a_call() {
        let blocks = [tested(0, 0, 1, 2), leaf(1, 4), leaf(2, 6)];
        assert!(is_known_float_here(&blocks, &[], &[0, 1, 1], &[usize::MAX, 0, 0], 1, 0, ValId(4)));
        let blocks = [leaf(0, 4), tested(1, 0, 0, 2), leaf(2, 6)];
        assert!(!is_known_float_here(&blocks, &[], &[1, 0, 1], &[1, usize::MAX, 1], 0, 0, ValId(4)));
    }
}
