//! `check_func_cert`: the small checker of the certified build (VERIFY-LINEAR-ROWS).
//!
//! The certificate is the Lean `MachRel.FuncCert` of one Mach function (`op_at`, `ret_op_at`,
//! `loc`, `loc_across`, one entry per FullSsa row of the function) plus the `rank` of `F0Rows`.
//! `fn`, `modAtom`, `base` and `entry` are not in it: they are the program's.
//!
//! `check_func_cert` reads only the certificate and the real program (`LowProgram`, the final
//! `PhysMachFunction`). Each check is a one-to-one mirror of a Lean definition, named after it:
//! `*RowOk` (`proofs/BeamcProofs/Sim/F0/*.lean`), `RowCert` / `EntryCert`
//! (`Sim/F0/HopRows.lean`), `TailRowCert` (`Sim/F0/TailDirectRow.lean`) and the decidable
//! fields of `Cert.WellFormed` (`Sim/F0/CertWF.lean`). Every existential of a `*RowOk` is
//! resolved here, never certified: by the next boundary (`op_at`) or as the maximal run of
//! moves up to the next non-move op. The unproved abstract interpreter `linear_check` only
//! produces certificates; the certified build accepts a function on this verdict alone.

// Aeneas-subset style: plain `%`, explicit comparisons, `if` inside `match` arms.
#![allow(clippy::manual_is_multiple_of, clippy::manual_range_contains, clippy::collapsible_match)]

use alloc::vec::Vec;

use crate::abi::{
    encode_atom, encode_small, CTX_OFF_STACK_LIMIT, CTX_OFF_X_EXTRA, CTX_OFF_X_REGS, CTX_X_EXTRA_COUNT,
    CTX_X_MAX_ARGS, CTX_X_REG_COUNT, TERM_NIL, TERM_THE_NON_VALUE,
};
use crate::abi_names::native_thunk::NativeThunk;
use crate::lower_rt::LowProgram;
use crate::mach::{AluOp, Cond, MachOp, PhysMachFunction, RtSym, SymRef, A64_CSR, X86_CSR};
use crate::ssa::{
    BlockId, CallConv, CmpOp, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, SwitchCase, SwitchKey, SwitchKind, ValId, ValType,
};
use crate::Target;

/// No boundary / no return point.
pub const NONE: u32 = u32::MAX;

/// `MachRel.VLoc`: `.at (.reg r)`, `.at (.slot off)`, `.imm w`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VLoc {
    Reg(u8),
    Slot(u32),
    Imm(u64),
}

/// One `(id, location)` pair of `FuncCert.loc` / `FuncCert.locAcross` at a row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocEntry {
    pub id: u32,
    pub loc: VLoc,
}

/// The certificate of FullSsa row `base + i` of the function (`i` its index in `rows`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowCert {
    /// `FuncCert.opAt`: the Mach op where the row's instance starts (`NONE`: none).
    pub op_at: u32,
    /// `FuncCert.retOpAt` (`NONE`). No form of the table has a return point yet: must be `NONE`.
    pub ret_op_at: u32,
    /// `FuncCert.loc`: ascending ids, one location each.
    pub loc: alloc::vec::Vec<LocEntry>,
    /// `FuncCert.locAcross`. Must be empty (no return point).
    pub loc_across: alloc::vec::Vec<LocEntry>,
    /// `F0Rows`' rank.
    pub rank: u32,
}

/// `MachRel.FuncCert` of one Mach function, by FullSsa row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncCert {
    pub rows: alloc::vec::Vec<RowCert>,
}

/// Why a certificate is rejected (fail closed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CertReject {
    /// A reason code: `why_text(why)`.
    pub why: u16,
    pub row: u32,
}

/// The text of reason code `why`, the reason a row or a certificate is rejected (1-based;
/// `"unknown"` outside its codes). Codes keep the checker free of `&'static str` (Aeneas
/// cannot carry `'static` loans through it); the text is a `match`, not an indexed constant
/// array, which Aeneas does not translate. The cut route's own codes (102 to 115,
/// `check_func_struct`) have no text here: that route answers `CUT_STRUCT` only.
pub fn why_text(why: u16) -> &'static str {
    match why {
        1 => "not a silent row",
        2 => "constant row not typed",
        3 => "silent row with code",
        4 => "silent row: rank does not decrease",
        5 => "silent row without a next row",
        6 => "silent row locations",
        7 => "reds_check: rank does not decrease",
        8 => "reds_check with its decrement",
        9 => "elided reds_check",
        10 => "jump to no block",
        11 => "jump parameters",
        12 => "jump argument type",
        13 => "jump target without a boundary",
        14 => "jump edge ops",
        15 => "jump moves",
        16 => "empty jump: rank does not decrease",
        17 => "jump target row",
        18 => "jump locations",
        19 => "return of other than one term",
        20 => "returned value without a location",
        21 => "return frame exit",
        22 => "return template",
        23 => "raise class",
        24 => "raise reason / frame",
        25 => "raise helper call",
        26 => "raise frame exit",
        27 => "raise reason without a location",
        28 => "raise template",
        29 => "tail_mfa: not an F0 builtin",
        30 => "tail_mfa: not packable",
        31 => "tail_mfa call",
        32 => "tail_mfa frame exit",
        33 => "tail_mfa template",
        34 => "tail_direct: no such function",
        35 => "tail_direct: callee",
        36 => "tail_direct: self tail call",
        37 => "tail_direct: arguments",
        38 => "tail_direct: argument type",
        39 => "tail_direct frame exit",
        40 => "tail_direct template",
        41 => "no certificate row",
        42 => "row without a boundary",
        43 => "return point in a table without calls",
        44 => "location",
        45 => "instruction row without a next row",
        46 => "flowInstr",
        47 => "usesTerm",
        48 => "jump target",
        49 => "flowEdge",
        50 => "terminator outside the table",
        51 => "no such function",
        52 => "function header",
        53 => "certificate rows",
        54 => "labels",
        55 => "parity",
        56 => "entry",
        57 => "frame fits",
        58 => "ops fit",
        59 => "module",
        60 => "rows fit",
        61 => "frame depth",
        62 => "pinned dst",
        63 => "jump distance",
        64 => "parameters",
        65 => "csr mask",
        66 => "register class",
        67 => "entry params",
        68 => "export arity",
        69 => "literal address",
        70 => "roots in frame",
        71 => "saved csr mask root",
        72 => "make_fun: closure shape",
        73 => "make_fun call",
        74 => "make_fun locations across the call",
        75 => "tail_fun call",
        76 => "tail_fun frame exit",
        77 => "tail_fun template",
        78 => "const_lit: not a pointer literal",
        79 => "const_lit template",
        80 => "const_lit locations",
        81 => "const_lit: a map of more than 32 keys reachable from the literal",
        82 => "const_lit: an exported fun reachable from the literal",
        83 => "const_lit: a native record reachable from the literal",
        84 => "tail_bif_direct: not an admitted builtin named by its first atom",
        85 => "tail_bif_direct: arguments beyond the C argument registers",
        86 => "tail_bif_direct: call",
        87 => "tail_bif_direct frame exit",
        88 => "tail_bif_direct template",
        89 => "const_lit: a map reachable from the literal whose keys are not checked to be in beamrt's order",
        90 => "cons_get: not moves then a load of the list's cell word",
        91 => "cons_get: a location after the load",
        92 => "switch: not an exact switch on a term with a case",
        93 => "switch: not moves then a comparison of the selector",
        94 => "switch: a case's integer key that is not a small one",
        95 => "switch: not the comparison and branch of the next case",
        96 => "branch: a condition that is not its block's last comparison, or a row with code",
        97 => "compare and branch: not a comparison of a term with an immediate",
        98 => "compare and branch: not moves then the comparison of the term with the immediate and its branch",
        _ => "unknown",
    }
}

// ---------------------------------------------------------------------------------------------
// `Arch` (`Sim/MachEv.lean`, `Arch.x86` / `Arch.a64`).
// ---------------------------------------------------------------------------------------------

/// The fields of the Lean `Arch` the rows read.
#[derive(Debug, Clone)]
pub struct ArchC {
    pub sp: u8,
    pub ret: u8,
    pub ctx: u8,
    pub heap: u8,
    /// `raReg` (`NO_REG`: none).
    pub ra: u8,
    pub ra_push: u32,
    /// `lr.isSome`.
    pub lr: bool,
    pub c_args: alloc::vec::Vec<u8>,
    pub csrs: alloc::vec::Vec<u8>,
}

const NO_REG: u8 = u8::MAX;
const X86_CARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];
const X86_CSRS: [u8; 3] = [3, 5, 12];
const A64_CARGS: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
const A64_CSRS: [u8; 7] = [19, 20, 21, 22, 23, 24, 25];
// The checker's copies of the CSR lists are `mach.rs`'s (`csr_regs`, `csr_index`: a `PhysReg`
// root's number is an index into them), element for element.
const _: () = assert!(
    X86_CSRS.len() == X86_CSR.len()
        && X86_CSRS[0] == X86_CSR[0]
        && X86_CSRS[1] == X86_CSR[1]
        && X86_CSRS[2] == X86_CSR[2]
);
const _: () = assert!(
    A64_CSRS.len() == A64_CSR.len()
        && A64_CSRS[0] == A64_CSR[0]
        && A64_CSRS[1] == A64_CSR[1]
        && A64_CSRS[2] == A64_CSR[2]
        && A64_CSRS[3] == A64_CSR[3]
        && A64_CSRS[4] == A64_CSR[4]
        && A64_CSRS[5] == A64_CSR[5]
        && A64_CSRS[6] == A64_CSR[6]
);

/// The headline's target (`CertifiedRun … .LinuxX86_64`): Linux x86-64.
#[allow(clippy::match_like_matches_macro)] // An explicit `match` (no macro) for the extraction.
pub fn is_x86_64(t: Target) -> bool {
    match t {
        Target::LinuxX86_64 => true,
        _ => false,
    }
}

pub fn arch_of(t: Target) -> ArchC {
    match t {
        Target::LinuxX86_64 => ArchC {
            sp: 4,
            ret: 0,
            ctx: 15,
            heap: 13,
            ra: NO_REG,
            ra_push: 8,
            lr: false,
            c_args: X86_CARGS.to_vec(),
            csrs: X86_CSRS.to_vec(),
        },
        Target::LinuxAArch64 | Target::MacOSAArch64 => ArchC {
            sp: 31,
            ret: 0,
            ctx: 28,
            heap: 26,
            ra: 30,
            ra_push: 0,
            lr: true,
            c_args: A64_CARGS.to_vec(),
            csrs: A64_CSRS.to_vec(),
        },
    }
}

/// `abi.stackGuard` (`abiReal`, `AbiWitness.lean`): the frame a leaf may use without a stack
/// probe. beamrt keeps `stack_limit >= stack_lo + 20480` and puts `ctx.x_extra` (1920 bytes) at
/// `stack_lo`; the entry return address and one runtime-call return address (8 bytes each) also
/// sit below the limit: 20480 - 1920 - 8 - 8 (asserted in `beamrt::exports`).
pub const STACK_GUARD: u64 = 18544;

/// `pinned arch` (`Moves.lean`): SP, `ctx`, the heap top, the return-address register.
fn pinned(a: &ArchC, r: u8) -> bool {
    r == a.sp || r == a.ctx || r == a.heap || (a.ra != NO_REG && r == a.ra)
}

fn is_gpr(r: u8) -> bool {
    r < 32
}

fn contains_u8(rs: &[u8], r: u8) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < rs.len() {
        if rs[i] == r {
            found = true;
        }
        i += 1;
    }
    found
}

/// An index of `r` in `rs` (the CSR lists hold distinct registers).
fn index_u8(rs: &[u8], r: u8) -> Option<u64> {
    let mut i = 0;
    let mut found = None;
    while i < rs.len() {
        if rs[i] == r {
            found = Some(i as u64);
        }
        i += 1;
    }
    found
}

/// `(prog.saved arch g).length`: the CSRs the mask selects.
fn nsaved(a: &ArchC, mask: u8) -> u64 {
    let mut i = 0;
    let mut n = 0u64;
    while i < a.csrs.len() && i < 8 {
        if (mask >> i) & 1 == 1 {
            n += 1;
        }
        i += 1;
    }
    n
}

/// `saveBytes arch prog g`.
fn save_bytes(a: &ArchC, mf: &PhysMachFunction) -> u64 {
    let lr = if a.lr { 1 } else { 0 };
    8 * (nsaved(a, mf.saved_csr_mask) + lr)
}

// ---------------------------------------------------------------------------------------------
// `Src`, `back`, `movesSrc` (`Moves.lean`).
// ---------------------------------------------------------------------------------------------

/// `Src`: where a word came from at the start of a run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Src {
    Reg(u8),
    Slot(u64),
    Ctxw(u64),
    /// The word at byte offset `o` of the `x_extra` buffer (`x[16 + o / 8]`), a region apart
    /// from the frame and from `ctx`.
    Xw(u64),
    Imm(u64),
    None,
}

/// `Src.ofVLoc`.
pub fn src_of_vloc(l: VLoc) -> Src {
    match l {
        VLoc::Reg(r) => Src::Reg(r),
        VLoc::Slot(o) => Src::Slot(o as u64),
        VLoc::Imm(w) => Src::Imm(w),
    }
}

/// `off.bv.signExtend 64`.
fn sext(off: i32) -> u64 {
    off as i64 as u64
}

/// `apart o o'`: the words at `o` and `o'` do not overlap (as naturals).
fn apart(o: u64, o2: u64) -> bool {
    (o <= u64::MAX - 8 && o + 8 <= o2) || (o2 <= u64::MAX - 8 && o2 + 8 <= o)
}

/// `XeOff o`: `o` is the byte offset of an `x_extra` word.
fn xe_off(o: u64) -> bool {
    o % 8 == 0 && o / 8 < CTX_X_EXTRA_COUNT as u64
}

/// `argSrc arch j`: where argument `j` of a boxed call is passed (`mach.rs` `arg_loc`): an
/// argument register, then the 16 `ctx` x registers, then `x_extra`.
pub fn arg_src(a: &ArchC, j: usize) -> Src {
    let n = a.c_args.len();
    if j < n {
        Src::Reg(a.c_args[j])
    } else {
        x_src(j - n)
    }
}

/// `xSrc j`: x register `j` (`ctx` x register below 16, else `x_extra[j - 16]`).
pub fn x_src(j: usize) -> Src {
    if j < CTX_X_REG_COUNT {
        Src::Ctxw((CTX_OFF_X_REGS as u64) + 8 * (j as u64))
    } else if j < CTX_X_MAX_ARGS {
        Src::Xw(8 * ((j - CTX_X_REG_COUNT) as u64))
    } else {
        Src::None
    }
}

/// `back arch op l`: the source, before `op`, of location `l` after it. A `Load` / `Store` off
/// `SP` is a frame slot, off `ctx` a `ctx` word, and off any other base an `x_extra` word
/// (`MovesOk` admits such a base only right after it is loaded from `ctx.x_extra`).
pub fn back(a: &ArchC, op: &MachOp, l: Src) -> Src {
    match (op, l) {
        (MachOp::MovRR { dst, src }, Src::Reg(r)) => {
            if *dst == r {
                Src::Reg(*src)
            } else {
                Src::Reg(r)
            }
        }
        (MachOp::MovRI { dst, imm }, Src::Reg(r)) => {
            if *dst == r {
                Src::Imm(*imm)
            } else {
                Src::Reg(r)
            }
        }
        (MachOp::Load { dst, base, off }, Src::Reg(r)) => {
            if *dst == r {
                if *base == a.sp {
                    Src::Slot(sext(*off))
                } else if *base == a.ctx {
                    Src::Ctxw(sext(*off))
                } else {
                    Src::Xw(sext(*off))
                }
            } else {
                Src::Reg(r)
            }
        }
        (MachOp::Store { src, base, off }, Src::Slot(o)) => {
            if *base == a.sp {
                if o == sext(*off) {
                    Src::Reg(*src)
                } else if apart(o, sext(*off)) {
                    Src::Slot(o)
                } else {
                    Src::None
                }
            } else {
                Src::Slot(o)
            }
        }
        (MachOp::Store { src, base, off }, Src::Ctxw(o)) => {
            if *base != a.ctx {
                Src::Ctxw(o)
            } else if o == sext(*off) {
                Src::Reg(*src)
            } else if apart(o, sext(*off)) {
                Src::Ctxw(o)
            } else {
                Src::None
            }
        }
        (MachOp::Store { src, base, off }, Src::Xw(o)) => {
            if *base == a.sp || *base == a.ctx {
                Src::Xw(o)
            } else if o == sext(*off) {
                Src::Reg(*src)
            } else if apart(o, sext(*off)) {
                Src::Xw(o)
            } else {
                Src::None
            }
        }
        _ => l,
    }
}

/// `movesSrc arch ops[from..to] l` (`foldr back`: the last move first).
pub fn moves_src(a: &ArchC, ops: &[MachOp], from: usize, to: usize, l: Src) -> Src {
    let mut s = l;
    let mut i = to;
    while i > from {
        i -= 1;
        s = back(a, &ops[i], s);
    }
    s
}

/// A move op (`MovRR` / `MovRI` / `Load` / `Store`), whatever its operands.
fn is_move(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::MovRR { .. } | MachOp::MovRI { .. } | MachOp::Load { .. } | MachOp::Store { .. }
    )
}

/// The end of the maximal run of moves from op `k`.
pub fn moves_end(ops: &[MachOp], k: usize) -> usize {
    let mut i = k;
    let mut run = true;
    while i < ops.len() && run {
        if is_move(&ops[i]) {
            i += 1;
        } else {
            run = false;
        }
    }
    i
}

/// The function-level facts a check reads.
pub struct Fx {
    pub a: ArchC,
    pub f: SsaFunction,
    pub mf: PhysMachFunction,
    pub frame: u64,
    pub save: u64,
    /// The op index of each label (`NONE`: unbound).
    pub label_at: alloc::vec::Vec<u32>,
    /// The first row of each block (relative to `base`): `blockPc f base b - base`.
    pub block_row: alloc::vec::Vec<u32>,
    pub cert: FuncCert,
}

/// `SlotIn`: the 8 bytes at `o` lie below the save area of a frame of `frame` bytes. The sum is
/// guarded, so an offset near `u64::MAX` (a negative `i32` slot, sign-extended) cannot wrap
/// around into range.
fn slot_in_frame(frame: u64, save: u64, o: u64) -> bool {
    frame < (1u64 << 31) && o <= u64::MAX - 8 - save && o + 8 + save <= frame
}

/// `Prog.FrameFits` at one function: no frame, or one that holds the save area and fits in 31 bits.
fn frame_fits(frame: u64, save: u64) -> bool {
    frame == 0 || (save <= frame && frame < (1u64 << 31))
}

impl Fx {
    /// `SlotIn arch prog g o`.
    fn slot_in(&self, o: u64) -> bool {
        slot_in_frame(self.frame, self.save, o)
    }

    /// `XOff abi o`: `o` is the `ctx` offset of an x register.
    fn x_off(&self, o: u64) -> bool {
        let base = CTX_OFF_X_REGS as u64;
        o >= base && (o - base) % 8 == 0 && (o - base) / 8 < CTX_X_REG_COUNT as u64
    }

    /// `SrcOk arch abi prog g`.
    fn src_ok(&self, s: Src) -> bool {
        match s {
            Src::Slot(o) => self.slot_in(o),
            Src::Ctxw(o) => self.x_off(o),
            Src::Xw(o) => xe_off(o),
            _ => true,
        }
    }

    /// `AddrOk arch abi prog g b off`.
    fn addr_ok(&self, b: u8, off: i32) -> bool {
        (b == self.a.sp && self.slot_in(sext(off))) || (b == self.a.ctx && self.x_off(sext(off)))
    }

    /// `MoveOk arch abi prog g op`.
    fn move_ok(&self, op: &MachOp) -> bool {
        match op {
            MachOp::MovRR { dst, src } => is_gpr(*dst) && is_gpr(*src) && !pinned(&self.a, *dst),
            MachOp::MovRI { dst, .. } => is_gpr(*dst) && !pinned(&self.a, *dst),
            MachOp::Load { dst, base, off } => {
                is_gpr(*dst) && is_gpr(*base) && !pinned(&self.a, *dst) && self.addr_ok(*base, *off)
            }
            MachOp::Store { src, base, off } => is_gpr(*src) && is_gpr(*base) && self.addr_ok(*base, *off),
            _ => false,
        }
    }

    /// `XPtrLoad arch op d`: `op` loads the `x_extra` pointer from `ctx` into GPR `d`.
    fn xptr_load(&self, op: &MachOp) -> Option<u8> {
        match op {
            MachOp::Load { dst, base, off } => {
                if *base == self.a.ctx && *off == CTX_OFF_X_EXTRA && is_gpr(*dst) && !pinned(&self.a, *dst) {
                    Some(*dst)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// `XeAccess arch op b`: `op` moves an `x_extra` word through base GPR `b` (neither `SP`
    /// nor `ctx`).
    fn xe_access(&self, op: &MachOp) -> Option<u8> {
        let (b, off, ok) = match op {
            MachOp::Load { dst, base, off } => (*base, *off, is_gpr(*dst) && !pinned(&self.a, *dst)),
            MachOp::Store { src, base, off } => (*base, *off, is_gpr(*src)),
            _ => return None,
        };
        if ok && is_gpr(b) && b != self.a.sp && b != self.a.ctx && xe_off(sext(off)) {
            Some(b)
        } else {
            None
        }
    }

    /// `MovesOk`: every op of `ops[from..to]` is a `MoveOk` move, a load of the `x_extra`
    /// pointer, or an `x_extra` access through the register the op right before it (in the
    /// run) loaded that pointer into.
    fn moves_ok(&self, from: usize, to: usize) -> bool {
        let mut i = from;
        let mut ok = to <= self.mf.ops.len();
        while ok && i < to {
            let op = &self.mf.ops[i];
            let xe = match self.xe_access(op) {
                Some(b) => i > from && self.xptr_load(&self.mf.ops[i - 1]) == Some(b),
                None => false,
            };
            if !(self.move_ok(op) || self.xptr_load(op).is_some() || xe) {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    fn msrc(&self, from: usize, to: usize, l: Src) -> Src {
        moves_src(&self.a, &self.mf.ops, from, to, l)
    }

    /// `LabelAt ops l k`.
    fn label_at_is(&self, l: u32, k: usize) -> bool {
        (l as usize) < self.label_at.len() && self.label_at[l as usize] as usize == k
            && self.label_at[l as usize] != NONE
    }

    /// The op of a label (`NONE`: unbound).
    fn label_pos(&self, l: u32) -> u32 {
        if (l as usize) < self.label_at.len() {
            self.label_at[l as usize]
        } else {
            NONE
        }
    }

    fn op(&self, k: usize) -> Option<MachOp> {
        if k < self.mf.ops.len() {
            Some(self.mf.ops[k].clone())
        } else {
            None
        }
    }

    /// `ExitOps prog g ops p k`: the `k`, if any.
    fn exit_ops(&self, p: usize) -> Option<usize> {
        if self.frame == 0 {
            Some(p)
        } else {
            match self.op(p) {
                Some(MachOp::FrameExit { frame }) => {
                    if frame as u64 == self.frame {
                        Some(p + 1)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
    }

    fn row(&self, i: usize) -> Option<RowCert> {
        if i < self.cert.rows.len() {
            Some(self.cert.rows[i].clone())
        } else {
            None
        }
    }

    /// `fc.opAt pc` (`NONE`: none).
    fn op_at(&self, i: usize) -> u32 {
        match self.row(i) {
            Some(r) => r.op_at,
            None => NONE,
        }
    }

    fn rank(&self, i: usize) -> u32 {
        match self.row(i) {
            Some(r) => r.rank,
            None => 0,
        }
    }

    /// `fc.loc pc id`.
    fn loc(&self, i: usize, id: u32) -> Option<VLoc> {
        match self.row(i) {
            Some(r) => find_loc(&r.loc, id),
            None => None,
        }
    }

    /// `SsaSym.TyIs fc.fn id ty`.
    fn ty_is(&self, id: ValId, ty: ValType) -> bool {
        (id.0 as usize) < self.f.val_types.len() && self.f.val_types[id.0 as usize] == ty
    }
}

/// The location of `id` in an ascending list (`None`: absent).
pub fn find_loc(ls: &[LocEntry], id: u32) -> Option<VLoc> {
    let mut lo = 0usize;
    let mut hi = ls.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ls[mid].id < id {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < ls.len() && ls[lo].id == id {
        Some(ls[lo].loc)
    } else {
        None
    }
}

fn ty_of(f: &SsaFunction, id: ValId) -> Option<ValType> {
    if (id.0 as usize) < f.val_types.len() {
        Some(f.val_types[id.0 as usize])
    } else {
        None
    }
}

/// Every parameter of the entry block is a `Term` (reason 67); `f` has a block.
fn entry_params_term(f: &SsaFunction) -> bool {
    let entry = &f.blocks[0].params;
    let mut ok = true;
    let mut j = 0;
    while ok && j < entry.len() {
        if !matches!(ty_of(f, entry[j]), Some(ValType::Term)) {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// Every export `(m, f, a, fid)` of `prog` with `fid` this function's id has `a` its entry block's
/// parameter count (reason 68); `f` has a block.
fn export_arities_ok(prog: &LowProgram, f: &SsaFunction) -> bool {
    let n = f.blocks[0].params.len();
    let mut ok = true;
    let mut e = 0;
    while ok && e < prog.exports.len() {
        let (_, _, a, fid) = prog.exports[e];
        if fid.0 == f.id.0 && a as usize != n {
            ok = false;
        }
        e += 1;
    }
    ok
}

/// No op of `mf` is `LeaSym _ (Literal _)` (reason 69). Shared with Route B
/// (`certcheck_mach::check_function_cut`, `CUT_LITERAL_LEA`): neither route models the image's
/// data relocation for a literal-pool address yet (ISA-DATA-RELOC).
pub fn no_literal_lea(mf: &PhysMachFunction) -> bool {
    let mut ok = true;
    let mut k = 0;
    while ok && k < mf.ops.len() {
        if matches!(mf.ops[k], MachOp::LeaSym { sym: SymRef::Literal(_), .. }) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Push the literal whose address `op` takes (`LeaSym _ (Literal n)`), if it takes one.
fn push_literal_lea(op: &MachOp, out: &mut Vec<u32>) {
    if let MachOp::LeaSym { sym: SymRef::Literal(n), .. } = op {
        out.push(*n);
    }
}

/// The literals whose address `mf` takes, one entry per `LeaSym _ (Literal n)`: each has a symbol
/// in the image (`encode::emit_data_tables` defines `beamc_lit_n` for these only). Route B's
/// `certcheck_mach::lit_leaves_ok` reads it.
pub fn literal_leas(mf: &PhysMachFunction) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < mf.ops.len() {
        push_literal_lea(&mf.ops[k], &mut out);
        k += 1;
    }
    out
}

/// Reason 69 on `target`: on x86-64 (the headline's target) a literal-pool address is admitted
/// when its literal is a pointer literal of the kinds the value proof covers (`lit_admitted`, the
/// check its row `lit_row` makes too; per op, so the headline reads it of every `LeaSym` of a
/// literal); elsewhere none is (`no_literal_lea`).
pub fn literal_lea_ok(prog: &LowProgram, target: Target, mf: &PhysMachFunction) -> bool {
    let x86 = is_x86_64(target);
    let mut ok = true;
    let mut k = 0;
    while ok && k < mf.ops.len() {
        ok = literal_op_ok(prog, x86, &mf.ops[k]);
        k += 1;
    }
    ok
}

/// One op of `literal_lea_ok`.
fn literal_op_ok(prog: &LowProgram, x86: bool, op: &MachOp) -> bool {
    match op {
        MachOp::LeaSym { sym: SymRef::Literal(n), .. } => {
            if x86 {
                lit_admitted(&prog.literals, &prog.atom_table, *n) == 0
            } else {
                false
            }
        }
        _ => true,
    }
}

fn contains_val(vs: &[ValId], v: u32) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < vs.len() {
        if vs[i].0 == v {
            found = true;
        }
        i += 1;
    }
    found
}

/// The position of `v` in `vs` (`NONE`: absent).
fn index_of(vs: &[ValId], v: u32) -> u32 {
    let mut i = 0;
    let mut at = NONE;
    while i < vs.len() {
        if vs[i].0 == v && at == NONE {
            at = i as u32;
        }
        i += 1;
    }
    at
}

fn nodup(vs: &[ValId]) -> bool {
    let mut i = 0;
    let mut ok = true;
    while i < vs.len() {
        let mut j = i + 1;
        while j < vs.len() {
            if vs[i].0 == vs[j].0 {
                ok = false;
            }
            j += 1;
        }
        i += 1;
    }
    ok
}

/// `LocOk arch prog g l` (`CertWF.lean`).
fn loc_ok(fx: &Fx, l: VLoc) -> bool {
    match l {
        VLoc::Slot(off) => {
            let o = off as u64;
            o % 8 == 0 && fx.slot_in(o)
        }
        VLoc::Reg(r) => {
            r != fx.a.sp && r != fx.a.ctx && r != fx.a.heap && (fx.a.ra == NO_REG || fx.a.ra != r)
        }
        VLoc::Imm(_) => true,
    }
}

/// `MovesLocs arch abi prog g fc pc pc' moves avoid` with `avoid r = (r = avoid)`
/// (`NO_REG`: avoid nothing).
fn moves_locs(fx: &Fx, i: usize, i2: usize, from: usize, to: usize, avoid: u8) -> bool {
    let r2 = match fx.row(i2) {
        Some(r) => r,
        None => return false,
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        let e = r2.loc[j];
        let s = src_of_vloc(e.loc);
        let avoid_ok = match s {
            Src::Reg(r) => avoid == NO_REG || r != avoid,
            _ => true,
        };
        let src = fx.msrc(from, to, s);
        let here = match fx.loc(i, e.id) {
            Some(l) => src == src_of_vloc(l),
            None => false,
        };
        if !(fx.src_ok(s) && avoid_ok && here) {
            ok = false;
        }
        j += 1;
    }
    ok
}

// ---------------------------------------------------------------------------------------------
// The rows.
// ---------------------------------------------------------------------------------------------

/// `ImmFor fc.fn ins w` (`Silent.lean`).
fn imm_for(f: &SsaFunction, ins: &SsaInstr, w: u64) -> bool {
    match ins {
        SsaInstr::ConstSmall { dst, val } => {
            let as_term = match encode_small(*val) {
                Some(e) => ty_of(f, *dst) == Some(ValType::Term) && w == e,
                None => false,
            };
            as_term || (ty_of(f, *dst) == Some(ValType::I64) && w == *val as u64)
        }
        SsaInstr::ConstAtom { atom_id, .. } => w == encode_atom(*atom_id),
        SsaInstr::ConstNil { .. } => w == TERM_NIL,
        _ => false,
    }
}

/// `SsaSym.RowTyped sigs fc.fn ins` for the constant rows.
fn const_typed(f: &SsaFunction, ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::ConstSmall { dst, .. } => {
            let t = ty_of(f, *dst);
            t == Some(ValType::Term) || t == Some(ValType::I64)
        }
        SsaInstr::ConstAtom { dst, .. } | SsaInstr::ConstNil { dst } => {
            ty_of(f, *dst) == Some(ValType::Term)
        }
        _ => false,
    }
}

fn const_dst(ins: &SsaInstr) -> Option<ValId> {
    match ins {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst } => Some(*dst),
        _ => None,
    }
}

/// `SilentRowOk fc pc ins` and the rank (rows `line` / `const` of `RowCert`).
fn silent_row(fx: &Fx, i: usize, ins: &SsaInstr) -> Result<(), u16> {
    let dst = const_dst(ins);
    let is_line = matches!(ins, SsaInstr::Line { .. });
    if !is_line && dst.is_none() {
        return Err(1);
    }
    if !is_line && !const_typed(&fx.f, ins) {
        return Err(2);
    }
    if fx.op_at(i + 1) != fx.op_at(i) {
        return Err(3);
    }
    if fx.rank(i + 1) >= fx.rank(i) {
        return Err(4);
    }
    let r2 = match fx.row(i + 1) {
        Some(r) => r,
        None => return Err(5),
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        let e = r2.loc[j];
        let is_dst = match dst {
            Some(d) => d.0 == e.id,
            None => false,
        };
        if is_dst {
            // `imm`: the constant is `ENC c`, materialised at its uses.
            match e.loc {
                VLoc::Imm(w) => {
                    if !imm_for(&fx.f, ins, w) {
                        ok = false;
                    }
                }
                _ => ok = false,
            }
        } else if fx.loc(i, e.id) != Some(e.loc) {
            // `keep`.
            ok = false;
        }
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(6)
    }
}

/// `x` is a multiple of `align`.
fn aligned(x: u32, align: u32) -> bool {
    x % align == 0
}

/// `CallCert arch prog tbl g pc c` for a callee that collects (every callee of the table).
/// `align` is `arch.callAlign c`: 8 for the x86-64 runtime symbols a frameless function may call
/// (`Yield`, `Raise`), else 16 (a thunk call; every AArch64 call).
fn call_cert(fx: &Fx, k: usize, align: u32) -> bool {
    // `aligned` is a call, not an inline `%`/`==`: inline, Aeneas puts the Prop `i = 0` in
    // the tuple it threads through the `||`, which Lean cannot read as a `Bool`.
    let frameless_ok = fx.frame != 0 || aligned(fx.a.ra_push, align);
    frameless_ok && roots_after(fx, k + 1).is_some()
}

/// `arch.callAlign (.rt _)` for `Yield` and `Raise`: 8 on x86-64 (`ra_push` 8), 16 on AArch64.
fn rt_align(a: &ArchC) -> u32 {
    if a.ra_push == 8 {
        8
    } else {
        16
    }
}

/// `prog.stackRoots g k` (`rootsAt`): the roots of the safepoint of the call at op `k - 1`.
/// Returns the safepoint's index; none for a call that names no safepoint (`NO_SAFEPOINT`:
/// `op_safepoint` emits no StackMap row for it).
fn roots_after(fx: &Fx, k: usize) -> Option<usize> {
    if k == 0 {
        return None;
    }
    let sp = match fx.op(k - 1) {
        Some(MachOp::CallFunc { safepoint, .. }) => safepoint,
        Some(MachOp::CallRt { safepoint, .. }) => safepoint,
        _ => return None,
    };
    if sp != crate::mach::NO_SAFEPOINT && (sp as usize) < fx.mf.safepoints.len() {
        Some(sp as usize)
    } else {
        None
    }
}

/// `RootsInFrame arch prog g`: every frame-slot root of every call's StackMap row lies in the
/// slot area.
fn roots_in_frame(fx: &Fx) -> bool {
    let mut s = 0;
    let mut ok = true;
    while s < fx.mf.safepoints.len() {
        let rs = &fx.mf.safepoints[s].roots;
        let mut j = 0;
        while j < rs.len() {
            if rs[j].loc_kind == crate::abi::GcLocKind::StackSlot {
                let o = rs[j].reg_or_slot as i64;
                if o < 0 || (o as u64) + 8 + fx.save > fx.frame {
                    ok = false;
                }
            }
            j += 1;
        }
        s += 1;
    }
    ok
}

/// `SavedCsrMaskOk`: every StackMap row carries the function's saved-CSR mask exactly once when it
/// saves CSRs (the collector walks to the callers' CSR roots through it, `MachEv.frameLoc`), and
/// no mask otherwise; with a mask, every call naming a row is made with the frame up.
fn csr_mask_roots_ok(fx: &Fx) -> bool {
    let mask = fx.mf.saved_csr_mask;
    let mut s = 0;
    let mut ok = true;
    while s < fx.mf.safepoints.len() {
        let rs = &fx.mf.safepoints[s].roots;
        let mut n = 0;
        let mut j = 0;
        while j < rs.len() {
            if rs[j].loc_kind == crate::abi::GcLocKind::SavedCsrMask {
                if rs[j].reg_or_slot != mask as i16 || rs[j].root_kind != crate::abi::GcRootKind::TaggedTerm {
                    ok = false;
                }
                n += 1;
            }
            j += 1;
        }
        if n != if mask != 0 { 1 } else { 0 } {
            ok = false;
        }
        s += 1;
    }
    // The collector reads and writes the callers' CSRs in this frame's save slots at every row
    // carrying the mask (R-GC-CSR): each call naming a row runs with the frame up (`depth`),
    // never before its `FrameEnter` or after its `FrameExit`.
    if mask != 0 {
        let q = first_frame_enter(&fx.mf.ops);
        let kc = grow_label(fx);
        let mut k = 0;
        while k < fx.mf.ops.len() {
            let sp = match fx.mf.ops[k] {
                MachOp::CallFunc { safepoint, .. } => safepoint,
                MachOp::CallRt { safepoint, .. } => safepoint,
                MachOp::CallInd { safepoint, .. } => safepoint,
                _ => crate::mach::NO_SAFEPOINT,
            };
            if sp != crate::mach::NO_SAFEPOINT && !depth(fx, q, kc, k) {
                ok = false;
            }
            k += 1;
        }
    }
    ok
}

/// `FLoc ∈ row` for a StackMap row.
fn root_has(rs: &[crate::abi::StackMapRoot], slot: bool, n: u64) -> bool {
    let mut j = 0;
    let mut found = false;
    while j < rs.len() {
        let kind_ok = if slot {
            rs[j].loc_kind == crate::abi::GcLocKind::StackSlot
        } else {
            rs[j].loc_kind == crate::abi::GcLocKind::PhysReg
        };
        if kind_ok && rs[j].reg_or_slot >= 0 && rs[j].reg_or_slot as u64 == n {
            found = true;
        }
        j += 1;
    }
    found
}

/// An immediate word (`ImmStable`): a small integer, an atom, `[]` or `THE_NON_VALUE`.
fn imm_stable(w: u64) -> bool {
    w & 0x3 == 0x3
}

/// `CallSafe arch fc.fn row id c`.
fn call_safe(fx: &Fx, rs: &[crate::abi::StackMapRoot], id: u32, c: Src) -> bool {
    let term = fx.ty_is(ValId(id), ValType::Term);
    match c {
        Src::Imm(w) => !term || imm_stable(w),
        // A `PhysReg` root names a CSR by its index in the target's CSR list (`mach.rs`
        // `csr_index`, read by beamrt's GC as `csr_locs[idx]`), not by register number.
        Src::Reg(r) => match index_u8(&fx.a.csrs, r) {
            Some(i) => {
                let root = root_has(rs, false, i);
                if term {
                    root
                } else {
                    !root
                }
            }
            None => false,
        },
        Src::Slot(o) => {
            let root = root_has(rs, true, o);
            o % 8 == 0 && (if term { root } else { !root })
        }
        _ => false,
    }
}

/// `raFrame`: a call clobbers the AArch64 link register, so the function has a frame.
fn ra_frame(fx: &Fx) -> bool {
    fx.a.ra == NO_REG || fx.frame != 0
}

/// `RedsColdOk arch abi prog tbl g fc pc moves reds kc p` (`RedsCold.lean`).
fn reds_cold(fx: &Fx, i: usize, k: usize, mend: usize, reds: u8, kc: usize, p: usize) -> bool {
    let is_label = matches!(fx.op(kc), Some(MachOp::Label(_)));
    let c1 = kc + 1;
    let c1e = moves_end(&fx.mf.ops, c1);
    let call_ok = matches!(fx.op(c1e), Some(MachOp::CallRt { sym: RtSym::Yield, .. }));
    let c2 = c1e + 1;
    let c2e = moves_end(&fx.mf.ops, c2);
    let back_ok = match fx.op(c2e) {
        Some(MachOp::Jmp { label }) => fx.label_at_is(label, p),
        _ => false,
    };
    let rejoin_ok = matches!(fx.op(p), Some(MachOp::Label(_))) && fx.op_at(i + 1) == (p + 1) as u32;
    if !(is_label
        && fx.moves_ok(c1, c1e)
        && call_ok
        && fx.moves_ok(c2, c2e)
        && back_ok
        && rejoin_ok
        && call_cert(fx, c1e, rt_align(&fx.a))
        && roots_in_frame(fx)
        && ra_frame(fx))
    {
        return false;
    }
    let rs = match roots_after(fx, c1e + 1) {
        Some(sp) => &fx.mf.safepoints[sp].roots,
        None => return false,
    };
    let r2 = match fx.row(i + 1) {
        Some(r) => r,
        None => return false,
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        let e = r2.loc[j];
        let l2 = src_of_vloc(e.loc);
        let c = fx.msrc(c2, c2e, l2);
        let d = fx.msrc(c1, c1e, c);
        let not_reds = match d {
            Src::Reg(r) => r != reds,
            _ => true,
        };
        let here = match fx.loc(i, e.id) {
            Some(l) => fx.msrc(k, mend, d) == src_of_vloc(l),
            None => false,
        };
        if !(fx.src_ok(l2) && call_safe(fx, rs, e.id, c) && fx.src_ok(c) && fx.src_ok(d) && not_reds && here) {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// `RedsRowOk` (both shapes), `RedsColdOk` for the full one, and the rank.
fn reds_row(fx: &Fx, i: usize) -> Result<(), u16> {
    let k = fx.op_at(i) as usize;
    let next = fx.op_at(i + 1);
    if next == fx.op_at(i) && fx.rank(i + 1) >= fx.rank(i) {
        return Err(7);
    }
    let mend = moves_end(&fx.mf.ops, k);
    // The decrement and its cold path.
    if let (Some(MachOp::AluRI { op: AluOp::Sub, dst, imm: _ }), Some(MachOp::Jcc { cond: Cond::Le, label })) =
        (fx.op(mend), fx.op(mend + 1))
    {
        let reds = dst;
        let kc = fx.label_pos(label);
        let back_ok = matches!(fx.op(mend + 2), Some(MachOp::Label(_)));
        if is_gpr(reds)
            && !pinned(&fx.a, reds)
            && kc != NONE
            && back_ok
            && next == (mend + 3) as u32
            && fx.moves_ok(k, mend)
            && moves_locs(fx, i, i + 1, k, mend, reds)
            && reds_cold(fx, i, k, mend, reds, kc as usize, mend + 2)
        {
            return Ok(());
        }
        return Err(8);
    }
    // Elided: the moves up to the next boundary.
    if next != NONE && next as usize >= k && fx.moves_ok(k, next as usize) && moves_locs(fx, i, i + 1, k, next as usize, NO_REG) {
        Ok(())
    } else {
        Err(9)
    }
}

/// `EdgeOps ops p kt`, and whether the edge is a `Jmp` (`JmpEdge`).
fn edge_ops(fx: &Fx, p: usize, kt: usize) -> Option<bool> {
    if kt == p {
        return Some(false);
    }
    match fx.op(p) {
        Some(MachOp::Label(_)) => {
            if kt == p + 1 {
                Some(false)
            } else {
                None
            }
        }
        Some(MachOp::Jmp { label }) => {
            let q = fx.label_pos(label);
            if q != NONE && matches!(fx.op(q as usize), Some(MachOp::Label(_))) && kt == q as usize + 1 {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Argument `a` of a jump has the type of parameter `j` of block `target` (in bounds).
fn arg_typed(fx: &Fx, target: usize, j: usize, a: ValId) -> bool {
    if j >= fx.f.blocks[target].params.len() {
        return false;
    }
    let p = fx.f.blocks[target].params[j];
    match ty_of(&fx.f, a) {
        Some(t) => ty_of(&fx.f, p) == Some(t),
        None => false,
    }
}

/// A location at the target's first row: the moves take it from the value's location here, or
/// (a target parameter) from its argument's.
fn jump_loc_ok(fx: &Fx, i: usize, target: usize, k: usize, m: usize, args: &[ValId], e: LocEntry) -> bool {
    let s = src_of_vloc(e.loc);
    if !fx.src_ok(s) {
        return false;
    }
    let src = fx.msrc(k, m, s);
    let at = index_of(&fx.f.blocks[target].params, e.id);
    let id = if at == NONE {
        e.id
    } else if (at as usize) < args.len() {
        args[at as usize].0
    } else {
        return false;
    };
    match fx.loc(i, id) {
        Some(l) => src == src_of_vloc(l),
        None => false,
    }
}

/// `JumpRowOk` (with `empty` chosen) and the rest of the `jump` row of `RowCert`.
fn jump_row(fx: &Fx, i: usize, target: usize, args: &[ValId]) -> Result<(), u16> {
    if target >= fx.f.blocks.len() {
        return Err(10);
    }
    // `index_of` stores a parameter position as a `u32` below `NONE`: the parameters fit.
    if fx.f.blocks[target].params.len() != args.len()
        || fx.f.blocks[target].params.len() >= NONE as usize
        || !nodup(&fx.f.blocks[target].params)
    {
        return Err(11);
    }
    // `Forall₂` typed edge: each argument has its parameter's type.
    let mut j = 0;
    let mut typed = true;
    while j < args.len() {
        if !arg_typed(fx, target, j, args[j]) {
            typed = false;
        }
        j += 1;
    }
    if !typed {
        return Err(12);
    }
    let tpc = fx.block_row[target] as usize;
    let kt = fx.op_at(tpc);
    if kt == NONE {
        return Err(13);
    }
    let kt = kt as usize;
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    // The moves: the maximal run, or (fall-through into the target) up to its boundary.
    let e0 = edge_ops(fx, mend, kt);
    let in_run = kt >= k && kt <= mend;
    let fall = match e0 {
        None => in_run,
        Some(_) => false,
    };
    let m = if fall { kt } else { mend };
    let edge = if fall { Some(false) } else { e0 };
    let jmp = match edge {
        Some(e) => e,
        None => return Err(14),
    };
    if !fx.moves_ok(k, m) {
        return Err(15);
    }
    let empty = m == k && kt == k;
    let _ = jmp;
    if empty && fx.rank(tpc) >= fx.rank(i) {
        return Err(16);
    }
    let r2 = match fx.row(tpc) {
        Some(r) => r,
        None => return Err(17),
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        if !jump_loc_ok(fx, i, target, k, m, args, r2.loc[j]) {
            ok = false;
        }
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(18)
    }
}

/// The word of a switch key (`None`: an integer that is not a small one).
pub fn switch_key_word(key: SwitchKey) -> Option<u64> {
    match key {
        SwitchKey::Small(v) => encode_small(v),
        SwitchKey::Atom(a) => Some(encode_atom(a)),
    }
}

/// `CmpRI key, imm` with `imm` (sign-extended) the word `word`.
pub fn compares(op: &MachOp, key: u8, word: u64) -> bool {
    match op {
        MachOp::CmpRI { a, imm } => *a == key && sext(*imm) == word,
        _ => false,
    }
}

/// `CmpAt` (Lean: `Sim/F0/Switch.lean`): at `p` the comparison of `key` with `word` and its
/// branch: where control continues when the words are equal, and when they differ.
fn switch_cmp(fx: &Fx, p: usize, key: u8, word: u64) -> Option<(usize, usize)> {
    let cmp = match fx.op(p) {
        Some(op) => compares(&op, key, word),
        None => false,
    };
    if !cmp {
        return None;
    }
    match fx.op(p + 1) {
        Some(MachOp::Jcc { cond, label }) => {
            let q = fx.label_pos(label);
            if q == NONE || !matches!(fx.op(q as usize), Some(MachOp::Label(_))) {
                return None;
            }
            match cond {
                Cond::Eq => Some((q as usize + 1, p + 2)),
                Cond::Ne => Some((p + 2, q as usize + 1)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A location at the target's first row of an edge that starts at `s` after the row's moves
/// `[k, c)`: as `jump_loc_ok`, through both runs of moves.
fn arm_loc_ok(
    fx: &Fx, i: usize, target: usize, (k, c): (usize, usize), (s, m): (usize, usize), args: &[ValId], e: LocEntry,
) -> bool {
    let l2 = src_of_vloc(e.loc);
    let l1 = fx.msrc(s, m, l2);
    if !(fx.src_ok(l2) && fx.src_ok(l1)) {
        return false;
    }
    let src = fx.msrc(k, c, l1);
    let at = index_of(&fx.f.blocks[target].params, e.id);
    let id = if at == NONE {
        e.id
    } else if (at as usize) < args.len() {
        args[at as usize].0
    } else {
        return false;
    };
    match fx.loc(i, id) {
        Some(l) => src == src_of_vloc(l),
        None => false,
    }
}

/// `ArmOk`: the ops from `s` are the edge to `target` with `args` (a run of moves, then `EdgeOps`),
/// entered with the registers and slots as the row's moves `[k, c)` left them.
fn arm_row(fx: &Fx, i: usize, (k, c): (usize, usize), s: usize, target: usize, args: &[ValId]) -> Result<(), u16> {
    if target >= fx.f.blocks.len() {
        return Err(10);
    }
    if fx.f.blocks[target].params.len() != args.len()
        || fx.f.blocks[target].params.len() >= NONE as usize
        || !nodup(&fx.f.blocks[target].params)
    {
        return Err(11);
    }
    let mut j = 0;
    let mut typed = true;
    while j < args.len() {
        if !arg_typed(fx, target, j, args[j]) {
            typed = false;
        }
        j += 1;
    }
    if !typed {
        return Err(12);
    }
    let tpc = fx.block_row[target] as usize;
    let kt = fx.op_at(tpc);
    if kt == NONE {
        return Err(13);
    }
    let kt = kt as usize;
    let mend = moves_end(&fx.mf.ops, s);
    // The moves: the maximal run, or (fall-through into the target) up to its boundary.
    let m = if kt >= s && kt <= mend { kt } else { mend };
    if edge_ops(fx, m, kt).is_none() {
        return Err(14);
    }
    if !fx.moves_ok(s, m) {
        return Err(15);
    }
    let r2 = match fx.row(tpc) {
        Some(r) => r,
        None => return Err(17),
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        if !arm_loc_ok(fx, i, target, (k, c), (s, m), args, r2.loc[j]) {
            ok = false;
        }
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(18)
    }
}

/// Case `case` of the chain at `p`: where the chain goes on, and the reason it is refused
/// (`0`: none).
fn switch_case(fx: &Fx, i: usize, (k, c): (usize, usize), key: u8, p: usize, case: &SwitchCase) -> (usize, u16) {
    let word = match switch_key_word(case.key) {
        Some(w) => w,
        None => return (p, 94),
    };
    match switch_cmp(fx, p, key, word) {
        Some((eq, ne)) => match arm_row(fx, i, (k, c), eq, case.target.0 as usize, &case.args) {
            Ok(()) => (ne, 0),
            Err(why) => (p, why),
        },
        None => (p, 95),
    }
}

/// `SwitchRowOk` (Lean: `Sim/F0/Switch.lean`): `Switch { val, Exact, cases, default }` of a `Term`
/// is a run of moves, then for each case in source order the comparison of `val`'s word with the
/// key's word, whose equal side is the case's edge and whose other side is the rest of the chain,
/// and at the end of the chain the default edge.
fn switch_row(
    fx: &Fx, i: usize, val: ValId, kind: SwitchKind, cases: &[SwitchCase], default: BlockId, default_args: &[ValId],
) -> Result<(), u16> {
    let exact = match kind {
        SwitchKind::Exact => true,
        SwitchKind::TupleArity => false,
    };
    if !exact || !fx.ty_is(val, ValType::Term) || cases.is_empty() {
        return Err(92);
    }
    let k = fx.op_at(i) as usize;
    let c = moves_end(&fx.mf.ops, k);
    let key = match fx.op(c) {
        Some(MachOp::CmpRI { a, .. }) => a,
        _ => return Err(93),
    };
    let held = match fx.loc(i, val.0) {
        Some(l) => fx.msrc(k, c, Src::Reg(key)) == src_of_vloc(l),
        None => false,
    };
    if !(held && is_gpr(key) && fx.moves_ok(k, c)) {
        return Err(93);
    }
    let mut p = c;
    let mut why = 0u16;
    let mut j = 0;
    while j < cases.len() && why == 0 {
        let (p2, w) = switch_case(fx, i, (k, c), key, p, &cases[j]);
        p = p2;
        why = w;
        j += 1;
    }
    if why != 0 {
        return Err(why);
    }
    arm_row(fx, i, (k, c), p, default.0 as usize, default_args)
}

/// The comparison that block `blk`'s `Branch` tests: `(c, x, k)` when the block ends in
/// `Prim { [c], Cmp(EqExact), [x, k] }` and `Branch { c, .. }`.
pub fn fused_compare(blk: &SsaBlock) -> Option<(ValId, ValId, ValId)> {
    let n = blk.instrs.len();
    if n == 0 {
        return None;
    }
    let cond = match &blk.term {
        SsaTerm::Branch { cond, .. } => *cond,
        _ => return None,
    };
    match exact_compare(&blk.instrs[n - 1]) {
        Some((c, x, k)) => {
            if c.0 == cond.0 {
                Some((c, x, k))
            } else {
                None
            }
        }
        None => None,
    }
}

/// `Prim { [c], Cmp(EqExact), [x, k] }`, which has no failure edge.
fn exact_compare(ins: &SsaInstr) -> Option<(ValId, ValId, ValId)> {
    match ins {
        SsaInstr::Prim { dsts, op: PrimOp::Cmp(CmpOp::EqExact), args, fail: None } => {
            if dsts.len() == 1 && args.len() == 2 {
                Some((dsts[0], args[0], args[1]))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `w` is the word of an immediate term: exact equality with it is equality of words.
pub fn is_immediate(w: u64) -> bool {
    w & crate::abi::TAG_PRIMARY_MASK == crate::abi::TAG_PRIMARY_IMMED
}

/// `CmpRowOk` (Lean: `Sim/F0/CmpBranch.lean`): the row of a comparison fused with its block's
/// `Branch`, both source steps in one: a run of moves, the comparison of `x`'s word with the
/// immediate `k`'s, whose equal side is the `then` edge and whose other side is the `else` edge.
/// The result `c` has no location, so neither edge can hand it on.
fn cmp_row(fx: &Fx, i: usize, (c, x, k): (ValId, ValId, ValId), t: &SsaTerm) -> Result<(), u16> {
    let typed = fx.ty_is(c, ValType::Bool) && fx.ty_is(x, ValType::Term) && fx.ty_is(k, ValType::Term);
    if !typed || fx.loc(i, c.0).is_some() {
        return Err(97);
    }
    let word = match fx.loc(i, k.0) {
        Some(VLoc::Imm(w)) => w,
        _ => return Err(97),
    };
    if !is_immediate(word) {
        return Err(97);
    }
    let from = fx.op_at(i) as usize;
    let p = moves_end(&fx.mf.ops, from);
    let key = match fx.op(p) {
        Some(MachOp::CmpRI { a, .. }) => a,
        _ => return Err(98),
    };
    let held = match fx.loc(i, x.0) {
        Some(l) => fx.msrc(from, p, Src::Reg(key)) == src_of_vloc(l),
        None => false,
    };
    if !(held && is_gpr(key) && fx.moves_ok(from, p)) {
        return Err(98);
    }
    let (eq, ne) = match switch_cmp(fx, p, key, word) {
        Some(sides) => sides,
        None => return Err(98),
    };
    match t {
        SsaTerm::Branch { then_bb, then_args, else_bb, else_args, .. } => {
            arm_row(fx, i, (from, p), eq, then_bb.0 as usize, then_args)?;
            arm_row(fx, i, (from, p), ne, else_bb.0 as usize, else_args)
        }
        _ => Err(96),
    }
}

/// Instruction `k` of `blk`, a `Prim`: only the comparison the block's `Branch` tests.
fn prim_row(fx: &Fx, i: usize, blk: &SsaBlock, k: usize) -> Result<(), u16> {
    if k + 1 != blk.instrs.len() {
        return Err(96);
    }
    match fused_compare(blk) {
        Some(cmp) => cmp_row(fx, i, cmp, &blk.term),
        None => Err(96),
    }
}

/// A `Branch`'s own row: the comparison's row before it (`cmp_row`) covers it, so it has no code
/// and no location.
fn branch_row(fx: &Fx, i: usize, blk: &SsaBlock) -> Result<(), u16> {
    let r = match fx.row(i) {
        Some(r) => r,
        None => return Err(41),
    };
    let bare = r.op_at == NONE && r.ret_op_at == NONE && r.loc.is_empty() && r.loc_across.is_empty();
    if bare && fused_compare(blk).is_some() {
        Ok(())
    } else {
        Err(96)
    }
}

/// `ReturnRowOk` (`Return.lean`).
fn return_row(fx: &Fx, i: usize, vs: &[ValId]) -> Result<(), u16> {
    if vs.len() != 1 || !fx.ty_is(vs[0], ValType::Term) {
        return Err(19);
    }
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    let l = match fx.loc(i, vs[0].0) {
        Some(l) => l,
        None => return Err(20),
    };
    let kret = match fx.exit_ops(mend) {
        Some(x) => x,
        None => return Err(21),
    };
    if fx.moves_ok(k, mend)
        && fx.msrc(k, mend, Src::Reg(fx.a.ret)) == src_of_vloc(l)
        && matches!(fx.op(kret), Some(MachOp::Ret))
    {
        Ok(())
    } else {
        Err(22)
    }
}

/// `RaiseRowOk` (`Raise.lean`) for `exceptionClass tag = some cls`.
fn raise_row(fx: &Fx, i: usize, class: u64, reason: ValId) -> Result<(), u16> {
    if class < 1 || class > 3 {
        return Err(23);
    }
    if !fx.ty_is(reason, ValType::Term) || !ra_frame(fx) {
        return Err(24);
    }
    let k = fx.op_at(i) as usize;
    let pe = moves_end(&fx.mf.ops, k);
    let call = match fx.op(pe) {
        Some(MachOp::CallRt { sym: RtSym::Raise, .. }) => pe,
        _ => return Err(25),
    };
    let post = call + 1;
    let poste = moves_end(&fx.mf.ops, post);
    // `post`, then optionally a shared tail: `Jmp l` to `Label l` at `q` and more moves (`tail`).
    let (tail, taile) = match fx.op(poste) {
        Some(MachOp::Jmp { label }) => {
            let q = fx.label_pos(label);
            if q != NONE && matches!(fx.op(q as usize), Some(MachOp::Label(_))) {
                let t = q as usize + 1;
                (t, moves_end(&fx.mf.ops, t))
            } else {
                (poste, poste)
            }
        }
        _ => (poste, poste),
    };
    let kret = match fx.exit_ops(taile) {
        Some(x) => x,
        None => return Err(26),
    };
    let l = match fx.loc(i, reason.0) {
        Some(l) => l,
        None => return Err(27),
    };
    let a1 = fx.a.c_args[1];
    let a2 = fx.a.c_args[2];
    let cls_ok = fx.msrc(k, pe, Src::Reg(a1)) == Src::Imm(class);
    // `R(0)` after both runs: the tail puts `THE_NON_VALUE` in it, or keeps it and so does `post`
    // (or `post` puts `THE_NON_VALUE` in it). Without a tail this is the contiguous template's.
    let nv = Src::Imm(TERM_THE_NON_VALUE);
    let ret = Src::Reg(fx.a.ret);
    let by_tail = fx.msrc(tail, taile, ret);
    let by_post = fx.msrc(post, poste, ret);
    let ret_ok = by_tail == nv || (by_tail == ret && (by_post == ret || by_post == nv));
    if fx.moves_ok(k, pe)
        && fx.moves_ok(post, poste)
        && fx.moves_ok(tail, taile)
        && matches!(fx.op(kret), Some(MachOp::Ret))
        && cls_ok
        && fx.msrc(k, pe, Src::Reg(a2)) == src_of_vloc(l)
        && ret_ok
        && call_cert(fx, call, rt_align(&fx.a))
    {
        Ok(())
    } else {
        Err(28)
    }
}

/// A BIF tail call: `tail_bif_direct` when the call after the moves is `CallBifDirect` (the
/// selector's `call_direct`, for a builtin with a direct key), else `tail_mfa`.
fn tail_bif_row(fx: &Fx, prog: &LowProgram, i: usize, m: u32, fu: u32, args: &[ValId]) -> Result<(), u16> {
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    let direct = match fx.op(mend) {
        Some(MachOp::CallFunc { func, .. }) => func == NativeThunk::CallBifDirect.func_id(),
        _ => false,
    };
    if direct {
        tail_bif_direct_row(fx, prog, i, m, fu, args)
    } else {
        tail_mfa_row(fx, prog, i, m, fu, args)
    }
}

/// `atoms[f]` is the first atom of its name (`atoms.idxOf? atoms[f] = some f`): the runtime
/// resolves a direct key's function by name (`prog.bifOfKey`, `directBifKeyOf`), so the call's
/// function atom is that first one.
fn first_of_name(atoms: &[alloc::string::String], f: usize) -> bool {
    let mut ok = f < atoms.len();
    let mut j = 0;
    while ok && j < f {
        let a: &str = &atoms[j];
        let b: &str = &atoms[f];
        if crate::beam::keys::cmp_bytes(a.as_bytes(), b.as_bytes()) == 0 {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// The direct-BIF key `w` names `atoms[m]:atoms[f]/n` as beamrt reads it (`bif_fast::call_direct`
/// after `split_key`): a `u32` whose low `MODULE_BITS` are `m` and whose registry row
/// (`direct_bif::MFAS`) has those names and arity. `m` and `f` index `atoms`.
fn direct_key_names(atoms: &[alloc::string::String], m: u32, f: u32, n: usize, w: u64) -> bool {
    let limit = crate::abi_names::direct_bif::MODULE_LIMIT as u64;
    let id = (w / limit) as usize;
    if w >= 1u64 << 32 || w % limit != m as u64 || id >= crate::abi_names::direct_bif::MFAS_COUNT {
        return false;
    }
    mfa_names_row(crate::abi_names::direct_bif::MFA_ROWS[id], &atoms[m as usize], &atoms[f as usize], n)
}

/// Registry row `e` names `module:function/n` (the shape of `table::admitted_row`).
fn mfa_names_row(e: crate::abi_names::direct_bif::MfaRow, module: &str, function: &str, n: usize) -> bool {
    e.arity as usize == n
        && crate::beam::keys::cmp_bytes(e.module.as_bytes(), module.as_bytes()) == 0
        && crate::beam::keys::cmp_bytes(e.function.as_bytes(), function.as_bytes()) == 0
}

/// `TailBifDirectRowOk` (`TailBifDirect.lean`): `tail_bif_direct`, an F0 builtin's tail call
/// through `CallBifDirect` (R-RT-CallBifDirect, `RowSem.bifDirect`): `A(1)` a direct key naming
/// the builtin (`direct_key_names`, with its function the first atom of its name), `A(2 + i)`
/// argument `i` (so `2 + arity <= |cArgs|`), the call a safepoint; then the frame left and `Ret`
/// with the thunk's answer in `R(0)` (the result, or the non-value with the exception pending).
fn tail_bif_direct_row(fx: &Fx, prog: &LowProgram, i: usize, m: u32, fu: u32, args: &[ValId]) -> Result<(), u16> {
    // `F0Builtin (prog.atomName m) (prog.atomName f) args.length`.
    let atoms = &prog.atom_table;
    if (m as usize) >= atoms.len()
        || (fu as usize) >= atoms.len()
        || !crate::mach_verify::linear::table::f0_builtin(&atoms[m as usize], &atoms[fu as usize], args.len())
        || !first_of_name(atoms, fu as usize)
    {
        return Err(84);
    }
    if args.len() > fx.a.c_args.len() || fx.a.c_args.len() - args.len() < 2 {
        return Err(85);
    }
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    let thunk_ok = match fx.op(mend) {
        Some(MachOp::CallFunc { func, .. }) => func == NativeThunk::CallBifDirect.func_id(),
        _ => false,
    };
    if !thunk_ok {
        return Err(86);
    }
    let kret = match fx.exit_ops(mend + 1) {
        Some(x) => x,
        None => return Err(87),
    };
    let ret_ok = matches!(fx.op(kret), Some(MachOp::Ret));
    let key_ok = match fx.msrc(k, mend, Src::Reg(fx.a.c_args[1])) {
        Src::Imm(w) => direct_key_names(atoms, m, fu, args.len(), w),
        _ => false,
    };
    let mut j = 0;
    let mut args_ok = true;
    while args_ok && j < args.len() {
        let here = match fx.loc(i, args[j].0) {
            Some(l) => fx.msrc(k, mend, Src::Reg(fx.a.c_args[2 + j])) == src_of_vloc(l),
            None => false,
        };
        if !(fx.ty_is(args[j], ValType::Term) && here) {
            args_ok = false;
        }
        j += 1;
    }
    if fx.moves_ok(k, mend)
        && ret_ok
        && key_ok
        && args_ok
        && call_cert(fx, mend, 16)
        && roots_in_frame(fx)
        && ra_frame(fx)
    {
        Ok(())
    } else {
        Err(88)
    }
}

/// `TailMfaRowOk` (`TailMfa.lean`): `tail_mfa` and its `cold_propagate`.
fn tail_mfa_row(fx: &Fx, prog: &LowProgram, i: usize, m: u32, fu: u32, args: &[ValId]) -> Result<(), u16> {
    // `F0Builtin (prog.atomName m) (prog.atomName f) args.length`.
    let atoms = &prog.atom_table;
    if (m as usize) >= atoms.len()
        || (fu as usize) >= atoms.len()
        || !crate::mach_verify::linear::table::f0_builtin(&atoms[m as usize], &atoms[fu as usize], args.len())
    {
        return Err(29);
    }
    let packed = match crate::mach_verify::linear::matcher::packed_mfa(m, fu, args.len()) {
        Some(p) => p,
        None => return Err(30),
    };
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    let thunk_ok = match fx.op(mend) {
        Some(MachOp::CallFunc { func, .. }) => func == NativeThunk::ApplyMfaPacked.func_id(),
        _ => false,
    };
    let cmp_ok = matches!(fx.op(mend + 1), Some(MachOp::CmpRI { a, imm: 0 }) if a == fx.a.ret);
    let cold = match fx.op(mend + 2) {
        Some(MachOp::Jcc { cond: Cond::Eq, label }) => fx.label_pos(label),
        _ => NONE,
    };
    if !(thunk_ok && cmp_ok && cold != NONE) {
        return Err(31);
    }
    let ktail = match fx.exit_ops(mend + 3) {
        Some(x) => x,
        None => return Err(32),
    };
    let tail_ok = matches!(fx.op(ktail), Some(MachOp::TailJmpInd { reg }) if reg == fx.a.ret);
    let a1 = fx.a.c_args[1];
    let packed_ok = fx.msrc(k, mend, Src::Reg(a1)) == Src::Imm(packed);
    let mut j = 0;
    let mut args_ok = args.len() <= CTX_X_REG_COUNT;
    while args_ok && j < args.len() {
        let here = match fx.loc(i, args[j].0) {
            Some(l) => fx.msrc(k, mend, x_src(j)) == src_of_vloc(l),
            None => false,
        };
        if !(fx.ty_is(args[j], ValType::Term) && here) {
            args_ok = false;
        }
        j += 1;
    }
    let c0 = cold as usize + 1;
    let ce = moves_end(&fx.mf.ops, c0);
    let kret = fx.exit_ops(ce);
    let cold_ok = fx.moves_ok(c0, ce)
        && fx.msrc(c0, ce, Src::Reg(fx.a.ret)) == Src::Imm(TERM_THE_NON_VALUE)
        && match kret {
            Some(x) => matches!(fx.op(x), Some(MachOp::Ret)),
            None => false,
        };
    if fx.moves_ok(k, mend)
        && tail_ok
        && packed_ok
        && args_ok
        && cold_ok
        && call_cert(fx, mend, 16)
        && roots_in_frame(fx)
        && ra_frame(fx)
    {
        Ok(())
    } else {
        Err(33)
    }
}

/// `TailRowCert` / `TailDirectRowOk` (`TailDirectRow.lean`), with the selector's exclusion of
/// the self tail call (`callee == f.id && entry_charged`: compiled as `Jmp 0`).
fn tail_direct_row(fx: &Fx, prog: &LowProgram, i: usize, callee: u32, args: &[ValId]) -> Result<(), u16> {
    let ci = callee as usize;
    if ci >= prog.functions.len() {
        return Err(34);
    }
    let cf = &prog.functions[ci].ssa;
    if cf.id.0 != callee || cf.conv != CallConv::Boxed || cf.blocks.is_empty() {
        return Err(35);
    }
    if callee == fx.f.id.0 && crate::mach_verify::linear::matcher::entry_charged(&fx.f) {
        return Err(36);
    }
    let entry = &cf.blocks[0].params;
    if args.len() != entry.len() || args.len() > CTX_X_MAX_ARGS {
        return Err(37);
    }
    let mut j = 0;
    let mut typed = true;
    while j < args.len() {
        let ta = ty_of(&fx.f, args[j]);
        if ta.is_none() || ta != ty_of(cf, entry[j]) {
            typed = false;
        }
        j += 1;
    }
    if !typed {
        return Err(38);
    }
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    let ktail = match fx.exit_ops(mend) {
        Some(x) => x,
        None => return Err(39),
    };
    let jump_ok = matches!(fx.op(ktail), Some(MachOp::TailJmpFunc { func }) if func == callee);
    let mut j = 0;
    let mut args_ok = true;
    while j < args.len() {
        let here = match fx.loc(i, args[j].0) {
            Some(l) => fx.msrc(k, mend, arg_src(&fx.a, j)) == src_of_vloc(l),
            None => false,
        };
        if !here {
            args_ok = false;
        }
        j += 1;
    }
    if fx.moves_ok(k, mend) && jump_ok && args_ok {
        Ok(())
    } else {
        Err(40)
    }
}

/// `ProbeOk` (`EntryProbe.lean`): the stack check at ops 0–4 and its `cold_grow`.
fn probe_ok(fx: &Fx) -> bool {
    let (s0, n) = match fx.op(0) {
        Some(MachOp::Lea { dst, base, off }) => {
            if base == fx.a.sp {
                (dst, off)
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let s1 = match fx.op(1) {
        Some(MachOp::Load { dst, base, off }) => {
            if base == fx.a.ctx && off == CTX_OFF_STACK_LIMIT {
                dst
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let cmp_ok = matches!(fx.op(2), Some(MachOp::CmpRR { a, b }) if a == s0 && b == s1);
    let kc = match fx.op(3) {
        Some(MachOp::Jcc { cond: Cond::Ult, label }) => fx.label_pos(label),
        _ => NONE,
    };
    let back_ok = matches!(fx.op(4), Some(MachOp::Label(_)));
    if !(cmp_ok && kc != NONE && back_ok) {
        return false;
    }
    let kc = kc as usize;
    let grow_ok = matches!(fx.op(kc + 1), Some(MachOp::GrowStack { frame }) if fx.frame <= frame as u64);
    let rejoin_ok = match fx.op(kc + 2) {
        Some(MachOp::Jmp { label }) => fx.label_at_is(label, 4),
        _ => false,
    };
    // `n = -nn` with `frame ≤ nn < 2^31`.
    let nn = -(n as i64);
    grow_ok
        && rejoin_ok
        && nn >= 0
        && (nn as u64) >= fx.frame
        && (nn as u64) < (1u64 << 31)
        && is_gpr(s0)
        && is_gpr(s1)
        && !pinned(&fx.a, s0)
        && !pinned(&fx.a, s1)
        && !contains_u8(&fx.a.c_args, s0)
        && !contains_u8(&fx.a.c_args, s1)
        && s0 != s1
}

/// `EntryBodyOk arch abi prog g fc ops moves q`.
fn entry_body(fx: &Fx, q: usize) -> bool {
    let k0 = fx.op_at(0);
    if k0 == NONE {
        return false;
    }
    let k0 = k0 as usize;
    let from = if fx.frame == 0 {
        q
    } else {
        match fx.op(q) {
            Some(MachOp::FrameEnter { frame }) => {
                if frame as u64 == fx.frame {
                    q + 1
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    };
    if k0 < from || !fx.moves_ok(from, k0) {
        return false;
    }
    let entry = &fx.f.blocks[0].params;
    // `index_of` stores a parameter position as a `u32` below `NONE`: the parameters fit.
    if entry.len() >= NONE as usize || !nodup(entry) {
        return false;
    }
    let r0 = match fx.row(0) {
        Some(r) => r,
        None => return false,
    };
    let mut j = 0;
    let mut ok = true;
    while j < r0.loc.len() {
        if !entry_loc_ok(fx, from, k0, r0.loc[j]) {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// An entry parameter located at row 0 holds, after the entry moves, the word of its argument
/// location (`arg_src`: an argument register or an x register).
fn entry_loc_ok(fx: &Fx, from: usize, k0: usize, e: LocEntry) -> bool {
    let at = index_of(&fx.f.blocks[0].params, e.id);
    if at == NONE {
        return true;
    }
    let s = src_of_vloc(e.loc);
    let p = arg_src(&fx.a, at as usize);
    p != Src::None && fx.src_ok(s) && fx.msrc(from, k0, s) == p
}

/// `EntryCert`: a leaf whose frame is within the guard, or the stack check at ops 0–4.
fn entry_cert(fx: &Fx) -> bool {
    (fx.frame <= STACK_GUARD && entry_body(fx, 0)) || (probe_ok(fx) && entry_body(fx, 5))
}

// ---------------------------------------------------------------------------------------------
// `Cert.WellFormed` (the decidable fields) and the driver.
// ---------------------------------------------------------------------------------------------

/// `termUses term` has a location at the row, for the forms of the table.
fn uses_term_ok(fx: &Fx, i: usize, t: &SsaTerm) -> bool {
    match t {
        SsaTerm::Jump { args, .. } => all_located(fx, i, args),
        SsaTerm::Return(vs) => all_located(fx, i, vs),
        SsaTerm::Raise { reason, .. } => fx.loc(i, reason.0).is_some(),
        SsaTerm::TailCallBif { args, .. } => all_located(fx, i, args),
        SsaTerm::TailCallDirect { args, .. } => all_located(fx, i, args),
        SsaTerm::Switch { val, cases, default_args, .. } => {
            fx.loc(i, val.0).is_some() && all_located(fx, i, default_args) && cases_located(fx, i, cases)
        }
        _ => true,
    }
}

fn cases_located(fx: &Fx, i: usize, cases: &[SwitchCase]) -> bool {
    let mut j = 0;
    let mut ok = true;
    while j < cases.len() {
        ok &= all_located(fx, i, &cases[j].args);
        j += 1;
    }
    ok
}

fn all_located(fx: &Fx, i: usize, vs: &[ValId]) -> bool {
    let mut j = 0;
    let mut ok = true;
    while j < vs.len() {
        if fx.loc(i, vs[j].0).is_none() {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// `MakeFunRowOk` (Lean: `Sim/F0/MakeFun.lean`, R-RT-MakeFun through `RowSem.makeFun`):
/// the free variables into `X(i)`, `A(1) = XEntry(callee)`, `A(2) = arity - n`, `A(3) = n`
/// (`ctx` implicit: the native thunk reads the pinned register), `CallRt MakeFun` naming a safepoint, and the next row
/// right after the call, where `dst` is in `CRET` and every other value it locates survives the
/// call (`CallSafe`: a root CSR or slot, or a stable immediate) where the moves read it from here.
// Not yet called: MakeFun's row: checked by `check_row` once the Lean row is in (12-21, U-RT-FUN-ROWS); until then MakeFun has no row and the certified build refuses it.
#[allow(dead_code)]
fn make_fun_row(fx: &Fx, prog: &LowProgram, i: usize, dst: ValId, callee: u32, free: &[ValId]) -> Result<(), u16> {
    let ci = callee as usize;
    if ci >= prog.functions.len() || !fx.ty_is(dst, ValType::Term) || free.len() > CTX_X_REG_COUNT {
        return Err(72);
    }
    let arity = prog.functions[ci].ssa.param_types.len() as u64;
    let n = free.len() as u64;
    if n > arity {
        return Err(72);
    }
    let k = fx.op_at(i) as usize;
    let m1 = moves_end(&fx.mf.ops, k);
    let a1 = fx.a.c_args[1];
    let a2 = fx.a.c_args[2];
    let a3 = fx.a.c_args[3];
    let lea_ok = match fx.op(m1) {
        Some(MachOp::LeaSym { dst: d, sym: SymRef::XEntry(f) }) => d == a1 && f == callee,
        _ => false,
    };
    let c = moves_end(&fx.mf.ops, m1 + 1);
    let sp_ok = match fx.op(c) {
        Some(MachOp::CallRt { sym: RtSym::MakeFun, safepoint }) => safepoint != crate::mach::NO_SAFEPOINT,
        _ => false,
    };
    if !(lea_ok && sp_ok && fx.op_at(i + 1) == (c + 1) as u32) {
        return Err(73);
    }
    let imm_ok = fx.msrc(m1 + 1, c, Src::Reg(a2)) == Src::Imm(arity - n)
        && fx.msrc(m1 + 1, c, Src::Reg(a3)) == Src::Imm(n)
        && fx.msrc(m1 + 1, c, Src::Reg(a1)) == Src::Reg(a1);
    // The free variables: `X(j)` at the call holds `free[j]` as located at this row (the second
    // run of moves leaves the context words alone).
    let mut j = 0;
    let mut args_ok = true;
    while args_ok && j < free.len() {
        let off = (CTX_OFF_X_REGS as u64) + 8 * (j as u64);
        let x = fx.msrc(m1 + 1, c, Src::Ctxw(off));
        let here = match fx.loc(i, free[j].0) {
            Some(l) => x == Src::Ctxw(off) && fx.msrc(k, m1, Src::Ctxw(off)) == src_of_vloc(l),
            None => false,
        };
        if !(fx.ty_is(free[j], ValType::Term) && here) {
            args_ok = false;
        }
        j += 1;
    }
    if !(fx.moves_ok(k, m1)
        && fx.moves_ok(m1 + 1, c)
        && imm_ok
        && args_ok
        && call_cert(fx, c, 16)
        && roots_in_frame(fx)
        && ra_frame(fx))
    {
        return Err(73);
    }
    let rs = match roots_after(fx, c + 1) {
        Some(sp) => &fx.mf.safepoints[sp].roots,
        None => return Err(73),
    };
    let r2 = match fx.row(i + 1) {
        Some(r) => r,
        None => return Err(74),
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        let e = r2.loc[j];
        let l2 = src_of_vloc(e.loc);
        if e.id == dst.0 {
            if l2 != Src::Reg(fx.a.ret) {
                ok = false;
            }
        } else {
            // Unchanged by the argument set-up, and where the first run of moves read it from.
            let d = fx.msrc(m1 + 1, c, l2);
            let here = match fx.loc(i, e.id) {
                Some(l) => fx.msrc(k, m1, d) == src_of_vloc(l),
                None => false,
            };
            if !(fx.src_ok(l2) && call_safe(fx, rs, e.id, l2) && d == l2 && l2 != Src::Reg(a1) && here) {
                ok = false;
            }
        }
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(74)
    }
}

/// `TailFunRowOk` (Lean: `Sim/F0/TailFun.lean`, R-RT-ApplyFun through `RowSem.applyFun`;
/// `TailMfaRowOk`'s continuation): the arguments into `X(i)`, `A(1) ~ fun`, `A(2) = n`
/// (`ctx` implicit: the native thunk reads the pinned register), `CallRt ApplyFun`, `CmpRI CRET, 0`, `Jcc Eq` to the
/// propagation fragment, the frame left, `TailJmpInd CRET`.
// Not yet called: TailCallFun's row: checked by `check_row` once the Lean row is in (12-21, U-RT-FUN-ROWS); until then the certified build refuses it.
#[allow(dead_code)]
fn tail_fun_row(fx: &Fx, i: usize, fun: ValId, args: &[ValId]) -> Result<(), u16> {
    if !fx.ty_is(fun, ValType::Term) || args.len() > CTX_X_REG_COUNT {
        return Err(75);
    }
    let k = fx.op_at(i) as usize;
    let mend = moves_end(&fx.mf.ops, k);
    let call_ok = match fx.op(mend) {
        Some(MachOp::CallRt { sym: RtSym::ApplyFun, safepoint }) => safepoint != crate::mach::NO_SAFEPOINT,
        _ => false,
    };
    let cmp_ok = matches!(fx.op(mend + 1), Some(MachOp::CmpRI { a, imm: 0 }) if a == fx.a.ret);
    let cold = match fx.op(mend + 2) {
        Some(MachOp::Jcc { cond: Cond::Eq, label }) => fx.label_pos(label),
        _ => NONE,
    };
    if !(call_ok && cmp_ok && cold != NONE) {
        return Err(75);
    }
    let ktail = match fx.exit_ops(mend + 3) {
        Some(x) => x,
        None => return Err(76),
    };
    let tail_ok = matches!(fx.op(ktail), Some(MachOp::TailJmpInd { reg }) if reg == fx.a.ret);
    let a1 = fx.a.c_args[1];
    let a2 = fx.a.c_args[2];
    let fun_ok = match fx.loc(i, fun.0) {
        Some(l) => fx.msrc(k, mend, Src::Reg(a1)) == src_of_vloc(l),
        None => false,
    };
    let n_ok = fx.msrc(k, mend, Src::Reg(a2)) == Src::Imm(args.len() as u64);
    let mut j = 0;
    let mut args_ok = true;
    while args_ok && j < args.len() {
        let off = (CTX_OFF_X_REGS as u64) + 8 * (j as u64);
        let here = match fx.loc(i, args[j].0) {
            Some(l) => fx.msrc(k, mend, Src::Ctxw(off)) == src_of_vloc(l),
            None => false,
        };
        if !(fx.ty_is(args[j], ValType::Term) && here) {
            args_ok = false;
        }
        j += 1;
    }
    let c0 = cold as usize + 1;
    let ce = moves_end(&fx.mf.ops, c0);
    let kret = fx.exit_ops(ce);
    let cold_ok = fx.moves_ok(c0, ce)
        && fx.msrc(c0, ce, Src::Reg(fx.a.ret)) == Src::Imm(TERM_THE_NON_VALUE)
        && match kret {
            Some(x) => matches!(fx.op(x), Some(MachOp::Ret)),
            None => false,
        };
    if fx.moves_ok(k, mend)
        && tail_ok
        && fun_ok
        && n_ok
        && args_ok
        && cold_ok
        && call_cert(fx, mend, 16)
        && roots_in_frame(fx)
        && ra_frame(fx)
    {
        Ok(())
    } else {
        Err(77)
    }
}

/// A literal node `ConstLiteral` materialises by `LeaSym _ (Literal n)` (the selector's
/// `sel_const_literal`): not one of the immediates (`Small`, `Atom`, `Nil`), which it
/// materialises as constants.
fn lit_pointer(lits: &[LitNode], n: u32) -> bool {
    (n as usize) < lits.len() && !matches!(&lits[n as usize], LitNode::Small(_) | LitNode::Atom(_) | LitNode::Nil)
}

/// The literal kinds the certified build refuses. Exported funs and native records: B3's value
/// proof does not cover them (`LitKindsCovered p n`, LIT-VALUE-KINDS-EXPORT-FUN /
/// LIT-VALUE-KINDS-NATIVE-RECORD: `FullRepr` has no constructor for either). A map of more than
/// `FLAT_MAX` (32) keys: the encoder emits every literal map flat, in its serialized key order,
/// while beamrt keeps a map of more than 32 keys as a HAMT, so such a literal iterates
/// (`maps:to_list/1`, `maps:keys/1`, ...) in another order than the equal map built at run time
/// (`docs/OTP29_CONFORMANCE.md`, Map iteration order). Its value (`=:=`, compare, hash, lookup,
/// merge) agrees (`beamrt` test `literal_flat_map_value_matches_runtime_map`). A map of up to
/// 32 keys iterates as the equal runtime map only when its keys are stored in beamrt's flat-map
/// order: `lit_maps_ordered` checks that (reason 89). Each kind is its own reason, so each can be
/// lifted alone.
fn lit_kind_refused(node: &LitNode) -> u16 {
    match node {
        LitNode::Map { keys, .. } => lit_map_refused(keys.len()),
        LitNode::ExternalFun { .. } => 82,
        LitNode::NativeRecord { .. } => 83,
        _ => 0,
    }
}

/// `81` for a literal map of more than `FLAT_MAX` (32) keys, else `0`.
fn lit_map_refused(n: usize) -> u16 {
    if n > 32 {
        81
    } else {
        0
    }
}

/// Push the children of literal node `node` (`litChildren`: a tuple's elements, a cons's head
/// and tail, a map's keys and values, a record's values) that are not yet `seen`.
fn lit_push_children(node: &LitNode, seen: &mut [bool], work: &mut alloc::vec::Vec<u32>) {
    match node {
        LitNode::Tuple(ids) => lit_push_all(ids, seen, work),
        LitNode::Cons { head, tail } => {
            lit_push(*head, seen, work);
            lit_push(*tail, seen, work);
        }
        LitNode::Map { keys, values } => {
            lit_push_all(keys, seen, work);
            lit_push_all(values, seen, work);
        }
        LitNode::NativeRecord { values, .. } => lit_push_all(values, seen, work),
        _ => {}
    }
}

fn lit_push_all(ids: &[u32], seen: &mut [bool], work: &mut alloc::vec::Vec<u32>) {
    let mut j = 0;
    while j < ids.len() {
        lit_push(ids[j], seen, work);
        j += 1;
    }
}

fn lit_push(c: u32, seen: &mut [bool], work: &mut alloc::vec::Vec<u32>) {
    if (c as usize) < seen.len() && !seen[c as usize] {
        seen[c as usize] = true;
        work.push(c);
    }
}

/// `LitKindsCovered p n` (B3, `Top/LitValue.lean`), checked: no node reachable from literal `n`
/// is of a refused kind (`0`: none; else the first refused node's reason). A breadth-first walk
/// over a work list with a read cursor; every node is queued at most once (`seen`), so it ends
/// after at most `lits.len()` nodes. A child index out of range is refused (`78`).
fn lit_kinds(lits: &[LitNode], n: u32) -> u16 {
    if (n as usize) >= lits.len() {
        return 78;
    }
    let mut seen = alloc::vec::Vec::new();
    seen.resize(lits.len(), false);
    let mut work = alloc::vec::Vec::new();
    seen[n as usize] = true;
    work.push(n);
    let mut why = 0u16;
    let mut cur = 0;
    while why == 0 && cur < work.len() {
        let node = &lits[work[cur] as usize];
        why = lit_kind_refused(node);
        if why == 0 && !lit_children_in_range(node, lits.len()) {
            why = 78;
        }
        if why == 0 {
            lit_push_children(node, &mut seen, &mut work);
        }
        cur += 1;
    }
    why
}

fn lit_children_in_range(node: &LitNode, len: usize) -> bool {
    match node {
        LitNode::Tuple(ids) => all_below(ids, len),
        LitNode::Cons { head, tail } => (*head as usize) < len && (*tail as usize) < len,
        LitNode::Map { keys, values } => all_below(keys, len) && all_below(values, len),
        LitNode::NativeRecord { values, .. } => all_below(values, len),
        _ => true,
    }
}

fn all_below(ids: &[u32], len: usize) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < ids.len() {
        if ids[j] as usize >= len {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// The literal `ConstLiteral` / `LeaSym _ (Literal n)` may name in the certified build: a
/// pointer literal of covered kinds (`0`), else the reason.
pub fn lit_admitted(lits: &[LitNode], atoms: &[alloc::string::String], n: u32) -> u16 {
    if !lit_pointer(lits, n) {
        78
    } else {
        lit_admitted_kinds(lits, atoms, n)
    }
}

/// `lit_kinds`, then (`89`) every literal map it reaches with its keys in beamrt's flat-map order.
fn lit_admitted_kinds(lits: &[LitNode], atoms: &[alloc::string::String], n: u32) -> u16 {
    let why = lit_kinds(lits, n);
    if why != 0 {
        why
    } else if lit_maps_ordered(lits, atoms, n) {
        0
    } else {
        89
    }
}

/// Every literal map reachable from literal `n` (`litChildren`, the walk of `lit_kinds`) has its
/// keys strictly ascending in beamrt's flat-map key order (`map::has_ordered_flat_parts`: a map of
/// at most one key, or `term::simple_key_order` `Less` between neighbours), so it iterates
/// (`maps:to_list/1`, ...) as the equal map beamrt builds at run time. Only keys this decides are
/// accepted (`lit_key_lt`); any other key type refuses (fail-closed).
fn lit_maps_ordered(lits: &[LitNode], atoms: &[alloc::string::String], n: u32) -> bool {
    if (n as usize) >= lits.len() {
        return false;
    }
    let mut seen = alloc::vec::Vec::new();
    seen.resize(lits.len(), false);
    let mut work = alloc::vec::Vec::new();
    seen[n as usize] = true;
    work.push(n);
    let mut ok = true;
    let mut cur = 0;
    while ok && cur < work.len() {
        let node = &lits[work[cur] as usize];
        if !lit_map_keys_ordered(lits, atoms, node) || !lit_children_in_range(node, lits.len()) {
            ok = false;
        } else {
            lit_push_children(node, &mut seen, &mut work);
        }
        cur += 1;
    }
    ok
}

/// A map node's keys strictly ascend (`lit_key_lt`); other nodes and maps of at most one key pass.
fn lit_map_keys_ordered(lits: &[LitNode], atoms: &[alloc::string::String], node: &LitNode) -> bool {
    match node {
        LitNode::Map { keys, .. } => {
            let mut ok = true;
            let mut j = 1;
            while ok && j < keys.len() {
                if !lit_key_lt(lits, atoms, keys[j - 1], keys[j]) {
                    ok = false;
                }
                j += 1;
            }
            ok
        }
        _ => true,
    }
}

/// `a < b` in beamrt's order of simple flat-map keys (`term::simple_key_order`): numbers before
/// atoms, small integers by value, atoms by name bytes (`term::cmp_atoms`). Any other key, or an
/// index out of range, is `false`.
fn lit_key_lt(lits: &[LitNode], atoms: &[alloc::string::String], a: u32, b: u32) -> bool {
    if (a as usize) >= lits.len() || (b as usize) >= lits.len() {
        return false;
    }
    match &lits[a as usize] {
        LitNode::Small(x) => match &lits[b as usize] {
            LitNode::Small(y) => *x < *y,
            LitNode::Atom(_) => true,
            _ => false,
        },
        LitNode::Atom(x) => match &lits[b as usize] {
            LitNode::Atom(y) => lit_atom_lt(atoms, *x, *y),
            _ => false,
        },
        _ => false,
    }
}

/// Atom `x` before atom `y` by name bytes (both in range).
fn lit_atom_lt(atoms: &[alloc::string::String], x: u32, y: u32) -> bool {
    if (x as usize) >= atoms.len() || (y as usize) >= atoms.len() {
        return false;
    }
    let a: &str = &atoms[x as usize];
    let b: &str = &atoms[y as usize];
    crate::beam::keys::cmp_bytes(a.as_bytes(), b.as_bytes()) < 0
}


/// `LitRowOk` (Lean: `Sim/F0/ConstLit.lean`; `LeaSym d (.Literal lit)` writes
/// `env.syms (.Literal lit)`, whose value is `LitWordRepr` (B3, LIT-VALUE-FROM-VERIFY (1)) under
/// `LitKindsCovered p lit`, checked here): a pointer literal of covered kinds, a run of moves, then
/// `LeaSym d (Literal lit)` into a general register that is not pinned, and the next row right
/// after it, where `dst` is in `d` and every other value it locates is where the moves put it
/// from this row's location, not in `d`.
fn lit_row(fx: &Fx, prog: &LowProgram, i: usize, dst: ValId, lit: u32) -> Result<(), u16> {
    if !fx.ty_is(dst, ValType::Term) {
        return Err(78);
    }
    let why = lit_admitted(&prog.literals, &prog.atom_table, lit);
    if why != 0 {
        return Err(why);
    }
    let k = fx.op_at(i) as usize;
    let m1 = moves_end(&fx.mf.ops, k);
    let d = match fx.op(m1) {
        Some(MachOp::LeaSym { dst: d, sym: SymRef::Literal(n) }) => {
            if n == lit {
                d
            } else {
                return Err(79);
            }
        }
        _ => return Err(79),
    };
    if !(is_gpr(d) && !pinned(&fx.a, d) && fx.moves_ok(k, m1) && fx.op_at(i + 1) == (m1 + 1) as u32) {
        return Err(79);
    }
    let r2 = match fx.row(i + 1) {
        Some(r) => r,
        None => return Err(80),
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        if !lit_loc_ok(fx, i, k, m1, d, dst, r2.loc[j]) {
            ok = false;
        }
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(80)
    }
}

/// A location at the row after `lit_row`'s `LeaSym`: `dst` is in `d`; any other value is where the
/// moves put it from its location here, and not in `d`.
fn lit_loc_ok(fx: &Fx, i: usize, k: usize, m1: usize, d: u8, dst: ValId, e: LocEntry) -> bool {
    let l2 = src_of_vloc(e.loc);
    if e.id == dst.0 {
        return l2 == Src::Reg(d);
    }
    if !fx.src_ok(l2) || l2 == Src::Reg(d) {
        return false;
    }
    match fx.loc(i, e.id) {
        Some(l) => fx.msrc(k, m1, l2) == src_of_vloc(l),
        None => false,
    }
}

/// `ConsRowOk` (Lean: `Sim/F0/ConsGet.lean`): `ConsHead` / `ConsTail { dst, list }` of `Term`
/// values is a run of moves, then `Load d, [r, off]` with `r` holding `list` after the moves and
/// `off` the cell word's offset from the list pointer (`-TAG_PRIMARY_LIST` for the head,
/// `8 - TAG_PRIMARY_LIST` for the tail), into a general register that is not pinned, and the
/// next row right after it, where `dst` is in `d` and every other value is where the moves put
/// it, not in `d` (`lit_loc_ok`'s rule).
fn cons_row(fx: &Fx, i: usize, dst: ValId, list: ValId, tail: bool) -> Result<(), u16> {
    if !fx.ty_is(dst, ValType::Term) || !fx.ty_is(list, ValType::Term) {
        return Err(90);
    }
    let want = cons_off(tail);
    let k = fx.op_at(i) as usize;
    // The load is the row's last op (a `Load` is a move by shape; `moves_ok` refuses one from a
    // base other than SP / CTX, so the moves before it are data moves).
    let n = fx.op_at(i + 1) as usize;
    if n <= k || n > fx.mf.ops.len() {
        return Err(90);
    }
    let m1 = n - 1;
    let (d, b) = match fx.op(m1) {
        Some(MachOp::Load { dst: d, base: b, off }) => {
            if off == want {
                (d, b)
            } else {
                return Err(90);
            }
        }
        _ => return Err(90),
    };
    if !(is_gpr(d) && is_gpr(b) && !pinned(&fx.a, d) && fx.src_ok(Src::Reg(b)) && fx.moves_ok(k, m1)) {
        return Err(90);
    }
    let base_ok = match fx.loc(i, list.0) {
        Some(l) => fx.msrc(k, m1, Src::Reg(b)) == src_of_vloc(l),
        None => false,
    };
    if !base_ok {
        return Err(90);
    }
    let r2 = match fx.row(i + 1) {
        Some(r) => r,
        None => return Err(91),
    };
    let mut j = 0;
    let mut ok = true;
    while j < r2.loc.len() {
        if !lit_loc_ok(fx, i, k, m1, d, dst, r2.loc[j]) {
            ok = false;
        }
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(91)
    }
}

/// The offset of a cons cell's head (`false`) or tail (`true`) word from the list pointer.
fn cons_off(tail: bool) -> i32 {
    if tail {
        8 - (crate::abi::TAG_PRIMARY_LIST as i32)
    } else {
        -(crate::abi::TAG_PRIMARY_LIST as i32)
    }
}

/// Row `k` of `blk` is its terminator's, a `Branch`.
fn at_branch(blk: &SsaBlock, k: usize) -> bool {
    if k != blk.instrs.len() {
        return false;
    }
    matches!(blk.term, SsaTerm::Branch { .. })
}

/// Row `i`, position `k` of block `b`: a `Branch`'s row has no code, every other row has.
fn check_row(fx: &Fx, prog: &LowProgram, b: usize, k: usize, i: usize) -> Result<(), u16> {
    let blk = &fx.f.blocks[b];
    if at_branch(blk, k) {
        branch_row(fx, i, blk)
    } else {
        code_row(fx, prog, b, k, i)
    }
}

/// The row's form (`RowCert`, `TailRowCert`) and the `Cert.WellFormed` fields at the row.
fn code_row(fx: &Fx, prog: &LowProgram, b: usize, k: usize, i: usize) -> Result<(), u16> {
    let blk = &fx.f.blocks[b];
    let r = match fx.row(i) {
        Some(r) => r,
        None => return Err(41),
    };
    if r.op_at == NONE || r.op_at as usize >= fx.mf.ops.len() {
        return Err(42);
    }
    if r.ret_op_at != NONE || !r.loc_across.is_empty() {
        return Err(43);
    }
    // `locs`, and the list is ascending (a function).
    let mut j = 0;
    let mut locs_ok = true;
    while j < r.loc.len() {
        if !loc_ok(fx, r.loc[j].loc) || (j > 0 && r.loc[j - 1].id >= r.loc[j].id) {
            locs_ok = false;
        }
        j += 1;
    }
    if !locs_ok {
        return Err(44);
    }
    if k < blk.instrs.len() {
        let ins = &blk.instrs[k];
        // `flowInstr`: values other than the row's destination live at the next row are live here.
        let dst = match ins {
            SsaInstr::ConstLiteral { dst, .. } => Some(*dst),
            SsaInstr::ConsHead { dst, .. } | SsaInstr::ConsTail { dst, .. } => Some(*dst),
            _ => const_dst(ins),
        };
        let r2 = match fx.row(i + 1) {
            Some(r2) => r2,
            None => return Err(45),
        };
        let mut j = 0;
        let mut flow_ok = true;
        while j < r2.loc.len() {
            let is_dst = match dst {
                Some(d) => d.0 == r2.loc[j].id,
                None => false,
            };
            if !is_dst && fx.loc(i, r2.loc[j].id).is_none() {
                flow_ok = false;
            }
            j += 1;
        }
        if !flow_ok {
            return Err(46);
        }
        match ins {
            SsaInstr::RedsCheck { .. } => reds_row(fx, i),
            SsaInstr::ConstLiteral { dst, lit } => lit_row(fx, prog, i, *dst, *lit),
            SsaInstr::ConsHead { dst, list } => cons_row(fx, i, *dst, *list, false),
            SsaInstr::ConsTail { dst, list } => cons_row(fx, i, *dst, *list, true),
            SsaInstr::Prim { .. } => prim_row(fx, i, blk, k),
            _ => silent_row(fx, i, ins),
        }
    } else {
        let t = &blk.term;
        // `usesTerm`.
        if !uses_term_ok(fx, i, t) {
            return Err(47);
        }
        match t {
            SsaTerm::Jump { target, args } => {
                // `flowEdge`: values live at the target that are not its parameters.
                let tb = target.0 as usize;
                if tb >= fx.f.blocks.len() {
                    return Err(48);
                }
                let tr = match fx.row(fx.block_row[tb] as usize) {
                    Some(tr) => tr,
                    None => return Err(17),
                };
                let mut j = 0;
                let mut flow_ok = true;
                while j < tr.loc.len() {
                    let id = tr.loc[j].id;
                    if !contains_val(&fx.f.blocks[tb].params, id) && fx.loc(i, id).is_none() {
                        flow_ok = false;
                    }
                    j += 1;
                }
                if !flow_ok {
                    return Err(49);
                }
                jump_row(fx, i, tb, args)
            }
            SsaTerm::Switch { val, kind, cases, default, default_args } => {
                switch_row(fx, i, *val, *kind, cases, *default, default_args)
            }
            SsaTerm::Return(vs) => return_row(fx, i, vs),
            SsaTerm::Raise { class, reason } => raise_row(fx, i, *class, *reason),
            SsaTerm::TailCallBif {
                mod_atom,
                fun_atom,
                args,
            } => tail_bif_row(fx, prog, i, *mod_atom, *fun_atom, args),
            SsaTerm::TailCallDirect { callee, args } => tail_direct_row(fx, prog, i, callee.0, args),
            _ => Err(50),
        }
    }
}

/// One block's rows added to the row count `n`: the new count and whether it stays a `u32` of at
/// most `NONE` (`n` unchanged when it would not).
fn row_step(n: u32, add: usize) -> (u32, bool) {
    if add < (NONE - n) as usize {
        (n + add as u32 + 1, true)
    } else {
        (n, false)
    }
}

/// **CUT-STRUCT-UNCHECKED**: the structural part of [`check_func_cert`], every check that reads
/// neither the certificate's rows nor the selection's equivalence with the source (reason codes
/// 51, 52, 59, 64, 67, 68, 69, 60, 58, 54, 55, 57, 65, 70, 71, then 61, 62, 63, 66, and 102, 103, 105 to 115). The cut route
/// (`certcheck_mach::check_function_cut`) runs it before the segment producer; the strict route runs the
/// same checks inside `check_func_cert`. Both call the same named predicates; only the inline
/// comparisons of the prelude appear twice (ids, module, parameter count, op count, the label
/// table, frame parity, the CSR mask). The cut route's soundness is proved of this body
/// (CUT-NATIVE), not borrowed from the strict route's lemmas.
pub fn check_func_struct(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
) -> Result<(), CertReject> {
    if fi >= prog.functions.len() {
        return Err(CertReject { why: 51, row: 0 });
    }
    let f = &prog.functions[fi].ssa;
    if mf.id != f.id || f.blocks.is_empty() {
        return Err(CertReject { why: 52, row: 0 });
    }
    if mf.mod_atom != f.mod_atom {
        return Err(CertReject { why: 59, row: 0 });
    }
    let a = arch_of(target);
    // Reason 64, cut form: the parameter count is the entry block's. The strict route also
    // requires every parameter in an argument register (`nparams <= c_args`, the boot's lanes);
    // the cut route places parameters past the argument registers in the context's x-register
    // words (`certcheck_mach::cut_args_fit` / `cut_abi`, refused `CUT_ABI` beyond them), so that
    // bound is not repeated here (the boot's model of those words: G7 BOOT-ARGS-CTXWORDS; the
    // native step's gap: CUT-NPARAMS; their upper bound stays `cut_args_fit`).
    if mf.nparams as usize != f.blocks[0].params.len() {
        return Err(CertReject { why: 64, row: 0 });
    }
    if !entry_params_term(f) {
        return Err(CertReject { why: 67, row: 0 });
    }
    if !export_arities_ok(prog, f) {
        return Err(CertReject { why: 68, row: 0 });
    }
    if !no_literal_lea(mf) {
        return Err(CertReject { why: 69, row: 0 });
    }
    let mut block_row = alloc::vec::Vec::new();
    let mut n = 0u32;
    let mut b = 0;
    let mut rows_ok = true;
    while b < f.blocks.len() && rows_ok {
        block_row.push(n);
        let (n2, fits) = row_step(n, f.blocks[b].instrs.len());
        rows_ok = fits;
        n = n2;
        b += 1;
    }
    if !rows_ok {
        return Err(CertReject { why: 60, row: 0 });
    }
    if mf.ops.len() > (NONE as usize) - 3 {
        return Err(CertReject { why: 58, row: 0 });
    }
    let mut label_at = alloc::vec::Vec::new();
    label_at.resize(mf.num_labels as usize, NONE);
    let mut i = 0;
    let mut labels_ok = true;
    while i < mf.ops.len() {
        if let MachOp::Label(l) = mf.ops[i] {
            if (l as usize) >= label_at.len() || label_at[l as usize] != NONE {
                labels_ok = false;
            } else {
                label_at[l as usize] = i as u32;
            }
        }
        i += 1;
    }
    if !labels_ok {
        return Err(CertReject { why: 54, row: 0 });
    }
    let frame = mf.frame_size as u64;
    if !frame_parity_ok(frame, a.ra_push as u64) {
        return Err(CertReject { why: 55, row: 0 });
    }
    // The structural predicates read no certificate row: an empty certificate.
    let fx = Fx {
        save: save_bytes(&a, mf),
        a,
        f: f.clone(),
        mf: mf.clone(),
        frame,
        label_at,
        block_row,
        cert: FuncCert { rows: alloc::vec::Vec::new() },
    };
    if !frame_fits(fx.frame, fx.save) {
        return Err(CertReject { why: 57, row: 0 });
    }
    if !csr_mask_ok(&fx) {
        return Err(CertReject { why: 65, row: 0 });
    }
    if !roots_in_frame(&fx) {
        return Err(CertReject { why: 70, row: 0 });
    }
    if !csr_mask_roots_ok(&fx) {
        return Err(CertReject { why: 71, row: 0 });
    }
    // Reason 61: `frame_depth_ok` makes every `FrameEnter` / `FrameExit` carry the function's
    // frame; `SelFactsX86.frameOk` also needs that frame nonzero (with 55 and 57: aligned, holds
    // the save area, below 2^31).
    if !frame_depth_ok(&fx) || !frame_ops_nonzero(&fx.mf.ops) {
        return Err(CertReject { why: 61, row: 0 });
    }
    if !pinned_safe_cut(&fx) {
        return Err(CertReject { why: 62, row: 0 });
    }
    if !jump_distance_ok(&fx.mf.ops, &fx.label_at) {
        return Err(CertReject { why: 63, row: 0 });
    }
    if !classes_ok_cut(&fx) {
        return Err(CertReject { why: 66, row: 0 });
    }
    let why = cut_shape_why(target, prog.functions.len(), &fx);
    if why != 0 {
        return Err(CertReject { why, row: 0 });
    }
    Ok(())
}

// The conditions of `check_func_struct` that join two tests, each its own function: inline, Aeneas
// copies the rest of the body into every branch of them.
fn frame_parity_ok(frame: u64, ra_push: u64) -> bool {
    frame == 0 || (frame + ra_push) % 16 == 0
}

/// Reason 65: the mask names only registers of the target, and a function without a frame saves none.
fn csr_mask_ok(fx: &Fx) -> bool {
    if (fx.mf.saved_csr_mask as u32) >> (fx.a.csrs.len() as u32) != 0 {
        return false;
    }
    fx.frame != 0 || fx.mf.saved_csr_mask == 0
}

/// Reason 66, the cut form.
fn classes_ok_cut(fx: &Fx) -> bool {
    if !register_class_ok(fx) {
        return false;
    }
    fx.a.lr || float_neg_xmm(&fx.mf.ops)
}

/// The checks only the cut route makes (102, 103, 105 to 115): the reason code of the first that
/// fails, 0 when all pass. `nfuncs`: the program's functions.
fn cut_shape_why(target: Target, nfuncs: usize, fx: &Fx) -> u16 {
    if !call_frames_ok(target, fx) {
        return 102;
    }
    if !call_rows_ok(&fx.mf) {
        return 103;
    }
    if !ind_jumps_ok(fx) {
        return 105;
    }
    if !jumps_bound(&fx.mf.ops, &fx.label_at) {
        return 106;
    }
    if !callees_ok(&fx.mf.ops, nfuncs) {
        return 107;
    }
    if !ops_supported(&fx.mf.ops) {
        return 108;
    }
    if !load_sizes_ok(&fx.mf.ops) {
        return 109;
    }
    if !flags_defined(&fx.mf.ops, &fx.label_at, fx.a.lr) {
        return 110;
    }
    if !ends_ok(&fx.mf.ops) {
        return 111;
    }
    if !sp_stores_ok(fx) {
        return 112;
    }
    if fx.frame > STACK_GUARD + 8 {
        return 113;
    }
    if !stack_checked(fx) {
        return 114;
    }
    if !reg_roots_saved(&fx.mf) {
        return 115;
    }
    0
}

/// Op `op` is a runtime call.
fn is_call_rt(op: &MachOp) -> bool {
    matches!(op, MachOp::CallRt { .. })
}

/// Reason 102: every call runs where its frame is (`MachEv.CallSiteOk`: `entered` or no frame, and the
/// callee's alignment). In a function with a frame, every runtime call has it up (`depth`; the BEAM
/// calls are `frame_depth_ok`'s, 61). A function with no frame runs its body at the entry stack
/// pointer (x86-64: 8 mod 16), so it has no op that needs a frame (`mach::op_needs_frame`, the rule
/// the compiler picks the frame by). The strict route checks these in its call rows (`call_cert`).
fn call_frames_ok(target: Target, fx: &Fx) -> bool {
    let q = first_frame_enter(&fx.mf.ops);
    let kc = grow_label(fx);
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        let here = if fx.frame == 0 {
            !crate::mach::op_needs_frame(target, &fx.mf.ops[k])
        } else {
            !is_call_rt(&fx.mf.ops[k]) || depth(fx, q, kc, k)
        };
        if !here {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The safepoint a call that may collect names: `None` for `BifCmp` (its row collects nothing),
/// `Raise` (it does not return here) and every other op.
fn collecting_safepoint(op: &MachOp) -> Option<u32> {
    match op {
        MachOp::CallFunc { safepoint, .. } => Some(*safepoint),
        MachOp::CallInd { safepoint, .. } => Some(*safepoint),
        MachOp::CallRt { sym, safepoint } => match sym {
            RtSym::BifCmp => None,
            RtSym::Raise => None,
            _ => Some(*safepoint),
        },
        _ => None,
    }
}

/// Reason 103 at one op, `rows` the function's StackMap rows.
fn call_row_ok(op: &MachOp, rows: usize) -> bool {
    match collecting_safepoint(op) {
        Some(sp) => sp != crate::mach::NO_SAFEPOINT && (sp as usize) < rows,
        None => true,
    }
}

/// Reason 103: every call that may collect names a StackMap row, which the collector's walk finds by
/// the return address: without one it stops there and misses the roots of every frame above. The
/// strict route checks it in its call rows (`call_cert`'s `roots_after`).
fn call_rows_ok(mf: &PhysMachFunction) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < mf.ops.len() {
        if !call_row_ok(&mf.ops[k], mf.safepoints.len()) {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn is_frame_exit(op: &MachOp) -> bool {
    matches!(op, MachOp::FrameExit { .. })
}

// One-op tests, each its own function: Aeneas joins no `let` over a `match` with calls or `&&` in it.
fn is_packed_call(op: &MachOp) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => *func == NativeThunk::ApplyMfaPacked.func_id(),
        _ => false,
    }
}

fn is_cmp_zero(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::CmpRI { a, imm } => *a == r && *imm == 0,
        _ => false,
    }
}

fn is_cmp_regs(op: &MachOp, x: u8, y: u8) -> bool {
    match op {
        MachOp::CmpRR { a, b } => *a == x && *b == y,
        _ => false,
    }
}

fn is_jcc_eq(op: &MachOp) -> bool {
    match op {
        MachOp::Jcc { cond, .. } => *cond == Cond::Eq,
        _ => false,
    }
}

/// Ops `k`, `k + 1`, `k + 2` are the packed-MFA resolver's call, the test of its answer in `cret` and
/// the branch on a raise: `CallFunc ApplyMfaPacked; CmpRI cret, 0; Jcc Eq _`.
fn resolver_head(ops: &[MachOp], cret: u8, k: usize) -> bool {
    if k + 2 >= ops.len() {
        return false;
    }
    is_packed_call(&ops[k]) && is_cmp_zero(&ops[k + 1], cret) && is_jcc_eq(&ops[k + 2])
}

/// Reason 105 at op `k`: an indirect call or jump goes through `cret` at the end of a packed
/// resolver's call, `resolver_head; CallInd cret` or `resolver_head; FrameExit; TailJmpInd cret`.
fn ind_jump_ok(ops: &[MachOp], cret: u8, k: usize) -> bool {
    match &ops[k] {
        MachOp::CallInd { reg, .. } => *reg == cret && k >= 3 && resolver_head(ops, cret, k - 3),
        MachOp::TailJmpInd { reg } => {
            *reg == cret && k >= 4 && is_frame_exit(&ops[k - 1]) && resolver_head(ops, cret, k - 4)
        }
        _ => true,
    }
}

/// Reason 105: every indirect jump ends a packed resolver's call (`segprod`'s `resolver_call_at` /
/// `tail_mfa_at`, the only shapes it takes), so it goes where the resolver's answer says and none is a
/// jump-table dispatch.
fn ind_jumps_ok(fx: &Fx) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        if !ind_jump_ok(&fx.mf.ops, fx.a.ret, k) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Label `l` is bound (no `Label` binds the id `NONE`: the table has at most `NONE` entries).
fn label_bound(label_at: &[u32], l: u32) -> bool {
    if l as usize >= label_at.len() {
        return false;
    }
    label_at[l as usize] != NONE
}

/// Reason 106 at one op. It reads the op's own label, not `jump_label`, whose `NONE` means "no jump":
/// a jump to the label `NONE` is one to an unbound label.
fn jump_bound(op: &MachOp, label_at: &[u32]) -> bool {
    match op {
        MachOp::Jmp { label } => label_bound(label_at, *label),
        MachOp::Jcc { label, .. } => label_bound(label_at, *label),
        _ => true,
    }
}

/// Reason 106: every `Jmp` / `Jcc` names a bound label (`MachStep` lands at it).
fn jumps_bound(ops: &[MachOp], label_at: &[u32]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if !jump_bound(&ops[k], label_at) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// `func` is a native thunk compiled code calls by `CallFunc` (the model's `reservedThunk`,
/// `Top/MachEvInst.lean`); the other reserved ids are the runtime symbols', called by `CallRt`.
fn is_call_thunk(func: u32) -> bool {
    func == NativeThunk::CallBifDirect.func_id()
        || func == NativeThunk::ApplyMfaPacked.func_id()
        || func == NativeThunk::RecvNext.func_id()
        || func == NativeThunk::FlatMapPut1.func_id()
        || func == NativeThunk::FlatMapGet1.func_id()
}

/// Reason 107 at one op: `CallFunc` names a function of the program or one of the call thunks,
/// `TailJmpFunc` a function of the program.
fn callee_ok(op: &MachOp, nfuncs: usize) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => (*func as usize) < nfuncs || is_call_thunk(*func),
        MachOp::TailJmpFunc { func } => (*func as usize) < nfuncs,
        _ => true,
    }
}

fn callees_ok(ops: &[MachOp], nfuncs: usize) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if !callee_ok(&ops[k], nfuncs) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Reason 108 at one op, a **scope narrowing** (`SCOPE_REJECT`, CUT-OPS-FLOAT-DIV): the cut route
/// takes no division and no float arithmetic, whose steps have a side condition the cut checker does
/// not discharge, and no `RecvWait`, whose row may stay at its own call and poll again
/// (`MachEv.Resume.poll`): the run's proof steps past every call. The producer refuses them where its
/// walk reaches one.
fn op_supported(op: &MachOp) -> bool {
    match op {
        MachOp::DivRem { .. } => false,
        MachOp::FloatBin { .. } => false,
        MachOp::FloatSqrt { .. } => false,
        MachOp::FloatNeg { .. } => false,
        MachOp::FloatToInt { .. } => false,
        MachOp::CallRt { sym, .. } => !matches!(sym, RtSym::RecvWait),
        _ => true,
    }
}

fn ops_supported(ops: &[MachOp]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if !op_supported(&ops[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Reason 109 at one op: an indexed load reads 1, 2, 4 or 8 bytes.
fn load_size_ok(op: &MachOp) -> bool {
    match op {
        MachOp::LoadIdx { size, .. } => *size == 1 || *size == 2 || *size == 4 || *size == 8,
        _ => true,
    }
}

fn load_sizes_ok(ops: &[MachOp]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if !load_size_ok(&ops[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// A condition's bit in a set of conditions.
fn cond_bit(c: Cond) -> u32 {
    match c {
        Cond::Eq => 1,
        Cond::Ne => 2,
        Cond::Lt => 4,
        Cond::Le => 8,
        Cond::Gt => 16,
        Cond::Ge => 32,
        Cond::Ult => 64,
        Cond::Ule => 128,
        Cond::Ugt => 256,
        Cond::Uge => 512,
        Cond::Ovf => 1024,
        Cond::NoOvf => 2048,
        Cond::MulOvf => 4096,
        Cond::Unord => 8192,
        Cond::Ord => 16384,
    }
}

/// The conditions a compare of two words defines (all but `MulOvf`, `Unord`, `Ord`).
const FLAGS_INT: u32 = 4095;
/// Those an addition defines: `Eq`, `Ne`, `Ovf`, `NoOvf`.
const FLAGS_ADD: u32 = 3075;
/// Those a zero test defines: `Eq`, `Ne`.
const FLAGS_ZERO: u32 = 3;
const FLAGS_ALL: u32 = 32767;

/// The conditions an ALU op defines (`MState.alu`); a logic op sets the flags on x86-64 only.
fn alu_flags(op: AluOp, lr: bool) -> u32 {
    match op {
        AluOp::Add => FLAGS_ADD,
        AluOp::Sub => FLAGS_INT,
        AluOp::Mul => 0,
        AluOp::And | AluOp::Or | AluOp::Xor => {
            if lr {
                0
            } else {
                FLAGS_INT
            }
        }
    }
}

/// The conditions defined after `op`, those before it being `before`: an op that sets the flags, one
/// that leaves them alone, or any other (none is defined). A `Label` is `flags_defined`'s.
fn flags_after(op: &MachOp, before: u32, lr: bool) -> u32 {
    match op {
        MachOp::CmpRR { .. } => FLAGS_INT,
        MachOp::CmpRI { .. } => FLAGS_INT,
        MachOp::AluRR { op, .. } => alu_flags(*op, lr),
        MachOp::AluRI { op, .. } => alu_flags(*op, lr),
        MachOp::Shift { amt, .. } => {
            if lr || *amt % 64 == 0 {
                0
            } else {
                FLAGS_ZERO
            }
        }
        MachOp::MulOvf { .. } => cond_bit(Cond::MulOvf),
        MachOp::MovRR { .. } => before,
        MachOp::MovRI { .. } => before,
        MachOp::Load { .. } => before,
        MachOp::Store { .. } => before,
        MachOp::Lea { .. } => before,
        MachOp::LoadIdx { .. } => before,
        MachOp::Bswap { .. } => before,
        MachOp::LeaSym { .. } => before,
        MachOp::PrimDesc { .. } => before,
        MachOp::SetCC { .. } => before,
        MachOp::Jcc { .. } => before,
        _ => 0,
    }
}

/// The conditions `op` reads.
fn flags_read(op: &MachOp) -> u32 {
    match op {
        MachOp::SetCC { cond, .. } => cond_bit(*cond),
        MachOp::Jcc { cond, .. } => cond_bit(*cond),
        _ => 0,
    }
}

fn label_of(op: &MachOp) -> u32 {
    match op {
        MachOp::Label(l) => *l,
        _ => NONE,
    }
}

/// The conditions common to every way into each label: the straight code before it (`flags_after`
/// from the label before that, none defined there) and before every jump to it.
fn label_flags(ops: &[MachOp], nlabels: usize, lr: bool) -> alloc::vec::Vec<u32> {
    let mut ins: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
    ins.resize(nlabels, FLAGS_ALL);
    let mut before: u32 = 0;
    let mut k = 0;
    while k < ops.len() {
        let l = label_of(&ops[k]);
        let j = jump_label(&ops[k]);
        if l != NONE {
            if (l as usize) < ins.len() {
                let known = ins[l as usize];
                ins[l as usize] = known & before;
            }
            before = 0;
        } else {
            if j != NONE && (j as usize) < ins.len() {
                let known = ins[j as usize];
                ins[j as usize] = known & before;
            }
            before = flags_after(&ops[k], before, lr);
        }
        k += 1;
    }
    ins
}

/// Reason 110: every condition a `SetCC` / `Jcc` reads is defined there (`MachStep` has no step at an
/// undefined one; the producer folds a cold stub's `Jcc` without reading its condition). The
/// conditions defined before an op are followed along the code; at a label they are those common to
/// every way in (`label_flags`, which looks through one label: the term comparison's fast and slow
/// paths compare, then share one `Jcc`).
fn flags_defined(ops: &[MachOp], label_at: &[u32], lr: bool) -> bool {
    let ins = label_flags(ops, label_at.len(), lr);
    let mut here: u32 = 0;
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        let l = label_of(&ops[k]);
        if l != NONE {
            here = if (l as usize) < ins.len() { ins[l as usize] } else { 0 };
        } else {
            let read = flags_read(&ops[k]);
            if here & read != read {
                ok = false;
            }
            here = flags_after(&ops[k], here, lr);
        }
        k += 1;
    }
    ok
}

/// `op` never falls through to the next op.
fn is_end(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::Ret | MachOp::Trap | MachOp::Jmp { .. } | MachOp::TailJmpFunc { .. } | MachOp::TailJmpInd { .. }
    )
}

/// Reason 111: the function has code, and its last op does not fall off the end.
fn ends_ok(ops: &[MachOp]) -> bool {
    let n = ops.len();
    if n == 0 {
        false
    } else {
        is_end(&ops[n - 1])
    }
}

/// The offset `op` stores 8 bytes at from the stack pointer `sp`, if it does.
fn sp_store_off(op: &MachOp, sp: u8) -> Option<i32> {
    match op {
        MachOp::Store { base, off, .. } => {
            if *base == sp {
                Some(*off)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Reason 112: a store off the stack pointer runs with the frame up and writes in the frame. With the
/// frame down it would write the return address or the caller's frame; in a cold stub the producer
/// folds, no walk sees it. (Reason 113, the frame in the checker's stack window `STACK_GUARD + 16`
/// with the return address, is `check_func_struct`'s own.)
fn sp_stores_ok(fx: &Fx) -> bool {
    let q = first_frame_enter(&fx.mf.ops);
    let kc = grow_label(fx);
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        if let Some(off) = sp_store_off(&fx.mf.ops[k], fx.a.sp) {
            if !depth(fx, q, kc, k) || off < 0 || off as u64 + 8 > fx.frame {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

/// Root `r` is no register root, or names (by its index among the target's CSRs) a register of the
/// saved-CSR mask `mask`.
fn reg_root_saved(r: &crate::abi::StackMapRoot, mask: u8) -> bool {
    if r.loc_kind != crate::abi::GcLocKind::PhysReg {
        return true;
    }
    let i = r.reg_or_slot;
    if i < 0 || i >= 8 {
        return false;
    }
    (mask >> (i as u32)) & 1 == 1
}

/// Reason 115: every register root of every StackMap row is a register this function saves, so the
/// collector finds the caller's copy in the frame's save area (`FrameCert.regs`, CUT-P-CALLEE). Not
/// part of `csr_mask_roots_ok` (71), which the strict route shares.
fn reg_roots_saved(mf: &PhysMachFunction) -> bool {
    let mut s = 0;
    let mut ok = true;
    while s < mf.safepoints.len() {
        let rs = &mf.safepoints[s].roots;
        let mut j = 0;
        while j < rs.len() {
            if !reg_root_saved(&rs[j], mf.saved_csr_mask) {
                ok = false;
            }
            j += 1;
        }
        s += 1;
    }
    ok
}

/// `op` pushes the frame of a compiled function: `CallInd`, or `CallFunc` of no call thunk.
fn pushes_frame(op: &MachOp) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => !is_call_thunk(*func),
        MachOp::CallInd { .. } => true,
        _ => false,
    }
}

/// Every `Jmp` / `Jcc` to label `l` is op `at`.
fn only_jump_at(ops: &[MachOp], l: u32, at: usize) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if jump_label(&ops[k]) == l && k != at {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The cold side of the stack check at label `lg`, whose hot side goes on at label `lb`:
/// `Label lg; GrowStack; Jmp lb`, entered only by the check's `Jcc` at `jcc`, and `lb` jumped to only
/// from here.
fn grow_side_ok(fx: &Fx, lg: u32, lb: u32, jcc: usize) -> bool {
    let kc = fx.label_pos(lg);
    if kc == NONE || kc == 0 {
        return false;
    }
    let g = kc as usize;
    if g + 2 >= fx.mf.ops.len() {
        return false;
    }
    let grows = match &fx.mf.ops[g + 1] {
        MachOp::GrowStack { frame } => fx.frame <= *frame as u64,
        _ => false,
    };
    let back = match &fx.mf.ops[g + 2] {
        MachOp::Jmp { label } => *label == lb,
        _ => false,
    };
    grows
        && back
        && is_end(&fx.mf.ops[g - 1])
        && only_jump_at(&fx.mf.ops, lg, jcc)
        && only_jump_at(&fx.mf.ops, lb, g + 2)
}

/// The stack check right before the `FrameEnter` at `q` (`probe_ok`'s ops, placed by the
/// `FrameEnter`): `Lea s0, [SP - nn]; Load s1, [ctx + STACK_LIMIT]; CmpRR s0, s1; Jcc Ult lg;
/// Label lb`, `nn` at least the frame and a return address.
fn stack_check_at(fx: &Fx, q: usize) -> bool {
    if q < 5 {
        return false;
    }
    let (s0, off) = match &fx.mf.ops[q - 5] {
        MachOp::Lea { dst, base, off } => {
            if *base == fx.a.sp {
                (*dst, *off)
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let s1 = match &fx.mf.ops[q - 4] {
        MachOp::Load { dst, base, off } => {
            if *base == fx.a.ctx && *off == CTX_OFF_STACK_LIMIT {
                *dst
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let lg = match &fx.mf.ops[q - 2] {
        MachOp::Jcc { cond, label } => {
            if *cond == Cond::Ult {
                *label
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let lb = label_of(&fx.mf.ops[q - 1]);
    let nn = -(off as i64);
    is_cmp_regs(&fx.mf.ops[q - 3], s0, s1)
        && lb != NONE
        && nn >= 0
        && (nn as u64) >= fx.frame + 8
        && s0 != s1
        && is_gpr(s0)
        && is_gpr(s1)
        && !pinned(&fx.a, s0)
        && !pinned(&fx.a, s1)
        && grow_side_ok(fx, lg, lb, q - 2)
}

/// Reason 114: a function that calls a compiled function checks the stack limit before every
/// `FrameEnter`, so its callee is entered with the stack guard below it (`EntryInit`'s
/// `stack_limit`). A function with no such call may run in the guard itself (113). The strict route
/// checks it in its entry (`entry_cert` / `probe_ok`).
fn stack_checked(fx: &Fx) -> bool {
    let mut calls = false;
    let mut checked = true;
    let mut k = 0;
    while k < fx.mf.ops.len() {
        if pushes_frame(&fx.mf.ops[k]) {
            calls = true;
        }
        if is_frame_enter(&fx.mf.ops[k]) && !stack_check_at(fx, k) {
            checked = false;
        }
        k += 1;
    }
    !calls || checked
}

fn is_frame_enter(op: &MachOp) -> bool {
    matches!(op, MachOp::FrameEnter { .. })
}

/// The size a `FrameEnter` / `FrameExit` carries (`NONE`: another op).
fn frame_op_size(op: &MachOp) -> u32 {
    match op {
        MachOp::FrameEnter { frame } => *frame,
        MachOp::FrameExit { frame } => *frame,
        _ => NONE,
    }
}

/// No `FrameEnter` / `FrameExit` of size 0 (`SelFactsX86.frameOk`: `fr != 0`).
fn frame_ops_nonzero(ops: &[MachOp]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if frame_op_size(&ops[k]) == 0 {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// `FloatNeg`'s operands are XMM registers (`true` for any other op).
fn float_neg_ok(op: &MachOp) -> bool {
    match op {
        MachOp::FloatNeg { dst, src } => xmm(*dst) && xmm(*src),
        _ => true,
    }
}

/// Reason 66, the part `op_class_ok` leaves to the strict route's rows: on x86-64 every
/// `FloatNeg` names XMM registers (`SelFactsX86.hfreg`).
fn float_neg_xmm(ops: &[MachOp]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        if !float_neg_ok(&ops[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Reason 62, cut form (`PINNED-SAFE` but the heap top): no local op writes SP, `ctx` or the
/// return-address register, and none writes a configuration register. A write of the heap top
/// (the inline allocation's `Add heap, imm`) is the cut checker's to judge: it accepts a heap
/// register write only as `heap0 + k` within the room the heap check gave
/// (`certcheck_mach::heap_reg_rises` / `heap_bump_ok`), so the strict route's blanket refusal is
/// not repeated here.
fn pinned_safe_cut(fx: &Fx) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        let d = local_dst(&fx.mf.ops[k]);
        let cfg = writes_config(&fx.mf.ops[k]);
        if cfg || (d != NO_REG && d != fx.a.heap && pinned(&fx.a, d)) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The certified build's verdict on function `fi` (`Ok`: the certificate proves every row).
pub fn check_func_cert(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    cert: &FuncCert,
) -> Result<(), CertReject> {
    if fi >= prog.functions.len() {
        return Err(CertReject { why: 51, row: 0 });
    }
    let f = &prog.functions[fi].ssa;
    if mf.id != f.id || f.blocks.is_empty() {
        return Err(CertReject { why: 52, row: 0 });
    }
    // The Mach function belongs to the SSA function's module.
    if mf.mod_atom != f.mod_atom {
        return Err(CertReject { why: 59, row: 0 });
    }
    let a = arch_of(target);
    // The Mach function takes the entry block's parameters, at most `CTX_X_MAX_ARGS` of them (the
    // first in argument registers, the rest in x registers: `arg_src`).
    if mf.nparams as usize != f.blocks[0].params.len() || mf.nparams as usize > CTX_X_MAX_ARGS {
        return Err(CertReject { why: 64, row: 0 });
    }
    // The boot enters with tagged terms in the argument registers: every entry parameter is a
    // `Term` (`MachBoot`'s lanes).
    if !entry_params_term(f) {
        return Err(CertReject { why: 67, row: 0 });
    }
    // Every export naming this function calls it with its entry block's arity (ENTRY-LINK).
    if !export_arities_ok(prog, f) {
        return Err(CertReject { why: 68, row: 0 });
    }
    // A literal-pool address (`LeaSym _ (Literal _)`) is admitted on x86-64 only, where the
    // headline carries its value (LIT-VALUE-FROM-VERIFY: `lit_row` checks the row and refuses the
    // kinds the certified build refuses, 78 / 81 / 82 / 83 / 89) and its data relocation
    // (ISA-DATA-RELOC); the other targets still refuse it.
    if !literal_lea_ok(prog, target, mf) {
        return Err(CertReject { why: 69, row: 0 });
    }
    // Rows: one per instruction and one per terminator, block by block (`blockPc`).
    let mut block_row = alloc::vec::Vec::new();
    let mut n = 0u32;
    let mut b = 0;
    let mut rows_ok = true;
    while b < f.blocks.len() && rows_ok {
        block_row.push(n);
        // The row count stays a `u32` of at most `NONE` (no wrap-around).
        let (n2, fits) = row_step(n, f.blocks[b].instrs.len());
        rows_ok = fits;
        n = n2;
        b += 1;
    }
    if !rows_ok {
        return Err(CertReject { why: 60, row: 0 });
    }
    if cert.rows.len() != n as usize {
        return Err(CertReject { why: 53, row: 0 });
    }
    // Op positions are stored as `u32` (`op_at`, the label table, `mend + 3`): the ops fit below
    // `NONE - 3`.
    if mf.ops.len() > (NONE as usize) - 3 {
        return Err(CertReject { why: 58, row: 0 });
    }
    // `ProgOk.labels`: each label bound once.
    let mut label_at = alloc::vec::Vec::new();
    label_at.resize(mf.num_labels as usize, NONE);
    let mut i = 0;
    let mut labels_ok = true;
    while i < mf.ops.len() {
        if let MachOp::Label(l) = mf.ops[i] {
            if (l as usize) >= label_at.len() || label_at[l as usize] != NONE {
                labels_ok = false;
            } else {
                label_at[l as usize] = i as u32;
            }
        }
        i += 1;
    }
    if !labels_ok {
        return Err(CertReject { why: 54, row: 0 });
    }
    let frame = mf.frame_size as u64;
    // `parity`.
    if !(frame == 0 || (frame + a.ra_push as u64) % 16 == 0) {
        return Err(CertReject { why: 55, row: 0 });
    }
    let fx = Fx {
        save: save_bytes(&a, mf),
        a,
        f: f.clone(),
        mf: mf.clone(),
        frame,
        label_at,
        block_row,
        cert: cert.clone(),
    };
    // `FrameFits`: a frame holds its save area and fits in 31 bits.
    if !frame_fits(fx.frame, fx.save) {
        return Err(CertReject { why: 57, row: 0 });
    }
    // The saved-CSR mask names only the target's CSRs, and none without a frame.
    if (fx.mf.saved_csr_mask as u32) >> (fx.a.csrs.len() as u32) != 0
        || (fx.frame == 0 && fx.mf.saved_csr_mask != 0)
    {
        return Err(CertReject { why: 65, row: 0 });
    }
    // `RootsInFrame`, once per function: every frame-slot root of every StackMap row lies in the
    // slot area (the collector's walk reads them below `stackTop`, `CurRootsInStack`).
    if !roots_in_frame(&fx) {
        return Err(CertReject { why: 70, row: 0 });
    }
    // `SavedCsrMask`: the collector finds the callers' CSR roots in this frame's save slots
    // (`MachEv.frameLoc`) by the mask each StackMap row carries; it must be the function's.
    if !csr_mask_roots_ok(&fx) {
        return Err(CertReject { why: 71, row: 0 });
    }
    if !entry_cert(&fx) {
        return Err(CertReject { why: 56, row: 0 });
    }
    let mut b = 0;
    let mut res = Ok(());
    while b < f.blocks.len() && res.is_ok() {
        res = check_block(&fx, prog, b);
        b += 1;
    }
    if res.is_ok() && !frame_depth_ok(&fx) {
        return Err(CertReject { why: 61, row: 0 });
    }
    if res.is_ok() && !pinned_safe_ok(&fx) {
        return Err(CertReject { why: 62, row: 0 });
    }
    if res.is_ok() && !jump_distance_ok(&fx.mf.ops, &fx.label_at) {
        return Err(CertReject { why: 63, row: 0 });
    }
    if res.is_ok() && !register_class_ok(&fx) {
        return Err(CertReject { why: 66, row: 0 });
    }
    res
}

// ---------------------------------------------------------------------------------------------
// Register classes on x86-64 (`EncodedX86`, `Sim/MachToIsa/X86EmitOp.lean`): the per-op emitter
// encodes a GPR operand in 4 bits and an XMM operand as `32 + n`, `n < 16`, without checking.
// ---------------------------------------------------------------------------------------------

/// An x86-64 GPR (`r < 16`).
fn gpr16(r: u8) -> bool {
    r < 16
}

/// An x86-64 XMM register (`X86Fpr`: `32 <= r < 48`).
fn xmm(r: u8) -> bool {
    r >= 32 && r < 48
}

/// `X86Tracked`: a GPR or an XMM register.
fn tracked(r: u8) -> bool {
    gpr16(r) || xmm(r)
}

/// `MachIntCond`: an integer condition (not a `FloatCmp` parity condition).
fn int_cond(c: &Cond) -> bool {
    !matches!(c, Cond::Unord | Cond::Ord)
}

/// `floatCommutes`.
fn float_commutes(op: &crate::mach::FloatBin) -> bool {
    matches!(op, crate::mach::FloatBin::Add | crate::mach::FloatBin::Mul)
}

/// The register classes of one op: `EncodedX86` on the data ops (`EffectOp`), and
/// `EncodedPatchedX86`'s GPR for `LeaSym`'s and `PrimDesc`'s destinations; other ops carry no
/// register class here.
fn op_class_ok(op: &MachOp) -> bool {
    match op {
        MachOp::MovRR { dst, src } => tracked(*dst) && tracked(*src),
        MachOp::AluRR { dst, src, .. } => gpr16(*dst) && gpr16(*src),
        MachOp::CmpRR { a, b } => gpr16(*a) && gpr16(*b),
        MachOp::MulOvf { dst, src } => gpr16(*dst) && gpr16(*src),
        MachOp::MovRI { dst, .. } => gpr16(*dst),
        MachOp::AluRI { dst, .. } => gpr16(*dst),
        MachOp::CmpRI { a, .. } => gpr16(*a),
        MachOp::Shift { dst, .. } => gpr16(*dst),
        MachOp::Bswap { dst, .. } => gpr16(*dst),
        MachOp::RorRI { dst, .. } => gpr16(*dst),
        MachOp::Load { dst, base, .. } => tracked(*dst) && gpr16(*base),
        MachOp::Store { src, base, .. } => tracked(*src) && gpr16(*base),
        MachOp::Lea { dst, base, .. } => gpr16(*dst) && gpr16(*base),
        MachOp::FloatBin { op, dst, lhs, rhs } => {
            xmm(*dst) && xmm(*lhs) && xmm(*rhs) && (*dst == *lhs || *dst != *rhs || float_commutes(op))
        }
        MachOp::FloatSqrt { dst, src } => xmm(*dst) && xmm(*src),
        MachOp::IntToFloat { dst, src } => xmm(*dst) && gpr16(*src),
        MachOp::FloatToInt { dst, src } => gpr16(*dst) && xmm(*src),
        MachOp::SetCC { cond, dst } => gpr16(*dst) && int_cond(cond),
        MachOp::LoadIdx { dst, base, index, .. } => {
            gpr16(*dst) && gpr16(*base) && gpr16(*index) && *index != 4
        }
        MachOp::FloatCmp { a, b } => xmm(*a) && xmm(*b),
        MachOp::LeaSym { dst, .. } => gpr16(*dst),
        MachOp::PrimDesc { dst, .. } => gpr16(*dst),
        MachOp::CallInd { reg, .. } => gpr16(*reg),
        MachOp::TailJmpInd { reg } => gpr16(*reg),
        _ => true,
    }
}

// ---------------------------------------------------------------------------------------------
// Register classes on AArch64 (`EncodedA64`, `Sim/MachToIsa/A64EmitOp.lean`): the instruction
// constructors keep the low 5 bits of a register number (`encode::aarch64::r`), FP registers are
// `32 + n`, and 16 / 17 (IP0 / IP1) are the emitter's scratch registers.
// ---------------------------------------------------------------------------------------------

/// `A64Reg`: a general register the emitter does not use as scratch (`r < 31`, not 16 or 17).
fn a64_reg(r: u8) -> bool {
    r < 31 && r != 16 && r != 17
}

/// `A64Base`: an `A64Reg` or SP (31).
fn a64_base(r: u8) -> bool {
    a64_reg(r) || r == 31
}

/// `A64Fpr`: an FP register (`32 <= r < 64`).
fn a64_fpr(r: u8) -> bool {
    r >= 32 && r < 64
}

/// `A64Tracked`: an `A64Reg` or an FP register.
fn a64_tracked(r: u8) -> bool {
    a64_reg(r) || a64_fpr(r)
}

/// The register classes of one op on AArch64: `EncodedA64` on the data ops (`EffectOp`), and
/// `EncodedPatchedA64`'s `A64Reg` for `LeaSym`'s and `PrimDesc`'s destinations (`adrp`/`add` and
/// `movz`/`movk` keep the low 5 bits); other ops carry no register class here.
fn op_class_ok_a64(op: &MachOp) -> bool {
    match op {
        MachOp::MovRR { dst, src } => a64_tracked(*dst) && a64_tracked(*src),
        MachOp::MovRI { dst, .. } => a64_reg(*dst),
        MachOp::Load { dst, base, .. } => a64_tracked(*dst) && a64_base(*base),
        MachOp::Store { src, base, .. } => a64_tracked(*src) && a64_base(*base),
        MachOp::Lea { dst, base, .. } => a64_base(*dst) && a64_base(*base),
        MachOp::AluRR { dst, src, .. } => a64_reg(*dst) && a64_reg(*src),
        MachOp::MulOvf { dst, src } => a64_reg(*dst) && a64_reg(*src),
        MachOp::AluRI { dst, .. } => a64_reg(*dst),
        MachOp::Shift { dst, .. } => a64_reg(*dst),
        MachOp::Bswap { dst, .. } => a64_reg(*dst),
        MachOp::RorRI { dst, .. } => a64_reg(*dst),
        MachOp::CmpRR { a, b } => a64_reg(*a) && a64_reg(*b),
        MachOp::CmpRI { a, .. } => a64_reg(*a),
        MachOp::FloatBin { dst, lhs, rhs, .. } => a64_fpr(*dst) && a64_fpr(*lhs) && a64_fpr(*rhs),
        MachOp::FloatSqrt { dst, src } => a64_fpr(*dst) && a64_fpr(*src),
        MachOp::IntToFloat { dst, src } => a64_fpr(*dst) && a64_reg(*src),
        MachOp::FloatToInt { dst, src } => a64_reg(*dst) && a64_fpr(*src),
        MachOp::SetCC { cond, dst } => a64_reg(*dst) && int_cond(cond),
        MachOp::LoadIdx { dst, base, index, .. } => {
            a64_reg(*dst) && a64_base(*base) && a64_reg(*index)
        }
        MachOp::FloatCmp { a, b } => a64_fpr(*a) && a64_fpr(*b),
        MachOp::LeaSym { dst, .. } => a64_reg(*dst),
        MachOp::PrimDesc { dst, .. } => a64_reg(*dst),
        _ => true,
    }
}

/// Every op's register classes: AArch64's when the target has a link register (`lr`), else
/// x86-64's.
fn register_class_ok(fx: &Fx) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        let here = if fx.a.lr {
            op_class_ok_a64(&fx.mf.ops[k])
        } else {
            op_class_ok(&fx.mf.ops[k])
        };
        if !here {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The register a local op (`MachStep`) writes, from its operands (`NO_REG`: none). `DivRem`
/// and `FloatNeg` also write registers of the target's configuration (`divCfg`, the `FloatNeg`
/// scratch), not of the op: `pinned_safe_ok` refuses them.
fn local_dst(op: &MachOp) -> u8 {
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
        | MachOp::IntToFloat { dst, .. }
        | MachOp::FloatToInt { dst, .. } => *dst,
        _ => NO_REG,
    }
}

/// `PINNED-SAFE`: no local op writes a pinned register (SP, `ctx`, the heap top, the
/// return-address register: `pinned`), and none writes a configuration register.
fn pinned_safe_ok(fx: &Fx) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        let d = local_dst(&fx.mf.ops[k]);
        let cfg = writes_config(&fx.mf.ops[k]);
        if cfg || (d != NO_REG && pinned(&fx.a, d)) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// `matches!(op, Label(_))`.
fn is_label(op: &MachOp) -> bool {
    matches!(op, MachOp::Label(_))
}

/// `DivRem` / `FloatNeg`: they write configuration registers.
fn writes_config(op: &MachOp) -> bool {
    matches!(op, MachOp::DivRem { .. } | MachOp::FloatNeg { .. })
}

/// The label a `Jmp` / `Jcc` jumps to (`NONE`: another op).
fn jump_label(op: &MachOp) -> u32 {
    match op {
        MachOp::Jmp { label } => *label,
        MachOp::Jcc { label, .. } => *label,
        _ => NONE,
    }
}

/// Every `Jmp` / `Jcc` lands at another address than its own: a backward target `Label` at `j`
/// has a non-`Label` op between it and the jump (`Label` is the only zero-byte op), so
/// `nl[k] > nl[j + 1]` with `nl[i]` the non-`Label` ops before `i`.
fn jump_distance_ok(ops: &[MachOp], label_at: &[u32]) -> bool {
    let mut nl: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
    nl.push(0);
    let mut k = 0;
    let mut c = 0u32;
    while k < ops.len() {
        if !is_label(&ops[k]) {
            c += 1;
        }
        nl.push(c);
        k += 1;
    }
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        let l = jump_label(&ops[k]);
        if l != NONE && (l as usize) < label_at.len() {
            let j = label_at[l as usize];
            if j != NONE && (j as usize) < k && nl[k] <= nl[j as usize + 1] {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

// ---------------------------------------------------------------------------------------------
// `FRAME-DEPTH` (`Top/NativeFrameDepth.lean`): the checker computes the frame-depth table by a
// fixed formula (`depth`) and checks the table's local conditions at every op.
// ---------------------------------------------------------------------------------------------

/// `DepthKeeping op`: the function goes on at the next op with the same frame depth.
fn depth_keeping(op: &MachOp) -> bool {
    !matches!(
        op,
        MachOp::FrameEnter { .. }
            | MachOp::FrameExit { .. }
            | MachOp::Ret
            | MachOp::Trap
            | MachOp::Jmp { .. }
            | MachOp::TailJmpFunc { .. }
            | MachOp::TailJmpInd { .. }
    )
}

/// The first `FrameEnter` (`NONE`: none).
fn first_frame_enter(ops: &[MachOp]) -> u32 {
    let mut k = 0;
    let mut q = NONE;
    while k < ops.len() {
        if q == NONE && matches!(ops[k], MachOp::FrameEnter { .. }) {
            q = k as u32;
        }
        k += 1;
    }
    q
}

/// The stack check's `cold_grow` label (op 3 `Jcc Ult -> cold_grow`; `NONE`: none).
fn grow_label(fx: &Fx) -> u32 {
    match fx.op(3) {
        Some(MachOp::Jcc { cond: Cond::Ult, label }) => fx.label_pos(label),
        _ => NONE,
    }
}

/// The frame depth at op `k`: up iff the frame is nonzero, `k` is past the first `FrameEnter`
/// (`q`), outside `cold_grow` (`kc..kc+3`), and not right after a `FrameExit`.
fn depth(fx: &Fx, q: u32, kc: u32, k: usize) -> bool {
    let after_exit = k > 0 && matches!(fx.op(k - 1), Some(MachOp::FrameExit { .. }));
    let in_grow = kc != NONE && k >= kc as usize && k < kc as usize + 3;
    fx.frame != 0 && q != NONE && k > q as usize && !in_grow && !after_exit
}

/// `a == b` (a function, so the extraction types the comparison as a `Bool`).
fn same(a: bool, b: bool) -> bool {
    a == b
}

/// The conditions on op `op` itself (`frame` the function's frame, `d` / `d1` the depth at it
/// and after it).
fn depth_here(op: &MachOp, frame: u64, d: bool, d1: bool) -> bool {
    match op {
        MachOp::FrameEnter { frame: f } => *f as u64 == frame && !d && d1,
        MachOp::FrameExit { frame: f } => *f as u64 == frame && d && !d1,
        MachOp::Ret => !d,
        MachOp::TailJmpFunc { .. } => !d,
        MachOp::TailJmpInd { .. } => !d,
        MachOp::CallFunc { .. } => d,
        MachOp::CallInd { .. } => d,
        _ => true,
    }
}

/// The local conditions of `FrameDepth` at every op, for `depth`; every `FrameEnter` /
/// `FrameExit` carries the function's frame (`FrameOk`).
fn frame_depth_ok(fx: &Fx) -> bool {
    let q = first_frame_enter(&fx.mf.ops);
    let kc = grow_label(fx);
    let mut k = 0;
    let mut ok = true;
    while k < fx.mf.ops.len() {
        let d = depth(fx, q, kc, k);
        let d1 = depth(fx, q, kc, k + 1);
        let here = depth_here(&fx.mf.ops[k], fx.frame, d, d1);
        let keep = !depth_keeping(&fx.mf.ops[k]) || same(d1, d);
        let l = jump_label(&fx.mf.ops[k]);
        let j = if l == NONE { NONE } else { fx.label_pos(l) };
        let target = j == NONE || same(depth(fx, q, kc, j as usize), d);
        if !(here && keep && target) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The rows of block `b`, in order; the first rejected row.
fn check_block(fx: &Fx, prog: &LowProgram, b: usize) -> Result<(), CertReject> {
    let n = fx.f.blocks[b].instrs.len();
    let mut k = 0;
    let mut bad = false;
    let mut why_out = 0u16;
    let mut row_out = 0u32;
    while k <= n && !bad {
        let i = fx.block_row[b] as usize + k;
        match check_row(fx, prog, b, k, i) {
            Ok(()) => {}
            Err(why) => {
                bad = true;
                why_out = why;
                row_out = i as u32;
            }
        }
        k += 1;
    }
    if bad {
        Err(CertReject { why: why_out, row: row_out })
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod slot_tests {
    use super::{frame_fits, slot_in_frame};

    /// A frame smaller than its save area, or of 2^31 bytes or more, is refused.
    #[test]
    fn frame_fits_save_area_and_31_bits() {
        assert!(frame_fits(0, 16));
        assert!(frame_fits(16, 16));
        assert!(!frame_fits(8, 16));
        assert!(!frame_fits(1u64 << 31, 0));
        assert!(frame_fits((1u64 << 31) - 16, 8));
    }

    /// A negative slot offset is out of the frame: `(-8i32) as u64 + 8 + save` wraps to `save`,
    /// which the unguarded sum accepted.
    #[test]
    fn negative_slot_is_out_of_frame() {
        let o = (-8i32) as u64;
        assert!(!slot_in_frame(64, 16, o));
        assert!(o.wrapping_add(8).wrapping_add(16) <= 64, "the unguarded sum would accept it");
        assert!(slot_in_frame(64, 16, 40));
        assert!(!slot_in_frame(64, 16, 48));
    }
}

#[cfg(test)]
mod lit_tests {
    use super::lit_admitted;
    use crate::ssa::LitNode;
    use alloc::vec;

    /// `LitKindsCovered` per literal: a map of more than 32 keys, an exported fun or a native
    /// record anywhere in the literal's reachable closure is refused with its own reason; a node
    /// not reachable from the literal is not looked at; immediates and out-of-range indices are
    /// refused (`78`).
    #[test]
    fn literal_kinds_by_reachable_closure() {
        let atoms = vec![alloc::string::String::from("a")];
        let mut lits = vec![
            LitNode::Atom(0),                                      // 0
            LitNode::Small(1),                                     // 1
            LitNode::Tuple(vec![0, 1]),                            // 2
            LitNode::Map { keys: vec![0], values: vec![1] },       // 3
            LitNode::ExternalFun { mod_atom: 0, fun_atom: 0, arity: 0 }, // 4
            LitNode::Cons { head: 2, tail: 99 },                  // 5: tail out of range
            LitNode::NativeRecord { mod_atom: 0, name_atom: 0, exported: false, field_atoms: vec![], values: vec![] }, // 6
            LitNode::Cons { head: 2, tail: 8 },                    // 7
            LitNode::Cons { head: 4, tail: 7 },                    // 8: a cycle through 7 (kept finite by `seen`)
            LitNode::Tuple(vec![2, 2, 7]),                         // 9
            LitNode::Tuple(vec![6]),                               // 10
            LitNode::Cons { head: 3, tail: 2 },                    // 11
        ];
        // 12..45: small integers 0..33; 45: 33 keys, 46: a cons reaching it, 47: 32 keys.
        for i in 0..33 {
            lits.push(LitNode::Small(i));
        }
        lits.push(LitNode::Map { keys: (12..45).collect(), values: vec![1; 33] });
        lits.push(LitNode::Cons { head: 45, tail: 2 });
        lits.push(LitNode::Map { keys: (12..44).collect(), values: vec![1; 32] });
        assert_eq!(lit_admitted(&lits, &atoms, 2), 0);
        assert_eq!(lit_admitted(&lits, &atoms, 0), 78);
        assert_eq!(lit_admitted(&lits, &atoms, 1), 78);
        assert_eq!(lit_admitted(&lits, &atoms, 1000), 78);
        assert_eq!(lit_admitted(&lits, &atoms, 3), 0);
        assert_eq!(lit_admitted(&lits, &atoms, 11), 0);
        assert_eq!(lit_admitted(&lits, &atoms, 47), 0);
        assert_eq!(lit_admitted(&lits, &atoms, 45), 81);
        assert_eq!(lit_admitted(&lits, &atoms, 46), 81);
        assert_eq!(lit_admitted(&lits, &atoms, 4), 82);
        assert_eq!(lit_admitted(&lits, &atoms, 7), 82);
        assert_eq!(lit_admitted(&lits, &atoms, 6), 83);
        assert_eq!(lit_admitted(&lits, &atoms, 10), 83);
        assert_eq!(lit_admitted(&lits, &atoms, 5), 78);
        assert_eq!(lit_admitted(&lits, &atoms, 9), 82);
    }

    /// Reason 89: a literal map's keys must strictly ascend in beamrt's flat-map key order
    /// (`term::simple_key_order`): small integers by value, before atoms, atoms by name; any other
    /// key type refuses, except in a map of at most one key (`map::has_ordered_flat_parts`).
    #[test]
    fn literal_map_keys_in_beamrt_order() {
        let atoms = vec![alloc::string::String::from("b"), alloc::string::String::from("a")];
        let lits = vec![
            LitNode::Small(1),                                     // 0
            LitNode::Small(2),                                     // 1
            LitNode::Atom(0),                                      // 2: b
            LitNode::Atom(1),                                      // 3: a
            LitNode::Tuple(vec![0]),                               // 4
            LitNode::Map { keys: vec![0, 1, 3, 2], values: vec![0, 0, 0, 0] }, // 5: 1 < 2 < a < b
            LitNode::Map { keys: vec![1, 0], values: vec![0, 0] }, // 6: 2, 1
            LitNode::Map { keys: vec![2, 3], values: vec![0, 0] }, // 7: b, a (atom ids ascend, names do not)
            LitNode::Map { keys: vec![3, 0], values: vec![0, 0] }, // 8: atom before number
            LitNode::Map { keys: vec![0, 0], values: vec![0, 0] }, // 9: a repeated key
            LitNode::Map { keys: vec![4], values: vec![0] },       // 10: one key of any type
            LitNode::Map { keys: vec![0, 4], values: vec![0, 0] }, // 11: a tuple key
            LitNode::Tuple(vec![6]),                               // 12: reaches 6
            LitNode::Map { keys: vec![0], values: vec![6] },       // 13: a value reaching 6
            LitNode::Cons { head: 0, tail: 7 },                    // 14: a list reaching 7
        ];
        assert_eq!(lit_admitted(&lits, &atoms, 5), 0);
        assert_eq!(lit_admitted(&lits, &atoms, 6), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 7), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 8), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 9), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 10), 0);
        assert_eq!(lit_admitted(&lits, &atoms, 11), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 12), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 13), 89);
        assert_eq!(lit_admitted(&lits, &atoms, 14), 89);
    }
}

#[cfg(test)]
mod csr_root_tests {
    use super::{arch_of, call_safe, Fx, FuncCert, Src};
    use crate::abi::{GcLocKind, GcRootKind, StackMapRoot};
    use crate::mach::{PhysMachFunction, RegAllocSource};
    use crate::ssa::{CallConv, FuncId, SsaFunction, ValType};
    use crate::witness::FuncRegAllocWitness;
    use crate::Target;
    use alloc::vec;
    use alloc::vec::Vec;

    /// A function whose value 0 has type `ty`; only `a` and `f.val_types` matter to `call_safe`.
    fn fx(t: Target, ty: ValType) -> Fx {
        Fx {
            a: arch_of(t),
            f: SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: 0,
                conv: CallConv::Boxed,
                param_types: Vec::new(),
                ret_types: Vec::new(),
                blocks: Vec::new(),
                val_types: vec![ty],
            },
            mf: PhysMachFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: 0,
                nparams: 0,
                nrets: 1,
                frame_size: 0,
                saved_csr_mask: 0,
                num_labels: 0,
                ops: Vec::new(),
                jump_tables: Vec::new(),
                safepoints: Vec::new(),
                regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: 0, assignments: Vec::new() },
                regalloc_source: RegAllocSource::Baseline,
                prims: Vec::new(),
            },
            frame: 0,
            save: 0,
            label_at: Vec::new(),
            block_row: Vec::new(),
            cert: FuncCert { rows: Vec::new() },
        }
    }

    fn reg_root(idx: i16) -> StackMapRoot {
        StackMapRoot { loc_kind: GcLocKind::PhysReg, root_kind: GcRootKind::TaggedTerm, reg_or_slot: idx }
    }

    /// (CSR register, its index in the CSR list) on each target.
    const CASES: [(Target, u8, i16); 3] =
        [(Target::LinuxX86_64, 5, 1), (Target::LinuxAArch64, 21, 2), (Target::MacOSAArch64, 25, 6)];

    /// A `PhysReg` root names the CSR by its index (`mach.rs` `csr_index`, beamrt `csr_locs[idx]`):
    /// a term in CSR `r` is safe across a call when the row has the root `csr_index(r)`, and not
    /// with a root numbered `r` itself.
    #[test]
    fn term_in_csr_needs_its_index_root() {
        for (t, r, i) in CASES {
            let f = fx(t, ValType::Term);
            assert!(call_safe(&f, &[reg_root(i)], 0, Src::Reg(r)), "{t:?}");
            assert!(!call_safe(&f, &[reg_root(r as i16)], 0, Src::Reg(r)), "{t:?}");
            assert!(!call_safe(&f, &[], 0, Src::Reg(r)), "{t:?}");
        }
    }

    /// A raw value in CSR `r` whose row has the root `csr_index(r)` is refused: the GC would
    /// relocate it as a term.
    #[test]
    fn raw_in_csr_with_its_index_root_is_refused() {
        for (t, r, i) in CASES {
            let f = fx(t, ValType::I64);
            assert!(!call_safe(&f, &[reg_root(i)], 0, Src::Reg(r)), "{t:?}");
            assert!(call_safe(&f, &[], 0, Src::Reg(r)), "{t:?}");
        }
    }

    /// A register outside the CSR list is refused, root or not.
    #[test]
    fn non_csr_register_is_refused() {
        let f = fx(Target::LinuxX86_64, ValType::Term);
        assert!(!call_safe(&f, &[reg_root(0)], 0, Src::Reg(0)));
        let f = fx(Target::LinuxX86_64, ValType::I64);
        assert!(!call_safe(&f, &[], 0, Src::Reg(0)));
    }
}

#[cfg(test)]
mod struct_tests {
    use super::check_func_struct;
    use crate::lower_rt::{LowFunction, LowProgram};
    use crate::mach::{AluOp, Cond, MachOp, PhysMachFunction, RegAllocSource};
    use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaTerm, ValType};
    use crate::witness::FuncRegAllocWitness;
    use crate::Target;

    fn low() -> LowProgram {
        let ssa = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: alloc::vec::Vec::new(),
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock { id: BlockId(0), params: alloc::vec::Vec::new(), instrs: alloc::vec::Vec::new(), term: SsaTerm::Unreachable }],
            val_types: alloc::vec::Vec::new(),
        };
        LowProgram {
            atom_table: alloc::vec::Vec::new(),
            functions: alloc::vec![LowFunction { ssa, safepoints: alloc::vec::Vec::new() }],
            exports: alloc::vec::Vec::new(),
            literals: alloc::vec::Vec::new(),
            on_load: alloc::vec::Vec::new(),
            records: alloc::vec::Vec::new(),
        }
    }

    fn mf(ops: alloc::vec::Vec<MachOp>, labels: u32) -> PhysMachFunction {
        PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            nparams: 0,
            nrets: 1,
            frame_size: 0,
            saved_csr_mask: 0,
            num_labels: labels,
            ops,
            jump_tables: alloc::vec::Vec::new(),
            safepoints: alloc::vec::Vec::new(),
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: 0, assignments: alloc::vec::Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: alloc::vec::Vec::new(),
        }
    }

    /// CUT-STRUCT-UNCHECKED: a well-formed function passes; a wrong parameter count (64), a label
    /// bound twice (54), a frame of the wrong parity (55), a write of SP (62) and a function index
    /// out of range (51) are refused with the strict route's reason codes; a heap-top bump passes.
    #[test]
    fn structural_checks_refuse_with_the_strict_codes() {
        let p = low();
        let t = Target::LinuxX86_64;
        assert_eq!(check_func_struct(&p, 0, t, &mf(alloc::vec![MachOp::Label(0), MachOp::Trap], 1)), Ok(()));
        let mut m = mf(alloc::vec![MachOp::Trap], 0);
        m.nparams = 1;
        assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), Err(64));
        let m = mf(alloc::vec![MachOp::Label(0), MachOp::Label(0), MachOp::Trap], 1);
        assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), Err(54));
        let mut m = mf(alloc::vec![MachOp::Trap], 0);
        m.frame_size = 16;
        assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), Err(55));
        // `rsp` (4) is pinned.
        let m = mf(alloc::vec![MachOp::MovRI { dst: 4, imm: 0 }, MachOp::Trap], 0);
        assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), Err(62));
        // The heap top (r13) is the cut checker's (`heap_reg_rises`): the inline allocation's
        // bump passes the structural check.
        let bump = mf(alloc::vec![MachOp::AluRI { op: crate::mach::AluOp::Add, dst: 13, imm: 16 }, MachOp::Trap], 0);
        assert_eq!(check_func_struct(&p, 0, t, &bump), Ok(()));
        assert_eq!(check_func_struct(&p, 1, t, &m).map_err(|e| e.why), Err(51));
        // Without a frame: a BEAM call is refused by the depth check (61), a runtime call that needs
        // an aligned stack by 102; the others run.
        let calls = [
            (MachOp::CallFunc { func: 0, safepoint: 0 }, Err(61)),
            (MachOp::CallInd { reg: 0, safepoint: 0 }, Err(61)),
            (MachOp::CallRt { sym: crate::mach::RtSym::MakeFun, safepoint: 0 }, Err(102)),
            (MachOp::CallRt { sym: crate::mach::RtSym::Yield, safepoint: 0 }, Ok(())),
            (MachOp::CallRt { sym: crate::mach::RtSym::BifCmp, safepoint: 0 }, Ok(())),
        ];
        for (op, want) in calls {
            let mut m = mf(alloc::vec![op, MachOp::Trap], 0);
            m.safepoints.push(crate::mach::MachSafepoint { line: 0, roots: alloc::vec::Vec::new() });
            assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), want);
        }
        // With a frame: entered first, the runtime call runs; before `FrameEnter` it is refused, and
        // a call that may collect needs its safepoint's row.
        let framed = |ops: alloc::vec::Vec<MachOp>, rows: usize| {
            let mut m = mf(ops, 0);
            m.frame_size = 8;
            for _ in 0..rows {
                m.safepoints.push(crate::mach::MachSafepoint { line: 0, roots: alloc::vec::Vec::new() });
            }
            check_func_struct(&p, 0, t, &m).map_err(|e| e.why)
        };
        let rt = |sym| MachOp::CallRt { sym, safepoint: 0 };
        let none = |sym| MachOp::CallRt { sym, safepoint: crate::mach::NO_SAFEPOINT };
        let enter = MachOp::FrameEnter { frame: 8 };
        let exit = MachOp::FrameExit { frame: 8 };
        for sym in [crate::mach::RtSym::BifCmp, crate::mach::RtSym::Raise] {
            assert_eq!(framed(alloc::vec![none(sym), enter.clone(), MachOp::Trap], 0), Err(102));
            assert_eq!(framed(alloc::vec![enter.clone(), none(sym), MachOp::Trap], 0), Ok(()));
        }
        let send = crate::mach::RtSym::Send;
        assert_eq!(framed(alloc::vec![enter.clone(), rt(send), MachOp::Trap], 1), Ok(()));
        assert_eq!(framed(alloc::vec![enter.clone(), rt(send), MachOp::Trap], 0), Err(103));
        assert_eq!(framed(alloc::vec![enter.clone(), none(send), MachOp::Trap], 1), Err(103));
        let call = |safepoint| MachOp::CallFunc { func: 0, safepoint };
        assert_eq!(framed(alloc::vec![enter.clone(), call(crate::mach::NO_SAFEPOINT), MachOp::Trap], 1), Err(103));
        // A function that calls a compiled function checks the stack limit before its `FrameEnter`.
        assert_eq!(framed(alloc::vec![enter.clone(), call(0), MachOp::Trap], 1), Err(114));
        // `Lea; Load; CmpRR; Jcc Ult 1; Label 0; FrameEnter; <body>; Label 1; GrowStack; Jmp 0`.
        let probe = alloc::vec![
            MachOp::Lea { dst: 10, base: 4, off: -16 },
            MachOp::Load { dst: 11, base: 15, off: super::CTX_OFF_STACK_LIMIT },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ult, label: 1 },
            MachOp::Label(0),
            enter.clone(),
        ];
        let checked = |head: &[MachOp], body: alloc::vec::Vec<MachOp>, grow: u32| {
            let mut ops = head.to_vec();
            ops.extend(body);
            ops.extend([MachOp::Label(1), MachOp::GrowStack { frame: grow }, MachOp::Jmp { label: 0 }]);
            let mut m = mf(ops, 3);
            m.frame_size = 8;
            m.safepoints.push(crate::mach::MachSafepoint { line: 0, roots: alloc::vec::Vec::new() });
            check_func_struct(&p, 0, t, &m).map_err(|e| e.why)
        };
        let body = alloc::vec![call(0), MachOp::Trap];
        assert_eq!(checked(&probe, body.clone(), 8), Ok(()));
        // The grown frame too small; the probe smaller than the frame and a return address; the wrong
        // base, limit word, compare or branch.
        assert_eq!(checked(&probe, body.clone(), 0), Err(114));
        for (k, op) in [
            (0, MachOp::Lea { dst: 10, base: 4, off: -8 }),
            (0, MachOp::Lea { dst: 10, base: 1, off: -16 }),
            (1, MachOp::Load { dst: 11, base: 15, off: super::CTX_OFF_STACK_LIMIT + 8 }),
            (2, MachOp::CmpRR { a: 11, b: 10 }),
            (3, MachOp::Jcc { cond: Cond::Eq, label: 1 }),
        ] {
            let mut bad = probe.clone();
            bad[k] = op;
            assert!(checked(&bad, body.clone(), 8).is_err());
        }
        // (Falling into the cold side with the frame up, the depth check refuses it first.)
        assert_eq!(checked(&probe, alloc::vec![call(0), MachOp::Trap, MachOp::MovRI { dst: 1, imm: 0 }], 8), Err(61));
        // An indirect jump off a resolver's call, then on one.
        let tail = MachOp::TailJmpInd { reg: 0 };
        assert_eq!(framed(alloc::vec![enter.clone(), exit.clone(), tail.clone()], 0), Err(105));
        let m = mf(alloc::vec![MachOp::Label(0), tail.clone()], 1);
        assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), Err(105));
        let packed = MachOp::CallFunc { func: super::NativeThunk::ApplyMfaPacked.func_id(), safepoint: 0 };
        // The resolver's call with answer test `cmp` on branch `cond`, then `last`; the branch's code.
        let resolver = |cmp: MachOp, cond, last: alloc::vec::Vec<MachOp>| {
            let mut body = alloc::vec![packed.clone(), cmp, MachOp::Jcc { cond, label: 2 }];
            body.extend(last);
            body.extend([MachOp::Trap, MachOp::Label(2), MachOp::Trap]);
            checked(&probe, body, 8)
        };
        let test0 = |a| MachOp::CmpRI { a, imm: 0 };
        let ind = |reg| MachOp::CallInd { reg, safepoint: 0 };
        assert_eq!(resolver(test0(0), Cond::Eq, alloc::vec![ind(0)]), Ok(()));
        assert_eq!(resolver(test0(0), Cond::Eq, alloc::vec![exit.clone(), tail.clone()]), Ok(()));
        assert_eq!(resolver(test0(0), Cond::Eq, alloc::vec![exit.clone(), MachOp::TailJmpInd { reg: 1 }]), Err(105));
        assert_eq!(resolver(test0(0), Cond::Eq, alloc::vec![ind(1)]), Err(105));
        assert_eq!(resolver(test0(1), Cond::Eq, alloc::vec![ind(0)]), Err(105));
        assert_eq!(resolver(test0(0), Cond::Ne, alloc::vec![ind(0)]), Err(105));
        assert_eq!(resolver(test0(0), Cond::Eq, alloc::vec![MachOp::MovRI { dst: 0, imm: 5 }, ind(0)]), Err(105));
        // A store off the stack pointer: in the frame, with the frame up.
        let store = |off| MachOp::Store { src: 0, base: 4, off };
        assert_eq!(framed(alloc::vec![enter.clone(), store(0), MachOp::Trap], 0), Ok(()));
        for off in [-8, 1, 8] {
            assert_eq!(framed(alloc::vec![enter.clone(), store(off), MachOp::Trap], 0), Err(112));
        }
        assert_eq!(framed(alloc::vec![store(0), enter.clone(), MachOp::Trap], 0), Err(112));
        // After the `FrameExit` the depth check refuses it first.
        assert_eq!(framed(alloc::vec![enter, exit, store(0), MachOp::Trap], 0), Err(61));
        // The largest frame the stack window holds, and the next aligned one.
        for (frame, want) in [(18552, Ok(())), (18568, Err(113))] {
            let mut m = mf(alloc::vec![MachOp::FrameEnter { frame }, MachOp::Trap], 0);
            m.frame_size = frame;
            assert_eq!(check_func_struct(&p, 0, t, &m).map_err(|e| e.why), want);
        }
        // A register root is a register the function saves (rbx: bit 0 of the mask).
        let rooted = |i: i16, mask: u8| {
            let mut m = mf(alloc::vec![MachOp::FrameEnter { frame: 24 }, MachOp::Trap], 0);
            m.frame_size = 24;
            m.saved_csr_mask = mask;
            let mask_root = crate::abi::StackMapRoot {
                loc_kind: crate::abi::GcLocKind::SavedCsrMask,
                root_kind: crate::abi::GcRootKind::TaggedTerm,
                reg_or_slot: mask as i16,
            };
            let reg_root = crate::abi::StackMapRoot { loc_kind: crate::abi::GcLocKind::PhysReg, reg_or_slot: i, ..mask_root };
            m.safepoints.push(crate::mach::MachSafepoint { line: 0, roots: alloc::vec![reg_root, mask_root] });
            check_func_struct(&p, 0, t, &m).map_err(|e| e.why)
        };
        assert_eq!(rooted(0, 0b001), Ok(()));
        assert_eq!(rooted(1, 0b010), Ok(()));
        for i in [1, 2, 3, 8, -1] {
            assert_eq!(rooted(i, 0b001), Err(115));
        }
        // Jumps, callees, ops, load sizes and the end.
        let jcc = |cond, label| MachOp::Jcc { cond, label };
        let cmp = MachOp::CmpRI { a: 0, imm: 0 };
        let plain = |ops: alloc::vec::Vec<MachOp>, labels| check_func_struct(&p, 0, t, &mf(ops, labels)).map_err(|e| e.why);
        assert_eq!(plain(alloc::vec![MachOp::Jmp { label: 0 }], 1), Err(106));
        assert_eq!(plain(alloc::vec![MachOp::Jmp { label: 7 }], 1), Err(106));
        // The label `NONE` is never bound; `jump_label` answers it for an op that is no jump.
        assert_eq!(plain(alloc::vec![MachOp::Jmp { label: super::NONE }], 1), Err(106));
        assert_eq!(plain(alloc::vec![MachOp::CmpRR { a: 0, b: 1 }, MachOp::Jcc { cond: Cond::Eq, label: super::NONE }], 1), Err(106));
        assert_eq!(plain(alloc::vec![MachOp::TailJmpFunc { func: 0 }], 0), Ok(()));
        assert_eq!(plain(alloc::vec![MachOp::TailJmpFunc { func: 99 }], 0), Err(107));
        // A runtime symbol's reserved id is no `CallFunc` callee.
        let yield_id = super::NativeThunk::from_rt(crate::mach::RtSym::Yield).func_id();
        assert_eq!(framed(alloc::vec![MachOp::FrameEnter { frame: 8 }, call(0), MachOp::Trap], 1), Err(114));
        let by_id = MachOp::CallFunc { func: yield_id, safepoint: 0 };
        assert_eq!(framed(alloc::vec![MachOp::FrameEnter { frame: 8 }, by_id, MachOp::Trap], 1), Err(107));
        assert_eq!(plain(alloc::vec![MachOp::FloatSqrt { dst: 32, src: 33 }, MachOp::Trap], 0), Err(108));
        // A `RecvWait` may poll again at its own call; another receive op does not.
        let recv = |sym| MachOp::CallRt { sym, safepoint: 0 };
        let wait = recv(crate::mach::RtSym::RecvWait);
        assert_eq!(framed(alloc::vec![MachOp::FrameEnter { frame: 8 }, wait, MachOp::Trap], 1), Err(108));
        let peek = recv(crate::mach::RtSym::RecvPeek);
        assert_eq!(framed(alloc::vec![MachOp::FrameEnter { frame: 8 }, peek, MachOp::Trap], 1), Ok(()));
        assert_eq!(plain(alloc::vec![MachOp::LoadIdx { dst: 0, base: 1, index: 2, size: 4 }, MachOp::Trap], 0), Ok(()));
        assert_eq!(plain(alloc::vec![MachOp::LoadIdx { dst: 0, base: 1, index: 2, size: 3 }, MachOp::Trap], 0), Err(109));
        assert_eq!(plain(alloc::vec![], 0), Err(111));
        assert_eq!(plain(alloc::vec![MachOp::Label(0)], 1), Err(111));
        // Flags: read after a compare, over ops that keep them; not from the function's start, after
        // an op that forgets them, or for a condition the setter does not define.
        let mov = MachOp::MovRI { dst: 1, imm: 0 };
        let shared = |slow: alloc::vec::Vec<MachOp>| {
            // fast: cmp; Label 0; Jcc Lt 1; Trap. slow: Label 1; <slow>; Jmp 0.
            let mut ops = alloc::vec![cmp.clone(), MachOp::Label(0), jcc(Cond::Lt, 1), MachOp::Trap, MachOp::Label(1)];
            ops.extend(slow);
            ops.push(MachOp::Jmp { label: 0 });
            plain(ops, 2)
        };
        let trap_at = |ops: alloc::vec::Vec<MachOp>| {
            let mut v = ops;
            v.push(MachOp::Trap);
            v.push(MachOp::Label(0));
            v.push(MachOp::Trap);
            plain(v, 1)
        };
        assert_eq!(trap_at(alloc::vec![cmp.clone(), mov.clone(), jcc(Cond::Lt, 0)]), Ok(()));
        assert_eq!(trap_at(alloc::vec![jcc(Cond::Lt, 0)]), Err(110));
        assert_eq!(trap_at(alloc::vec![cmp.clone(), jcc(Cond::MulOvf, 0)]), Err(110));
        assert_eq!(trap_at(alloc::vec![cmp.clone(), MachOp::RorRI { dst: 0, amt: 1 }, jcc(Cond::Lt, 0)]), Err(110));
        let add = MachOp::AluRI { op: AluOp::Add, dst: 0, imm: 1 };
        assert_eq!(trap_at(alloc::vec![add.clone(), jcc(Cond::Ovf, 0)]), Ok(()));
        assert_eq!(trap_at(alloc::vec![add, jcc(Cond::Lt, 0)]), Err(110));
        // At a shared label, every way in must compare.
        assert_eq!(shared(alloc::vec![cmp.clone(), mov.clone()]), Ok(()));
        assert_eq!(shared(alloc::vec![mov]), Err(110));
    }
}
