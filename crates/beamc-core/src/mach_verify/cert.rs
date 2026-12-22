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

use crate::abi::{
    encode_atom, encode_small, CTX_OFF_STACK_LIMIT, CTX_OFF_X_REGS, CTX_X_REG_COUNT, TERM_NIL,
    TERM_THE_NON_VALUE,
};
use crate::abi_names::native_thunk::NativeThunk;
use crate::lower_rt::LowProgram;
use crate::mach::{AluOp, Cond, MachOp, PhysMachFunction, RtSym, SymRef, A64_CSR, X86_CSR};
use crate::ssa::{CallConv, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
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
/// `"unknown"` outside the 69 codes). Codes keep the checker free of `&'static str` (Aeneas
/// cannot carry `'static` loans through it); the text is a `match`, not an indexed constant
/// array, which Aeneas does not translate.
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
        102 => "call without a frame",
        103 => "call without a safepoint row",
        105 => "indirect jump off a resolver call",
        106 => "jump to an unbound label",
        107 => "callee out of range",
        108 => "op outside the cut route",
        109 => "indexed load size",
        110 => "flags read undefined",
        111 => "code falls off its end",
        112 => "stack store outside the frame",
        113 => "frame past the stack window",
        114 => "call without a stack check",
        115 => "register root of an unsaved register",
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

/// `back arch op l`: the source, before `op`, of location `l` after it.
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
                } else {
                    Src::Ctxw(sext(*off))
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
            if *base == a.sp {
                Src::Ctxw(o)
            } else if o == sext(*off) {
                Src::Reg(*src)
            } else if apart(o, sext(*off)) {
                Src::Ctxw(o)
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
fn moves_end(ops: &[MachOp], k: usize) -> usize {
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

    /// `∀ op ∈ ops[from..to], MoveOk`.
    fn moves_ok(&self, from: usize, to: usize) -> bool {
        let mut i = from;
        let mut ok = to <= self.mf.ops.len();
        while ok && i < to {
            if !self.move_ok(&self.mf.ops[i]) {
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
    if args.len() != entry.len() || args.len() > fx.a.c_args.len() {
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
            Some(l) => fx.msrc(k, mend, Src::Reg(fx.a.c_args[j])) == src_of_vloc(l),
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

/// An entry parameter located at row 0 is in its argument register after the entry moves.
fn entry_loc_ok(fx: &Fx, from: usize, k0: usize, e: LocEntry) -> bool {
    let at = index_of(&fx.f.blocks[0].params, e.id);
    if at == NONE {
        return true;
    }
    let s = src_of_vloc(e.loc);
    if (at as usize) >= fx.a.c_args.len() {
        return false;
    }
    let r = fx.a.c_args[at as usize];
    fx.src_ok(s) && fx.msrc(from, k0, s) == Src::Reg(r)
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
        _ => true,
    }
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

/// The row's form (`RowCert`, `TailRowCert`) and the `Cert.WellFormed` fields at the row.
fn check_row(fx: &Fx, prog: &LowProgram, b: usize, k: usize, i: usize) -> Result<(), u16> {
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
        let dst = const_dst(ins);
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
            SsaTerm::Return(vs) => return_row(fx, i, vs),
            SsaTerm::Raise { class, reason } => raise_row(fx, i, *class, *reason),
            SsaTerm::TailCallBif {
                mod_atom,
                fun_atom,
                args,
            } => tail_mfa_row(fx, prog, i, *mod_atom, *fun_atom, args),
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
/// (`certcheck_mach::check_function_cut`) runs it before anything else; the strict route runs the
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
    if !(frame == 0 || (frame + a.ra_push as u64) % 16 == 0) {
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
    if (fx.mf.saved_csr_mask as u32) >> (fx.a.csrs.len() as u32) != 0
        || (fx.frame == 0 && fx.mf.saved_csr_mask != 0)
    {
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
    if !register_class_ok(&fx) || (!fx.a.lr && !float_neg_xmm(&fx.mf.ops)) {
        return Err(CertReject { why: 66, row: 0 });
    }
    if !call_frames_ok(target, &fx) {
        return Err(CertReject { why: 102, row: 0 });
    }
    if !call_rows_ok(&fx.mf) {
        return Err(CertReject { why: 103, row: 0 });
    }
    if !ind_jumps_ok(&fx) {
        return Err(CertReject { why: 105, row: 0 });
    }
    if !jumps_bound(&fx.mf.ops, &fx.label_at) {
        return Err(CertReject { why: 106, row: 0 });
    }
    if !callees_ok(&fx.mf.ops, prog.functions.len()) {
        return Err(CertReject { why: 107, row: 0 });
    }
    if !ops_supported(&fx.mf.ops) {
        return Err(CertReject { why: 108, row: 0 });
    }
    if !load_sizes_ok(&fx.mf.ops) {
        return Err(CertReject { why: 109, row: 0 });
    }
    if !flags_defined(&fx.mf.ops, &fx.label_at, fx.a.lr) {
        return Err(CertReject { why: 110, row: 0 });
    }
    if !ends_ok(&fx.mf.ops) {
        return Err(CertReject { why: 111, row: 0 });
    }
    if !sp_stores_ok(&fx) {
        return Err(CertReject { why: 112, row: 0 });
    }
    if fx.frame > STACK_GUARD + 8 {
        return Err(CertReject { why: 113, row: 0 });
    }
    if !stack_checked(&fx) {
        return Err(CertReject { why: 114, row: 0 });
    }
    if !reg_roots_saved(&fx.mf) {
        return Err(CertReject { why: 115, row: 0 });
    }
    Ok(())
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

/// Reason 103: every call that may collect names a StackMap row, which the collector's walk finds by
/// the return address: without one it stops there and misses the roots of every frame above. The
/// strict route checks it in its call rows (`call_cert`'s `roots_after`).
fn call_rows_ok(mf: &PhysMachFunction) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < mf.ops.len() {
        if let Some(sp) = collecting_safepoint(&mf.ops[k]) {
            if sp == crate::mach::NO_SAFEPOINT || sp as usize >= mf.safepoints.len() {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

fn is_frame_exit(op: &MachOp) -> bool {
    matches!(op, MachOp::FrameExit { .. })
}

/// Ops `k`, `k + 1`, `k + 2` are the packed-MFA resolver's call, the test of its answer in `cret` and
/// the branch on a raise: `CallFunc ApplyMfaPacked; CmpRI cret, 0; Jcc Eq _`.
fn resolver_head(ops: &[MachOp], cret: u8, k: usize) -> bool {
    if k + 2 >= ops.len() {
        return false;
    }
    let call = match &ops[k] {
        MachOp::CallFunc { func, .. } => *func == NativeThunk::ApplyMfaPacked.func_id(),
        _ => false,
    };
    let cmp = match &ops[k + 1] {
        MachOp::CmpRI { a, imm } => *a == cret && *imm == 0,
        _ => false,
    };
    let jcc = match &ops[k + 2] {
        MachOp::Jcc { cond, .. } => *cond == Cond::Eq,
        _ => false,
    };
    call && cmp && jcc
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

/// Reason 106: every `Jmp` / `Jcc` names a bound label (`MachStep` lands at it).
fn jumps_bound(ops: &[MachOp], label_at: &[u32]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() {
        let l = jump_label(&ops[k]);
        if l != NONE && (l as usize >= label_at.len() || label_at[l as usize] == NONE) {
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
/// not discharge (the producer refuses them where its walk reaches one).
fn op_supported(op: &MachOp) -> bool {
    !matches!(
        op,
        MachOp::DivRem { .. }
            | MachOp::FloatBin { .. }
            | MachOp::FloatSqrt { .. }
            | MachOp::FloatNeg { .. }
            | MachOp::FloatToInt { .. }
    )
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
    let cmp = match &fx.mf.ops[q - 3] {
        MachOp::CmpRR { a, b } => *a == s0 && *b == s1,
        _ => false,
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
    cmp && lb != NONE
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
    // The Mach function takes the entry block's parameters, all in argument registers.
    if mf.nparams as usize != f.blocks[0].params.len() || mf.nparams as usize > a.c_args.len() {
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
    // The certified build takes no literal-pool address (`LeaSym _ (Literal _)`): the image's
    // data relocations for it are not modelled yet (ISA-DATA-RELOC).
    if !no_literal_lea(mf) {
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
    /// out of range (51); a heap-top bump passes are refused with the strict route's reason codes.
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
        assert_eq!(plain(alloc::vec![MachOp::TailJmpFunc { func: 0 }], 0), Ok(()));
        assert_eq!(plain(alloc::vec![MachOp::TailJmpFunc { func: 99 }], 0), Err(107));
        // A runtime symbol's reserved id is no `CallFunc` callee.
        let yield_id = super::NativeThunk::from_rt(crate::mach::RtSym::Yield).func_id();
        assert_eq!(framed(alloc::vec![MachOp::FrameEnter { frame: 8 }, call(0), MachOp::Trap], 1), Err(114));
        let by_id = MachOp::CallFunc { func: yield_id, safepoint: 0 };
        assert_eq!(framed(alloc::vec![MachOp::FrameEnter { frame: 8 }, by_id, MachOp::Trap], 1), Err(107));
        assert_eq!(plain(alloc::vec![MachOp::FloatSqrt { dst: 32, src: 33 }, MachOp::Trap], 0), Err(108));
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
