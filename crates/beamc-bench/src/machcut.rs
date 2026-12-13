//! `machcut`: a **census-only** SSA → Mach certificate emitter for `certcheck_mach::check_mach`.
//!
//! Not trusted and not on any trusted path: the trusted producer of Mach segments is E2
//! (`mach_verify`). This module exists to measure, one function at a time, how much of a real
//! program the cut checker's SSA → Mach side accepts (the headline census's `cut` stage). A wrong
//! field here only makes the checker reject; what the emitter cannot express is reported as its
//! own class (`emitter:<reason>`), never mixed with the checker's reject codes.
//!
//! What it emits, per function (x86-64 only):
//! * **cuts**: every SSA block `b` whose label `Label(b)` survives in the final Mach, plus the
//!   entry (`(0, 0)`, its segment starting at op 0);
//! * **segments**: the Mach ops from each cut translated to `SymStep`s on the read leaves
//!   (`in_reg` / `in_flags` / `in_mem`), as a tree (control joins are duplicated), ending at the
//!   next cut label or a function exit. A cold stub that only calls the runtime's yield, GC or
//!   stack growth and jumps back becomes a one-sided `Gc` step (roots: the safepoint's);
//! * **contracts**: the values live into the cut block at their register-allocation locations
//!   (`PhysMachFunction::regalloc`), the entry's parameters at the BEAM argument locations;
//! * **paths**: every branch choice sequence of each segment; for each, an SSA path from the cut
//!   block found by search, with barrier pairs in order and decisions searched among the word
//!   rules and the path's target literals (every literal of the path is a premise).
//!
//! A segment path with no SSA path the checker accepts is reported with the checker's code for
//! the most plausible candidate (`check_mach:<code>`).
//!
//! Known gaps of the checker this census found (recorded, not fixed here): `check_mach` checks
//! only the paths a certificate lists, with no target-side coverage check (a Mach-side
//! counterpart of `cut::check_structure`'s cover check is owed before the E route is trusted;
//! this emitter lists every target path itself); `certcheck_word::wexpand` has no row for a
//! barrier's result node (`Fresh`).

// Census code, outside every trusted path: kept close to how it was measured.
#![allow(
    clippy::ptr_arg,
    clippy::manual_pattern_char_comparison,
    clippy::unnecessary_sort_by,
    clippy::type_complexity,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::collapsible_match
)]

use beamc_core::abi::{GcLocKind, CTX_OFF_X_REGS, CTX_X_REG_COUNT};
use beamc_core::certcheck::{
    CC_CTX, CC_DECIDE, CC_END, CC_ENTRY, CC_FACT, CC_FORMAT, CC_RANK, CC_STRUCTURE, CC_SYNC,
    CC_UNDEF, CC_UNLISTED, CC_WORK,
};
use beamc_core::certcheck_mach::{
    barrier_key, bif_first, check_mach, check_mach_listed, in_flags, in_mem, in_reg, instr_sym_mach, Abi, CM_ALIAS, CM_CHOICE, CM_DEPTH,
    CM_SEGMENT,
};

/// `certcheck_mach`'s barrier op of a direct call (`path_check::B_CALL_DIRECT`).
const B_CALL_DIRECT: u32 = 1;
/// `certcheck_mach`'s barrier op of a send (`path_check::B_SEND`).
const B_SEND: u32 = 4;
use beamc_core::certcheck_word::{
    W_EXACT_EQ_IMM, W_I64_ARITH, W_I64_CMP, W_TAG_BITS, W_TERM_ADD, W_TERM_ORDER, W_UNBOX,
};
use beamc_core::certfmt::{
    Cert, ContractExt, Decision, LocMeaning, MachCarry, MachLoc, PathExt, WordPremise, LANE_BOOL,
    LANE_F64, LANE_I64, LANE_MATCH_CTX, LANE_TERM,
};
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{reg_info, AluOp, MachOp, PhysMachFunction, RegInfo, RtSym, SymRef};
use beamc_core::opt_verify::cut::{CutCert, CutInv, PathCert, PathEnd, ValExpr};
use beamc_core::opt_verify::seg::{Callee, Loc, SegEnd, Segment, StepKind, SymStep, Write, NONE};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::verify::{instr_defs, instr_edge, instr_uses, term_succs, term_uses};
use beamc_core::ssa::{SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use beamc_core::ssa_sym::ssa::{
    term_sym, Kind, TermSym, OP_ADD_I64, OP_ADD_TERM, OP_CMP, OP_EQ_I64, OP_LT_I64,
    OP_SUB_I64, OP_SUB_TERM, OP_TYPE_TEST, OP_UNBOX_I64,
};
use beamc_core::ssa_sym::sym::{cond_code, Arena, Node};
use beamc_core::witness::PhysLoc;
use beamc_core::Target;

/// Bounds of the census emitter (each a reported `emitter:` class when hit).
const MAX_STEPS: usize = 20_000;
const MAX_TGT_PATHS: usize = 2_048;
const MAX_SRC_PATHS: usize = 64;
const MAX_TRIES: usize = 512;

/// Census only: `Loc::Mem` writes (all / narrower than 8 bytes) in the last function's segments.
pub static NARROW_WRITES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
pub static MEM_WRITES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
const MAX_SRC_DEPTH: usize = 64;

/// The census verdict of one function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Accept,
    /// What the emitter does not express (not a checker verdict).
    Emitter(String),
    /// `check_mach`'s reject code for the most plausible certificate.
    Check(u8),
    /// A target path (to an exit, or to a cut) with no SSA path from the cut block at all:
    /// mostly the target's exception propagation, which `check_mach` v0 does not relate.
    NoMatch(String),
}

impl Outcome {
    pub fn class(&self) -> String {
        match self {
            Outcome::Accept => "accept".into(),
            Outcome::Emitter(s) => format!("emitter:{s}"),
            Outcome::Check(c) => format!("check_mach:{}", code_name(*c)),
            Outcome::NoMatch(k) => format!("nomatch:{k}"),
        }
    }
}

pub fn code_name(c: u8) -> &'static str {
    match c {
        x if x == CC_FORMAT => "FORMAT",
        x if x == CC_DECIDE => "DECIDE",
        x if x == CC_SYNC => "SYNC",
        x if x == CC_UNLISTED => "UNLISTED",
        x if x == CC_END => "END",
        x if x == CC_ENTRY => "ENTRY",
        x if x == CC_CTX => "CTX",
        x if x == CC_WORK => "WORK",
        x if x == CC_STRUCTURE => "STRUCTURE",
        x if x == CC_UNDEF => "UNDEF",
        x if x == CC_FACT => "FACT",
        x if x == CC_RANK => "RANK",
        x if x == CM_ALIAS => "ALIAS",
        x if x == CM_SEGMENT => "SEGMENT",
        x if x == CM_CHOICE => "CHOICE",
        x if x == CM_DEPTH => "DEPTH",
        _ => "OTHER",
    }
}

type R<T> = Result<T, String>;

/// Print each failing path (debugging; `cutcensus` sets it for `CUT_DUMP`'s function).
pub static TRACE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn op_name(op: &MachOp) -> &'static str {
    match op {
        MachOp::Label(_) => "Label",
        MachOp::MovRR { .. } => "MovRR",
        MachOp::MovRI { .. } => "MovRI",
        MachOp::Load { .. } => "Load",
        MachOp::Store { .. } => "Store",
        MachOp::Lea { .. } => "Lea",
        MachOp::AluRR { .. } => "AluRR",
        MachOp::AluRI { .. } => "AluRI",
        MachOp::MulOvf { .. } => "MulOvf",
        MachOp::Shift { .. } => "Shift",
        MachOp::CmpRR { .. } => "CmpRR",
        MachOp::CmpRI { .. } => "CmpRI",
        MachOp::SetCC { .. } => "SetCC",
        MachOp::Jmp { .. } => "Jmp",
        MachOp::Jcc { .. } => "Jcc",
        MachOp::DivRem { .. } => "DivRem",
        MachOp::CallFunc { .. } => "CallFunc",
        MachOp::CallRt { .. } => "CallRt",
        MachOp::TailJmpFunc { .. } => "TailJmpFunc",
        MachOp::GrowStack { .. } => "GrowStack",
        MachOp::FrameEnter { .. } => "FrameEnter",
        MachOp::FrameExit { .. } => "FrameExit",
        MachOp::Ret => "Ret",
        MachOp::Trap => "Trap",
        MachOp::LeaSym { .. } => "LeaSym",
        MachOp::PrimDesc { .. } => "PrimDesc",
        MachOp::CallInd { .. } => "CallInd",
        MachOp::TailJmpInd { .. } => "TailJmpInd",
        MachOp::LoadIdx { .. } => "LoadIdx",
        MachOp::Bswap { .. } => "Bswap",
        MachOp::RorRI { .. } => "RorRI",
        MachOp::FloatBin { .. } => "FloatBin",
        MachOp::FloatSqrt { .. } => "FloatSqrt",
        MachOp::FloatNeg { .. } => "FloatNeg",
        MachOp::IntToFloat { .. } => "IntToFloat",
        MachOp::FloatToInt { .. } => "FloatToInt",
        MachOp::FloatCmp { .. } => "FloatCmp",
    }
}

/// The BEAM argument location `i` (`mach::arg_loc`), as a contract location.
fn arg_loc(ri: &RegInfo, i: usize) -> R<MachLoc> {
    if i < ri.args.len() {
        Ok(MachLoc::Reg(ri.args[i] as u32))
    } else if i - ri.args.len() < CTX_X_REG_COUNT {
        Ok(MachLoc::CtxWord(
            (CTX_OFF_X_REGS + 8 * ((i - ri.args.len()) as i32)) as u32,
        ))
    } else {
        Err("args-beyond-x-regs".into())
    }
}

fn ret_loc(ri: &RegInfo, i: usize) -> R<MachLoc> {
    if i < ri.rets.len() {
        Ok(MachLoc::Reg(ri.rets[i] as u32))
    } else if i - ri.rets.len() < CTX_X_REG_COUNT {
        Ok(MachLoc::CtxWord(
            (CTX_OFF_X_REGS + 8 * ((i - ri.rets.len()) as i32)) as u32,
        ))
    } else {
        Err("rets-beyond-x-regs".into())
    }
}

/// The segment producer for one function.
struct Prod<'a> {
    ar: Arena,
    mf: &'a PhysMachFunction,
    ri: RegInfo,
    /// Op index of `Label(l)`, by label.
    label_pos: Vec<usize>,
    /// Labels that are cuts.
    is_cut: Vec<bool>,
    /// `(nparams, nrets)` of every function of the program, by id.
    sigs: &'a [(u32, u32)],
    /// The frame size the non-entry segments start under (`sp = SpEntry - frame`).
    framed: i64,
    steps: Vec<SymStep>,
    ends: Vec<(u32, SegEnd)>,
    /// The program's atom table (for direct BIF keys).
    atoms: &'a [String],
    /// `(module atom, function atom, arity)` of the last resolved `ApplyMfa` on this walk.
    resolved: Option<(u32, u32, u32)>,
    /// Branch steps (of the segment being built) whose taken arm is an exception check's
    /// (the call returned the non-value, a resolver failed, `exc_class` is set).
    exc_branches: Vec<u32>,
}

/// Native thunk ids (`abi_names::native_thunk`, `FIRST_FUNC_ID + index`).
const THUNK_CALL_BIF_DIRECT: u32 = u32::MAX - 4;
const THUNK_APPLY_MFA_PACKED: u32 = u32::MAX - 3;
/// `certcheck_mach` barrier op of a BIF / remote call.
const B_CALL_BIF: u32 = 2;

const NOPOS: usize = usize::MAX;

impl<'a> Prod<'a> {
    fn leaf(&mut self, n: Node) -> u32 {
        self.ar.intern(n)
    }

    fn imm(&mut self, k: i64) -> u32 {
        self.ar.imm(k as u64)
    }

    fn sp_node(&mut self, delta: i64) -> u32 {
        let base = self.ar.intern(Node::SpEntry);
        if delta == 0 {
            base
        } else {
            let k = self.imm(delta);
            self.ar.add(base, k, false)
        }
    }

    /// The node read from register `r` (the pinned `ctx` register is `Ctx`, `sp` the frame's).
    fn reg(&mut self, r: u8, sp: i64) -> u32 {
        if r == self.ri.ctx {
            self.ar.intern(Node::Ctx)
        } else if r == self.ri.sp {
            self.sp_node(sp)
        } else {
            self.leaf(in_reg(r as u32))
        }
    }

    fn addr(&mut self, base: u8, off: i32, sp: i64) -> u32 {
        let b = self.reg(base, sp);
        if off == 0 {
            b
        } else {
            let k = self.imm(off as i64);
            self.ar.add(b, k, false)
        }
    }

    fn mloc_node(&mut self, l: &MachLoc, sp: i64) -> (Loc, u32) {
        match l {
            MachLoc::Reg(r) => (Loc::Reg(*r), self.reg(*r as u8, sp)),
            MachLoc::CtxWord(off) => {
                let c = self.ar.intern(Node::Ctx);
                let k = self.imm(*off as i64);
                let a = self.ar.add(c, k, false);
                let v = self.leaf(in_mem(a, 8));
                (Loc::Mem { addr: a, width: 8 }, v)
            }
            MachLoc::Slot(off) => {
                let a = self.sp_node(*off as i64);
                let v = self.leaf(in_mem(a, 8));
                (Loc::Mem { addr: a, width: 8 }, v)
            }
        }
    }

    fn push(&mut self, kind: StepKind, writes: Vec<Write>) -> R<u32> {
        if self.steps.len() >= MAX_STEPS {
            return Err("segment-size".into());
        }
        self.steps.push(SymStep {
            kind,
            writes,
            fails: NONE,
            exit: NONE,
            next: NONE,
        });
        Ok((self.steps.len() - 1) as u32)
    }

    fn end(&mut self, e: SegEnd) -> R<u32> {
        let i = self.push(StepKind::End, Vec::new())?;
        self.ends.push((i, e));
        Ok(i)
    }

    fn reg_write(&mut self, r: u8, v: u32) -> R<Write> {
        if r == self.ri.sp || r == self.ri.ctx {
            return Err("write-of-sp-or-ctx".into());
        }
        Ok(Write {
            loc: Loc::Reg(r as u32),
            val: v,
        })
    }

    fn flags_of(&mut self, op: AluOp, a: u32, b: u32, res: u32) -> u32 {
        match op {
            AluOp::Add => self.ar.intern(Node::Add(a, b)),
            AluOp::Sub => self.ar.intern(Node::Sub(a, b)),
            AluOp::And | AluOp::Or | AluOp::Xor => {
                let z = self.ar.imm(0);
                self.ar.intern(Node::Sub(res, z))
            }
            AluOp::Mul => NONE,
        }
    }

    /// A cold stub at label `l` that only calls the runtime's yield / GC / stack growth (with
    /// moves around it) and jumps back: its safepoint, if so.
    /// A cold stub at label `l` that only saves registers, calls the runtime's yield / GC /
    /// stack growth, restores them and jumps back: `(safepoint, restored registers, label it
    /// jumps back to)`.
    fn yield_stub(&self, l: u32) -> Option<(u32, Vec<u32>, u32)> {
        let p = *self.label_pos.get(l as usize)?;
        if p == NOPOS {
            return None;
        }
        let ops = &self.mf.ops;
        let mut i = p + 1;
        let mut sp = None;
        let mut restored = Vec::new();
        while i < ops.len() && i < p + 64 {
            match &ops[i] {
                MachOp::CallRt {
                    sym: RtSym::Yield | RtSym::GcAlloc | RtSym::GrowStack,
                    safepoint,
                } => {
                    if sp.is_some() {
                        return None;
                    }
                    sp = Some(*safepoint);
                }
                MachOp::GrowStack { .. } => {
                    if sp.is_some() {
                        return None;
                    }
                    sp = Some(NONE);
                }
                MachOp::Load { dst, base, .. } if *base == self.ri.sp && sp.is_some() => {
                    restored.push(*dst as u32)
                }
                MachOp::MovRR { .. }
                | MachOp::MovRI { .. }
                | MachOp::Load { .. }
                | MachOp::Store { .. } => {}
                MachOp::Jmp { label } => return sp.map(|s| (s, restored, *label)),
                _ => return None,
            }
            i += 1;
        }
        None
    }

    fn gc_roots(&mut self, safepoint: u32, sp: i64) -> Vec<Loc> {
        let mut roots = Vec::new();
        if safepoint == NONE || safepoint as usize >= self.mf.safepoints.len() {
            // Stack growth: every argument register is preserved.
            for &r in self.ri.args {
                roots.push(Loc::Reg(r as u32));
            }
            return roots;
        }
        let rs = self.mf.safepoints[safepoint as usize].roots.clone();
        for r in rs {
            match r.loc_kind {
                GcLocKind::PhysReg => roots.push(Loc::Reg(r.reg_or_slot as u32)),
                GcLocKind::StackSlot => {
                    let a = self.sp_node(sp + r.reg_or_slot as i64);
                    roots.push(Loc::Mem { addr: a, width: 8 });
                }
                _ => {}
            }
        }
        roots
    }

    /// The immediate the last `MovRI` before op `pos` (in the same straight-line run) put in
    /// register `r`.
    fn const_before(&self, pos: usize, r: u8) -> Option<u64> {
        let ops = &self.mf.ops;
        let mut i = pos;
        while i > 0 {
            i -= 1;
            match &ops[i] {
                MachOp::MovRI { dst, imm } if *dst == r => return Some(*imm),
                MachOp::Label(_)
                | MachOp::Jmp { .. }
                | MachOp::CallFunc { .. }
                | MachOp::CallRt { .. }
                | MachOp::CallInd { .. } => return None,
                MachOp::MovRR { dst, .. }
                | MachOp::Load { dst, .. }
                | MachOp::Lea { dst, .. }
                | MachOp::AluRR { dst, .. }
                | MachOp::AluRI { dst, .. }
                | MachOp::LeaSym { dst, .. }
                    if *dst == r =>
                {
                    return None
                }
                _ => {}
            }
        }
        None
    }

    /// Caller-saved clobbers of a call returning in `rets`, and the flags.
    fn call_clobbers(&mut self, rets: &[u32]) -> Vec<Write> {
        let mut ws = Vec::new();
        let placeholder = self.ar.imm(0);
        for &r in rets {
            ws.push(Write {
                loc: Loc::Reg(r),
                val: placeholder,
            });
        }
        for &r in self.ri.alloc {
            let r = r as u32;
            if !beamc_core::mach::X86_CSR.contains(&(r as u8)) && !rets.contains(&r) {
                ws.push(Write {
                    loc: Loc::Reg(r),
                    val: NONE,
                });
            }
        }
        ws.push(Write {
            loc: Loc::Flags,
            val: NONE,
        });
        ws
    }

    /// `ops[pos]` (`ApplyMfaPacked`) starts a `TailMfa`: `CmpRI cret, 0; Jcc Eq; FrameExit;
    /// TailJmpInd cret`.
    fn tail_mfa_at(&self, pos: usize) -> bool {
        let ops = &self.mf.ops;
        let cret = self.ri.cret;
        pos + 4 < ops.len()
            && matches!(&ops[pos + 1], MachOp::CmpRI { a, imm: 0 } if *a == cret)
            && matches!(&ops[pos + 2], MachOp::Jcc { cond: beamc_core::mach::Cond::Eq, .. })
            && matches!(&ops[pos + 3], MachOp::FrameExit { .. })
            && matches!(&ops[pos + 4], MachOp::TailJmpInd { reg } if *reg == cret)
    }

    /// The `Jcc` at `pos` (after its `CmpRI`) checks a BIF call made just before: the call is
    /// `ops[pos - 2]`, `call_bif_direct`, the `ApplyMfaPacked` resolver or the `CallInd` to
    /// what it resolved.
    fn after_bif_call(&self, pos: usize) -> bool {
        pos >= 2
            && match &self.mf.ops[pos - 2] {
                MachOp::CallFunc { func, .. } => {
                    *func == THUNK_CALL_BIF_DIRECT || *func == THUNK_APPLY_MFA_PACKED
                }
                MachOp::CallInd { .. } => self.resolved.is_some(),
                MachOp::CallRt {
                    sym: RtSym::Send, ..
                } => true,
                _ => false,
            }
    }

    fn xreg_words(&mut self, n: u32) -> R<Vec<u32>> {
        let mut out = Vec::new();
        for i in 0..n as usize {
            if i >= CTX_X_REG_COUNT {
                return Err("dyn-call-args-beyond-x-regs".into());
            }
            let l = MachLoc::CtxWord((CTX_OFF_X_REGS + 8 * i as i32) as u32);
            out.push(self.mloc_node(&l, 0).1);
        }
        Ok(out)
    }

    fn arg_words(&mut self, n: u32, sp: i64) -> R<Vec<u32>> {
        let mut out = Vec::new();
        for i in 0..n as usize {
            let l = arg_loc(&self.ri, i)?;
            out.push(self.mloc_node(&l, sp).1);
        }
        Ok(out)
    }

    /// Translate from op `pos` (stack pointer `SpEntry + sp`) to the segment's ends; the index
    /// of the first step. `on_path`: labels passed on this path (a repeat is an internal loop).
    fn walk(
        &mut self,
        mut pos: usize,
        mut sp: i64,
        start: usize,
        on_path: &mut Vec<u32>,
    ) -> R<u32> {
        let ops = &self.mf.ops;
        let mut first = NONE;
        let mut prev: u32 = NONE;
        let depth0 = on_path.len();
        let result = loop {
            if pos >= ops.len() {
                break Err("fallthrough-past-end".into());
            }
            let op = ops[pos].clone();
            // `Some(writes)`: one straight-line step; `None`: handled below.
            let straight: Option<(StepKind, Vec<Write>)>;
            match &op {
                MachOp::Label(l) => {
                    if pos != start
                        && *l != 0
                        && (*l as usize) < self.is_cut.len()
                        && self.is_cut[*l as usize]
                    {
                        let e = self.end(SegEnd::Edge {
                            block: *l,
                            args: Vec::new(),
                        })?;
                        break Ok(self.link(&mut first, prev, e));
                    }
                    if on_path.contains(l) {
                        break Err("internal-loop".into());
                    }
                    on_path.push(*l);
                    pos += 1;
                    continue;
                }
                MachOp::MovRR { dst, src } => {
                    let v = self.reg(*src, sp);
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, v)?]));
                }
                MachOp::MovRI { dst, imm } => {
                    let v = self.ar.imm(*imm);
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, v)?]));
                }
                MachOp::Load { dst, base, off } => {
                    let a = self.addr(*base, *off, sp);
                    let v = self.leaf(in_mem(a, 8));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, v)?]));
                }
                MachOp::Store { src, base, off } => {
                    let a = self.addr(*base, *off, sp);
                    let v = self.reg(*src, sp);
                    straight = Some((
                        StepKind::Float,
                        vec![Write {
                            loc: Loc::Mem { addr: a, width: 8 },
                            val: v,
                        }],
                    ));
                }
                MachOp::Lea { dst, base, off } => {
                    let a = self.addr(*base, *off, sp);
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, a)?]));
                }
                MachOp::AluRR { op: aop, dst, src } => {
                    let a = self.reg(*dst, sp);
                    let b = self.reg(*src, sp);
                    let r = self.ar.alu(*aop, a, b);
                    let fl = self.flags_of(*aop, a, b, r);
                    straight = Some((
                        StepKind::Float,
                        vec![
                            self.reg_write(*dst, r)?,
                            Write {
                                loc: Loc::Flags,
                                val: fl,
                            },
                        ],
                    ));
                }
                MachOp::AluRI { op: aop, dst, imm } => {
                    if *dst == self.ri.sp {
                        break Err("sp-arith".into());
                    }
                    let a = self.reg(*dst, sp);
                    let b = self.imm(*imm as i64);
                    let r = self.ar.alu(*aop, a, b);
                    let fl = self.flags_of(*aop, a, b, r);
                    straight = Some((
                        StepKind::Float,
                        vec![
                            self.reg_write(*dst, r)?,
                            Write {
                                loc: Loc::Flags,
                                val: fl,
                            },
                        ],
                    ));
                }
                MachOp::MulOvf { dst, src } => {
                    let a = self.reg(*dst, sp);
                    let b = self.reg(*src, sp);
                    let r = self.ar.alu(AluOp::Mul, a, b);
                    straight = Some((
                        StepKind::Float,
                        vec![
                            self.reg_write(*dst, r)?,
                            Write {
                                loc: Loc::Flags,
                                val: NONE,
                            },
                        ],
                    ));
                }
                MachOp::Shift { op: sop, dst, amt } => {
                    let a = self.reg(*dst, sp);
                    let r = self.ar.shift(*sop, a, *amt);
                    straight = Some((
                        StepKind::Float,
                        vec![
                            self.reg_write(*dst, r)?,
                            Write {
                                loc: Loc::Flags,
                                val: NONE,
                            },
                        ],
                    ));
                }
                MachOp::RorRI { dst, amt } => {
                    let a = self.reg(*dst, sp);
                    let k = self.imm(*amt as i64);
                    let r = self.ar.intern(Node::Opaque(0x0E00_0001, a, k));
                    straight = Some((
                        StepKind::Float,
                        vec![
                            self.reg_write(*dst, r)?,
                            Write {
                                loc: Loc::Flags,
                                val: NONE,
                            },
                        ],
                    ));
                }
                MachOp::Bswap { dst, wide } => {
                    let a = self.reg(*dst, sp);
                    let r = self
                        .ar
                        .intern(Node::Opaque(0x0E00_0002 + *wide as u32, a, NONE));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, r)?]));
                }
                MachOp::LoadIdx {
                    dst,
                    base,
                    index,
                    size,
                } => {
                    let b = self.reg(*base, sp);
                    let x = self.reg(*index, sp);
                    let r = self
                        .ar
                        .intern(Node::Opaque(0x0E00_0010 + *size as u32, b, x));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, r)?]));
                }
                MachOp::CmpRR { a, b } => {
                    let x = self.reg(*a, sp);
                    let y = self.reg(*b, sp);
                    let fl = self.ar.intern(Node::Sub(x, y));
                    straight = Some((
                        StepKind::Float,
                        vec![Write {
                            loc: Loc::Flags,
                            val: fl,
                        }],
                    ));
                }
                MachOp::CmpRI { a, imm } => {
                    let x = self.reg(*a, sp);
                    let y = self.imm(*imm as i64);
                    let fl = self.ar.intern(Node::Sub(x, y));
                    straight = Some((
                        StepKind::Float,
                        vec![Write {
                            loc: Loc::Flags,
                            val: fl,
                        }],
                    ));
                }
                MachOp::SetCC { cond, dst } => {
                    let f = self.leaf(in_flags());
                    let c = self.ar.intern(Node::SetCC(cond_code(*cond), f, f));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, c)?]));
                }
                MachOp::DivRem { rem } => {
                    let a = self.reg(self.ri.s0, sp);
                    let b = self.reg(self.ri.s1, sp);
                    let r = self
                        .ar
                        .intern(Node::Opaque(0x0E00_0020 + *rem as u32, a, b));
                    let s0 = self.ri.s0;
                    straight = Some((
                        StepKind::Float,
                        vec![
                            self.reg_write(s0, r)?,
                            Write {
                                loc: Loc::Flags,
                                val: NONE,
                            },
                        ],
                    ));
                }
                MachOp::LeaSym { dst, sym } => {
                    let n = match sym {
                        SymRef::Literal(n) => Node::Literal(*n),
                        SymRef::XEntry(n) => Node::XEntry(*n),
                        SymRef::XRet => Node::XRet,
                    };
                    let v = self.ar.intern(n);
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, v)?]));
                }
                MachOp::PrimDesc { dst, local } => {
                    let v = self.ar.intern(Node::PrimDesc(*local));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, v)?]));
                }
                MachOp::FloatBin {
                    op: fop,
                    dst,
                    lhs,
                    rhs,
                } => {
                    let a = self.reg(*lhs, sp);
                    let b = self.reg(*rhs, sp);
                    let r = self
                        .ar
                        .intern(Node::Opaque(0x0E00_0100 + *fop as u32, a, b));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, r)?]));
                }
                MachOp::FloatSqrt { dst, src }
                | MachOp::FloatNeg { dst, src }
                | MachOp::IntToFloat { dst, src }
                | MachOp::FloatToInt { dst, src } => {
                    let code = match &op {
                        MachOp::FloatSqrt { .. } => 0x0E00_0200,
                        MachOp::FloatNeg { .. } => 0x0E00_0201,
                        MachOp::IntToFloat { .. } => 0x0E00_0202,
                        _ => 0x0E00_0203,
                    };
                    let a = self.reg(*src, sp);
                    let r = self.ar.intern(Node::Opaque(code, a, NONE));
                    straight = Some((StepKind::Float, vec![self.reg_write(*dst, r)?]));
                }
                MachOp::FloatCmp { .. } => {
                    straight = Some((
                        StepKind::Float,
                        vec![Write {
                            loc: Loc::Flags,
                            val: NONE,
                        }],
                    ));
                }
                MachOp::FrameEnter { frame } => {
                    sp = -(*frame as i64);
                    straight = Some((StepKind::Stutter, Vec::new()));
                }
                MachOp::FrameExit { .. } => {
                    sp = 0;
                    straight = Some((StepKind::Stutter, Vec::new()));
                }
                MachOp::GrowStack { .. } => {
                    let roots = self.gc_roots(NONE, sp);
                    straight = Some((
                        StepKind::Gc {
                            sp: NONE,
                            roots,
                            kept: Vec::new(),
                        },
                        Vec::new(),
                    ));
                }
                MachOp::CallRt {
                    sym: RtSym::Yield | RtSym::GcAlloc | RtSym::GrowStack,
                    safepoint,
                } => {
                    let roots = self.gc_roots(*safepoint, sp);
                    straight = Some((
                        StepKind::Gc {
                            sp: *safepoint,
                            roots,
                            kept: Vec::new(),
                        },
                        Vec::new(),
                    ));
                }
                MachOp::CallFunc { func, .. } if *func == THUNK_CALL_BIF_DIRECT => {
                    // `call_direct`: key in args[1], operands from args[2]; result in `cret`.
                    let key = match self.const_before(pos, self.ri.args[1]) {
                        Some(k) => k as u32,
                        None => break Err("direct-bif-key-not-constant".into()),
                    };
                    let (m, id) = beamc_core::abi_names::direct_bif::split_key(key);
                    let (_, fname, ar) = match beamc_core::abi_names::direct_bif::MFAS.get(id) {
                        Some(x) => *x,
                        None => break Err("direct-bif-id".into()),
                    };
                    let f = match self.atoms.iter().position(|a| a == fname) {
                        Some(f) => f as u32,
                        None => break Err("direct-bif-atom".into()),
                    };
                    let mut args = Vec::new();
                    for i in 0..ar as usize {
                        let r = self.ri.args[2 + i];
                        args.push(self.reg(r, sp));
                    }
                    let cret = self.ri.cret as u32;
                    let ws = self.call_clobbers(&[cret]);
                    straight = Some((
                        StepKind::Barrier {
                            op: B_CALL_BIF,
                            imm: vec![m as u64, f as u64],
                            args,
                        },
                        ws,
                    ));
                }
                MachOp::CallFunc { func, .. } if *func == THUNK_APPLY_MFA_PACKED => {
                    let packed = match self.const_before(pos, self.ri.args[1]) {
                        Some(k) => k,
                        None => break Err("packed-mfa-not-constant".into()),
                    };
                    self.resolved = Some((
                        (packed & 0xFFFF) as u32,
                        ((packed >> 16) & 0xFFFF) as u32,
                        ((packed >> 32) & 0xFFFF) as u32,
                    ));
                    if self.tail_mfa_at(pos) {
                        // `TailMfa`: resolve, the resolver-failure check (to the propagation
                        // exit), `FrameExit`, `TailJmpInd` to the resolved code, which runs the
                        // BIF and returns to the caller. One `B_CALL_BIF` barrier on the X
                        // registers, its result in the return register, then the return.
                        let (m, f, ar) = self.resolved.unwrap_or((0, 0, 0));
                        let args = self.xreg_words(ar)?;
                        let r0 = self.ri.rets[0] as u32;
                        let ws = self.call_clobbers(&[r0]);
                        let b = self.push(
                            StepKind::Barrier {
                                op: B_CALL_BIF,
                                imm: vec![m as u64, f as u64],
                                args,
                            },
                            ws,
                        )?;
                        let b = self.link(&mut first, prev, b);
                        prev = b;
                        let v = self.leaf(in_reg(r0));
                        let e = self.end(SegEnd::Return { vals: vec![v] })?;
                        break Ok(self.link(&mut first, prev, e));
                    }
                    let cret = self.ri.cret;
                    // The resolved code address: no machine tree describes it (`MachTree`), so a
                    // clobber (fresh word); only the `CallInd` barrier that follows uses it.
                    let _ = packed;
                    let v = NONE;
                    let mut ws = self.call_clobbers(&[]);
                    ws.insert(
                        0,
                        Write {
                            loc: Loc::Reg(cret as u32),
                            val: v,
                        },
                    );
                    straight = Some((StepKind::Float, ws));
                }
                MachOp::CallInd { .. } => {
                    let (m, f, ar) = match self.resolved {
                        Some(x) => x,
                        None => break Err("callind-unresolved".into()),
                    };
                    let args = self.xreg_words(ar)?;
                    let r0 = self.ri.rets[0] as u32;
                    let ws = self.call_clobbers(&[r0]);
                    straight = Some((
                        StepKind::Barrier {
                            op: B_CALL_BIF,
                            imm: vec![m as u64, f as u64],
                            args,
                        },
                        ws,
                    ));
                }
                MachOp::CallFunc { func, .. } if *func >= 0xFFFF_FF00 => {
                    break Err(format!("native-thunk:{}", u32::MAX - *func));
                }
                MachOp::CallFunc { func, .. } => {
                    let (np, nr) = match self.sigs.get(*func as usize) {
                        Some(s) => *s,
                        None => break Err("callee-unknown".into()),
                    };
                    let args = self.arg_words(np, sp)?;
                    let mut ws = Vec::new();
                    let placeholder = self.ar.imm(0);
                    let mut rets = Vec::new();
                    for i in 0..nr as usize {
                        match ret_loc(&self.ri, i)? {
                            MachLoc::Reg(r) => {
                                rets.push(r);
                                ws.push(Write {
                                    loc: Loc::Reg(r),
                                    val: placeholder,
                                });
                            }
                            _ => break,
                        }
                    }
                    if rets.len() != nr as usize {
                        break Err("call-rets-in-ctx".into());
                    }
                    for &r in self.ri.alloc {
                        let r = r as u32;
                        let csr = beamc_core::mach::X86_CSR.contains(&(r as u8));
                        if !csr && !rets.contains(&r) {
                            ws.push(Write {
                                loc: Loc::Reg(r),
                                val: NONE,
                            });
                        }
                    }
                    ws.push(Write {
                        loc: Loc::Flags,
                        val: NONE,
                    });
                    straight = Some((
                        StepKind::Barrier {
                            op: B_CALL_DIRECT,
                            imm: vec![*func as u64],
                            args,
                        },
                        ws,
                    ));
                }
                MachOp::Jmp { label } => match self.label_pos.get(*label as usize) {
                    Some(&p) if p != NOPOS => {
                        if (*label as usize) < self.is_cut.len() && self.is_cut[*label as usize] {
                            let e = self.end(SegEnd::Edge {
                                block: *label,
                                args: Vec::new(),
                            })?;
                            break Ok(self.link(&mut first, prev, e));
                        }
                        pos = p;
                        continue;
                    }
                    _ => break Err("jump-to-missing-label".into()),
                },
                MachOp::Jcc { cond, label } => {
                    if let Some((spi, restored, back)) = self.yield_stub(*label) {
                        // A runtime yield / GC / stack-growth stub that saves registers, calls
                        // the runtime and jumps back: one one-sided `Gc` whose roots are the
                        // registers it restores (or the argument registers, for stack growth),
                        // then the code it jumps back to. Taken on every path: an
                        // over-approximation of the hot path that skips it.
                        let roots: Vec<Loc> = if spi == NONE {
                            self.gc_roots(NONE, sp)
                        } else {
                            restored.iter().map(|r| Loc::Reg(*r)).collect()
                        };
                        let g = self.push(
                            StepKind::Gc {
                                sp: spi,
                                roots,
                                kept: Vec::new(),
                            },
                            Vec::new(),
                        )?;
                        let g = self.link(&mut first, prev, g);
                        prev = g;
                        if (back as usize) < self.is_cut.len()
                            && self.is_cut[back as usize]
                            && back != 0
                        {
                            let e = self.end(SegEnd::Edge {
                                block: back,
                                args: Vec::new(),
                            })?;
                            break Ok(self.link(&mut first, prev, e));
                        }
                        pos = match self.label_pos.get(back as usize) {
                            Some(&p) if p != NOPOS => p,
                            _ => break Err("jump-to-missing-label".into()),
                        };
                        continue;
                    } else {
                        let tp = match self.label_pos.get(*label as usize) {
                            Some(&p) if p != NOPOS => p,
                            _ => break Err("jump-to-missing-label".into()),
                        };
                        let f = self.leaf(in_flags());
                        let c = self.ar.intern(Node::SetCC(cond_code(*cond), f, f));
                        let exc = pos > 0
                            && match (&ops[pos - 1], cond) {
                                (MachOp::CmpRI { a, imm }, beamc_core::mach::Cond::Eq) => {
                                    (*imm as i64 as u64 == beamc_core::abi::TERM_THE_NON_VALUE
                                        && (*a == self.ri.rets[0] || *a == self.ri.cret))
                                        || (*imm == 0 && *a == self.ri.cret)
                                }
                                (MachOp::CmpRI { a, imm: 0 }, beamc_core::mach::Cond::Ne) => {
                                    *a == self.ri.s0
                                        && pos > 1
                                        && matches!(&ops[pos - 2], MachOp::Load { base, .. } if *base == self.ri.ctx)
                                }
                                _ => false,
                            };
                        if exc && self.after_bif_call(pos) {
                            // The exception check of a BIF call (resolver failure, or the
                            // non-value result): the barrier's own exception, which propagates
                            // out of the function on both sides (`exit = NONE`), not a branch.
                            pos += 1;
                            continue;
                        }
                        let b = self.push(
                            StepKind::Branch {
                                cond: c,
                                then_step: NONE,
                                else_step: NONE,
                            },
                            Vec::new(),
                        )?;
                        if exc {
                            self.exc_branches.push(b);
                        }
                        let b = self.link(&mut first, prev, b);
                        let lab = *label;
                        let t = if (lab as usize) < self.is_cut.len() && self.is_cut[lab as usize] {
                            self.end(SegEnd::Edge {
                                block: lab,
                                args: Vec::new(),
                            })?
                        } else {
                            let mut sub = on_path.clone();
                            self.walk(tp, sp, NOPOS, &mut sub)?
                        };
                        let mut sub = on_path.clone();
                        let e = self.walk(pos + 1, sp, NOPOS, &mut sub)?;
                        if let StepKind::Branch {
                            then_step,
                            else_step,
                            ..
                        } = &mut self.steps[b as usize].kind
                        {
                            *then_step = t;
                            *else_step = e;
                        }
                        let _ = b;
                        break Ok(first);
                    }
                }
                MachOp::Ret => {
                    let nr = self.mf.nrets as usize;
                    let mut vals = Vec::new();
                    for i in 0..nr {
                        let l = ret_loc(&self.ri, i)?;
                        vals.push(self.mloc_node(&l, sp).1);
                    }
                    let e = self.end(SegEnd::Return { vals })?;
                    break Ok(self.link(&mut first, prev, e));
                }
                MachOp::TailJmpFunc { func } => {
                    let np = match self.sigs.get(*func as usize) {
                        Some(s) => s.0,
                        None => break Err("callee-unknown".into()),
                    };
                    let args = self.arg_words(np, sp)?;
                    let e = self.end(SegEnd::TailCall {
                        callee: Callee::Direct(*func),
                        imm: Vec::new(),
                        args,
                    })?;
                    break Ok(self.link(&mut first, prev, e));
                }
                MachOp::Trap => {
                    let e = self.end(SegEnd::Unreachable)?;
                    break Ok(self.link(&mut first, prev, e));
                }
                MachOp::CallRt {
                    sym: RtSym::Raise, ..
                } => {
                    // C ABI (ctx, class, reason): the exception leaves the function.
                    let class = self.leaf(in_reg(6));
                    let reason = self.leaf(in_reg(2));
                    let e = self.end(SegEnd::Raise { class, reason })?;
                    break Ok(self.link(&mut first, prev, e));
                }
                MachOp::CallRt {
                    sym: RtSym::Send, ..
                } => {
                    // `beamrt_send(ctx, pid, msg, move_unique)`: the result (the message) in `cret`.
                    let p = self.reg(self.ri.args[1], sp);
                    let m = self.reg(self.ri.args[2], sp);
                    let cret = self.ri.cret as u32;
                    let ws = self.call_clobbers(&[cret]);
                    straight = Some((
                        StepKind::Barrier {
                            op: B_SEND,
                            imm: Vec::new(),
                            args: vec![p, m],
                        },
                        ws,
                    ));
                }
                MachOp::CallRt { sym, .. } => break Err(format!("op:CallRt:{sym:?}")),
                other => break Err(format!("op:{}", op_name(other))),
            }
            if let Some((kind, writes)) = straight {
                let i = self.push(kind, writes)?;
                let i = self.link(&mut first, prev, i);
                prev = i;
                pos += 1;
            }
        };
        on_path.truncate(depth0);
        let r = result?;
        Ok(if first == NONE { r } else { first })
    }

    /// Link step `i` after `prev` (or make it the first); returns `i`.
    fn link(&mut self, first: &mut u32, prev: u32, i: u32) -> u32 {
        if *first == NONE {
            *first = i;
        }
        if prev != NONE {
            self.steps[prev as usize].next = i;
        }
        i
    }
}

/// One target path of a segment: its choices, end step, literals `(step, polarity)` and
/// barrier steps.
#[derive(Debug, Clone)]
struct TgtPath {
    arms: Vec<u32>,
    end: u32,
    lits: Vec<(u32, bool)>,
}

/// Census diagnostic (`CUT_ALIASDIAG`): walk target path `arms` of `seg` from the read leaves (no
/// contract) and, at the first `CM_ALIAS`, say which step kind failed; for a memory read that a
/// write of the same epoch may alias, the shape of that write against the read: the same base
/// with overlapping offsets, a region base (sp / ctx) against a non-region one, or two non-region
/// bases. An example address pair is printed.
fn alias_diag(ar: &mut Arena, seg: &Segment, arms: &[u32]) -> Option<(String, String)> {
    use beamc_core::certcheck_mach::{
        base_off, disjoint, leaf, next_event, subst, Cursor, Ev, Leaf, MState,
    };
    let mut st = MState::new();
    let mut cur = Cursor { step: 0, choice: 0 };
    loop {
        let before = st.clone();
        let step = cur.step;
        let ev = next_event(ar, seg, &mut st, arms, &mut cur);
        match ev {
            Ev::Bad(c) if c == CM_ALIAS => {
                let stp = seg.steps.get(step as usize)?;
                let kind = match &stp.kind {
                    StepKind::Barrier { .. } => "barrier-arg",
                    StepKind::Float => "float-write",
                    StepKind::Gc { .. } => "gc-roots",
                    StepKind::Branch { .. } => "branch-cond",
                    StepKind::End => "end",
                    _ => "other",
                };
                // The memory leaves the failing step reads, and the write that blocks each.
                let mut roots: Vec<u32> = match &stp.kind {
                    StepKind::Barrier { args, .. } => args.clone(),
                    StepKind::Branch { cond, .. } => vec![*cond],
                    _ => {
                        let mut r: Vec<u32> = stp.writes.iter().map(|w| w.val).filter(|v| *v != NONE).collect();
                        for w in &stp.writes {
                            if let Loc::Mem { addr, .. } = &w.loc {
                                r.push(*addr);
                            }
                        }
                        r
                    }
                };
                if let StepKind::End = stp.kind {
                    if let Some((_, e)) = seg.ends.iter().find(|e| e.0 == step) {
                        roots = match e {
                            SegEnd::Edge { args, .. } => args.clone(),
                            SegEnd::Return { vals } => vals.clone(),
                            SegEnd::TailCall { args, .. } => args.clone(),
                            SegEnd::Raise { class, reason } => vec![*class, *reason],
                            SegEnd::Unreachable => Vec::new(),
                        };
                    }
                }
                let mut stack = roots;
                let mut seen = Vec::new();
                while let Some(n) = stack.pop() {
                    if n == NONE || seen.contains(&n) {
                        continue;
                    }
                    seen.push(n);
                    let node = ar.get(n);
                    if let Some(Leaf::Mem(a, w)) = leaf(node) {
                        let mut st2 = before.clone();
                        let addr = subst(ar, &mut st2, a);
                        if addr == NONE {
                            stack.push(a);
                            continue;
                        }
                        for &(wa, ww, _) in before.mem.iter().rev() {
                            if (wa == addr || base_off(ar, wa) == base_off(ar, addr)) && ww == w {
                                break;
                            }
                            if !disjoint(ar, wa, ww, addr, w) {
                                let (bw, _) = base_off(ar, wa);
                                let (br, _) = base_off(ar, addr);
                                let reg = |x: u32| matches!(ar.get(x), Node::SpEntry | Node::Ctx);
                                let shape = if bw == br {
                                    "mem:same-base-overlap"
                                } else if reg(bw) || reg(br) {
                                    "mem:region-vs-nonregion"
                                } else {
                                    "mem:two-nonregion-bases"
                                };
                                let kindof = |x: u32| -> String {
                                    match ar.get(x) {
                                        Node::SpEntry => "sp".into(),
                                        Node::Ctx => "ctx".into(),
                                        Node::Fresh(_) => "fresh".into(),
                                        Node::Val(_) => "val".into(),
                                        n => {
                                            let s = format!("{n:?}");
                                            s.split('(').next().unwrap_or("?").to_string()
                                        }
                                    }
                                };
                                let (_, ko) = base_off(ar, addr);
                                let (_, kw) = base_off(ar, wa);
                                return Some((
                                    format!("{kind}/{shape}/read:{}{:+}/write:{}{:+}", kindof(br), ko, kindof(bw), kw),
                                    format!("read {:?}/{w} after write {:?}/{ww}", ar.get(addr), ar.get(wa)),
                                ));
                            }
                        }
                    } else {
                        let k: [u32; 3] = match node {
                            Node::Op(_, a, b)
                            | Node::Fails(_, a, b)
                            | Node::Add(a, b)
                            | Node::Sub(a, b)
                            | Node::And(a, b)
                            | Node::Or(a, b)
                            | Node::Xor(a, b)
                            | Node::Mul(a, b)
                            | Node::SetCC(_, a, b)
                            | Node::Opaque(_, a, b) => [a, b, NONE],
                            Node::Shift(_, a, _) | Node::Load(a, _) => [a, NONE, NONE],
                            _ => [NONE, NONE, NONE],
                        };
                        for c in k {
                            if c != NONE {
                                stack.push(c);
                            }
                        }
                    }
                }
                // No blocking write found for any memory leaf: the substitution itself gave up
                // (`MAX_SUBST`), or a non-memory leaf failed.
                let total = seen.len();
                return Some((format!("{kind}/no-blocking-write"), format!("{total} nodes under the step")));
            }
            Ev::Bad(_) => return None,
            Ev::End { .. } => return None,
            Ev::Barrier { step, ref args, .. } => {
                let nres = seg.steps[step as usize].writes.iter().filter(|w| w.val != NONE).count();
                let res: Vec<u32> = (0..nres).map(|_| ar.fresh()).collect();
                let _ = args;
                if !beamc_core::certcheck_mach::finish_barrier(ar, seg, &mut st, step, &res, &mut cur) {
                    return None;
                }
            }
            _ => {}
        }
    }
}

fn tgt_paths(seg: &Segment) -> R<Vec<TgtPath>> {
    let mut out = Vec::new();
    let mut work = vec![(0u32, Vec::<u32>::new(), Vec::<(u32, bool)>::new())];
    while let Some((mut s, mut arms, mut lits)) = work.pop() {
        loop {
            let st = &seg.steps[s as usize];
            match &st.kind {
                StepKind::Branch {
                    then_step,
                    else_step,
                    ..
                } => {
                    let mut a2 = arms.clone();
                    a2.push(1);
                    let mut l2 = lits.clone();
                    l2.push((s, false));
                    work.push((*else_step, a2, l2));
                    arms.push(0);
                    lits.push((s, true));
                    s = *then_step;
                }
                StepKind::End => {
                    out.push(TgtPath { arms, end: s, lits });
                    break;
                }
                _ => s = st.next,
            }
        }
        if out.len() > MAX_TGT_PATHS {
            return Err("tgt-path-explosion".into());
        }
    }
    Ok(out)
}

/// What a src path needs decided, in order: the candidate rules of each decision.
#[derive(Debug, Clone)]
struct SrcPath {
    blocks: Vec<u32>,
    arms: Vec<u32>,
    end: PathEnd,
    /// Per decision: the rules to try (empty: try `Const`).
    decisions: Vec<Vec<u16>>,
    /// The walk's row counter at each barrier row.
    barrier_rows: Vec<u32>,
}

fn rules_of_op(op: u16, fails: bool) -> Vec<u16> {
    if fails {
        let o = op;
        if o == OP_ADD_TERM || o == OP_SUB_TERM {
            vec![W_TERM_ADD]
        } else if o == OP_UNBOX_I64 {
            vec![W_UNBOX]
        } else if o == OP_ADD_I64 || o == OP_SUB_I64 {
            vec![W_I64_ARITH]
        } else {
            Vec::new()
        }
    } else if op == OP_EQ_I64 || op == OP_LT_I64 {
        vec![W_I64_CMP]
    } else if op == OP_CMP + 4 || op == OP_CMP + 5 {
        vec![W_TERM_ORDER]
    } else if op == OP_CMP || op == OP_CMP + 1 {
        vec![W_EXACT_EQ_IMM]
    } else if (OP_TYPE_TEST..OP_TYPE_TEST + 100).contains(&op) {
        vec![W_TAG_BITS, beamc_core::certcheck_word::W_HDR_SUBTAG]
    } else {
        Vec::new()
    }
}

struct SrcCtx<'a> {
    f: &'a SsaFunction,
    is_cut_block: Vec<bool>,
}

/// SSA paths from cut block `s` to cut block `want` (`Some`) or to an exit (`None`).
fn src_paths(ar: &mut Arena, cx: &SrcCtx, s: u32, want: Option<u32>) -> Vec<SrcPath> {
    let f = cx.f;
    let mut out = Vec::new();
    // DFS: (block, blocks so far, arms so far, op of each defined bool so far).
    let mut work: Vec<(u32, Vec<u32>, Vec<u32>)> = vec![(s, Vec::new(), Vec::new())];
    while let Some((b, blocks, arms)) = work.pop() {
        if out.len() >= MAX_SRC_PATHS || blocks.len() >= MAX_SRC_DEPTH {
            continue;
        }
        let blk = &f.blocks[b as usize];
        let mut nfail = 0u32;
        let mut fail_t = Vec::new();
        for ins in &blk.instrs {
            if let Some(t) = instr_edge(ins) {
                nfail += 1;
                fail_t.push(t.0);
            }
        }
        let mut succ: Vec<(beamc_core::ssa::BlockId, usize)> = Vec::new();
        term_succs(&blk.term, &mut succ);
        let exit = matches!(
            blk.term,
            SsaTerm::Return(_)
                | SsaTerm::TailCallDirect { .. }
                | SsaTerm::TailCallBif { .. }
                | SsaTerm::Unreachable
                | SsaTerm::Raise { .. }
        );
        let narms = nfail as usize + succ.len() + if exit { 1 } else { 0 };
        for arm in 0..narms {
            let mut bl = blocks.clone();
            bl.push(b);
            let mut ar2 = arms.clone();
            ar2.push(arm as u32);
            let next = if arm < nfail as usize {
                Some(fail_t[arm])
            } else if arm - (nfail as usize) < succ.len() {
                Some(succ[arm - nfail as usize].0 .0)
            } else {
                None
            };
            match next {
                None => {
                    if want.is_none() {
                        out.push(SrcPath {
                            blocks: bl,
                            arms: ar2,
                            end: PathEnd::Exit,
                            decisions: Vec::new(),
                            barrier_rows: Vec::new(),
                        });
                    }
                }
                Some(t) => {
                    if cx.is_cut_block[t as usize] {
                        if want == Some(t) {
                            out.push(SrcPath {
                                blocks: bl,
                                arms: ar2,
                                end: PathEnd::Block(t),
                                decisions: Vec::new(),
                                barrier_rows: Vec::new(),
                            });
                        }
                    } else if !bl.contains(&t) {
                        work.push((t, bl, ar2));
                    }
                }
            }
        }
    }
    for p in out.iter_mut() {
        annotate(ar, f, p);
    }
    out
}

/// The decisions and barrier rows a src path needs (mirrors `certcheck_mach`'s src walk).
fn annotate(ar: &mut Arena, f: &SsaFunction, p: &mut SrcPath) {
    let mut defop: Vec<(u32, u16)> = Vec::new();
    let mut row: u32 = 0;
    for (bi, &b) in p.blocks.iter().enumerate() {
        let blk = &f.blocks[b as usize];
        let arm = p.arms[bi];
        let fr = beamc_core::opt_verify::cut::failure_row(blk, arm);
        let mut left = false;
        for (k, ins) in blk.instrs.iter().enumerate() {
            let mut uses: Vec<ValId> = Vec::new();
            instr_uses(ins, &mut uses);
            let args: Vec<u32> = uses.iter().map(|_| ar.fresh()).collect();
            let s = instr_sym_mach(ar, f, ins, &args);
            let takes = fr != NONE && fr as usize == k;
            match s.kind {
                Kind::Fallible => {
                    let rules = match ar.get(s.fails) {
                        Node::Fails(op, _, _) => rules_of_op(op, true),
                        _ => Vec::new(),
                    };
                    p.decisions.push(rules);
                }
                Kind::Pure => {
                    if s.defs.len() == 1 {
                        if let Node::Op(op, _, _) = ar.get(s.defs[0].1) {
                            defop.push((s.defs[0].0 .0, op));
                        }
                    }
                }
                Kind::Effect | Kind::Raising => {
                    if barrier_key(ins).is_some() {
                        p.barrier_rows.push(row);
                    }
                }
                _ => {}
            }
            row += 1;
            if takes {
                left = true;
                break;
            }
        }
        if left {
            continue;
        }
        let mut uses: Vec<ValId> = Vec::new();
        term_uses(&blk.term, &mut uses);
        let ops: Vec<u32> = uses.iter().map(|_| ar.fresh()).collect();
        if matches!(blk.term, SsaTerm::TailCallBif { .. }) {
            // A tail BIF call: the BIF barrier at the terminator's step, then the return.
            p.barrier_rows.push(row);
        }
        if let SsaTerm::Switch { cases, .. } = &blk.term {
            // An exact switch: one decision per key compared, up to the taken one (all keys for
            // the default arm).
            let nfail = blk.instrs.iter().filter(|i| instr_edge(i).is_some()).count() as u32;
            let a = arm.saturating_sub(nfail) as usize;
            let keys = if a < cases.len() { a + 1 } else { cases.len() };
            for _ in 0..keys {
                p.decisions.push(vec![W_EXACT_EQ_IMM, W_TAG_BITS]);
            }
        }
        if let TermSym::Goto { cond, edges } = term_sym(&blk.term, &ops) {
            if cond != NONE && edges.len() == 2 {
                let cv = match &blk.term {
                    SsaTerm::Branch { cond, .. } => Some(cond.0),
                    _ => None,
                };
                let op = cv.and_then(|v| defop.iter().rev().find(|d| d.0 == v).map(|d| d.1));
                p.decisions.push(match op {
                    Some(op) => rules_of_op(op, false),
                    None => vec![W_I64_CMP, W_TERM_ORDER, W_EXACT_EQ_IMM, W_TAG_BITS],
                });
            }
        }
        row += 1;
    }
}

fn cx_cut_blocks(f: &SsaFunction, cut_labels: &[u32]) -> Vec<bool> {
    let mut v = vec![false; f.blocks.len()];
    for &l in cut_labels {
        v[l as usize] = true;
    }
    v
}

/// Values the SSA makes equal by edge arguments into blocks with one incoming edge that are not
/// cuts: the root of each value's class.
fn same_value_roots(f: &SsaFunction, is_cut: &[bool]) -> Vec<u32> {
    let nv = f.val_types.len();
    let mut parent: Vec<u32> = (0..nv as u32).collect();
    fn find(p: &mut Vec<u32>, x: u32) -> u32 {
        let mut r = x;
        while p[r as usize] != r {
            r = p[r as usize];
        }
        let mut y = x;
        while p[y as usize] != r {
            let n = p[y as usize];
            p[y as usize] = r;
            y = n;
        }
        r
    }
    // Incoming edges per block, with their arguments.
    let mut inc: Vec<Vec<Vec<ValId>>> = vec![Vec::new(); f.blocks.len()];
    for blk in &f.blocks {
        for ins in &blk.instrs {
            if let Some(t) = instr_edge(ins) {
                inc[t.0 as usize].push(Vec::new());
            }
        }
        match &blk.term {
            SsaTerm::Jump { target, args } => inc[target.0 as usize].push(args.clone()),
            SsaTerm::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                inc[then_bb.0 as usize].push(then_args.clone());
                inc[else_bb.0 as usize].push(else_args.clone());
            }
            other => {
                let mut ts = Vec::new();
                term_succs(other, &mut ts);
                for (t, _) in ts {
                    // Unknown argument shape: make the target's parameters unrelated.
                    inc[t.0 as usize].push(Vec::new());
                    inc[t.0 as usize].push(Vec::new());
                }
            }
        }
    }
    for (b, blk) in f.blocks.iter().enumerate() {
        if is_cut[b] || inc[b].len() != 1 || inc[b][0].len() != blk.params.len() {
            continue;
        }
        for (p, a) in blk.params.iter().zip(inc[b][0].iter()) {
            if (p.0 as usize) < nv && (a.0 as usize) < nv {
                let rp = find(&mut parent, p.0);
                let ra = find(&mut parent, a.0);
                if rp != ra {
                    parent[rp as usize] = ra;
                }
            }
        }
    }
    (0..nv as u32).map(|x| find(&mut parent, x)).collect()
}

/// The end of target path `tp` of `seg` from contract `k`'s start state (as `check_mach`
/// builds it), with the end state; `None` when the walk stops early.
fn walk_end(
    ar: &mut Arena,
    seg: &Segment,
    k: &ContractExt,
    tp: &TgtPath,
) -> Option<(SegEnd, beamc_core::certcheck_mach::MState)> {
    use beamc_core::certcheck_mach::{finish_barrier, next_event, reg_set, Cursor, Ev, MState};
    let mut st = MState::new();
    for (l, m) in &k.mach_locs {
        let w = match m {
            LocMeaning::Val {
                e: ValExpr::Val(u), ..
            } => {
                let mut work = 0u64;
                let v = ar.val(*u);
                beamc_core::certcheck_word::wexpand(
                    ar,
                    &beamc_core::certcheck_word::Lits::new(),
                    v,
                    0,
                    &mut work,
                )
            }
            _ => continue,
        };
        if w == NONE {
            continue;
        }
        match l {
            MachLoc::Reg(r) => reg_set(&mut st, *r, w),
            MachLoc::Slot(off) => {
                let sp = ar.intern(Node::SpEntry);
                let k2 = ar.imm(*off as i64 as u64);
                let a = ar.add(sp, k2, false);
                st.mem.push((a, 8, w));
            }
            MachLoc::CtxWord(off) => {
                let c = ar.intern(Node::Ctx);
                let k2 = ar.imm(*off as u64);
                let a = ar.add(c, k2, false);
                st.mem.push((a, 8, w));
            }
        }
    }
    let mut cur = Cursor { step: 0, choice: 0 };
    for _ in 0..100_000 {
        match next_event(ar, seg, &mut st, &tp.arms, &mut cur) {
            Ev::Barrier { step, .. } => {
                let n = seg.steps[step as usize]
                    .writes
                    .iter()
                    .filter(|w| w.val != NONE)
                    .count();
                let res: Vec<u32> = (0..n).map(|_| ar.fresh()).collect();
                if !finish_barrier(ar, seg, &mut st, step, &res, &mut cur) {
                    return None;
                }
            }
            Ev::End { end, .. } => return Some((end, st)),
            Ev::Bad(_) => return None,
            Ev::Fails { failed: true, .. } => return None,
            _ => {}
        }
    }
    None
}

fn lane(t: &ValType) -> u8 {
    match t {
        ValType::Term => LANE_TERM,
        ValType::I64 => LANE_I64,
        ValType::F64 => LANE_F64,
        ValType::Bool => LANE_BOOL,
        _ => LANE_MATCH_CTX,
    }
}

/// Live-in values of every block (block parameters included when live).
fn live_in(f: &SsaFunction) -> Vec<Vec<u32>> {
    let n = f.blocks.len();
    let nv = f.val_types.len();
    let mut gen: Vec<Vec<bool>> = vec![vec![false; nv]; n];
    let mut kill: Vec<Vec<bool>> = vec![vec![false; nv]; n];
    let mut succs: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (b, blk) in f.blocks.iter().enumerate() {
        for ins in &blk.instrs {
            let mut u = Vec::new();
            instr_uses(ins, &mut u);
            for v in u {
                if (v.0 as usize) < nv && !kill[b][v.0 as usize] {
                    gen[b][v.0 as usize] = true;
                }
            }
            let mut d = Vec::new();
            instr_defs(ins, &mut d);
            for v in d {
                if (v.0 as usize) < nv {
                    kill[b][v.0 as usize] = true;
                }
            }
            if let Some(t) = instr_edge(ins) {
                succs[b].push(t.0);
            }
        }
        let mut u = Vec::new();
        term_uses(&blk.term, &mut u);
        for v in u {
            if (v.0 as usize) < nv && !kill[b][v.0 as usize] {
                gen[b][v.0 as usize] = true;
            }
        }
        let mut ts = Vec::new();
        term_succs(&blk.term, &mut ts);
        for (t, _) in ts {
            succs[b].push(t.0);
        }
    }
    let mut live: Vec<Vec<bool>> = vec![vec![false; nv]; n];
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..n).rev() {
            let mut out = vec![false; nv];
            for &s in &succs[b] {
                let ps: Vec<u32> = f.blocks[s as usize].params.iter().map(|p| p.0).collect();
                for v in 0..nv {
                    if live[s as usize][v] && !ps.contains(&(v as u32)) {
                        out[v] = true;
                    }
                }
            }
            for v in 0..nv {
                let x = gen[b][v] || (out[v] && !kill[b][v]);
                if x && !live[b][v] {
                    live[b][v] = true;
                    changed = true;
                }
            }
        }
    }
    live.iter()
        .map(|l| {
            l.iter()
                .enumerate()
                .filter(|(_, &x)| x)
                .map(|(v, _)| v as u32)
                .collect()
        })
        .collect()
}

fn contract(mach_locs: Vec<(MachLoc, LocMeaning)>) -> ContractExt {
    ContractExt {
        copies: Vec::new(),
        claims: Vec::new(),
        pending: Vec::new(),
        avail: Vec::new(),
        live: Vec::new(),
        mach: MachCarry {
            frame_live: false,
            flags: None,
            reds_owed: false,
            must_yield: false,
        },
        mach_locs,
    }
}

fn variant(d: String) -> String {
    d.split(|c: char| c == ' ' || c == '{' || c == '(')
        .next()
        .unwrap_or("")
        .to_string()
}

/// The SSA rows and terminators of `f` that `check_mach`'s src walk rejects whatever the
/// certificate (`CC_UNDEF`: `instr_sym_ext` has no rule, or the row is an effect / raising row
/// that is not a barrier; terminators other than goto, return, direct tail call, unreachable),
/// by variant name, in block order, deduplicated.
pub fn checker_uncovered(f: &SsaFunction, names: &[String]) -> Vec<String> {
    let mut ar = Arena::new();
    let mut out: Vec<String> = Vec::new();
    for blk in &f.blocks {
        for ins in &blk.instrs {
            let mut uses: Vec<ValId> = Vec::new();
            instr_uses(ins, &mut uses);
            let args: Vec<u32> = uses.iter().map(|_| ar.fresh()).collect();
            let sy = instr_sym_mach(&mut ar, f, ins, &args);
            if matches!(ins, SsaInstr::ConstLiteral { .. }) {
                let name = "ConstLiteral(LitC: no word row in v0)".to_string();
                if !out.contains(&name) {
                    out.push(name);
                }
                continue;
            }
            let non_bif = matches!(ins, SsaInstr::CallBif { mod_atom, fun_atom, args, .. }
                if !bif_first(names, *mod_atom, *fun_atom, args.len()));
            let bad = non_bif || match sy.kind {
                Kind::Unsupported => true,
                Kind::Effect | Kind::Raising => {
                    barrier_key(ins).is_none()
                        || (std::env::var_os("P1_RELAX").is_none()
                            && !matches!(
                                ins,
                                SsaInstr::CallDirect { .. } | SsaInstr::CallBif { exc: None, .. } | SsaInstr::Send { .. }
                            ))
                }
                Kind::Pure => sy.defs.len() != 1 || sy.defs[0].1 == NONE,
                _ => false,
            };
            if bad {
                let name = match ins {
                    SsaInstr::Prim { op, .. } => format!("Prim:{}", variant(format!("{op:?}"))),
                    _ => variant(format!("{ins:?}")),
                };
                if !out.contains(&name) {
                    out.push(name);
                }
            }
        }
        let mut uses: Vec<ValId> = Vec::new();
        term_uses(&blk.term, &mut uses);
        let ops: Vec<u32> = uses.iter().map(|_| ar.fresh()).collect();
        let ok = match term_sym(&blk.term, &ops) {
            TermSym::Goto { cond, edges } => cond == NONE || edges.len() == 2,
            TermSym::Return(_) | TermSym::TailCall(_, _) => true,
            _ if matches!(&blk.term, SsaTerm::Switch { kind: beamc_core::ssa::SwitchKind::Exact, .. }) => true,
            _ if matches!(&blk.term, SsaTerm::TailCallBif { mod_atom, fun_atom, args }
                if bif_first(names, *mod_atom, *fun_atom, args.len())) => true,
            _ => matches!(blk.term, SsaTerm::Unreachable | SsaTerm::Raise { .. }),
        };
        if !ok {
            let name = format!("term:{}", variant(format!("{:?}", blk.term)));
            if !out.contains(&name) {
                out.push(name);
            }
        }
    }
    out
}

/// Coarse features of `f` that explain the checker's word-level rejections (diagnostic only):
/// `alloc` (a heap allocation row), `heapread` (a load from a term), `boxtest` (a type test
/// that reads a header or arity), `call` (a direct call).
pub fn features(f: &SsaFunction) -> Vec<&'static str> {
    let mut out = Vec::new();
    let add = |x: &'static str, out: &mut Vec<&'static str>| {
        if !out.contains(&x) {
            out.push(x);
        }
    };
    for blk in &f.blocks {
        for ins in &blk.instrs {
            let d = format!("{ins:?}");
            let v = variant(d.clone());
            if v.starts_with("Make") {
                add("alloc", &mut out);
            }
            if v == "TupleGet" || v == "ConsHead" || v == "ConsTail" {
                add("heapread", &mut out);
            }
            if v == "CallDirect" {
                add("call", &mut out);
            }
            if let SsaInstr::Prim { op, .. } = ins {
                let o = format!("{op:?}");
                if o.starts_with("TestArity")
                    || o.starts_with("IsTaggedTuple")
                    || o.contains("Tuple")
                    || o.contains("Map")
                    || o.contains("Binary")
                    || o.contains("Float")
                    || o.contains("Function")
                    || o.contains("NonEmptyList")
                    || o == "TypeTest(List)"
                {
                    add("boxtest", &mut out);
                }
            }
        }
    }
    out
}

/// The census verdict of function `fi` of `low` selected as `mf` (x86-64).
pub fn check_function(
    low: &LowProgram,
    fi: usize,
    mf: &PhysMachFunction,
    sigs: &[(u32, u32)],
) -> Outcome {
    match run(low, fi, mf, sigs) {
        Ok(None) => Outcome::Accept,
        Ok(Some(c)) => Outcome::Check(c),
        Err(e) => match e.strip_prefix("NOMATCH:") {
            Some(k) => Outcome::NoMatch(k.to_string()),
            None => Outcome::Emitter(e),
        },
    }
}

fn run(low: &LowProgram, fi: usize, mf: &PhysMachFunction, sigs: &[(u32, u32)]) -> R<Option<u8>> {
    let f = &low.functions[fi].ssa;
    let ri = reg_info(Target::LinuxX86_64);
    if f.blocks.is_empty() {
        return Err("no-blocks".into());
    }
    let nb = f.blocks.len();
    // Labels.
    let mut label_pos = vec![NOPOS; (mf.num_labels as usize).max(nb) + 1];
    for (i, op) in mf.ops.iter().enumerate() {
        if let MachOp::Label(l) = op {
            if (*l as usize) < label_pos.len() {
                label_pos[*l as usize] = i;
            }
        }
    }
    let mut is_cut = vec![false; label_pos.len()];
    let mut is_cut_block = vec![false; nb];
    is_cut[0] = true;
    is_cut_block[0] = true;
    for b in 1..nb {
        if label_pos[b] != NOPOS {
            is_cut[b] = true;
            is_cut_block[b] = true;
        }
    }
    let framed = if mf
        .ops
        .iter()
        .any(|o| matches!(o, MachOp::FrameEnter { .. }))
    {
        -(mf.frame_size as i64)
    } else {
        0
    };
    let mut p = Prod {
        ar: Arena::new(),
        mf,
        ri,
        label_pos: label_pos.clone(),
        is_cut: is_cut.clone(),
        sigs,
        framed,
        steps: Vec::new(),
        ends: Vec::new(),
        atoms: &low.atom_table,
        resolved: None,
        exc_branches: Vec::new(),
    };
    // Segments, by ascending cut label.
    let cut_labels: Vec<u32> = (0..nb as u32)
        .filter(|&b| is_cut_block[b as usize])
        .collect();
    let mut segs = Vec::new();
    let mut exc_sets: Vec<Vec<u32>> = Vec::new();
    for &l in &cut_labels {
        p.steps = Vec::new();
        p.ends = Vec::new();
        p.exc_branches = Vec::new();
        let (start, sp) = if l == 0 {
            (0usize, 0i64)
        } else {
            (label_pos[l as usize], p.framed)
        };
        let mut on_path = Vec::new();
        let first = p.walk(start, sp, start, &mut on_path)?;
        if first != 0 {
            return Err("segment-shape".into());
        }
        segs.push(Segment {
            steps: std::mem::take(&mut p.steps),
            ends: std::mem::take(&mut p.ends),
        });
        exc_sets.push(std::mem::take(&mut p.exc_branches));
    }
    let mut ar = p.ar;
    // Contracts.
    let live = live_in(f);
    let assign = &mf.regalloc.assignments;
    let loc_of = |v: u32| -> Option<MachLoc> {
        assign
            .binary_search_by_key(&v, |a| a.0 .0)
            .ok()
            .map(|i| match assign[i].1 {
                PhysLoc::Reg(r) => MachLoc::Reg(r as u32),
                PhysLoc::SpillSlot(s) => MachLoc::Slot((s as i64 + framed) as i32),
            })
    };
    let mut contracts = Vec::new();
    let mut arg_locs = Vec::new();
    for i in 0..f.blocks[0].params.len() {
        arg_locs.push(arg_loc(&ri, i)?);
    }
    for &l in &cut_labels {
        let mut ml: Vec<(MachLoc, LocMeaning)> = Vec::new();
        if l == 0 {
            for (j, prm) in f.blocks[0].params.iter().enumerate() {
                if live[0].contains(&prm.0) {
                    ml.push((
                        arg_locs[j],
                        LocMeaning::Val {
                            lane: lane(&f.val_types[prm.0 as usize]),
                            e: ValExpr::Val(prm.0),
                        },
                    ));
                }
            }
        } else {
            for &v in &live[l as usize] {
                match loc_of(v) {
                    Some(m) => ml.push((
                        m,
                        LocMeaning::Val {
                            lane: lane(&f.val_types[v as usize]),
                            e: ValExpr::Val(v),
                        },
                    )),
                    None => {
                        // A rematerialized constant: the checker takes it from its row.
                        if !is_const_def(f, v) {
                            return Err("live-value-without-location".into());
                        }
                    }
                }
            }
        }
        ml.sort_by(|a, b| a.0.cmp(&b.0));
        for w in ml.windows(2) {
            if w[0].0 == w[1].0 {
                return Err("two-values-one-location".into());
            }
        }
        contracts.push(contract(ml));
    }
    // Copies: a pass-through value the Mach also keeps in another register or frame slot on
    // every path into a cut (spill copies, moves) is listed there too, so the code after the
    // cut may read it from either. Found by walking every target path from the current
    // contracts and intersecting, to a fixpoint (a few rounds).
    {
        let mut narrow = 0usize;
        let mut mem = 0usize;
        for sg in &segs {
            for stp in &sg.steps {
                for w in &stp.writes {
                    if let beamc_core::opt_verify::seg::Loc::Mem { width, .. } = w.loc {
                        mem += 1;
                        if width < 8 {
                            narrow += 1;
                        }
                    }
                }
            }
        }
        NARROW_WRITES.store(narrow, std::sync::atomic::Ordering::Relaxed);
        MEM_WRITES.store(mem, std::sync::atomic::Ordering::Relaxed);
    }
    let tps_all: Vec<Vec<TgtPath>> = segs.iter().map(tgt_paths).collect::<R<Vec<_>>>()?;
    if std::env::var_os("CUT_ALIASDIAG").is_some() {
        let name = format!(
            "{}:{}/{}",
            low.atom_table.get(f.mod_atom as usize).map(|s| s.as_str()).unwrap_or("?"),
            low.atom_table.get(f.fun_atom as usize).map(|s| s.as_str()).unwrap_or("?"),
            f.arity
        );
        'diag: for (ci, tps) in tps_all.iter().enumerate() {
            for tp in tps {
                if let Some((kind, ex)) = alias_diag(&mut ar, &segs[ci], &tp.arms) {
                    eprintln!("ALIASDIAG\t{name}\t{kind}\t{ex}");
                    break 'diag;
                }
            }
        }
    }
    let root = same_value_roots(f, &cx_cut_blocks(f, &cut_labels));
    let base: Vec<Vec<(MachLoc, LocMeaning)>> =
        contracts.iter().map(|c| c.mach_locs.clone()).collect();
    for _round in 0..4 {
        // Per cut: per live value, the locations holding its word on every incoming path.
        let mut seen: Vec<Option<Vec<(u32, Vec<MachLoc>)>>> = vec![None; cut_labels.len()];
        for (ci, _) in cut_labels.iter().enumerate() {
            for tp in &tps_all[ci] {
                let (end, st) = match walk_end(&mut ar, &segs[ci], &contracts[ci], tp) {
                    Some(x) => x,
                    None => continue,
                };
                let t = match end {
                    SegEnd::Edge { block, .. } => block,
                    _ => continue,
                };
                let ti = match cut_labels.iter().position(|&c| c == t) {
                    Some(i) => i,
                    None => continue,
                };
                // Values of the start contract that are live into `t` and not its parameters.
                let tparams: Vec<u32> = f.blocks[t as usize].params.iter().map(|p| p.0).collect();
                let mut here: Vec<(u32, Vec<MachLoc>)> = Vec::new();
                for &tu in &live[t as usize] {
                    if tparams.contains(&tu) {
                        continue;
                    }
                    // A start value the SSA keeps as `tu` (itself, or through parameters of
                    // single-predecessor blocks that are not cuts).
                    let src_u = contracts[ci].mach_locs.iter().find_map(|(_, m)| match m {
                        LocMeaning::Val {
                            e: ValExpr::Val(u0),
                            ..
                        } if root[*u0 as usize] == root[tu as usize] => Some(*u0),
                        _ => None,
                    });
                    if let Some(u0) = src_u {
                        let u = &u0;
                        let mut work = 0u64;
                        let vu = ar.val(*u);
                        let w = beamc_core::certcheck_word::wexpand(
                            &mut ar,
                            &beamc_core::certcheck_word::Lits::new(),
                            vu,
                            st.epoch,
                            &mut work,
                        );
                        let mut locs = Vec::new();
                        for (r, n) in &st.regs {
                            if *n == w {
                                locs.push(MachLoc::Reg(*r));
                            }
                        }
                        for (a, wd, n) in &st.mem {
                            if *n == w && *wd == 8 {
                                let (b, k) = beamc_core::certcheck_mach::base_off(&ar, *a);
                                if ar.get(b) == Node::SpEntry {
                                    locs.push(MachLoc::Slot(k as i32));
                                }
                            }
                        }
                        here.push((tu, locs));
                    }
                }
                seen[ti] = Some(match seen[ti].take() {
                    None => here,
                    Some(prev) => prev
                        .into_iter()
                        .filter_map(|(u, ls)| {
                            here.iter()
                                .find(|h| h.0 == u)
                                .map(|h| (u, ls.into_iter().filter(|l| h.1.contains(l)).collect()))
                        })
                        .collect(),
                });
            }
        }
        let mut changed = false;
        for (ti, sv) in seen.into_iter().enumerate() {
            if cut_labels[ti] == 0 {
                continue;
            }
            let mut ml = base[ti].clone();
            if let Some(sv) = sv {
                for (u, ls) in sv {
                    for l in ls {
                        if !ml.iter().any(|(x, _)| *x == l) {
                            ml.push((
                                l,
                                LocMeaning::Val {
                                    lane: lane(&f.val_types[u as usize]),
                                    e: ValExpr::Val(u),
                                },
                            ));
                        }
                    }
                }
            }
            ml.sort_by(|a, b| a.0.cmp(&b.0));
            if ml != contracts[ti].mach_locs {
                contracts[ti].mach_locs = ml;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let abi = Abi {
        arg_locs,
        names: low.atom_table.clone(),
        heap_reg: ri.heap as u32,
        // The frame (and the encoder's slack below it) under the entry stack pointer; the
        // return address above it.
        stack_lo: mf.frame_size as i64 + ri.stack_slack as i64,
        stack_hi: 8,
    };
    let cuts: Vec<(u32, u32)> = cut_labels.iter().map(|&l| (l, l)).collect();
    let inv: Vec<CutInv> = cuts
        .iter()
        .map(|_| CutInv {
            eqs: Vec::new(),
            facts: Vec::new(),
        })
        .collect();
    let cut_rank = vec![0u32; cuts.len()];
    let cx = SrcCtx { f, is_cut_block };
    let mut all_pc = Vec::new();
    let mut all_px = Vec::new();
    // Failed target paths: (through an exception check's taken arm, code or `None` = no SSA path).
    let mut failures: Vec<(bool, Option<u8>, bool)> = Vec::new();
    for (ci, &l) in cut_labels.iter().enumerate() {
        let tps = tps_all[ci].clone();
        for tp in tps {
            let want = match segs[ci].ends.iter().find(|e| e.0 == tp.end).map(|e| &e.1) {
                Some(SegEnd::Edge { block, .. }) => Some(*block),
                Some(_) => None,
                None => return Err("end-not-listed".into()),
            };
            let barriers: Vec<u32> = {
                // Barrier steps on this path, in order.
                let mut out = Vec::new();
                let mut s = 0u32;
                let mut c = 0usize;
                loop {
                    let st = &segs[ci].steps[s as usize];
                    match &st.kind {
                        StepKind::Branch {
                            then_step,
                            else_step,
                            ..
                        } => {
                            s = if tp.arms[c] == 0 {
                                *then_step
                            } else {
                                *else_step
                            };
                            c += 1;
                        }
                        StepKind::End => break,
                        StepKind::Barrier { .. } => {
                            out.push(s);
                            s = st.next;
                        }
                        _ => s = st.next,
                    }
                }
                out
            };
            let exc_path = tp
                .lits
                .iter()
                .any(|&(st, pol)| pol && exc_sets[ci].contains(&st));
            let cands = src_paths(&mut ar, &cx, l, want);
            if cands.is_empty() {
                failures.push((exc_path, None, want.is_some()));
                continue;
            }
            let mut first_code: Option<u8> = None;
            let mut found: Option<(PathCert, PathExt)> = None;
            let mut tries = 0usize;
            'cand: for sp in &cands {
                let pc = PathCert {
                    g_blocks: vec![l],
                    g_arms: tp.arms.clone(),
                    f_blocks: sp.blocks.clone(),
                    f_arms: sp.arms.clone(),
                    end: sp.end.clone(),
                };
                let pairs: Vec<(u32, u32)> = barriers
                    .iter()
                    .copied()
                    .zip(sp.barrier_rows.iter().copied())
                    .collect();
                let premises: Vec<WordPremise> = tp
                    .lits
                    .iter()
                    .map(|&(s, pol)| WordPremise::TgtLit {
                        step: s,
                        polarity: pol,
                    })
                    .collect();
                let lit_steps: Vec<u32> = tp.lits.iter().map(|x| x.0).collect();
                // Enumerate decision assignments: per decision, (rule, step) pairs.
                let mut options: Vec<Vec<Decision>> = Vec::new();
                for rules in &sp.decisions {
                    let mut o = Vec::new();
                    if rules.is_empty() {
                        o.push(Decision::Const);
                    }
                    for &r in rules {
                        for &s in &lit_steps {
                            o.push(Decision::FromTgtWord {
                                step: s,
                                rule: r,
                                first: 0,
                                count: premises.len() as u32,
                            });
                        }
                    }
                    if o.is_empty() {
                        o.push(Decision::Const);
                    }
                    options.push(o);
                }
                let mut idx = vec![0usize; options.len()];
                loop {
                    tries += 1;
                    if tries > MAX_TRIES {
                        break 'cand;
                    }
                    let decisions: Vec<Decision> = idx
                        .iter()
                        .enumerate()
                        .map(|(i, &k)| options[i][k])
                        .collect();
                    let px = PathExt {
                        pairs: pairs.clone(),
                        decisions,
                        tgt_decisions: Vec::new(),
                        infeasible_fact: NONE,
                        word_premises: premises.clone(),
                    };
                    let cert = Cert {
                        cut: CutCert {
                            cuts: cuts.clone(),
                            paths: vec![pc.clone()],
                            inv: inv.clone(),
                            pure: Vec::new(),
                        },
                        contracts: contracts.clone(),
                        paths: vec![px.clone()],
                        cut_rank: cut_rank.clone(),
                    };
                    let code = check_mach_listed(&mut ar, f, &segs, &cert, &abi);
                    if code == VALID {
                        found = Some((pc.clone(), px));
                        break 'cand;
                    }
                    if first_code.is_none() {
                        first_code = Some(code);
                    }
                    // Next assignment (odometer); only `DECIDE` failures are worth another one.
                    if code != CC_DECIDE {
                        break;
                    }
                    let mut i = 0;
                    loop {
                        if i == idx.len() {
                            break;
                        }
                        idx[i] += 1;
                        if idx[i] < options[i].len() {
                            break;
                        }
                        idx[i] = 0;
                        i += 1;
                    }
                    if i == idx.len() {
                        break;
                    }
                }
            }
            match found {
                Some((pc, px)) => {
                    all_pc.push(pc);
                    all_px.push(px);
                }
                None => {
                    if TRACE.load(std::sync::atomic::Ordering::Relaxed) {
                        eprintln!("FAIL cut {l} tgt arms {:?} end step {} lits {:?} barriers {:?} code {:?}", tp.arms, tp.end, tp.lits, barriers, first_code.map(code_name));
                        for (i, st) in segs[ci].steps.iter().enumerate() {
                            eprintln!(
                                "  step {i}: {:?} next {} writes {:?}",
                                st.kind,
                                st.next,
                                st.writes
                                    .iter()
                                    .map(|w| (w.loc.clone(), show(&ar, w.val)))
                                    .collect::<Vec<_>>()
                            );
                        }
                        eprintln!("  ends {:?}", segs[ci].ends);
                        for sp in &cands {
                            eprintln!("  src cand blocks {:?} arms {:?} end {:?} decisions {:?} barrier_rows {:?}", sp.blocks, sp.arms, sp.end, sp.decisions, sp.barrier_rows);
                        }
                        eprintln!("  contract here {:?}", contracts[ci].mach_locs);
                    }
                    failures.push((exc_path, Some(first_code.unwrap_or(CC_DECIDE)), false));
                }
            }
        }
    }
    if !failures.is_empty() {
        // The most informative failure: a checker code off the exception paths, then a target
        // path with no SSA path, then the exception paths (`check_mach` v0 relates no
        // exception propagation).
        if let Some(f) = failures.iter().find(|f| !f.0 && f.1.is_some()) {
            return Ok(f.1);
        }
        if let Some(f) = failures.iter().find(|f| !f.0) {
            return Err(if f.2 {
                "NOMATCH:cut".into()
            } else {
                "NOMATCH:exit".into()
            });
        }
        return Err("NOMATCH:exception-propagation".into());
    }
    // The whole certificate, once.
    let cert = Cert {
        cut: CutCert {
            cuts,
            paths: all_pc,
            inv,
            pure: Vec::new(),
        },
        contracts,
        paths: all_px,
        cut_rank,
    };
    let code = check_mach(&mut ar, f, &segs, &cert, &abi);
    if code == VALID {
        Ok(None)
    } else {
        Ok(Some(code))
    }
}

/// A node as a small expression (debugging).
fn show(ar: &Arena, n: u32) -> String {
    fn go(ar: &Arena, n: u32, d: u32, out: &mut String) {
        if n == NONE {
            out.push_str("NONE");
            return;
        }
        if d > 6 {
            out.push_str("..");
            return;
        }
        let node = ar.get(n);
        let kids: Vec<u32> = match node {
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::And(a, b)
            | Node::Or(a, b)
            | Node::Xor(a, b)
            | Node::Mul(a, b)
            | Node::Op(_, a, b)
            | Node::Fails(_, a, b)
            | Node::SetCC(_, a, b)
            | Node::Opaque(_, a, b) => vec![a, b],
            Node::Load(a, _) | Node::Shift(_, a, _) => vec![a],
            _ => vec![],
        };
        let name = format!("{node:?}");
        let head = name.split('(').next().unwrap_or("").to_string();
        if kids.is_empty() {
            out.push_str(&name);
        } else {
            out.push_str(&head);
            if let Node::Op(op, _, _) | Node::Fails(op, _, _) = node {
                out.push_str(&format!("#{op}"));
            }
            if let Node::Opaque(op, _, _) = node {
                out.push_str(&format!("#{op:x}"));
            }
            if let Node::SetCC(c, _, _) = node {
                out.push_str(&format!("#{c}"));
            }
            out.push('(');
            for (i, k) in kids.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                go(ar, *k, d + 1, out);
            }
            out.push(')');
        }
    }
    let mut s = String::new();
    go(ar, n, 0, &mut s);
    s
}

fn is_const_def(f: &SsaFunction, v: u32) -> bool {
    for b in &f.blocks {
        for ins in &b.instrs {
            let is = match ins {
                SsaInstr::ConstSmall { dst, .. } => dst.0 == v,
                SsaInstr::ConstAtom { dst, .. } => dst.0 == v,
                SsaInstr::ConstNil { dst } => dst.0 == v,
                SsaInstr::ConstFloatBits { dst, .. } => dst.0 == v,
                SsaInstr::ConstLiteral { dst, .. } => dst.0 == v,
                _ => false,
            };
            if is {
                return true;
            }
        }
    }
    false
}
