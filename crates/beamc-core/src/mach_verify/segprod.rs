//! E2, the Mach-side segment producer: a function's `MachOp`s, translated into `opt_verify::seg`
//! segments (one per cut label), for `certcheck_mach`. The checker reads only segments, so each
//! translation pattern below is a Lean translation lemma (E2, owner LV; split agreed with P1
//! 2026-12-13): the `MachEvStep` trace of the matched ops is the `machSem` trace of the steps.
//!
//! | pattern | ops | steps |
//! |---|---|---|
//! | T1a moves / memory | `MovRR` `MovRI` `Load` `Store` `Lea` | one `Float` step |
//! | T1b ALU / flags | `AluRR` `AluRI` `MulOvf` `Shift` `RorRI` `Bswap` `LoadIdx` `DivRem` `CmpRR` `CmpRI` `SetCC` | one `Float` step, flags per `flags_of` |
//! | T2 float | `FloatBin` `FloatSqrt` `FloatNeg` `IntToFloat` `FloatToInt` `FloatCmp` | `Opaque(k, a, b)`: a deterministic function of its inputs |
//! | T3 environment | `LeaSym` `PrimDesc` | `Literal n` (the tagged literal word) / `XEntry` / `XRet` / `PrimDesc` |
//! | T4 control | `Label` `Jmp` `Jcc` | `Branch(SetCC(c, InFlags, InFlags))`, `Edge` at a cut label; a label met twice on one path is refused |
//! | T5 frame | `FrameEnter` `FrameExit` `GrowStack` | `Stutter` (the frame offset moves), `Gc` with the argument registers |
//! | T6 cold stub | `Jcc L` to a save / runtime call / restore / `Jmp back` stub | one `Gc`: roots are the saved-and-restored registers and the safepoint's callee-saved `PhysReg` roots |
//! | T7 direct call | `CallFunc f` | `Barrier(B_CALL_DIRECT, [f], args)`, caller-saved clobbers |
//! | T8 BIF call | `call_bif_direct` thunk, `ApplyMfaPacked` + `CallInd`, `TailMfa` | `Barrier(B_CALL_BIF, [m, f], args)` (`TailMfa`: then `Return`) |
//! | T9 runtime effect | `CallRt Send`, `CallRt Raise` | `Barrier(B_SEND, [], [pid, msg])`, `End Raise` |
//! | T10 exits | `Ret` `TailJmpFunc` `Trap` | `Return` / `TailCall` / `Unreachable` |
//! | T11 E2-PPROP | after T7 / T8 / T9-`Send`: `CmpRI cret, k; Jcc Eq L`, `L` exactly `MovRI cret, THE_NON_VALUE; FrameExit; Ret` | folded into the call's barrier (`exit = NONE`) |
//!
//! x86-64 only (CERT-X86-ONLY); any other target is refused. Anything outside the patterns is
//! refused with a code (`ERR_*`): the function is not validated (fail closed).
//!
//! The walk is iterative (an explicit task stack, depth-first, `then` arm before `else`): a
//! `Jcc` that is not folded ends the current task and queues one task per arm.

#![allow(
    clippy::too_many_arguments,
    clippy::collapsible_else_if,
    clippy::collapsible_match,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::new_without_default,
    clippy::ptr_arg,
    clippy::vec_init_then_push
)]

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi::{GcLocKind, CTX_OFF_X_REGS, CTX_X_REG_COUNT, TERM_THE_NON_VALUE};
use crate::certcheck_mach::{in_flags, in_mem, in_reg, term_cmp_seg};
use crate::mach::{reg_info, AluOp, Cond, MachOp, PhysMachFunction, RegInfo, RtSym, SymRef, X86_CSR};
use crate::opt_verify::seg::{Callee, Loc, SegEnd, Segment, StepKind, SymStep, Write, NONE};
use crate::ssa_sym::sym::{cond_code, Arena, Node};
use crate::Target;

/// Barrier ops (`certcheck_mach::barrier_key`).
pub const B_CALL_DIRECT: u32 = 1;
pub const B_CALL_BIF: u32 = 2;
pub const B_SEND: u32 = 4;

/// Native thunk ids (`abi_names::native_thunk`).
const THUNK_CALL_BIF_DIRECT: u32 = u32::MAX - 4;
const THUNK_APPLY_MFA_PACKED: u32 = u32::MAX - 3;

/// Bound on the steps of one segment.
pub const MAX_STEPS: usize = 20_000;

const NOPOS: usize = usize::MAX;

/// Refusal codes.
pub const ERR_TARGET: u16 = 1;
pub const ERR_NO_BLOCKS: u16 = 2;
pub const ERR_SEGMENT_SIZE: u16 = 3;
pub const ERR_SEGMENT_SHAPE: u16 = 4;
pub const ERR_FALLTHROUGH: u16 = 5;
pub const ERR_INTERNAL_LOOP: u16 = 6;
pub const ERR_MISSING_LABEL: u16 = 7;
pub const ERR_WRITE_SP_CTX: u16 = 8;
pub const ERR_SP_ARITH: u16 = 9;
pub const ERR_ARGS_BEYOND_X: u16 = 10;
pub const ERR_RETS_IN_CTX: u16 = 11;
pub const ERR_CALLEE_UNKNOWN: u16 = 12;
pub const ERR_DIRECT_BIF_KEY: u16 = 13;
pub const ERR_DIRECT_BIF_ID: u16 = 14;
pub const ERR_DIRECT_BIF_ATOM: u16 = 15;
pub const ERR_PACKED_MFA: u16 = 16;
pub const ERR_CALLIND_UNRESOLVED: u16 = 17;
pub const ERR_NATIVE_THUNK: u16 = 18;
pub const ERR_CALLRT: u16 = 19;
pub const ERR_OP: u16 = 20;
pub const ERR_BIFCMP_EXACT: u16 = 21;
/// A collecting runtime call (`Yield`, `GcAlloc`) without a valid safepoint, or a stack-slot
/// root below the stack pointer: no machine root set to state (fail-closed).
pub const ERR_GC_ROOTS: u16 = 22;

/// A short name of refusal `c` (census tables).
pub fn err_name(c: u16) -> &'static str {
    match c {
        ERR_TARGET => "target",
        ERR_NO_BLOCKS => "no-blocks",
        ERR_SEGMENT_SIZE => "segment-size",
        ERR_SEGMENT_SHAPE => "segment-shape",
        ERR_FALLTHROUGH => "fallthrough-past-end",
        ERR_INTERNAL_LOOP => "internal-loop",
        ERR_MISSING_LABEL => "jump-to-missing-label",
        ERR_WRITE_SP_CTX => "write-of-sp-or-ctx",
        ERR_SP_ARITH => "sp-arith",
        ERR_ARGS_BEYOND_X => "args-beyond-x-regs",
        ERR_RETS_IN_CTX => "call-rets-in-ctx",
        ERR_CALLEE_UNKNOWN => "callee-unknown",
        ERR_DIRECT_BIF_KEY => "direct-bif-key-not-constant",
        ERR_DIRECT_BIF_ID => "direct-bif-id",
        ERR_DIRECT_BIF_ATOM => "direct-bif-atom",
        ERR_PACKED_MFA => "packed-mfa-not-constant",
        ERR_CALLIND_UNRESOLVED => "callind-unresolved",
        ERR_NATIVE_THUNK => "native-thunk",
        ERR_CALLRT => "op:CallRt",
        ERR_BIFCMP_EXACT => "bifcmp-exact-not-constant",
        _ => "op",
    }
}

/// The producer's output: one segment per cut label (ascending), and per segment the `Branch`
/// steps that are a call's unfolded exception check (diagnostics).
pub struct SegOut {
    pub cut_labels: Vec<u32>,
    pub segs: Vec<Segment>,
    pub exc_branches: Vec<Vec<u32>>,
}

/// A pending walk: from op `pos` (stack pointer `SpEntry + sp`), the labels passed so far, and
/// where its first step goes (`fix_step`'s `then` arm when `fix_then`, else its `else` arm;
/// `NONE`: the segment's first step).
#[derive(Clone)]
struct Task {
    pos: usize,
    sp: i64,
    start: usize,
    on_path: Vec<u32>,
    fix_step: u32,
    fix_then: bool,
}

/// A cold runtime stub (T6): its safepoint (`NONE`: stack growth), the registers it saves and
/// restores, the label it jumps back to.
struct Stub {
    sp: u32,
    /// The stub's call collects (`CallRt Yield` / `GcAlloc`; not stack growth).
    collects: bool,
    regs: Vec<u32>,
    back: u32,
    /// A `GcAlloc` stub: the words it asks for (`MovRI` into the second argument register).
    alloc_words: Option<u64>,
}

/// The register conventions the producer reads (`mach::RegInfo`, owned).
#[derive(Clone)]
struct Regs {
    pool: Vec<u8>,
    args: Vec<u8>,
    rets: Vec<u8>,
    s0: u8,
    s1: u8,
    sp: u8,
    ctx: u8,
    heap: u8,
    cret: u8,
    fs1: u8,
}

fn regs_of(ri: &RegInfo) -> Regs {
    Regs {
        pool: ri.alloc.to_vec(),
        args: ri.args.to_vec(),
        rets: ri.rets.to_vec(),
        s0: ri.s0,
        s1: ri.s1,
        sp: ri.sp,
        ctx: ri.ctx,
        heap: ri.heap,
        cret: ri.cret,
        fs1: ri.fs1,
    }
}

/// The producer's state (owned; the inputs `mf`, `sigs`, `atoms` are passed alongside).
struct Prod {
    ri: Regs,
    label_pos: Vec<usize>,
    is_cut: Vec<bool>,
    /// The function's frame size (`FrameEnter`), if it has a frame.
    frame: Option<u32>,
    steps: Vec<SymStep>,
    ends: Vec<(u32, SegEnd)>,
    resolved: Option<(u32, u32, u32)>,
    exc_branches: Vec<u32>,
}

/// What one op of a task produced.
enum Op {
    /// One straight-line step, then the next op.
    Step(StepKind, Vec<Write>),
    /// Continue at op `pos` (the stack pointer may have moved).
    Goto(usize),
    /// The task ends; its first step is already linked.
    Done,
}

/// Translate `mf` (for an SSA function of `nblocks` blocks) into segments, interning in `ar`.
/// `sigs`: `(nparams, nrets)` of every function of the program; `atoms`: the atom table.
pub fn produce(ar: &mut Arena, mf: &PhysMachFunction, target: Target, nblocks: usize, sigs: &[(u32, u32)], atoms: &[String]) -> Result<SegOut, u16> {
    if target != Target::LinuxX86_64 {
        return Err(ERR_TARGET);
    }
    if nblocks == 0 {
        return Err(ERR_NO_BLOCKS);
    }
    let nl = if (mf.num_labels as usize) > nblocks { mf.num_labels as usize } else { nblocks };
    let mut label_pos: Vec<usize> = Vec::new();
    label_pos.resize(nl + 1, NOPOS);
    let mut i = 0;
    while i < mf.ops.len() {
        if let MachOp::Label(l) = mf.ops[i] {
            if (l as usize) < label_pos.len() {
                label_pos[l as usize] = i;
            }
        }
        i += 1;
    }
    let mut is_cut: Vec<bool> = Vec::new();
    is_cut.resize(label_pos.len(), false);
    is_cut[0] = true;
    let mut cut_labels: Vec<u32> = Vec::new();
    cut_labels.push(0);
    let mut b = 1;
    while b < nblocks {
        if label_pos[b] != NOPOS {
            is_cut[b] = true;
            cut_labels.push(b as u32);
        }
        b += 1;
    }
    let mut frame: Option<u32> = None;
    let mut k = 0;
    while k < mf.ops.len() && frame.is_none() {
        if let MachOp::FrameEnter { frame: f } = mf.ops[k] {
            frame = Some(f);
        }
        k += 1;
    }
    let framed: i64 = if frame.is_some() { -(mf.frame_size as i64) } else { 0 };
    // Each segment's first op: op 0 for the entry, the cut label's op otherwise.
    let mut starts: Vec<usize> = Vec::new();
    let mut sps: Vec<i64> = Vec::new();
    let mut q = 0;
    while q < cut_labels.len() {
        let l = cut_labels[q] as usize;
        if l == 0 {
            starts.push(0);
            sps.push(0);
        } else {
            starts.push(label_pos[l]);
            sps.push(framed);
        }
        q += 1;
    }
    let ri = reg_info(target);
    let mut p = Prod {
        ri: regs_of(&ri),
        label_pos,
        is_cut,
        frame,
        steps: Vec::new(),
        ends: Vec::new(),
        resolved: None,
        exc_branches: Vec::new(),
    };
    let (segs, excs) = all_segs(&mut p, mf, sigs, atoms, ar, &starts, &sps)?;
    Ok(SegOut { cut_labels, segs, exc_branches: excs })
}

/// Every segment, in cut order: segment `c` starts at op `starts[c]` with stack offset `sps[c]`.
fn all_segs(p: &mut Prod, mf: &PhysMachFunction, sigs: &[(u32, u32)], atoms: &[String], ar: &mut Arena, starts: &[usize], sps: &[i64]) -> Result<(Vec<Segment>, Vec<Vec<u32>>), u16> {
    let mut segs: Vec<Segment> = Vec::new();
    let mut excs: Vec<Vec<u32>> = Vec::new();
    let mut err: u16 = 0;
    let mut c = 0;
    while c < starts.len() && err == 0 {
        match seg_at(p, mf, sigs, atoms, ar, starts[c], sps[c]) {
            Ok((seg, exc)) => {
                segs.push(seg);
                excs.push(exc);
            }
            Err(e) => err = e,
        }
        c += 1;
    }
    if err != 0 {
        Err(err)
    } else {
        Ok((segs, excs))
    }
}

/// One segment: the walk from op `start` at stack offset `sp`, which must begin at step 0.
fn seg_at(p: &mut Prod, mf: &PhysMachFunction, sigs: &[(u32, u32)], atoms: &[String], ar: &mut Arena, start: usize, sp: i64) -> Result<(Segment, Vec<u32>), u16> {
    p.steps = Vec::new();
    p.ends = Vec::new();
    p.exc_branches = Vec::new();
    let first = run_tasks(p, mf, sigs, atoms, ar, start, sp)?;
    if first != 0 {
        Err(ERR_SEGMENT_SHAPE)
    } else {
        Ok((Segment { steps: p.steps.clone(), ends: p.ends.clone() }, p.exc_branches.clone()))
    }
}

/// Run the segment's walk from op `start`: tasks depth-first, `then` before `else`. Returns the
/// segment's first step. The task stack is `stack[..top]` (slots above `top` are reused).
fn run_tasks(p: &mut Prod, mf: &PhysMachFunction, sigs: &[(u32, u32)], atoms: &[String], ar: &mut Arena, start: usize, sp: i64) -> Result<u32, u16> {
    let mut stack: Vec<Task> = Vec::new();
    stack.push(Task { pos: start, sp, start, on_path: Vec::new(), fix_step: NONE, fix_then: false });
    let mut top: usize = 1;
    let mut root = NONE;
    let mut err: u16 = 0;
    while top > 0 && err == 0 {
        top -= 1;
        let t = stack[top].clone();
        let fix_step = t.fix_step;
        let fix_then = t.fix_then;
        let mut sub: Vec<Task> = Vec::new();
        match walk(p, mf, sigs, atoms, ar, t, &mut sub) {
            Ok(first) => {
                if fix_step == NONE {
                    root = first;
                } else {
                    set_arm(p, fix_step, fix_then, first);
                }
                // `sub` is in run order (`then` first): push it reversed.
                let mut j = sub.len();
                while j > 0 {
                    j -= 1;
                    if top < stack.len() {
                        stack[top] = sub[j].clone();
                    } else {
                        stack.push(sub[j].clone());
                    }
                    top += 1;
                }
            }
            Err(e) => err = e,
        }
    }
    if err != 0 {
        Err(err)
    } else {
        Ok(root)
    }
}

/// Set branch step `b`'s `then` (or `else`) arm to step `to`.
fn set_arm(p: &mut Prod, b: u32, then_arm: bool, to: u32) {
    let k = p.steps[b as usize].kind.clone();
    if let StepKind::Branch { cond, then_step, else_step } = k {
        p.steps[b as usize].kind = if then_arm {
            StepKind::Branch { cond, then_step: to, else_step }
        } else {
            StepKind::Branch { cond, then_step, else_step: to }
        };
    }
}

fn push_step(p: &mut Prod, kind: StepKind, writes: Vec<Write>) -> Result<u32, u16> {
    if p.steps.len() >= MAX_STEPS {
        return Err(ERR_SEGMENT_SIZE);
    }
    p.steps.push(SymStep { kind, writes, fails: NONE, exit: NONE, next: NONE });
    Ok((p.steps.len() - 1) as u32)
}

fn push_end(p: &mut Prod, e: SegEnd) -> Result<u32, u16> {
    let i = push_step(p, StepKind::End, Vec::new())?;
    p.ends.push((i, e));
    Ok(i)
}

/// Link step `i` after `prev` (or make it the first).
fn link(p: &mut Prod, first: &mut u32, prev: u32, i: u32) {
    if *first == NONE {
        *first = i;
    }
    if prev != NONE {
        p.steps[prev as usize].next = i;
    }
}

fn sp_node(ar: &mut Arena, delta: i64) -> u32 {
    let base = ar.intern(Node::SpEntry);
    if delta == 0 {
        base
    } else {
        let k = ar.imm(delta as u64);
        ar.add(base, k, false)
    }
}

/// The node read from register `r` (the pinned `ctx` register is `Ctx`, `sp` the frame's).
fn reg(p: &Prod, ar: &mut Arena, r: u8, sp: i64) -> u32 {
    if r == p.ri.ctx {
        ar.intern(Node::Ctx)
    } else if r == p.ri.sp {
        sp_node(ar, sp)
    } else {
        ar.intern(in_reg(r as u32))
    }
}

fn addr(p: &Prod, ar: &mut Arena, base: u8, off: i32, sp: i64) -> u32 {
    let b = reg(p, ar, base, sp);
    if off == 0 {
        b
    } else {
        let k = ar.imm(off as i64 as u64);
        ar.add(b, k, false)
    }
}

fn reg_write(p: &Prod, r: u8, v: u32) -> Result<Write, u16> {
    if r == p.ri.sp || r == p.ri.ctx {
        return Err(ERR_WRITE_SP_CTX);
    }
    Ok(Write { loc: Loc::Reg(r as u32), val: v })
}

fn flags_none() -> Write {
    Write { loc: Loc::Flags, val: NONE }
}

/// Small `Vec` literals without `vec!` (its `Box<MaybeUninit>` expansion is outside the
/// extracted std models).
fn one<T>(a: T) -> Vec<T> {
    let mut v = Vec::new();
    v.push(a);
    v
}

fn two<T>(a: T, b: T) -> Vec<T> {
    let mut v = Vec::new();
    v.push(a);
    v.push(b);
    v
}

fn four<T>(a: T, b: T, c: T, d: T) -> Vec<T> {
    let mut v = Vec::new();
    v.push(a);
    v.push(b);
    v.push(c);
    v.push(d);
    v
}

/// The flags an ALU op leaves (`NONE`: unknown).
fn flags_of(ar: &mut Arena, op: AluOp, a: u32, b: u32, res: u32) -> u32 {
    match op {
        AluOp::Add => ar.intern(Node::Add(a, b)),
        AluOp::Sub => ar.intern(Node::Sub(a, b)),
        AluOp::And | AluOp::Or | AluOp::Xor => {
            let z = ar.imm(0);
            ar.intern(Node::Sub(res, z))
        }
        AluOp::Mul => NONE,
    }
}


/// The word of `ctx.x_regs[i]`.
fn xreg_word(ar: &mut Arena, i: usize) -> u32 {
    let c = ar.intern(Node::Ctx);
    let k = ar.imm((CTX_OFF_X_REGS + 8 * i as i32) as u32 as u64);
    let a = ar.add(c, k, false);
    ar.intern(in_mem(a, 8))
}

fn xreg_words(ar: &mut Arena, n: u32) -> Result<Vec<u32>, u16> {
    if n as usize > CTX_X_REG_COUNT {
        return Err(ERR_ARGS_BEYOND_X);
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < n as usize {
        out.push(xreg_word(ar, i));
        i += 1;
    }
    Ok(out)
}

/// The words of the first `n` argument locations.
fn arg_words(p: &Prod, ar: &mut Arena, n: u32, sp: i64) -> Result<Vec<u32>, u16> {
    if (n as usize) > p.ri.args.len() + CTX_X_REG_COUNT {
        return Err(ERR_ARGS_BEYOND_X);
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < n as usize {
        if i < p.ri.args.len() {
            out.push(reg(p, ar, p.ri.args[i], sp));
        } else {
            out.push(xreg_word(ar, i - p.ri.args.len()));
        }
        i += 1;
    }
    Ok(out)
}

/// The registers of the first `n` return locations (`ERR_RETS_IN_CTX` past them).
fn ret_regs(p: &Prod, n: u32) -> Result<Vec<u32>, u16> {
    if (n as usize) > p.ri.rets.len() {
        return Err(ERR_RETS_IN_CTX);
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < n as usize {
        out.push(p.ri.rets[i] as u32);
        i += 1;
    }
    Ok(out)
}

/// The words of the first `n` return locations (registers, then `ctx.x_regs`).
fn ret_words(p: &Prod, ar: &mut Arena, n: u32, sp: i64) -> Result<Vec<u32>, u16> {
    if (n as usize) > p.ri.rets.len() + CTX_X_REG_COUNT {
        return Err(ERR_ARGS_BEYOND_X);
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < n as usize {
        if i < p.ri.rets.len() {
            out.push(reg(p, ar, p.ri.rets[i], sp));
        } else {
            out.push(xreg_word(ar, i - p.ri.rets.len()));
        }
        i += 1;
    }
    Ok(out)
}


/// The callee-saved registers the function's prologue saves (`saved_csr_mask`, ascending CSR
/// slot order): the `saved` list of `FrameEnterPost` / `FrameExitPost`.
fn saved_csrs(mf: &PhysMachFunction) -> Vec<u32> {
    let mut out = Vec::new();
    let mut k = 0;
    while k < X86_CSR.len() {
        if (mf.saved_csr_mask & (1u8 << k)) != 0 {
            out.push(X86_CSR[k] as u32);
        }
        k += 1;
    }
    out
}

/// One `Float` step before a runtime yield / GC / stack-growth call: the C call clobbers every
/// caller-saved allocatable register but `keep` (the ones the stub restores, or stack growth's
/// argument registers) and the flags, whatever they hold (a GC keeps only roots; an `I64` in a
/// caller-saved register is overwritten too).
fn push_rt_clobbers(p: &mut Prod, first: &mut u32, prev: &mut u32, keep: &[u32]) -> Result<(), u16> {
    let mut ws: Vec<Write> = Vec::new();
    let mut j = 0;
    while j < p.ri.pool.len() {
        let r = p.ri.pool[j] as u32;
        if !is_csr(r) && !has_u32(keep, r) {
            ws.push(Write { loc: Loc::Reg(r), val: NONE });
        }
        j += 1;
    }
    ws.push(flags_none());
    let i = push_step(p, StepKind::Float, ws)?;
    link(p, first, *prev, i);
    *prev = i;
    Ok(())
}

fn arg_regs(p: &Prod) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < p.ri.args.len() {
        out.push(p.ri.args[i] as u32);
        i += 1;
    }
    out
}

fn is_arg_reg(p: &Prod, r: u8) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < p.ri.args.len() {
        if p.ri.args[j] == r {
            found = true;
        }
        j += 1;
    }
    found
}

fn is_csr(r: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < X86_CSR.len() {
        if X86_CSR[i] as u32 == r {
            found = true;
        }
        i += 1;
    }
    found
}

fn has_u32(v: &[u32], x: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            found = true;
        }
        i += 1;
    }
    found
}

/// The safepoint of the call op at `pos` (`CallFunc` / `CallInd` / `CallRt`); `NONE` otherwise
/// (`gc_roots` then takes the argument registers).
fn call_safepoint(mf: &PhysMachFunction, pos: usize) -> u32 {
    if pos >= mf.ops.len() {
        return NONE;
    }
    match &mf.ops[pos] {
        MachOp::CallFunc { safepoint, .. } => *safepoint,
        MachOp::CallInd { safepoint, .. } => *safepoint,
        MachOp::CallRt { safepoint, .. } => *safepoint,
        _ => NONE,
    }
}

/// The GC roots a call at `pos` may collect under (`Barrier.roots`): its safepoint's, or none
/// when the call has no safepoint (the checker then keeps only GC-stable words, fail-closed).
fn call_roots(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64) -> Vec<Loc> {
    let sp = call_safepoint(mf, pos);
    if sp == NONE {
        Vec::new()
    } else {
        gc_roots(p, mf, ar, sp, s)
    }
}

/// A call's writes: `rets` take the barrier's results, every other caller-saved allocatable
/// register and the flags are clobbered.
fn call_clobbers(p: &Prod, ar: &mut Arena, rets: &[u32]) -> Vec<Write> {
    let mut ws = Vec::new();
    let placeholder = ar.imm(0);
    let mut i = 0;
    while i < rets.len() {
        ws.push(Write { loc: Loc::Reg(rets[i]), val: placeholder });
        i += 1;
    }
    let mut j = 0;
    while j < p.ri.pool.len() {
        let r = p.ri.pool[j] as u32;
        if !is_csr(r) && !has_u32(rets, r) {
            ws.push(Write { loc: Loc::Reg(r), val: NONE });
        }
        j += 1;
    }
    ws.push(flags_none());
    ws
}

/// The GC roots of safepoint `sp` as locations: frame slots, and callee-saved registers by
/// their CSR index (`X86_CSR`). `NONE` (stack growth): the argument registers; an index out of
/// range: `[Reg(NONE)]` (refused).
fn gc_roots(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, safepoint: u32, sp: i64) -> Vec<Loc> {
    let mut roots = Vec::new();
    if safepoint != NONE && safepoint as usize >= mf.safepoints.len() {
        // A safepoint index out of range: no root set to state; `Reg(NONE)` is refused by
        // `check_segment` (fail-closed, every caller).
        roots.push(Loc::Reg(NONE));
        return roots;
    }
    if safepoint == NONE {
        let mut i = 0;
        while i < p.ri.args.len() {
            roots.push(Loc::Reg(p.ri.args[i] as u32));
            i += 1;
        }
        return roots;
    }
    let rs = &mf.safepoints[safepoint as usize].roots;
    let mut i = 0;
    while i < rs.len() {
        let r = &rs[i];
        match r.loc_kind {
            GcLocKind::PhysReg => {
                let idx = r.reg_or_slot as i64;
                if idx >= 0 && (idx as usize) < X86_CSR.len() {
                    roots.push(Loc::Reg(X86_CSR[idx as usize] as u32));
                } else {
                    roots.push(Loc::Reg(NONE));
                }
            }
            GcLocKind::StackSlot => {
                // A slot below the stack pointer is no machine root (Lean's `rootRaw` drops it):
                // `Reg(NONE)`, which `check_segment` refuses (fail-closed).
                if (r.reg_or_slot as i64) < 0 {
                    roots.push(Loc::Reg(NONE));
                } else {
                    let a = sp_node(ar, sp + r.reg_or_slot as i64);
                    roots.push(Loc::Mem { addr: a, width: 8 });
                }
            }
            _ => {}
        }
        i += 1;
    }
    roots
}

/// The immediate the last `MovRI` before op `pos` (in the same straight-line run) put in `r`.
fn const_before(mf: &PhysMachFunction, pos: usize, r: u8) -> Option<u64> {
    let mut out: Option<u64> = None;
    let mut done = false;
    let mut i = pos;
    while i > 0 && !done {
        i -= 1;
        match mf.ops[i] {
            MachOp::MovRI { dst, imm } => {
                if dst == r {
                    out = Some(imm);
                    done = true;
                }
            }
            MachOp::Label(_) | MachOp::Jmp { .. } | MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::CallInd { .. } => {
                done = true;
            }
            MachOp::MovRR { dst, .. } | MachOp::Load { dst, .. } | MachOp::Lea { dst, .. } | MachOp::AluRR { dst, .. } | MachOp::AluRI { dst, .. } | MachOp::LeaSym { dst, .. } => {
                if dst == r {
                    done = true;
                }
            }
            _ => {}
        }
    }
    out
}

/// The code at label `l` is exactly the propagation block (T11): `MovRI cret, THE_NON_VALUE`,
/// `FrameExit { frame }` with the function's own frame (none in a frameless function), `Ret`;
/// non-cut labels between them are not instructions.
fn prop_block(p: &Prod, mf: &PhysMachFunction, l: u32) -> bool {
    let at = if (l as usize) < p.label_pos.len() { p.label_pos[l as usize] } else { NOPOS };
    if at == NOPOS {
        return false;
    }
    let cret = p.ri.cret;
    // 0: want the `MovRI`, 1: the `FrameExit`, 2: the `Ret`, 3: matched, 4: not.
    let mut state: u8 = 0;
    let mut i = at + 1;
    while state < 3 && i < mf.ops.len() {
        match mf.ops[i] {
            MachOp::Label(x) => {
                if cut_label(p, x) {
                    state = 4;
                }
            }
            MachOp::MovRI { dst, imm } => {
                if state == 0 && dst == cret && imm == TERM_THE_NON_VALUE {
                    state = if p.frame.is_some() { 1 } else { 2 };
                } else {
                    state = 4;
                }
            }
            MachOp::FrameExit { frame } => {
                if state == 1 && Some(frame) == p.frame {
                    state = 2;
                } else {
                    state = 4;
                }
            }
            MachOp::Ret => {
                state = if state == 2 { 3 } else { 4 };
            }
            _ => state = 4,
        }
        i += 1;
    }
    state == 3
}

/// **T11 / E2-PPROP**: the `CmpRI cret, k` at `pos - 1` and `Jcc Eq label` at `pos`, right
/// after a call, is that call's exception check: `k = THE_NON_VALUE` after a direct call,
/// `call_bif_direct`, the `CallInd` to a resolved MFA or `Send`; `k = 0` after the
/// `ApplyMfaPacked` resolver; and `label` is exactly the propagation block (`prop_block`).
fn p_prop(p: &Prod, mf: &PhysMachFunction, pos: usize, k: u64, label: u32) -> bool {
    if pos < 2 {
        false
    } else if call_exc_value(p, mf, pos - 2, k) {
        prop_block(p, mf, label)
    } else {
        false
    }
}

/// The call `ops[at]` signals an exception by result `k` (`THE_NON_VALUE`; 0 for
/// `ApplyMfaPacked`).
fn call_exc_value(p: &Prod, mf: &PhysMachFunction, at: usize, k: u64) -> bool {
    let nv = TERM_THE_NON_VALUE;
    match mf.ops[at] {
        MachOp::CallFunc { func, .. } => {
            if func == THUNK_APPLY_MFA_PACKED {
                k == 0
            } else {
                k == nv
            }
        }
        MachOp::CallInd { .. } => k == nv && p.resolved.is_some(),
        MachOp::CallRt { sym: RtSym::Send, .. } => k == nv,
        _ => false,
    }
}

/// `ops[pos]` (`ApplyMfaPacked`) starts a `TailMfa`: `CmpRI cret, 0; Jcc Eq L; FrameExit;
/// TailJmpInd cret`, `L` the propagation block.
fn tail_mfa_at(p: &Prod, mf: &PhysMachFunction, pos: usize) -> bool {
    let cret = p.ri.cret;
    if pos + 4 >= mf.ops.len() {
        return false;
    }
    let mut a = false;
    if let MachOp::CmpRI { a: r, imm } = mf.ops[pos + 1] {
        a = r == cret && imm == 0;
    }
    let b = match mf.ops[pos + 2] {
        MachOp::Jcc { cond: Cond::Eq, label } => prop_block(p, mf, label),
        _ => false,
    };
    let c = matches!(mf.ops[pos + 3], MachOp::FrameExit { .. });
    let mut d = false;
    if let MachOp::TailJmpInd { reg } = mf.ops[pos + 4] {
        d = reg == cret;
    }
    a && b && c && d
}

/// The scan state of `stub_at`.
struct StubScan {
    i: usize,
    steps: u32,
    hopped: bool,
    ok: bool,
    called: bool,
    gc_alloc: bool,
    collects: bool,
    has_words: bool,
    words: u64,
    sp: u32,
    back: u32,
    saves: Vec<(u32, i32)>,
    loads: Vec<(u32, i32)>,
}

/// One op of the stub scan (`stub_at`) at `sc.i`.
fn stub_scan_op(p: &Prod, mf: &PhysMachFunction, frame: i64, sc: &mut StubScan) {
    sc.steps += 1;
    let op = mf.ops[sc.i].clone();
    match op {
        MachOp::Store { src, base, off } => {
            let in_frame = (off as i64) >= 0 && (off as i64) + 8 <= frame;
            if sc.called || base != p.ri.sp || !in_frame {
                sc.ok = false;
            } else {
                sc.saves.push((src as u32, off));
            }
        }
        MachOp::MovRR { dst, .. } => {
            if sc.called || !is_arg_reg(p, dst) {
                sc.ok = false;
            }
        }
        MachOp::MovRI { dst, imm } => {
            if sc.called || !is_arg_reg(p, dst) {
                sc.ok = false;
            }
            if dst == p.ri.args[1] {
                sc.has_words = true;
                sc.words = imm;
            }
        }
        MachOp::CallRt { sym, safepoint } => {
            let rt = sym == RtSym::Yield || sym == RtSym::GcAlloc || sym == RtSym::GrowStack;
            if sc.called || !rt {
                sc.ok = false;
            } else {
                sc.called = true;
                sc.sp = safepoint;
                sc.gc_alloc = sym == RtSym::GcAlloc;
                sc.collects = sym == RtSym::Yield || sym == RtSym::GcAlloc;
            }
        }
        MachOp::GrowStack { .. } => {
            if sc.called {
                sc.ok = false;
            } else {
                sc.called = true;
                sc.sp = NONE;
            }
        }
        MachOp::Load { dst, base, off } => {
            if !sc.called || base != p.ri.sp {
                sc.ok = false;
            } else {
                sc.loads.push((dst as u32, off));
            }
        }
        MachOp::Jmp { label } => {
            let to = label_at(p, label);
            if !sc.called {
                sc.ok = false;
            } else if !sc.hopped && sc.loads.is_empty() && !cut_label(p, label) && to != NOPOS {
                // Into another stub's shared restore tail (once): the scan goes on there.
                sc.hopped = true;
                sc.i = to;
            } else {
                sc.back = label;
            }
        }
        // A label inside the stub (another stub's shared restore tail): not an instruction.
        MachOp::Label(x) => {
            if cut_label(p, x) {
                sc.ok = false;
            }
        }
        _ => sc.ok = false,
    }
    sc.i += 1;
}

/// **T6**: the cold stub at label `l`: saves (`Store r, [sp + off]`, each slot in the frame),
/// argument moves (`MovRR` / `MovRI` into argument registers), one runtime yield / GC / stack
/// growth, restores (`Load r, [sp + off]`) that undo the saves exactly (the same register and
/// slot pairs), and `Jmp back`. Anything else in it: not a stub.
fn stub_at(p: &Prod, mf: &PhysMachFunction, l: u32) -> Option<Stub> {
    let at = if (l as usize) < p.label_pos.len() { p.label_pos[l as usize] } else { NOPOS };
    if at == NOPOS {
        return None;
    }
    let frame = match p.frame {
        Some(f) => f as i64,
        None => 0,
    };
    let mut sc = StubScan {
        i: at + 1,
        steps: 0,
        hopped: false,
        ok: true,
        called: false,
        gc_alloc: false,
        collects: false,
        has_words: false,
        words: 0,
        sp: NONE,
        back: NONE,
        saves: Vec::new(),
        loads: Vec::new(),
    };
    while sc.ok && sc.back == NONE && sc.i < mf.ops.len() && sc.steps < 64 {
        stub_scan_op(p, mf, frame, &mut sc);
    }
    let mut ok = sc.ok;
    let back = sc.back;
    let saves = sc.saves.clone();
    let loads = sc.loads.clone();
    let sp = sc.sp;
    let gc_alloc = sc.gc_alloc;
    let collects = sc.collects;
    let words: Option<u64> = if sc.has_words { Some(sc.words) } else { None };
    if !ok || back == NONE || saves.len() != loads.len() {
        return None;
    }
    // Every save is undone by exactly one restore of the same register and slot.
    let mut used: Vec<bool> = Vec::new();
    used.resize(loads.len(), false);
    let mut regs: Vec<u32> = Vec::new();
    let mut s = 0;
    while s < saves.len() && ok {
        let mut hit = false;
        let mut t = 0;
        while t < loads.len() {
            if !hit && !used[t] && loads[t] == saves[s] {
                used[t] = true;
                hit = true;
            }
            t += 1;
        }
        if hit {
            regs.push(saves[s].0);
        } else {
            ok = false;
        }
        s += 1;
    }
    if ok {
        Some(Stub { sp, collects, regs, back, alloc_words: if gc_alloc { words } else { None } })
    } else {
        None
    }
}

/// The heap room a `GcAlloc` stub's `Gc` step guarantees (T6): the inline heap check before the
/// `Jcc Ugt stub` at `pos` is exactly `Lea t, [heap + n]; Load l, [ctx + HEAP_LIMIT];
/// CmpRR t, l`, and the stub asks `GcAlloc` for `n / 8` words. Then on either path, after the
/// step, `heap_top + n <= heap_limit` (the compare not taken, or the runtime's `GcAlloc`
/// contract). Anything else: 0 (no room known).
fn heap_room(p: &Prod, mf: &PhysMachFunction, pos: usize, stub: &Stub) -> u32 {
    let words = match stub.alloc_words {
        Some(w) => w,
        None => return 0,
    };
    if pos < 3 {
        return 0;
    }
    let mut ok = false;
    if let MachOp::Lea { dst: t, base, off } = mf.ops[pos - 3] {
        if let MachOp::Load { dst: l, base: c, off: lim } = mf.ops[pos - 2] {
            if let MachOp::CmpRR { a, b } = mf.ops[pos - 1] {
                if let MachOp::Jcc { cond: Cond::Ugt, .. } = mf.ops[pos] {
                    ok = base == p.ri.heap
                        && c == p.ri.ctx
                        && lim as i64 == crate::abi::CTX_OFF_HEAP_LIMIT as i64
                        && a == t
                        && b == l
                        && off > 0
                        && (off as u64) == words.saturating_mul(8);
                }
            }
        }
    }
    if ok {
        (words * 8) as u32
    } else {
        0
    }
}

fn label_at(p: &Prod, l: u32) -> usize {
    if (l as usize) < p.label_pos.len() {
        p.label_pos[l as usize]
    } else {
        NOPOS
    }
}

fn cut_label(p: &Prod, l: u32) -> bool {
    (l as usize) < p.is_cut.len() && p.is_cut[l as usize]
}

/// One task: translate ops from `t.pos` until the task ends (an end, or a `Jcc` whose arms go
/// to `sub`, in run order). Returns the task's first step.
fn walk(p: &mut Prod, mf: &PhysMachFunction, sigs: &[(u32, u32)], atoms: &[String], ar: &mut Arena, t: Task, sub: &mut Vec<Task>) -> Result<u32, u16> {
    let mut pos = t.pos;
    let mut sp = t.sp;
    let start = t.start;
    let mut on_path = t.on_path;
    let mut first = NONE;
    let mut prev = NONE;
    let mut going = true;
    let mut err: u16 = 0;
    while going {
        if pos >= mf.ops.len() {
            err = ERR_FALLTHROUGH;
            going = false;
        } else {
            let op = mf.ops[pos].clone();
            match one_op(p, mf, sigs, atoms, ar, &op, pos, &mut sp, start, &mut on_path, &mut first, &mut prev, sub) {
                Ok(Op::Step(kind, writes)) => match push_step(p, kind, writes) {
                    Ok(i) => {
                        link(p, &mut first, prev, i);
                        prev = i;
                        pos += 1;
                    }
                    Err(e) => {
                        err = e;
                        going = false;
                    }
                },
                Ok(Op::Goto(q)) => pos = q,
                Ok(Op::Done) => going = false,
                Err(e) => {
                    err = e;
                    going = false;
                }
            }
        }
    }
    if err != 0 {
        Err(err)
    } else {
        Ok(first)
    }
}

/// Translate op `op` at `pos`.
fn one_op(p: &mut Prod, mf: &PhysMachFunction, sigs: &[(u32, u32)], atoms: &[String], ar: &mut Arena, op: &MachOp, pos: usize, sp: &mut i64, start: usize, on_path: &mut Vec<u32>, first: &mut u32, prev: &mut u32, sub: &mut Vec<Task>) -> Result<Op, u16> {
    let s = *sp;
    match op {
        MachOp::Label(l) => {
            if pos != start && *l != 0 && cut_label(p, *l) {
                let e = push_end(p, SegEnd::Edge { block: *l, args: Vec::new() })?;
                link(p, first, *prev, e);
                return Ok(Op::Done);
            }
            if has_u32(on_path, *l) {
                return Err(ERR_INTERNAL_LOOP);
            }
            on_path.push(*l);
            Ok(Op::Goto(pos + 1))
        }
        // T1a.
        MachOp::MovRR { dst, src } => {
            let v = reg(p, ar, *src, s);
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, v)?)))
        }
        MachOp::MovRI { dst, imm } => {
            let v = ar.imm(*imm);
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, v)?)))
        }
        MachOp::Load { dst, base, off } => {
            let a = addr(p, ar, *base, *off, s);
            let v = ar.intern(in_mem(a, 8));
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, v)?)))
        }
        MachOp::Store { src, base, off } => {
            let a = addr(p, ar, *base, *off, s);
            let v = reg(p, ar, *src, s);
            Ok(Op::Step(StepKind::Float, one(Write { loc: Loc::Mem { addr: a, width: 8 }, val: v })))
        }
        MachOp::Lea { dst, base, off } => {
            let a = addr(p, ar, *base, *off, s);
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, a)?)))
        }
        // T1b.
        MachOp::AluRR { op: aop, dst, src } => {
            let a = reg(p, ar, *dst, s);
            let b = reg(p, ar, *src, s);
            let r = ar.alu(*aop, a, b);
            let fl = flags_of(ar, *aop, a, b, r);
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, Write { loc: Loc::Flags, val: fl })))
        }
        MachOp::AluRI { op: aop, dst, imm } => {
            if *dst == p.ri.sp {
                return Err(ERR_SP_ARITH);
            }
            let a = reg(p, ar, *dst, s);
            let b = ar.imm(*imm as i64 as u64);
            let r = ar.alu(*aop, a, b);
            let fl = flags_of(ar, *aop, a, b, r);
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, Write { loc: Loc::Flags, val: fl })))
        }
        MachOp::MulOvf { dst, src } => {
            let a = reg(p, ar, *dst, s);
            let b = reg(p, ar, *src, s);
            let r = ar.alu(AluOp::Mul, a, b);
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, flags_none())))
        }
        MachOp::Shift { op: sop, dst, amt } => {
            let a = reg(p, ar, *dst, s);
            let r = ar.shift(*sop, a, *amt);
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, flags_none())))
        }
        MachOp::RorRI { dst, amt } => {
            let a = reg(p, ar, *dst, s);
            let k = ar.imm(*amt as i64 as u64);
            let r = ar.intern(Node::Opaque(0x0E00_0001, a, k));
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, flags_none())))
        }
        MachOp::Bswap { dst, wide } => {
            let a = reg(p, ar, *dst, s);
            let r = ar.intern(Node::Opaque(0x0E00_0002 + *wide as u32, a, NONE));
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, r)?)))
        }
        MachOp::LoadIdx { dst, base, index, size } => {
            // A zero-extended memory read of `size` bytes at `base + index` (T1a).
            let b = reg(p, ar, *base, s);
            let x = reg(p, ar, *index, s);
            let a = ar.add(b, x, false);
            let r = ar.intern(in_mem(a, *size));
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, r)?)))
        }
        MachOp::CmpRR { a, b } => {
            let x = reg(p, ar, *a, s);
            let y = reg(p, ar, *b, s);
            let fl = ar.intern(Node::Sub(x, y));
            Ok(Op::Step(StepKind::Float, one(Write { loc: Loc::Flags, val: fl })))
        }
        MachOp::CmpRI { a, imm } => {
            let x = reg(p, ar, *a, s);
            let y = ar.imm(*imm as i64 as u64);
            let fl = ar.intern(Node::Sub(x, y));
            Ok(Op::Step(StepKind::Float, one(Write { loc: Loc::Flags, val: fl })))
        }
        MachOp::SetCC { cond, dst } => {
            let f = ar.intern(in_flags());
            let c = ar.intern(Node::SetCC(cond_code(*cond), f, f));
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, c)?)))
        }
        MachOp::DivRem { rem } => {
            let a = reg(p, ar, p.ri.s0, s);
            let b = reg(p, ar, p.ri.s1, s);
            let r = ar.intern(Node::Opaque(0x0E00_0020 + *rem as u32, a, b));
            // The x86 expansion pushes `rax` and `rdx` (`MState.divRem`): two words below SP.
            let m8 = sp_node(ar, s - 8);
            let m16 = sp_node(ar, s - 16);
            Ok(Op::Step(
                StepKind::Float,
                four(reg_write(p, p.ri.s0, r)?, flags_none(), Write { loc: Loc::Mem { addr: m8, width: 8 }, val: NONE }, Write { loc: Loc::Mem { addr: m16, width: 8 }, val: NONE }),
            ))
        }
        // T3.
        MachOp::LeaSym { dst, sym } => {
            let n = match sym {
                SymRef::Literal(n) => Node::Literal(*n),
                SymRef::XEntry(n) => Node::XEntry(*n),
                SymRef::XRet => Node::XRet,
            };
            let v = ar.intern(n);
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, v)?)))
        }
        MachOp::PrimDesc { dst, local } => {
            let v = ar.intern(Node::PrimDesc(*local));
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, v)?)))
        }
        // T2.
        MachOp::FloatBin { op: fop, dst, lhs, rhs } => {
            let a = reg(p, ar, *lhs, s);
            let b = reg(p, ar, *rhs, s);
            let r = ar.intern(Node::Opaque(0x0E00_0100 + *fop as u32, a, b));
            Ok(Op::Step(StepKind::Float, one(reg_write(p, *dst, r)?)))
        }
        MachOp::FloatSqrt { dst, src } => float_un(p, ar, 0x0E00_0200, *dst, *src, s),
        MachOp::FloatNeg { dst, src } => {
            // The x86 expansion loads the sign mask into the scratch FP register `fs1`
            // (`MState.fnegScratch`).
            let a = reg(p, ar, *src, s);
            let r = ar.intern(Node::Opaque(0x0E00_0201, a, NONE));
            let fs1 = p.ri.fs1 as u32;
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, Write { loc: Loc::Reg(fs1), val: NONE })))
        }
        MachOp::IntToFloat { dst, src } => float_un(p, ar, 0x0E00_0202, *dst, *src, s),
        MachOp::FloatToInt { dst, src } => float_un(p, ar, 0x0E00_0203, *dst, *src, s),
        MachOp::FloatCmp { .. } => Ok(Op::Step(StepKind::Float, one(flags_none()))),
        // T5.
        MachOp::FrameEnter { frame } => {
            // `FrameEnterPost`: SP drops by `frame`; each saved CSR is stored in its slot; the
            // other frame words are unconstrained; the flags are unknown.
            let f = *frame as i64;
            *sp = s - f;
            let mut ws: Vec<Write> = Vec::new();
            ws.push(flags_none());
            let saved = saved_csrs(mf);
            let n = saved.len() as i64;
            let mut w: i64 = 0;
            while w + 8 <= f {
                let a = sp_node(ar, s - f + w);
                let k = (w - (f - 8 * n)) / 8;
                let v = if n > 0 && w >= f - 8 * n && k < n { ar.intern(in_reg(saved[k as usize])) } else { NONE };
                ws.push(Write { loc: Loc::Mem { addr: a, width: 8 }, val: v });
                w += 8;
            }
            Ok(Op::Step(StepKind::Float, ws))
        }
        MachOp::FrameExit { frame } => {
            // `FrameExitPost`: each saved CSR is reloaded from its slot; SP rises by `frame`; the
            // flags are unknown.
            let f = *frame as i64;
            let saved = saved_csrs(mf);
            let n = saved.len() as i64;
            let mut ws: Vec<Write> = Vec::new();
            ws.push(flags_none());
            let mut k: i64 = 0;
            while k < n {
                let a = sp_node(ar, s + f - 8 * n + 8 * k);
                let v = ar.intern(in_mem(a, 8));
                ws.push(Write { loc: Loc::Reg(saved[k as usize]), val: v });
                k += 1;
            }
            *sp = s + f;
            Ok(Op::Step(StepKind::Float, ws))
        }
        MachOp::GrowStack { .. } => {
            let args: Vec<u32> = arg_regs(p);
            push_rt_clobbers(p, first, prev, &args)?;
            let roots = gc_roots(p, mf, ar, NONE, s);
            Ok(Op::Step(StepKind::Gc { sp: NONE, roots, kept: Vec::new(), room: 0 }, Vec::new()))
        }
        MachOp::CallRt { sym: RtSym::Yield | RtSym::GcAlloc | RtSym::GrowStack, safepoint } => {
            // A collecting call (`Yield`, `GcAlloc`) needs its safepoint's root set: the argument
            // registers are not machine roots.
            #[allow(clippy::match_like_matches_macro)] // An explicit `match` (no macro) for the extraction.
            let collects = match op {
                MachOp::CallRt { sym: RtSym::Yield, .. } | MachOp::CallRt { sym: RtSym::GcAlloc, .. } => true,
                _ => false,
            };
            if collects && (*safepoint == NONE || *safepoint as usize >= mf.safepoints.len()) {
                return Err(ERR_GC_ROOTS);
            }
            push_rt_clobbers(p, first, prev, &[])?;
            let roots = gc_roots(p, mf, ar, *safepoint, s);
            Ok(Op::Step(StepKind::Gc { sp: *safepoint, roots, kept: Vec::new(), room: 0 }, Vec::new()))
        }
        // T8.
        MachOp::CallFunc { func, .. } if *func == THUNK_CALL_BIF_DIRECT => call_bif_direct(p, mf, atoms, ar, pos, s),
        MachOp::CallFunc { func, .. } if *func == THUNK_APPLY_MFA_PACKED => {
            let packed = match const_before(mf, pos, p.ri.args[1]) {
                Some(k) => k,
                None => return Err(ERR_PACKED_MFA),
            };
            p.resolved = Some(((packed & 0xFFFF) as u32, ((packed >> 16) & 0xFFFF) as u32, ((packed >> 32) & 0xFFFF) as u32));
            if tail_mfa_at(p, mf, pos) {
                // `TailMfa`: one `B_CALL_BIF` barrier on the X registers, then the return of
                // its result.
                let (m, f, n) = match p.resolved {
                    Some(x) => x,
                    None => (0, 0, 0),
                };
                let args = xreg_words(ar, n)?;
                let r0 = p.ri.rets[0] as u32;
                let ws = call_clobbers(p, ar, &[r0]);
                let roots = call_roots(p, mf, ar, pos, s);
                let b = push_step(p, StepKind::Barrier { op: B_CALL_BIF, imm: two(m as u64, f as u64), args, roots }, ws)?;
                link(p, first, *prev, b);
                *prev = b;
                let v = ar.intern(in_reg(r0));
                let e = push_end(p, SegEnd::Return { vals: one(v) })?;
                link(p, first, *prev, e);
                return Ok(Op::Done);
            }
            // The resolved code address: a clobber (no machine tree describes it).
            let cret = p.ri.cret as u32;
            let mut ws = Vec::new();
            ws.push(Write { loc: Loc::Reg(cret), val: NONE });
            let rest = call_clobbers(p, ar, &[]);
            let mut i = 0;
            while i < rest.len() {
                ws.push(rest[i].clone());
                i += 1;
            }
            Ok(Op::Step(StepKind::Float, ws))
        }
        MachOp::CallInd { .. } => {
            let (m, f, n) = match p.resolved {
                Some(x) => x,
                None => return Err(ERR_CALLIND_UNRESOLVED),
            };
            let args = xreg_words(ar, n)?;
            let r0 = p.ri.rets[0] as u32;
            let ws = call_clobbers(p, ar, &[r0]);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: B_CALL_BIF, imm: two(m as u64, f as u64), args, roots }, ws))
        }
        MachOp::CallFunc { func, .. } if *func >= 0xFFFF_FF00 => Err(ERR_NATIVE_THUNK),
        // T7.
        MachOp::CallFunc { func, .. } => {
            if (*func as usize) >= sigs.len() {
                return Err(ERR_CALLEE_UNKNOWN);
            }
            let (np, nr) = sigs[*func as usize];
            let args = arg_words(p, ar, np, s)?;
            let rets = ret_regs(p, nr)?;
            let ws = call_clobbers(p, ar, &rets);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: B_CALL_DIRECT, imm: one(*func as u64), args, roots }, ws))
        }
        // T4.
        MachOp::Jmp { label } => {
            let at = label_at(p, *label);
            if at == NOPOS {
                return Err(ERR_MISSING_LABEL);
            }
            if cut_label(p, *label) {
                let e = push_end(p, SegEnd::Edge { block: *label, args: Vec::new() })?;
                link(p, first, *prev, e);
                return Ok(Op::Done);
            }
            Ok(Op::Goto(at))
        }
        MachOp::Jcc { cond, label } => jcc(p, mf, ar, pos, s, *cond, *label, on_path, first, prev, sub),
        // T10.
        MachOp::Ret => {
            let vals = ret_words(p, ar, mf.nrets, s)?;
            let e = push_end(p, SegEnd::Return { vals })?;
            link(p, first, *prev, e);
            Ok(Op::Done)
        }
        MachOp::TailJmpFunc { func } => {
            if (*func as usize) >= sigs.len() {
                return Err(ERR_CALLEE_UNKNOWN);
            }
            let np = sigs[*func as usize].0;
            let args = arg_words(p, ar, np, s)?;
            let e = push_end(p, SegEnd::TailCall { callee: Callee::Direct(*func), imm: Vec::new(), args })?;
            link(p, first, *prev, e);
            Ok(Op::Done)
        }
        MachOp::Trap => {
            let e = push_end(p, SegEnd::Unreachable)?;
            link(p, first, *prev, e);
            Ok(Op::Done)
        }
        // T9.
        MachOp::CallRt { sym: RtSym::Raise, .. } => {
            // C ABI (ctx, class, reason): the exception leaves the function.
            let class = ar.intern(in_reg(p.ri.args[1] as u32));
            let reason = ar.intern(in_reg(p.ri.args[2] as u32));
            let e = push_end(p, SegEnd::Raise { class, reason })?;
            link(p, first, *prev, e);
            Ok(Op::Done)
        }
        MachOp::CallRt { sym: RtSym::Send, .. } => {
            // `beamrt_send(ctx, pid, msg, move_unique)`: the result (the message) in `cret`.
            let pid = reg(p, ar, p.ri.args[1], s);
            let msg = reg(p, ar, p.ri.args[2], s);
            let cret = p.ri.cret as u32;
            let ws = call_clobbers(p, ar, &[cret]);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: B_SEND, imm: Vec::new(), args: two(pid, msg), roots }, ws))
        }
        // T13: `beamrt_bif_cmp(ctx, a, b, exact)`: `cret`'s sign is the term order of `a` and
        // `b` (`exact`: `=:=`); no collection, no heap write (R-RT-BifCmp). One `Float` step:
        // `cret` the comparison in the current memory (`TermCmp`, no epoch boundary), the other
        // caller-saved registers and the flags clobbered.
        MachOp::CallRt { sym: RtSym::BifCmp, .. } => {
            let exact = match const_before(mf, pos, p.ri.args[3]) {
                Some(0) => 0,
                Some(1) => 1,
                _ => return Err(ERR_BIFCMP_EXACT),
            };
            let a = reg(p, ar, p.ri.args[1], s);
            let b = reg(p, ar, p.ri.args[2], s);
            let cret = p.ri.cret as u32;
            let mut ws = call_clobbers(p, ar, &[cret]);
            ws[0].val = ar.intern(term_cmp_seg(exact, a, b));
            Ok(Op::Step(StepKind::Float, ws))
        }
        MachOp::CallRt { .. } => Err(ERR_CALLRT),
        _ => Err(ERR_OP),
    }
}

fn float_un(p: &Prod, ar: &mut Arena, code: u32, dst: u8, src: u8, s: i64) -> Result<Op, u16> {
    let a = reg(p, ar, src, s);
    let r = ar.intern(Node::Opaque(code, a, NONE));
    Ok(Op::Step(StepKind::Float, one(reg_write(p, dst, r)?)))
}

/// `call_direct` (T8): key in `args[1]` (a constant), operands from `args[2]`, result in `cret`.
fn call_bif_direct(p: &Prod, mf: &PhysMachFunction, atoms: &[String], ar: &mut Arena, pos: usize, s: i64) -> Result<Op, u16> {
    let key = match const_before(mf, pos, p.ri.args[1]) {
        Some(k) => k as u32,
        None => return Err(ERR_DIRECT_BIF_KEY),
    };
    let (m, f, n) = direct_bif_fun(atoms, key)?;
    if 2 + n as usize > p.ri.args.len() {
        return Err(ERR_ARGS_BEYOND_X);
    }
    let mut args = Vec::new();
    let mut j = 0;
    while j < n as usize {
        args.push(reg(p, ar, p.ri.args[2 + j], s));
        j += 1;
    }
    let cret = p.ri.cret as u32;
    let ws = call_clobbers(p, ar, &[cret]);
    let roots = call_roots(p, mf, ar, pos, s);
    Ok(Op::Step(StepKind::Barrier { op: B_CALL_BIF, imm: two(m as u64, f as u64), args, roots }, ws))
}

/// The direct-BIF key `key`'s `(module atom, function atom, arity)`: the module atom from the
/// key, and the first atom `f` and arity `n` that `abi_names::direct_bif::lookup` maps, with
/// that module, to the key's id (the `MFAS` entry `id`, found through the table lookup the Mach
/// side already uses rather than through its strings).
pub fn direct_bif_fun(atoms: &[String], key: u32) -> Result<(u32, u32, u8), u16> {
    let limit = crate::abi_names::direct_bif::MODULE_LIMIT;
    let m = key & (limit - 1);
    let id = key / limit;
    if (m as usize) >= atoms.len() {
        return Err(ERR_DIRECT_BIF_ID);
    }
    let mut f: u32 = NONE;
    let mut n: u8 = 0;
    let mut i = 0;
    while i < atoms.len() && f == NONE {
        let mut a = 0;
        while a <= crate::abi_names::direct_bif::MAX_ARITY && f == NONE {
            if let Some(x) = crate::abi_names::direct_bif::lookup(&atoms[m as usize], &atoms[i], a) {
                if x as u32 == id {
                    f = i as u32;
                    n = a as u8;
                }
            }
            a += 1;
        }
        i += 1;
    }
    if f == NONE {
        Err(ERR_DIRECT_BIF_ATOM)
    } else {
        Ok((m, f, n))
    }
}

/// Is the `Jcc cond` at `pos` an exception check left unfolded (a call's non-value result, a
/// resolver failure, a set `exc_class`)? Diagnostics only.
fn exc_check(p: &Prod, mf: &PhysMachFunction, pos: usize, cond: Cond) -> bool {
    if pos == 0 {
        return false;
    }
    let mut out = false;
    if let MachOp::CmpRI { a, imm } = mf.ops[pos - 1] {
        if cond == Cond::Eq {
            out = (imm as i64 as u64 == TERM_THE_NON_VALUE && (a == p.ri.rets[0] || a == p.ri.cret)) || (imm == 0 && a == p.ri.cret);
        } else if cond == Cond::Ne && imm == 0 && a == p.ri.s0 && pos > 1 {
            if let MachOp::Load { base, .. } = mf.ops[pos - 2] {
                out = base == p.ri.ctx;
            }
        }
    }
    out
}

/// `Jcc cond label` at `pos` (T4, T6, T11).
fn jcc(p: &mut Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64, cond: Cond, label: u32, on_path: &Vec<u32>, first: &mut u32, prev: &mut u32, sub: &mut Vec<Task>) -> Result<Op, u16> {
    if let Some(stub) = stub_at(p, mf, label) {
        // A collecting stub (`Yield`, `GcAlloc`) needs its safepoint's root set.
        if stub.collects && (stub.sp == NONE || stub.sp as usize >= mf.safepoints.len()) {
            return Err(ERR_GC_ROOTS);
        }
        // T6: one one-sided `Gc` (taken on every path: an over-approximation of the hot path
        // that skips it), then the code it jumps back to.
        let roots = if stub.sp == NONE {
            gc_roots(p, mf, ar, NONE, s)
        } else {
            let mut rs: Vec<Loc> = Vec::new();
            let mut i = 0;
            while i < stub.regs.len() {
                rs.push(Loc::Reg(stub.regs[i]));
                i += 1;
            }
            // The safepoint's own roots after the stub's registers, in their order: its
            // registers not already listed, and its frame slots (a slot root must reach the
            // `Gc` step, or the collection drops the word the code reloads after it).
            let more = gc_roots(p, mf, ar, stub.sp, s);
            let mut j = 0;
            while j < more.len() {
                let skip = match &more[j] {
                    Loc::Reg(r) => has_u32(&stub.regs, *r),
                    _ => false,
                };
                if !skip {
                    let mut dup = false;
                    let mut k = 0;
                    while k < rs.len() {
                        if rs[k] == more[j] {
                            dup = true;
                        }
                        k += 1;
                    }
                    if !dup {
                        rs.push(more[j].clone());
                    }
                }
                j += 1;
            }
            rs
        };
        let keep: Vec<u32> = if stub.sp == NONE { arg_regs(p) } else { stub.regs.clone() };
        push_rt_clobbers(p, first, prev, &keep)?;
        let room = heap_room(p, mf, pos, &stub);
        let g = push_step(p, StepKind::Gc { sp: stub.sp, roots, kept: Vec::new(), room }, Vec::new())?;
        link(p, first, *prev, g);
        *prev = g;
        if cut_label(p, stub.back) && stub.back != 0 {
            let e = push_end(p, SegEnd::Edge { block: stub.back, args: Vec::new() })?;
            link(p, first, *prev, e);
            return Ok(Op::Done);
        }
        let at = label_at(p, stub.back);
        if at == NOPOS {
            return Err(ERR_MISSING_LABEL);
        }
        return Ok(Op::Goto(at));
    }
    let tp = label_at(p, label);
    if tp == NOPOS {
        return Err(ERR_MISSING_LABEL);
    }
    // T11: a call's exception check, folded by the exact P_prop rule.
    let fold = pos > 0
        && cond == Cond::Eq
        && match &mf.ops[pos - 1] {
            MachOp::CmpRI { a, imm } => *a == p.ri.cret && p_prop(p, mf, pos, *imm as i64 as u64, label),
            _ => false,
        };
    if fold {
        return Ok(Op::Goto(pos + 1));
    }
    let exc = exc_check(p, mf, pos, cond);
    let f = ar.intern(in_flags());
    let c = ar.intern(Node::SetCC(cond_code(cond), f, f));
    let b = push_step(p, StepKind::Branch { cond: c, then_step: NONE, else_step: NONE }, Vec::new())?;
    if exc {
        p.exc_branches.push(b);
    }
    link(p, first, *prev, b);
    if cut_label(p, label) {
        let e = push_end(p, SegEnd::Edge { block: label, args: Vec::new() })?;
        if let StepKind::Branch { then_step, .. } = &mut p.steps[b as usize].kind {
            *then_step = e;
        }
    } else {
        sub.push(Task { pos: tp, sp: s, start: NOPOS, on_path: on_path.clone(), fix_step: b, fix_then: true });
    }
    sub.push(Task { pos: pos + 1, sp: s, start: NOPOS, on_path: on_path.clone(), fix_step: b, fix_then: false });
    Ok(Op::Done)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::{RegAllocSource, MachSafepoint};
    use crate::ssa::FuncId;
    use crate::witness::FuncRegAllocWitness;

    fn mf(ops: Vec<MachOp>, frame: u32, nrets: u32, safepoints: Vec<MachSafepoint>) -> PhysMachFunction {
        PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            nparams: 1,
            nrets,
            frame_size: frame,
            saved_csr_mask: 0,
            num_labels: 8,
            ops,
            jump_tables: Vec::new(),
            safepoints,
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: frame, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        }
    }

    fn kinds(s: &Segment) -> Vec<u8> {
        let mut out = Vec::new();
        for st in &s.steps {
            out.push(match st.kind {
                StepKind::Float => 0,
                StepKind::Stutter => 1,
                StepKind::Barrier { .. } => 2,
                StepKind::Gc { .. } => 3,
                StepKind::Branch { .. } => 4,
                StepKind::Join => 5,
                StepKind::End => 6,
            });
        }
        out
    }

    fn run(m: &PhysMachFunction) -> Result<SegOut, u16> {
        let mut ar = Arena::new();
        produce(&mut ar, m, Target::LinuxX86_64, 1, &[(0, 1)], &[])
    }

    /// `FrameEnter; call f; cmp rax, NV; je L1; FrameExit; ret; L1: <prop>`.
    fn call_then(prop: Vec<MachOp>) -> PhysMachFunction {
        let nv = TERM_THE_NON_VALUE;
        let mut ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::CallFunc { func: 0, safepoint: 0 },
            MachOp::CmpRI { a: 0, imm: nv as i32 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
        ];
        ops.extend(prop);
        mf(ops, 16, 1, Vec::new())
    }

    /// `cmp; jl L1; L2: mov rax, rdi; ret; L1: <args>; call beamrt_bif_cmp; cmp rax, 0; setcc; jmp L2`.
    fn bif_cmp_fn(exact: Option<u64>) -> PhysMachFunction {
        let ri = reg_info(Target::LinuxX86_64);
        let mut ops = alloc::vec![
            MachOp::CmpRR { a: 7, b: 6 },
            MachOp::Jcc { cond: Cond::Lt, label: 1 },
            MachOp::Label(2),
            MachOp::MovRR { dst: 0, src: 7 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRR { dst: ri.args[1], src: 7 },
            MachOp::MovRR { dst: ri.args[2], src: 6 },
        ];
        if let Some(x) = exact {
            ops.push(MachOp::MovRI { dst: ri.args[3], imm: x });
        }
        ops.push(MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 0 });
        ops.push(MachOp::CmpRI { a: 0, imm: 0 });
        ops.push(MachOp::SetCC { cond: Cond::Lt, dst: 10 });
        ops.push(MachOp::Jmp { label: 2 });
        mf(ops, 0, 1, Vec::new())
    }

    #[test]
    fn bif_cmp_is_one_float_step_with_the_comparison() {
        let mut ar = Arena::new();
        let out = produce(&mut ar, &bif_cmp_fn(Some(1)), Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
        let seg = &out.segs[0];
        // The call's step: `cret` the exact comparison of the two argument registers, flags and
        // the other caller-saved registers clobbered.
        let ri = reg_info(Target::LinuxX86_64);
        let mut found = false;
        for st in &seg.steps {
            for w in &st.writes {
                if w.loc == Loc::Reg(0) && w.val != NONE {
                    if let Node::Opaque(k, a, b) = ar.get(w.val) {
                        if k == crate::certcheck_mach::OPQ_TERM_CMP_SEG + 1 {
                            assert_eq!(st.kind, StepKind::Float);
                            assert!(st.writes.contains(&flags_none()));
                            // The C argument registers at the call (the walk resolves them).
                            assert_eq!(ar.get(a), crate::certcheck_mach::in_reg(ri.args[1] as u32));
                            assert_eq!(ar.get(b), crate::certcheck_mach::in_reg(ri.args[2] as u32));
                            found = true;
                        }
                    }
                }
            }
        }
        assert!(found);
        assert!(crate::opt_verify::seg::check_segment(&ar, seg));
        // `exact` not a known constant: refused.
        assert_eq!(run(&bif_cmp_fn(None)).err(), Some(ERR_BIFCMP_EXACT));
        assert_eq!(run(&bif_cmp_fn(Some(2))).err(), Some(ERR_BIFCMP_EXACT));
    }

    #[test]
    fn straight_ops_and_return() {
        let m = mf(alloc::vec![MachOp::MovRR { dst: 0, src: 7 }, MachOp::Ret], 0, 1, Vec::new());
        let out = run(&m).unwrap();
        assert_eq!(out.segs.len(), 1);
        assert_eq!(kinds(&out.segs[0]), alloc::vec![0, 6]);
        assert!(matches!(out.segs[0].ends[0].1, SegEnd::Return { .. }));
    }

    #[test]
    fn exact_propagation_block_folds_into_the_call() {
        let nv = TERM_THE_NON_VALUE;
        let exact = alloc::vec![MachOp::MovRI { dst: 0, imm: nv }, MachOp::FrameExit { frame: 16 }, MachOp::Ret];
        let out = run(&call_then(exact)).unwrap();
        // FrameEnter, barrier, the compare, FrameExit, end: no branch.
        assert_eq!(kinds(&out.segs[0]), alloc::vec![0, 2, 0, 0, 6]);
        // One extra instruction in the block: the check stays an explicit branch.
        let extra = alloc::vec![
            MachOp::MovRI { dst: 1, imm: 0 },
            MachOp::MovRI { dst: 0, imm: nv },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        let out2 = run(&call_then(extra)).unwrap();
        assert!(kinds(&out2.segs[0]).contains(&4));
        assert_eq!(out2.exc_branches[0].len(), 1);
        // A framed function with the frameless block (no `FrameExit`): not folded (the `Ret`
        // would leave with the frame still pushed).
        let frameless = alloc::vec![MachOp::MovRI { dst: 0, imm: nv }, MachOp::Ret];
        assert!(kinds(&run(&call_then(frameless)).unwrap().segs[0]).contains(&4));
        // Another frame size in the block: not folded either.
        let frame = alloc::vec![MachOp::MovRI { dst: 0, imm: nv }, MachOp::FrameExit { frame: 8 }, MachOp::Ret];
        assert!(kinds(&run(&call_then(frame)).unwrap().segs[0]).contains(&4));
    }

    /// `FrameEnter; cmp; ja L1; L2: mov rax, rdi; FrameExit; ret; L1: <stub>`.
    fn stub_fn(stub: Vec<MachOp>, sp: MachSafepoint) -> PhysMachFunction {
        let mut ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 1 },
            MachOp::Label(2),
            MachOp::MovRR { dst: 0, src: 7 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
        ];
        ops.extend(stub);
        mf(ops, 16, 1, alloc::vec![sp])
    }

    #[test]
    fn saved_and_restored_stub_is_one_gc() {
        use crate::abi::{GcRootKind, StackMapRoot};
        let csr = MachSafepoint {
            line: 0,
            roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::PhysReg, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 1 }],
        };
        let stub = |load_reg: u8| {
            alloc::vec![
                MachOp::Store { src: 7, base: 4, off: 0 },
                MachOp::MovRI { dst: 6, imm: 3 },
                MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
                MachOp::Load { dst: load_reg, base: 4, off: 0 },
                MachOp::Jmp { label: 2 },
            ]
        };
        let out = run(&stub_fn(stub(7), csr.clone())).unwrap();
        let k = kinds(&out.segs[0]);
        assert!(!k.contains(&4));
        let gc = out.segs[0].steps.iter().find(|s| matches!(s.kind, StepKind::Gc { .. })).unwrap();
        // Roots: the saved register, and rbp (CSR index 1).
        if let StepKind::Gc { roots, .. } = &gc.kind {
            assert_eq!(roots, &alloc::vec![Loc::Reg(7), Loc::Reg(5)]);
        }
        // The runtime call keeps only the stub's saved registers: an argument register it set up
        // (rsi) is clobbered before the `Gc`, the saved one (rdi) is not.
        let clobbers = |r: u32| out.segs[0].steps.iter().any(|s| s.writes.iter().any(|w| w.loc == Loc::Reg(r) && w.val == NONE));
        assert!(clobbers(6));
        assert!(!clobbers(7));
        // A restore into another register: not the stub pattern, an explicit branch.
        let out2 = run(&stub_fn(stub(1), csr)).unwrap();
        assert!(kinds(&out2.segs[0]).contains(&4));
        // A save with no restore (the stub would leave the slot changed): not a stub either.
        let unrestored = alloc::vec![
            MachOp::Store { src: 7, base: 4, off: 0 },
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Jmp { label: 2 },
        ];
        let csr0 = MachSafepoint { line: 0, roots: Vec::new() };
        let out3 = run(&stub_fn(unrestored, csr0)).unwrap();
        assert!(kinds(&out3.segs[0]).contains(&4));
    }

    /// A collecting stub (`GcAlloc`, `Yield`) without a valid safepoint is refused, not given
    /// the argument registers as roots; a stack-slot root below the stack pointer becomes
    /// `Reg(NONE)`, which `check_segment` refuses.
    #[test]
    fn collecting_calls_need_a_root_set() {
        use crate::abi::{GcRootKind, StackMapRoot};
        use crate::opt_verify::seg::check_segment;
        let none_sp = MachSafepoint { line: 0, roots: Vec::new() };
        let stub = |sym: RtSym, safepoint: u32| {
            alloc::vec![
                MachOp::MovRI { dst: 6, imm: 3 },
                MachOp::CallRt { sym, safepoint },
                MachOp::Jmp { label: 2 },
            ]
        };
        assert!(run(&stub_fn(stub(RtSym::GcAlloc, 0), none_sp.clone())).is_ok());
        assert_eq!(run(&stub_fn(stub(RtSym::GcAlloc, 7), none_sp.clone())).err(), Some(ERR_GC_ROOTS));
        assert_eq!(run(&stub_fn(stub(RtSym::Yield, NONE), none_sp.clone())).err(), Some(ERR_GC_ROOTS));
        // A direct collecting call without a safepoint, likewise.
        let direct = |safepoint: u32| mf(alloc::vec![MachOp::CallRt { sym: RtSym::Yield, safepoint }, MachOp::MovRR { dst: 0, src: 7 }, MachOp::Ret], 0, 1, alloc::vec![none_sp.clone()]);
        assert!(run(&direct(0)).is_ok());
        assert_eq!(run(&direct(NONE)).err(), Some(ERR_GC_ROOTS));
        // An ordinary call whose safepoint is out of range: its barrier roots are `[Reg(NONE)]`.
        let mut ar0 = Arena::new();
        let call = mf(alloc::vec![MachOp::FrameEnter { frame: 16 }, MachOp::CallFunc { func: 0, safepoint: 9 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret], 16, 1, alloc::vec![none_sp.clone()]);
        let out0 = produce(&mut ar0, &call, Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
        let bar = out0.segs[0].steps.iter().find(|s| matches!(s.kind, StepKind::Barrier { .. })).unwrap();
        if let StepKind::Barrier { roots, .. } = &bar.kind {
            assert_eq!(roots, &alloc::vec![Loc::Reg(NONE)]);
        }
        assert!(!check_segment(&ar0, &out0.segs[0]));
        // A negative stack slot root: produced as `Reg(NONE)`, refused by `check_segment`.
        let neg = MachSafepoint { line: 0, roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: -8 }] };
        let mut ar = Arena::new();
        let m = mf(alloc::vec![MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 }, MachOp::MovRR { dst: 0, src: 7 }, MachOp::Ret], 0, 1, alloc::vec![neg]);
        let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
        let gc = out.segs[0].steps.iter().find(|s| matches!(s.kind, StepKind::Gc { .. })).unwrap();
        if let StepKind::Gc { roots, .. } = &gc.kind {
            assert_eq!(roots, &alloc::vec![Loc::Reg(NONE)]);
        }
        assert!(!check_segment(&ar, &out.segs[0]));
    }

    /// A frame slot among a stub safepoint's roots is a root of the stub's one-sided `Gc` too
    /// (`gb_sets:merge/2`, P1/R3 2026-12-16): a value stored in the slot before the collection
    /// is the value reloaded after it on the target walk. The same segment with the slot left
    /// out of the `Gc` roots loses the word: the reload is a fresh word of the new epoch (a
    /// `Load` of it), not the stored value, so the walk no longer returns what the source does.
    #[test]
    fn stub_gc_keeps_frame_slot_roots() {
        use crate::abi::{GcRootKind, StackMapRoot};
        use crate::certcheck_mach::{next_event, reg_set, Cursor, Ev, MState};
        use crate::opt_verify::seg::check_segment;
        let slot_root = MachSafepoint { line: 0, roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 8 }] };
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::Store { src: 3, base: 4, off: 8 },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 1 },
            MachOp::Label(2),
            MachOp::Load { dst: 3, base: 4, off: 8 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Jmp { label: 2 },
        ];
        let mut ar = Arena::new();
        let out = produce(&mut ar, &mf(ops, 16, 1, alloc::vec![slot_root]), Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
        let seg = out.segs[0].clone();
        assert!(check_segment(&ar, &seg));
        let gi = seg.steps.iter().position(|s| matches!(s.kind, StepKind::Gc { .. })).expect("one Gc step");
        if let StepKind::Gc { roots, .. } = &seg.steps[gi].kind {
            assert!(roots.iter().any(|l| matches!(l, Loc::Mem { width: 8, .. })), "{roots:?}");
        }
        // The walk: the value in `r3` goes to the slot, through the collection, back to `rax`.
        let walk = |ar: &mut Arena, s: &Segment| -> Ev {
            let v = ar.val(0);
            let mut st = MState::new();
            reg_set(&mut st, 3, v);
            let mut cur = Cursor { step: 0, choice: 0 };
            let mut ev = Ev::Bad(0);
            for _ in 0..16 {
                ev = next_event(ar, s, &mut st, &[0, 0, 0, 0], &mut cur);
                if !matches!(ev, Ev::Gc { .. } | Ev::Branch { .. }) {
                    break;
                }
            }
            ev
        };
        let v = ar.val(0);
        match walk(&mut ar, &seg) {
            Ev::End { end: SegEnd::Return { vals }, .. } => assert_eq!(vals[0], v),
            other => panic!("walk: {other:?}"),
        }
        // Negative: the same `Gc` without its frame-slot roots.
        let mut cut = seg.clone();
        if let StepKind::Gc { roots, .. } = &mut cut.steps[gi].kind {
            let regs: Vec<Loc> = roots.iter().filter(|l| !matches!(l, Loc::Mem { .. })).cloned().collect();
            *roots = regs;
        }
        match walk(&mut ar, &cut) {
            Ev::End { end: SegEnd::Return { vals }, .. } => {
                assert_ne!(vals[0], v);
                assert!(matches!(ar.get(vals[0]), Node::Load(_, 1)), "{:?}", ar.get(vals[0]));
            }
            other => panic!("walk without the slot root: {other:?}"),
        }
    }

    #[test]
    fn stub_with_a_shared_restore_label() {
        // The OTP shape: `Store; MovRR rdi, ctx; MovRI rsi, n; GcAlloc; L28: Load; Jmp back`.
        let stub = alloc::vec![
            MachOp::Store { src: 0, base: 4, off: 0 },
            MachOp::MovRR { dst: 7, src: 15 },
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Label(5),
            MachOp::Load { dst: 0, base: 4, off: 0 },
            MachOp::Jmp { label: 2 },
        ];
        let sp = MachSafepoint { line: 0, roots: Vec::new() };
        let out = run(&stub_fn(stub, sp)).unwrap();
        assert!(!kinds(&out.segs[0]).contains(&4));
    }

    #[test]
    fn frameless_propagation_block_with_labels() {
        let nv = TERM_THE_NON_VALUE;
        let ops = alloc::vec![
            MachOp::CallRt { sym: RtSym::Send, safepoint: 0 },
            MachOp::CmpRI { a: 0, imm: nv as i32 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::Label(3),
            MachOp::MovRI { dst: 0, imm: nv },
            MachOp::Ret,
        ];
        let out = run(&mf(ops, 0, 1, Vec::new())).unwrap();
        assert_eq!(kinds(&out.segs[0]), alloc::vec![2, 0, 6]);
    }

    #[test]
    fn stub_into_a_shared_restore_tail() {
        // `L1: Store; MovRI; GcAlloc; Jmp L5` and `L5: Load; Jmp L2` (another stub's tail).
        let stub = alloc::vec![
            MachOp::Store { src: 0, base: 4, off: 0 },
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Jmp { label: 5 },
            MachOp::Label(5),
            MachOp::Load { dst: 0, base: 4, off: 0 },
            MachOp::Jmp { label: 2 },
        ];
        let sp = MachSafepoint { line: 0, roots: Vec::new() };
        let out = run(&stub_fn(stub, sp)).unwrap();
        assert!(!kinds(&out.segs[0]).contains(&4));
    }

    #[test]
    fn frame_steps_write_the_csr_slots() {
        // `saved_csr_mask` 0b011: rbx, rbp saved in the top two words of a 32-byte frame.
        let mut m = mf(alloc::vec![MachOp::FrameEnter { frame: 32 }, MachOp::FrameExit { frame: 32 }, MachOp::Ret], 32, 0, Vec::new());
        m.saved_csr_mask = 0b011;
        let mut ar = Arena::new();
        let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[], &[]).unwrap();
        let enter = &out.segs[0].steps[0];
        // Flags plus four frame words; the slots at SpEntry - 16 / - 8 hold rbx / rbp.
        assert_eq!(enter.writes.len(), 5);
        let rbx = ar.intern(in_reg(3));
        let rbp = ar.intern(in_reg(5));
        assert_eq!(enter.writes[3].val, rbx);
        assert_eq!(enter.writes[4].val, rbp);
        assert_eq!(enter.writes[1].val, NONE);
        let exit = &out.segs[0].steps[1];
        assert_eq!(exit.writes[1].loc, Loc::Reg(3));
        assert_eq!(exit.writes[2].loc, Loc::Reg(5));
    }

    fn heap_check_fn(words: u64) -> PhysMachFunction {
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::Lea { dst: 10, base: 13, off: 24 },
            MachOp::Load { dst: 11, base: 15, off: crate::abi::CTX_OFF_HEAP_LIMIT },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 1 },
            MachOp::Label(2),
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::Store { src: 7, base: 4, off: 0 },
            MachOp::MovRI { dst: 6, imm: words },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Load { dst: 7, base: 4, off: 0 },
            MachOp::Jmp { label: 2 },
        ];
        mf(ops, 16, 0, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }])
    }

    fn gc_room(out: &SegOut) -> Option<u32> {
        let mut r = None;
        for st in &out.segs[0].steps {
            if let StepKind::Gc { room, .. } = st.kind {
                r = Some(room);
            }
        }
        r
    }

    #[test]
    fn gc_alloc_stub_carries_the_heap_room() {
        // `lea t, [heap + 24]; cmp t, [ctx + HEAP_LIMIT]; ja stub` and `GcAlloc(3 words)`.
        assert_eq!(gc_room(&run(&heap_check_fn(3)).unwrap()), Some(24));
        // The stub asks for another size: no room known.
        assert_eq!(gc_room(&run(&heap_check_fn(2)).unwrap()), Some(0));
    }

    #[test]
    fn refusals() {
        let m = mf(alloc::vec![MachOp::Ret], 0, 0, Vec::new());
        let mut ar = Arena::new();
        assert!(matches!(produce(&mut ar, &m, Target::LinuxAArch64, 1, &[], &[]), Err(ERR_TARGET)));
        // A label met twice on one path.
        let lp = mf(alloc::vec![MachOp::Label(3), MachOp::MovRR { dst: 0, src: 7 }, MachOp::Jmp { label: 3 }], 0, 1, Vec::new());
        assert!(matches!(run(&lp), Err(ERR_INTERNAL_LOOP)));
        // An unknown runtime call.
        let rt = mf(alloc::vec![MachOp::CallRt { sym: RtSym::ApplyMfa, safepoint: 0 }, MachOp::Ret], 0, 0, Vec::new());
        assert!(matches!(run(&rt), Err(ERR_CALLRT)));
    }
}

/// The producer against a concrete machine (mutation-test coverage, RC 2026-12-16): random
/// straight-line and diamond-shaped T1 / T4 / T5 / T10 code is run on a concrete x86 register
/// file and word memory, and the produced segment is run from the same initial state by a
/// concrete reading of its nodes. A word the machine has not defined (a frame word
/// `FrameEnter` leaves, and whatever is computed from one) is `None` on both sides. Every
/// location the segment states must hold the machine's value, every register the machine
/// defines must be stated, every stored word too, and the returned words must be the
/// machine's return registers / `ctx.x_regs`. The segment's reading of `Opaque` nodes is the
/// producer's (`in_reg`, `in_mem`, ror); everything else is the `ssa_sym` node meaning.
#[cfg(test)]
mod concrete_tests {
    use super::*;
    use crate::mach::{RegAllocSource, ShiftOp};
    use crate::ssa::FuncId;
    use crate::ssa_sym::sym::shift_code;
    use crate::witness::FuncRegAllocWitness;
    use alloc::collections::BTreeMap as TMap; // test models only (check-aeneas-subset rule 4 is for non-test code)

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    type W = Option<u64>;
    /// A step's write read before the step: location, address, value, compared pair.
    type SegWrite = (Loc, u64, W, Option<(u64, u64)>);

    const SP0: u64 = 0x7fff_0000;
    const CTX0: u64 = 0x5000_0000;
    const RSP: u8 = 4;
    const RCTX: u8 = 15;
    /// Registers the generated code writes (never `sp` / `ctx`).
    const DSTS: [u8; 13] = [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13];

    fn mem0(a: u64) -> u64 {
        let mut z = a ^ 0x9E37_79B9_7F4A_7C15;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn cond_holds(c: Cond, a: u64, b: u64) -> bool {
        match c {
            Cond::Eq => a == b,
            Cond::Ne => a != b,
            Cond::Lt => (a as i64) < (b as i64),
            Cond::Le => (a as i64) <= (b as i64),
            Cond::Gt => (a as i64) > (b as i64),
            Cond::Ge => (a as i64) >= (b as i64),
            Cond::Ult => a < b,
            Cond::Ule => a <= b,
            Cond::Ugt => a > b,
            Cond::Uge => a >= b,
            _ => panic!("cond {c:?}"),
        }
    }

    fn cond_of_code(c: u8) -> Cond {
        [Cond::Eq, Cond::Ne, Cond::Lt, Cond::Le, Cond::Gt, Cond::Ge, Cond::Ult, Cond::Ule, Cond::Ugt, Cond::Uge][c as usize]
    }

    fn narrow(v: u64, size: u8) -> u64 {
        if size >= 8 {
            v
        } else {
            v & ((1u64 << (8 * size as u32)) - 1)
        }
    }

    fn lift2(a: W, b: W, f: fn(u64, u64) -> u64) -> W {
        Some(f(a?, b?))
    }

    /// The uninterpreted value ops (`Bswap`, `DivRem`, the float ops): one fixed function of the
    /// `Opaque` code and the operand words, the same in the machine and the segment, so a wrong
    /// code, operand or destination shows as a different word.
    fn is_value_opq(k: u32) -> bool {
        matches!(k, 0x0E00_0002 | 0x0E00_0003 | 0x0E00_0020 | 0x0E00_0021 | 0x0E00_0100..=0x0E00_0103 | 0x0E00_0200..=0x0E00_0203)
    }

    fn opq(k: u32, a: W, b: W) -> W {
        Some(mem0(k as u64 ^ a?.rotate_left(7) ^ b?.rotate_left(29).wrapping_mul(3)))
    }

    fn prim_desc(l: u32) -> u64 {
        mem0(0xDE5C_0000_0000 ^ l as u64)
    }

    /// The FP registers (`xmm0`..`xmm15`); `xmm15` is the scratch `fs1`.
    const FREGS: [u8; 16] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47];
    const FS1: u8 = 47;
    const S0: u8 = 10;
    const S1: u8 = 11;

    /// The concrete machine: registers, word memory (`mem0` where never written), the flags as
    /// the compared pair (`None`: no comparison of defined words known).
    struct Mach {
        r: [W; 64],
        mem: TMap<u64, W>,
        flags: Option<(u64, u64)>,
        stored: Vec<u64>,
    }

    impl Mach {
        fn rd(&self, a: W) -> W {
            let a = a?;
            match self.mem.get(&a) {
                Some(v) => *v,
                None => Some(mem0(a)),
            }
        }
    }

    fn saved_of(mask: u8) -> Vec<u8> {
        let mut out = Vec::new();
        for (k, &r) in X86_CSR.iter().enumerate() {
            if mask & (1 << k) != 0 {
                out.push(r);
            }
        }
        out
    }

    fn label_pc(ops: &[MachOp], l: u32) -> usize {
        ops.iter().position(|o| *o == MachOp::Label(l)).unwrap()
    }

    fn alu(m: &mut Mach, op: AluOp, dst: u8, b: W) {
        let a = m.r[dst as usize];
        let r = match op {
            AluOp::Add => lift2(a, b, u64::wrapping_add),
            AluOp::Sub => lift2(a, b, u64::wrapping_sub),
            AluOp::And => lift2(a, b, |x, y| x & y),
            AluOp::Or => lift2(a, b, |x, y| x | y),
            AluOp::Xor => lift2(a, b, |x, y| x ^ y),
            AluOp::Mul => lift2(a, b, u64::wrapping_mul),
        };
        m.flags = match op {
            AluOp::Sub => a.zip(b),
            AluOp::And | AluOp::Or | AluOp::Xor => r.map(|x| (x, 0)),
            _ => None,
        };
        m.r[dst as usize] = r;
    }

    /// Run `ops` from op 0 to its `Ret` or its `Jmp` to cut label 1 (that op's index); `None`
    /// when a branch depends on an undefined word.
    fn exec(ops: &[MachOp], mask: u8, m: &mut Mach) -> Option<usize> {
        let mut pc = 0;
        loop {
            match ops[pc] {
                MachOp::Label(_) => {}
                MachOp::MovRR { dst, src } => m.r[dst as usize] = m.r[src as usize],
                MachOp::MovRI { dst, imm } => m.r[dst as usize] = Some(imm),
                MachOp::Load { dst, base, off } => {
                    let a = m.r[base as usize].map(|b| b.wrapping_add(off as i64 as u64));
                    m.r[dst as usize] = m.rd(a);
                }
                MachOp::Store { src, base, off } => {
                    let a = m.r[base as usize].expect("generator: store address defined").wrapping_add(off as i64 as u64);
                    let v = m.r[src as usize];
                    m.mem.insert(a, v);
                    m.stored.push(a);
                }
                MachOp::Lea { dst, base, off } => m.r[dst as usize] = m.r[base as usize].map(|b| b.wrapping_add(off as i64 as u64)),
                MachOp::LoadIdx { dst, base, index, size } => {
                    let a = lift2(m.r[base as usize], m.r[index as usize], u64::wrapping_add);
                    m.r[dst as usize] = m.rd(a).map(|v| narrow(v, size));
                }
                MachOp::AluRR { op, dst, src } => {
                    let b = m.r[src as usize];
                    alu(m, op, dst, b);
                }
                MachOp::AluRI { op, dst, imm } => alu(m, op, dst, Some(imm as i64 as u64)),
                MachOp::MulOvf { dst, src } => {
                    m.r[dst as usize] = lift2(m.r[dst as usize], m.r[src as usize], u64::wrapping_mul);
                    m.flags = None;
                }
                MachOp::Shift { op, dst, amt } => {
                    let k = (amt % 64) as u32;
                    m.r[dst as usize] = m.r[dst as usize].map(|x| match op {
                        ShiftOp::Shl => x << k,
                        ShiftOp::Shr => x >> k,
                        ShiftOp::Sar => ((x as i64) >> k) as u64,
                    });
                    m.flags = None;
                }
                MachOp::RorRI { dst, amt } => {
                    m.r[dst as usize] = m.r[dst as usize].map(|x| x.rotate_right((amt % 64) as u32));
                    m.flags = None;
                }
                MachOp::Bswap { dst, wide } => m.r[dst as usize] = opq(0x0E00_0002 + wide as u32, m.r[dst as usize], Some(0)),
                MachOp::DivRem { rem } => {
                    // `s0` gets the quotient / remainder; the two words below `sp` (the pushed
                    // `rax` / `rdx`) and the flags are undefined.
                    m.r[S0 as usize] = opq(0x0E00_0020 + rem as u32, m.r[S0 as usize], m.r[S1 as usize]);
                    let sp = m.r[RSP as usize].unwrap();
                    m.mem.insert(sp.wrapping_sub(8), None);
                    m.mem.insert(sp.wrapping_sub(16), None);
                    m.flags = None;
                }
                MachOp::PrimDesc { dst, local } => m.r[dst as usize] = Some(prim_desc(local)),
                MachOp::FloatBin { op, dst, lhs, rhs } => m.r[dst as usize] = opq(0x0E00_0100 + op as u32, m.r[lhs as usize], m.r[rhs as usize]),
                MachOp::FloatSqrt { dst, src } => m.r[dst as usize] = opq(0x0E00_0200, m.r[src as usize], Some(0)),
                MachOp::FloatNeg { dst, src } => {
                    let v = opq(0x0E00_0201, m.r[src as usize], Some(0));
                    m.r[FS1 as usize] = None;
                    m.r[dst as usize] = v;
                }
                MachOp::IntToFloat { dst, src } => m.r[dst as usize] = opq(0x0E00_0202, m.r[src as usize], Some(0)),
                MachOp::FloatToInt { dst, src } => m.r[dst as usize] = opq(0x0E00_0203, m.r[src as usize], Some(0)),
                MachOp::FloatCmp { .. } => m.flags = None,
                MachOp::CmpRR { a, b } => m.flags = m.r[a as usize].zip(m.r[b as usize]),
                MachOp::CmpRI { a, imm } => m.flags = m.r[a as usize].map(|x| (x, imm as i64 as u64)),
                MachOp::SetCC { cond, dst } => m.r[dst as usize] = m.flags.map(|(a, b)| cond_holds(cond, a, b) as u64),
                MachOp::FrameEnter { frame } => {
                    let saved = saved_of(mask);
                    let f = frame as u64;
                    let sp = m.r[RSP as usize].unwrap().wrapping_sub(f);
                    m.r[RSP as usize] = Some(sp);
                    let n = saved.len() as u64;
                    let mut w = 0;
                    while w + 8 <= f {
                        // The saved CSRs in the frame's top words (ascending CSR slot order);
                        // the other words undefined.
                        let v = if w >= f - 8 * n { m.r[saved[((w - (f - 8 * n)) / 8) as usize] as usize] } else { None };
                        m.mem.insert(sp + w, v);
                        w += 8;
                    }
                    m.flags = None;
                }
                MachOp::FrameExit { frame } => {
                    let saved = saved_of(mask);
                    let f = frame as u64;
                    let sp = m.r[RSP as usize].unwrap();
                    let n = saved.len() as u64;
                    for (k, &r) in saved.iter().enumerate() {
                        m.r[r as usize] = m.rd(Some(sp + f - 8 * n + 8 * k as u64));
                    }
                    m.r[RSP as usize] = Some(sp + f);
                    m.flags = None;
                }
                MachOp::Jcc { cond, label } => {
                    let (a, b) = m.flags?;
                    if cond_holds(cond, a, b) {
                        pc = label_pc(ops, label);
                    }
                }
                MachOp::Jmp { label } => {
                    if label == 1 {
                        return Some(pc);
                    }
                    pc = label_pc(ops, label);
                }
                MachOp::Ret => return Some(pc),
                ref o => panic!("exec: {o:?}"),
            }
            pc += 1;
        }
    }

    /// The segment's state: registers and memory as stated (unstated: the initial machine's).
    struct SegSt {
        r: TMap<u32, W>,
        mem: TMap<u64, W>,
        flags: Option<(u64, u64)>,
        r0: [W; 64],
    }

    impl SegSt {
        fn reg(&self, r: u32) -> W {
            match self.r.get(&r) {
                Some(v) => *v,
                None => self.r0[r as usize],
            }
        }
        fn rd(&self, a: u64) -> W {
            match self.mem.get(&a) {
                Some(v) => *v,
                None => Some(mem0(a)),
            }
        }
    }

    fn ev(ar: &Arena, s: &SegSt, n: u32) -> W {
        match ar.get(n) {
            Node::Imm(k) => Some(k),
            Node::SpEntry => Some(SP0),
            Node::PrimDesc(l) => Some(prim_desc(l)),
            Node::Ctx => Some(CTX0),
            Node::Add(a, b) => lift2(ev(ar, s, a), ev(ar, s, b), u64::wrapping_add),
            Node::Sub(a, b) => lift2(ev(ar, s, a), ev(ar, s, b), u64::wrapping_sub),
            Node::And(a, b) => lift2(ev(ar, s, a), ev(ar, s, b), |x, y| x & y),
            Node::Or(a, b) => lift2(ev(ar, s, a), ev(ar, s, b), |x, y| x | y),
            Node::Xor(a, b) => lift2(ev(ar, s, a), ev(ar, s, b), |x, y| x ^ y),
            Node::Mul(a, b) => lift2(ev(ar, s, a), ev(ar, s, b), u64::wrapping_mul),
            Node::Shift(c, a, k) => {
                let x = ev(ar, s, a)?;
                let k = (k % 64) as u32;
                Some(if c == shift_code(ShiftOp::Shl) {
                    x << k
                } else if c == shift_code(ShiftOp::Shr) {
                    x >> k
                } else {
                    assert_eq!(c, shift_code(ShiftOp::Sar));
                    ((x as i64) >> k) as u64
                })
            }
            Node::SetCC(c, a, b) => {
                let fl = in_flags();
                let (x, y) = if ar.get(a) == fl && ar.get(b) == fl { s.flags? } else { (ev(ar, s, a)?, ev(ar, s, b)?) };
                Some(cond_holds(cond_of_code(c), x, y) as u64)
            }
            Node::Opaque(k, a, b) => {
                if k == 0x0E00_0001 {
                    Some(ev(ar, s, a)?.rotate_right((ev(ar, s, b)? % 64) as u32))
                } else if is_value_opq(k) {
                    opq(k, ev(ar, s, a), if b == NONE { Some(0) } else { ev(ar, s, b) })
                } else {
                    match crate::certcheck_mach::leaf(ar.get(n)) {
                        Some(crate::certcheck_mach::Leaf::Reg(r)) => s.reg(r),
                        Some(crate::certcheck_mach::Leaf::Mem(a, w)) => s.rd(ev(ar, s, a)?).map(|v| narrow(v, w)),
                        other => panic!("ev: opaque {k:#x} {other:?}"),
                    }
                }
            }
            other => panic!("ev: {other:?}"),
        }
    }

    /// Run segment `seg` to its end; the end and the state there (`None`: a branch on an
    /// undefined word).
    fn run_seg(ar: &Arena, seg: &Segment, mut s: SegSt) -> Option<(SegEnd, SegSt)> {
        let mut i = 0u32;
        let mut fuel = 0;
        loop {
            fuel += 1;
            assert!(fuel < 10_000, "segment loops");
            let st = &seg.steps[i as usize];
            match &st.kind {
                StepKind::Float | StepKind::Stutter => {
                    // Read every write's value and address before the step, then write.
                    let mut ws: Vec<SegWrite> = Vec::new();
                    for w in &st.writes {
                        let v = if w.val == NONE { None } else { ev(ar, &s, w.val) };
                        let a = match w.loc {
                            Loc::Mem { addr, width } => {
                                assert_eq!(width, 8);
                                ev(ar, &s, addr).expect("store address defined")
                            }
                            _ => 0,
                        };
                        let fl = if w.loc == Loc::Flags && w.val != NONE {
                            match ar.get(w.val) {
                                Node::Sub(a, b) => ev(ar, &s, a).zip(ev(ar, &s, b)),
                                _ => None,
                            }
                        } else {
                            None
                        };
                        ws.push((w.loc.clone(), a, v, fl));
                    }
                    for (loc, a, v, fl) in ws {
                        match loc {
                            Loc::Reg(r) => {
                                s.r.insert(r, v);
                            }
                            Loc::Mem { .. } => {
                                s.mem.insert(a, v);
                            }
                            Loc::Flags => s.flags = fl,
                        }
                    }
                    i = st.next;
                }
                StepKind::Branch { cond, then_step, else_step } => {
                    i = if ev(ar, &s, *cond)? != 0 { *then_step } else { *else_step };
                }
                StepKind::Join => i = st.next,
                StepKind::End => {
                    let e = seg.ends.iter().find(|(k, _)| *k == i).expect("end listed").1.clone();
                    return Some((e, s));
                }
                other => panic!("run_seg: {other:?}"),
            }
        }
    }

    fn pf(ops: Vec<MachOp>, frame: u32, mask: u8, nrets: u32) -> PhysMachFunction {
        PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            nparams: 1,
            nrets,
            frame_size: frame,
            saved_csr_mask: mask,
            num_labels: 64,
            ops,
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: frame, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        }
    }

    fn pick<T: Copy>(r: &mut Rng, xs: &[T]) -> T {
        xs[r.below(xs.len() as u64) as usize]
    }

    /// A word for an immediate or a register (small, edge and random values).
    fn word(r: &mut Rng) -> u64 {
        match r.below(4) {
            0 => pick(r, &[0, 1, 2, 7, 8, 63, 64, u64::MAX, 1 << 63, (1 << 63) - 1]),
            1 => r.below(32),
            2 => (r.below(64) as i64 - 32) as u64,
            _ => r.next(),
        }
    }

    /// One random straight-line op. Memory goes through `sp`, `ctx` or the heap register only
    /// (whose values the generated code never changes), so every address is defined.
    fn gen_op(r: &mut Rng, frame: i32) -> MachOp {
        let d = pick(r, &DSTS[..12]);
        let s = pick(r, &[0u8, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, RSP, RCTX]);
        let off = match r.below(3) {
            0 => 8 * (r.below(6) as i32) - frame.min(16),
            1 => 0x68 + 8 * r.below(4) as i32,
            _ => 8 * (r.below(5) as i32 - 2),
        };
        let base = pick(r, &[RSP, RCTX, 13]);
        let aop = pick(r, &[AluOp::Add, AluOp::Sub, AluOp::And, AluOp::Or, AluOp::Xor, AluOp::Mul]);
        let fd = pick(r, &FREGS[..14]);
        let fs = pick(r, &FREGS);
        match r.below(24) {
            16 => MachOp::Bswap { dst: d, wide: r.below(2) == 0 },
            17 => MachOp::DivRem { rem: r.below(2) == 0 },
            18 => MachOp::PrimDesc { dst: d, local: r.below(4) as u32 },
            19 => MachOp::FloatBin { op: pick(r, &[crate::mach::FloatBin::Add, crate::mach::FloatBin::Sub, crate::mach::FloatBin::Mul, crate::mach::FloatBin::Div]), dst: fd, lhs: fs, rhs: pick(r, &FREGS) },
            20 => match r.below(3) {
                0 => MachOp::FloatSqrt { dst: fd, src: fs },
                1 => MachOp::FloatNeg { dst: fd, src: fs },
                _ => MachOp::FloatCmp { a: fd, b: fs },
            },
            21 => MachOp::IntToFloat { dst: fd, src: s },
            22 => MachOp::FloatToInt { dst: d, src: fs },
            23 => MachOp::MovRR { dst: d, src: pick(r, &[S0, S1]) },
            0 => MachOp::MovRR { dst: d, src: s },
            1 => MachOp::MovRI { dst: d, imm: word(r) },
            2 => MachOp::Load { dst: d, base, off },
            3 => MachOp::Store { src: s, base, off },
            4 => MachOp::Lea { dst: d, base, off },
            5 => MachOp::AluRR { op: aop, dst: d, src: s },
            6 => MachOp::AluRI { op: if aop == AluOp::Mul { AluOp::Add } else { aop }, dst: d, imm: word(r) as i32 },
            7 => MachOp::Shift { op: pick(r, &[ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar]), dst: d, amt: r.below(70) as u8 },
            8 => MachOp::CmpRR { a: d, b: s },
            9 => MachOp::CmpRI { a: s, imm: word(r) as i32 },
            10 => MachOp::SetCC { cond: cond_of_code(r.below(10) as u8), dst: d },
            11 => MachOp::MulOvf { dst: d, src: s },
            12 => MachOp::RorRI { dst: d, amt: r.below(70) as u8 },
            13 => MachOp::LoadIdx { dst: d, base, index: pick(r, &[0u8, 1, 2, 6]), size: pick(r, &[1u8, 2, 4, 8]) },
            14 => MachOp::Lea { dst: d, base: s, off },
            _ => MachOp::MovRR { dst: d, src: pick(r, &[RSP, RCTX, 13]) },
        }
    }

    fn gen_run(r: &mut Rng, ops: &mut Vec<MachOp>, frame: i32, max: u64) {
        let n = r.below(max);
        for _ in 0..n {
            let o = gen_op(r, frame);
            ops.push(o);
        }
    }

    /// A random function: optional frame, straight runs, up to two diamonds, then `Ret` (or a
    /// `Jmp` to cut label 1 whose segment is `Label 1; Ret`).
    fn gen_fn(r: &mut Rng) -> (Vec<MachOp>, u32, u8, u32, bool) {
        let framed = r.below(2) == 0;
        let mask = if framed { r.below(8) as u8 } else { 0 };
        let frame: u32 = if framed { 8 * (mask.count_ones() + r.below(3) as u32) + 8 } else { 0 };
        let mut ops = Vec::new();
        if framed {
            ops.push(MachOp::FrameEnter { frame });
        }
        let mut next_label = 2;
        gen_run(r, &mut ops, frame as i32, 5);
        for _ in 0..r.below(3) {
            let (a, b) = (pick(r, &DSTS), pick(r, &DSTS));
            if r.below(2) == 0 {
                ops.push(MachOp::CmpRR { a, b });
            } else {
                ops.push(MachOp::CmpRI { a, imm: word(r) as i32 });
            }
            let lt = next_label;
            let lj = next_label + 1;
            next_label += 2;
            ops.push(MachOp::Jcc { cond: cond_of_code(r.below(10) as u8), label: lt });
            gen_run(r, &mut ops, frame as i32, 4);
            ops.push(MachOp::Jmp { label: lj });
            ops.push(MachOp::Label(lt));
            gen_run(r, &mut ops, frame as i32, 4);
            ops.push(MachOp::Label(lj));
            gen_run(r, &mut ops, frame as i32, 3);
        }
        if framed {
            ops.push(MachOp::FrameExit { frame });
            gen_run(r, &mut ops, 0, 3);
        }
        let nrets = 1 + r.below(8) as u32;
        let edge = r.below(4) == 0;
        if edge {
            ops.push(MachOp::Jmp { label: 1 });
            ops.push(MachOp::Label(1));
        }
        ops.push(MachOp::Ret);
        (ops, frame, mask, nrets, edge)
    }

    #[test]
    fn segments_agree_with_the_concrete_machine() {
        let mut rng = Rng(0x5EC_9D0D);
        let ri = reg_info(Target::LinuxX86_64);
        let mut checked = 0usize;
        let mut defined = 0usize;
        for case in 0..4000 {
            let (ops, frame, mask, nrets, edge) = gen_fn(&mut rng);
            let m = pf(ops.clone(), frame, mask, nrets);
            let mut ar = Arena::new();
            let nblocks = if edge { 2 } else { 1 };
            let out = produce(&mut ar, &m, Target::LinuxX86_64, nblocks, &[(1, 1)], &[]).unwrap_or_else(|e| panic!("case {case}: refused {e} {ops:?}"));
            assert!(!ar.overflow);
            assert_eq!(out.segs.len(), nblocks);
            assert_eq!(out.cut_labels, if edge { alloc::vec![0, 1] } else { alloc::vec![0] });
            let mut r0: [W; 64] = [None; 64];
            for x in r0.iter_mut() {
                *x = Some(word(&mut rng));
            }
            r0[RSP as usize] = Some(SP0);
            r0[RCTX as usize] = Some(CTX0);
            let mut mach = Mach { r: r0, mem: TMap::new(), flags: None, stored: Vec::new() };
            let what = alloc::format!("case {case}: {ops:?}");
            let fresh = || SegSt { r: TMap::new(), mem: TMap::new(), flags: None, r0 };
            let end_pc = match exec(&ops, mask, &mut mach) {
                Some(pc) => pc,
                None => {
                    // A branch on an undefined word: the segment cannot decide it either.
                    assert!(run_seg(&ar, &out.segs[0], fresh()).is_none(), "{what}");
                    continue;
                }
            };
            let (end, s) = run_seg(&ar, &out.segs[0], fresh()).unwrap_or_else(|| panic!("{what}: segment branch undecided"));
            // Every register: the machine's value, stated exactly when the machine defines it.
            for &reg in DSTS.iter().chain([14u8].iter()).chain(FREGS.iter()) {
                assert_eq!(s.reg(reg as u32), mach.r[reg as usize], "{what}: register {reg}");
                checked += 1;
                defined += mach.r[reg as usize].is_some() as usize;
            }
            // Memory: every stated word is the machine's, every word the machine wrote too.
            for (a, v) in &s.mem {
                if v.is_some() {
                    assert_eq!(*v, mach.rd(Some(*a)), "{what}: memory {a:#x}");
                }
            }
            for a in &mach.stored {
                assert_eq!(s.rd(*a), mach.rd(Some(*a)), "{what}: stored word {a:#x}");
            }
            match end {
                SegEnd::Return { vals } => {
                    assert!(!edge, "{what}");
                    assert!(matches!(ops[end_pc], MachOp::Ret));
                    assert_eq!(vals.len(), nrets as usize, "{what}");
                    for (i, v) in vals.iter().enumerate() {
                        let want = if i < ri.rets.len() { mach.r[ri.rets[i] as usize] } else { mach.rd(Some(CTX0 + 0x68 + 8 * (i - ri.rets.len()) as u64)) };
                        assert_eq!(ev(&ar, &s, *v), want, "{what}: returned word {i}");
                    }
                }
                SegEnd::Edge { block, args } => {
                    assert!(edge, "{what}");
                    assert!(matches!(ops[end_pc], MachOp::Jmp { label: 1 }));
                    assert_eq!(block, 1);
                    assert!(args.is_empty());
                    // The cut label's own segment: its `Ret`.
                    let (e1, _) = run_seg(&ar, &out.segs[1], fresh()).unwrap();
                    assert!(matches!(e1, SegEnd::Return { .. }), "{what}");
                }
                other => panic!("{what}: end {other:?}"),
            }
            // `RorRI`'s `Opaque` is no `MachTree` node: such a segment is refused (fail-closed).
            let ror = ops.iter().any(|o| matches!(o, MachOp::RorRI { .. }));
            if ror {
                assert!(!crate::opt_verify::seg::check_segment(&ar, &out.segs[0]), "{what}");
            } else if !ops.iter().any(|o| matches!(o, MachOp::Bswap { .. } | MachOp::DivRem { .. } | MachOp::PrimDesc { .. } | MachOp::FloatBin { .. } | MachOp::FloatSqrt { .. } | MachOp::FloatNeg { .. } | MachOp::IntToFloat { .. } | MachOp::FloatToInt { .. } | MachOp::FloatCmp { .. })) {
                assert!(crate::opt_verify::seg::check_segment(&ar, &out.segs[0]), "{what}");
            }
        }
        assert!(checked > 30_000 && defined > checked / 2, "{checked} {defined}");
    }

    /// Falling through into a cut label ends the segment there with the edge to that block
    /// (the next block's code is its own segment, never inlined into this one).
    #[test]
    fn fallthrough_into_a_cut_label_ends_the_segment() {
        let ops = alloc::vec![MachOp::MovRI { dst: 0, imm: 5 }, MachOp::Label(1), MachOp::MovRI { dst: 0, imm: 7 }, MachOp::Ret];
        let m = pf(ops, 0, 0, 1);
        let mut ar = Arena::new();
        let out = produce(&mut ar, &m, Target::LinuxX86_64, 2, &[(1, 1)], &[]).unwrap();
        assert_eq!(out.cut_labels, alloc::vec![0, 1]);
        let mut r0: [W; 64] = [Some(0); 64];
        r0[RSP as usize] = Some(SP0);
        r0[RCTX as usize] = Some(CTX0);
        let fresh = || SegSt { r: TMap::new(), mem: TMap::new(), flags: None, r0 };
        let (e0, s0) = run_seg(&ar, &out.segs[0], fresh()).unwrap();
        assert!(matches!(e0, SegEnd::Edge { block: 1, .. }), "{e0:?}");
        assert_eq!(s0.reg(0), Some(5));
        let (e1, s1) = run_seg(&ar, &out.segs[1], fresh()).unwrap();
        assert!(matches!(e1, SegEnd::Return { .. }), "{e1:?}");
        assert_eq!(s1.reg(0), Some(7));
    }

    /// A cut block inside a frame: its segment starts with `sp` at `SpEntry - frame` (the frame
    /// the entry block set up), so its frame-slot reads and writes, its `FrameExit` and its
    /// returns agree with the machine run from that label with `rsp = SP0 - frame`.
    #[test]
    fn cut_blocks_inside_a_frame_agree_with_the_concrete_machine() {
        let mut rng = Rng(0xF2A3_E0B1);
        let ri = reg_info(Target::LinuxX86_64);
        let mut checked = 0usize;
        for case in 0..1500 {
            let frame: u32 = 8 * (1 + rng.below(4) as u32);
            let mut body = Vec::new();
            gen_run(&mut rng, &mut body, frame as i32, 6);
            let mut tail = body.clone();
            tail.push(MachOp::FrameExit { frame });
            tail.push(MachOp::Ret);
            let mut ops = alloc::vec![MachOp::FrameEnter { frame }, MachOp::Jmp { label: 1 }, MachOp::Label(1)];
            ops.extend(tail.iter().cloned());
            let nrets = 1 + rng.below(8) as u32;
            let m = pf(ops.clone(), frame, 0, nrets);
            let mut ar = Arena::new();
            let out = produce(&mut ar, &m, Target::LinuxX86_64, 2, &[(1, 1)], &[]).unwrap_or_else(|e| panic!("case {case}: refused {e} {ops:?}"));
            assert_eq!(out.cut_labels, alloc::vec![0, 1]);
            let mut r0: [W; 64] = [None; 64];
            for x in r0.iter_mut() {
                *x = Some(word(&mut rng));
            }
            r0[RSP as usize] = Some(SP0);
            r0[RCTX as usize] = Some(CTX0);
            let mut mr = r0;
            mr[RSP as usize] = Some(SP0 - frame as u64);
            let mut mach = Mach { r: mr, mem: TMap::new(), flags: None, stored: Vec::new() };
            let what = alloc::format!("case {case}: frame {frame} {tail:?}");
            if exec(&tail, 0, &mut mach).is_none() {
                continue;
            }
            let (end, s) = run_seg(&ar, &out.segs[1], SegSt { r: TMap::new(), mem: TMap::new(), flags: None, r0 }).unwrap_or_else(|| panic!("{what}: undecided"));
            for &reg in DSTS.iter().chain([14u8].iter()).chain(FREGS.iter()) {
                assert_eq!(s.reg(reg as u32), mach.r[reg as usize], "{what}: register {reg}");
                checked += 1;
            }
            for (a, v) in &s.mem {
                if v.is_some() {
                    assert_eq!(*v, mach.rd(Some(*a)), "{what}: memory {a:#x}");
                }
            }
            for a in &mach.stored {
                assert_eq!(s.rd(*a), mach.rd(Some(*a)), "{what}: stored word {a:#x}");
            }
            match end {
                SegEnd::Return { vals } => {
                    for (i, v) in vals.iter().enumerate() {
                        let want = if i < ri.rets.len() { mach.r[ri.rets[i] as usize] } else { mach.rd(Some(CTX0 + 0x68 + 8 * (i - ri.rets.len()) as u64)) };
                        assert_eq!(ev(&ar, &s, *v), want, "{what}: returned word {i}");
                    }
                }
                other => panic!("{what}: end {other:?}"),
            }
        }
        assert!(checked > 10_000, "{checked}");
    }

    /// `sp` / `ctx` are never written (only through `FrameEnter` / `FrameExit`): refused.
    #[test]
    fn writes_of_sp_and_ctx_are_refused() {
        let run1 = |o: MachOp| {
            let mut ar = Arena::new();
            produce(&mut ar, &pf(alloc::vec![o, MachOp::Ret], 0, 0, 1), Target::LinuxX86_64, 1, &[(1, 1)], &[]).err()
        };
        for d in [RSP, RCTX] {
            assert_eq!(run1(MachOp::MovRR { dst: d, src: 0 }), Some(ERR_WRITE_SP_CTX));
            assert_eq!(run1(MachOp::MovRI { dst: d, imm: 0 }), Some(ERR_WRITE_SP_CTX));
            assert_eq!(run1(MachOp::Load { dst: d, base: 0, off: 0 }), Some(ERR_WRITE_SP_CTX));
            assert_eq!(run1(MachOp::Lea { dst: d, base: 0, off: 0 }), Some(ERR_WRITE_SP_CTX));
            assert_eq!(run1(MachOp::AluRR { op: AluOp::Add, dst: d, src: 0 }), Some(ERR_WRITE_SP_CTX));
            assert_eq!(run1(MachOp::SetCC { cond: Cond::Eq, dst: d }), Some(ERR_WRITE_SP_CTX));
        }
        assert_eq!(run1(MachOp::AluRI { op: AluOp::Sub, dst: RSP, imm: 8 }), Some(ERR_SP_ARITH));
        assert_eq!(run1(MachOp::AluRI { op: AluOp::Add, dst: RCTX, imm: 8 }), Some(ERR_WRITE_SP_CTX));
        assert_eq!(run1(MachOp::MovRR { dst: 13, src: 0 }), None);
        let mut ar = Arena::new();
        let m = pf(alloc::vec![MachOp::Ret], 0, 0, 1);
        assert_eq!(produce(&mut ar, &m, Target::LinuxAArch64, 1, &[(1, 1)], &[]).err(), Some(ERR_TARGET));
        assert_eq!(produce(&mut ar, &m, Target::LinuxX86_64, 0, &[(1, 1)], &[]).err(), Some(ERR_NO_BLOCKS));
    }
}

/// The producer's call, runtime and stub patterns (T6–T11) against hand-stated segments
/// (mutation-test coverage, RC 2026-12-16): each pattern's exact barrier, writes and roots, and
/// each near miss of a folded pattern (stub, propagation block, `TailMfa`, constant operand)
/// left unfolded or refused.
#[cfg(test)]
mod pattern_tests {
    use super::*;
    use crate::abi::{GcRootKind, StackMapRoot};
    use crate::mach::{MachSafepoint, RegAllocSource};
    use crate::ssa::FuncId;
    use crate::witness::FuncRegAllocWitness;
    use alloc::string::ToString;

    const NV: u64 = TERM_THE_NON_VALUE;
    const APPLY: u32 = u32::MAX - 3;
    const BIFD: u32 = u32::MAX - 4;

    fn pf(ops: Vec<MachOp>, frame: u32, mask: u8, nrets: u32, sps: Vec<MachSafepoint>) -> PhysMachFunction {
        PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            nparams: 1,
            nrets,
            frame_size: frame,
            saved_csr_mask: mask,
            num_labels: 32,
            ops,
            jump_tables: Vec::new(),
            safepoints: sps,
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: frame, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        }
    }

    fn go(ar: &mut Arena, m: &PhysMachFunction, sigs: &[(u32, u32)], atoms: &[String]) -> Result<SegOut, u16> {
        produce(ar, m, Target::LinuxX86_64, 1, sigs, atoms)
    }

    fn reg_root(i: i16) -> StackMapRoot {
        StackMapRoot { loc_kind: GcLocKind::PhysReg, root_kind: GcRootKind::TaggedTerm, reg_or_slot: i }
    }

    fn slot_root(i: i16) -> StackMapRoot {
        StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: i }
    }

    fn sp(roots: Vec<StackMapRoot>) -> MachSafepoint {
        MachSafepoint { line: 0, roots }
    }

    fn r(ar: &mut Arena, x: u32) -> u32 {
        ar.intern(crate::certcheck_mach::in_reg(x))
    }

    fn xr(ar: &mut Arena, i: u64) -> u32 {
        let c = ar.intern(Node::Ctx);
        let k = ar.imm(0x68 + 8 * i);
        let a = ar.add(c, k, false);
        ar.intern(crate::certcheck_mach::in_mem(a, 8))
    }

    fn spn(ar: &mut Arena, d: i64) -> u32 {
        let b = ar.intern(Node::SpEntry);
        if d == 0 {
            b
        } else {
            let k = ar.imm(d as u64);
            ar.add(b, k, false)
        }
    }

    fn wr(x: u32, v: u32) -> Write {
        Write { loc: Loc::Reg(x), val: v }
    }

    fn fl() -> Write {
        Write { loc: Loc::Flags, val: NONE }
    }

    /// The writes of a call returning in `rets`: those take the placeholder, every other
    /// caller-saved allocatable register (0, 1, 2, 6, 7, 8, 9) is clobbered, then the flags.
    fn clob(ar: &mut Arena, rets: &[u32]) -> Vec<Write> {
        let z = ar.imm(0);
        let mut ws: Vec<Write> = rets.iter().map(|&x| wr(x, z)).collect();
        for x in [0u32, 1, 2, 6, 7, 8, 9] {
            if !rets.contains(&x) {
                ws.push(wr(x, NONE));
            }
        }
        ws.push(fl());
        ws
    }

    fn has_branch(o: &SegOut) -> bool {
        o.segs[0].steps.iter().any(|s| matches!(s.kind, StepKind::Branch { .. }))
    }

    fn barrier(o: &SegOut) -> (u32, Vec<u64>, Vec<u32>, Vec<Loc>, Vec<Write>) {
        let st = o.segs[0].steps.iter().find(|s| matches!(s.kind, StepKind::Barrier { .. })).expect("a barrier");
        match &st.kind {
            StepKind::Barrier { op, imm, args, roots } => (*op, imm.clone(), args.clone(), roots.clone(), st.writes.clone()),
            _ => unreachable!(),
        }
    }

    fn gc_step(o: &SegOut) -> (u32, Vec<Loc>, u32, Vec<Write>) {
        let steps = &o.segs[0].steps;
        let k = steps.iter().position(|s| matches!(s.kind, StepKind::Gc { .. })).expect("a gc step");
        // The clobbering `Float` right before it.
        let before = steps.iter().find(|s| s.next == k as u32).expect("linked before").writes.clone();
        match &steps[k].kind {
            StepKind::Gc { sp, roots, kept, room } => {
                assert!(kept.is_empty());
                (*sp, roots.clone(), *room, before)
            }
            _ => unreachable!(),
        }
    }

    fn ret_of(o: &SegOut, c: usize) -> Option<Vec<u32>> {
        o.ends_of(c)
    }

    impl SegOut {
        fn ends_of(&self, c: usize) -> Option<Vec<u32>> {
            for (_, e) in &self.segs[c].ends {
                if let SegEnd::Return { vals } = e {
                    return Some(vals.clone());
                }
            }
            None
        }
    }

    #[test]
    fn err_names_are_distinct() {
        let mut seen: Vec<&str> = Vec::new();
        for c in 1..=21u16 {
            let n = err_name(c);
            if c != ERR_OP {
                assert_ne!(n, "op", "code {c}");
            }
            assert!(!n.is_empty() && !seen.contains(&n), "code {c}: {n}");
            seen.push(n);
        }
        assert_eq!(err_name(ERR_TARGET), "target");
        assert_eq!(err_name(ERR_CALLRT), "op:CallRt");
        assert_eq!(err_name(999), "op");
    }

    /// T7: the callee's parameters from the argument registers then `ctx.x_regs`, its returns'
    /// registers given the placeholder, the safepoint's roots (CSRs by index, frame slots).
    #[test]
    fn direct_call_barrier() {
        let sps = alloc::vec![sp(alloc::vec![reg_root(0), slot_root(8), reg_root(2), slot_root(0)]), sp(alloc::vec![reg_root(3)]), sp(alloc::vec![slot_root(-8), reg_root(-1)])];
        let call = |func: u32, safepoint: u32| pf(alloc::vec![MachOp::FrameEnter { frame: 16 }, MachOp::CallFunc { func, safepoint }, MachOp::FrameExit { frame: 16 }, MachOp::Ret], 16, 0, 1, sps.clone());
        let sigs = [(8u32, 2u32), (22, 6), (23, 1), (1, 7), (0, 0)];
        let mut ar = Arena::new();
        let o = go(&mut ar, &call(0, 0), &sigs, &[]).unwrap();
        let (op, imm, args, roots, ws) = barrier(&o);
        assert_eq!(op, B_CALL_DIRECT);
        assert_eq!(imm, alloc::vec![0]);
        let mut want = Vec::new();
        for x in [7u32, 6, 2, 1, 8, 9] {
            want.push(r(&mut ar, x));
        }
        want.push(xr(&mut ar, 0));
        want.push(xr(&mut ar, 1));
        assert_eq!(args, want);
        let s8 = spn(&mut ar, -8);
        let s16 = spn(&mut ar, -16);
        assert_eq!(roots, alloc::vec![Loc::Reg(3), Loc::Mem { addr: s8, width: 8 }, Loc::Reg(12), Loc::Mem { addr: s16, width: 8 }]);
        assert_eq!(ws, clob(&mut ar, &[0, 2]));
        assert!(crate::opt_verify::seg::check_segment(&ar, &o.segs[0]));
        // The most registers a call can pass and return; one past them is refused.
        let o1 = go(&mut ar, &call(1, 1), &sigs, &[]).unwrap();
        let (_, imm1, args1, roots1, ws1) = barrier(&o1);
        assert_eq!(imm1, alloc::vec![1]);
        assert_eq!(args1.len(), 22);
        assert_eq!(args1[21], xr(&mut ar, 15));
        // CSR index 3 is out of range (x86-64 has 3): refused through `Reg(NONE)`.
        assert_eq!(roots1, alloc::vec![Loc::Reg(NONE)]);
        assert_eq!(ws1, clob(&mut ar, &[0, 2, 1, 6, 7, 8]));
        assert_eq!(go(&mut ar, &call(2, 0), &sigs, &[]).err(), Some(ERR_ARGS_BEYOND_X));
        assert_eq!(go(&mut ar, &call(3, 0), &sigs, &[]).err(), Some(ERR_RETS_IN_CTX));
        // Negative slots and CSR indices: `Reg(NONE)`.
        let o2 = go(&mut ar, &call(4, 2), &sigs, &[]).unwrap();
        assert_eq!(barrier(&o2).3, alloc::vec![Loc::Reg(NONE), Loc::Reg(NONE)]);
        assert_eq!(barrier(&o2).2, Vec::<u32>::new());
        // No safepoint: no roots; a safepoint index out of range: `Reg(NONE)`.
        let o3 = go(&mut ar, &call(4, NONE), &sigs, &[]).unwrap();
        assert!(barrier(&o3).3.is_empty());
        let o4 = go(&mut ar, &call(4, 3), &sigs, &[]).unwrap();
        assert_eq!(barrier(&o4).3, alloc::vec![Loc::Reg(NONE)]);
        assert_eq!(go(&mut ar, &call(5, 0), &sigs, &[]).err(), Some(ERR_CALLEE_UNKNOWN));
        assert_eq!(go(&mut ar, &call(0xFFFF_FF00, 0), &sigs, &[]).err(), Some(ERR_NATIVE_THUNK));
        // Returns past the return registers: refused at the `Ret`.
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::Ret], 0, 0, 23, Vec::new()), &sigs, &[]).err(), Some(ERR_ARGS_BEYOND_X));
        let o5 = go(&mut ar, &pf(alloc::vec![MachOp::Ret], 0, 0, 22, Vec::new()), &sigs, &[]).unwrap();
        assert_eq!(ret_of(&o5, 0).unwrap()[21], xr(&mut ar, 15));
    }

    #[test]
    fn tail_call_and_exits() {
        let sigs = [(7u32, 1u32), (23, 1)];
        let mut ar = Arena::new();
        let o = go(&mut ar, &pf(alloc::vec![MachOp::TailJmpFunc { func: 0 }], 0, 0, 1, Vec::new()), &sigs, &[]).unwrap();
        let mut want = Vec::new();
        for x in [7u32, 6, 2, 1, 8, 9] {
            want.push(r(&mut ar, x));
        }
        want.push(xr(&mut ar, 0));
        assert_eq!(o.segs[0].ends, alloc::vec![(0, SegEnd::TailCall { callee: Callee::Direct(0), imm: Vec::new(), args: want })]);
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::TailJmpFunc { func: 1 }], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_ARGS_BEYOND_X));
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::TailJmpFunc { func: 2 }], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_CALLEE_UNKNOWN));
        let t = go(&mut ar, &pf(alloc::vec![MachOp::Trap], 0, 0, 1, Vec::new()), &sigs, &[]).unwrap();
        assert_eq!(t.segs[0].ends, alloc::vec![(0, SegEnd::Unreachable)]);
        let raise = go(&mut ar, &pf(alloc::vec![MachOp::CallRt { sym: RtSym::Raise, safepoint: NONE }], 0, 0, 1, Vec::new()), &sigs, &[]).unwrap();
        let (c, rs) = (r(&mut ar, 6), r(&mut ar, 2));
        assert_eq!(raise.segs[0].ends, alloc::vec![(0, SegEnd::Raise { class: c, reason: rs })]);
        // Falling off the end, a jump to a missing label, a label met twice on a path.
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::MovRI { dst: 0, imm: 1 }], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_FALLTHROUGH));
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::Jmp { label: 9 }], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_MISSING_LABEL));
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::Label(9), MachOp::Jmp { label: 9 }], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_INTERNAL_LOOP));
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::CmpRI { a: 0, imm: 0 }, MachOp::Jcc { cond: Cond::Eq, label: 9 }, MachOp::Ret], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_MISSING_LABEL));
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::TailJmpInd { reg: 0 }], 0, 0, 1, Vec::new()), &sigs, &[]).err(), Some(ERR_OP));
    }

    /// The `ApplyMfaPacked` resolver, the `CallInd` it resolves, and the `TailMfa` shape.
    #[test]
    fn apply_mfa_and_call_ind() {
        let packed = 5u64 | (6 << 16) | (3 << 32) | (0x77 << 48);
        let sps = alloc::vec![sp(alloc::vec![reg_root(1)])];
        let body = |pre: Vec<MachOp>| {
            let mut ops = alloc::vec![MachOp::FrameEnter { frame: 16 }, MachOp::MovRI { dst: 6, imm: packed }];
            ops.extend(pre);
            ops.extend(alloc::vec![MachOp::CallFunc { func: APPLY, safepoint: NONE }, MachOp::CallInd { reg: 0, safepoint: 0 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret]);
            pf(ops, 16, 0, 1, sps.clone())
        };
        let mut ar = Arena::new();
        let o = go(&mut ar, &body(Vec::new()), &[], &[]).unwrap();
        let (op, imm, args, roots, ws) = barrier(&o);
        assert_eq!((op, imm), (B_CALL_BIF, alloc::vec![5, 6]));
        let want: Vec<u32> = (0..3).map(|i| xr(&mut ar, i)).collect();
        assert_eq!(args, want);
        assert_eq!(roots, alloc::vec![Loc::Reg(5)]);
        assert_eq!(ws, clob(&mut ar, &[0]));
        // The resolver's step: the code address in `cret`, every caller-saved register clobbered.
        let res = &o.segs[0].steps[2];
        assert_eq!(res.kind, StepKind::Float);
        let mut want_ws = alloc::vec![wr(0, NONE)];
        want_ws.extend(clob(&mut ar, &[]));
        assert_eq!(res.writes, want_ws);
        // Anything that redefines the packed register between: refused.
        let kills = [
            MachOp::MovRR { dst: 6, src: 0 },
            MachOp::Load { dst: 6, base: 4, off: 0 },
            MachOp::Lea { dst: 6, base: 4, off: 0 },
            MachOp::AluRR { op: AluOp::Add, dst: 6, src: 0 },
            MachOp::AluRI { op: AluOp::Add, dst: 6, imm: 1 },
            MachOp::LeaSym { dst: 6, sym: SymRef::XRet },
        ];
        for k in kills {
            assert_eq!(go(&mut ar, &body(alloc::vec![k.clone()]), &[], &[]).err(), Some(ERR_PACKED_MFA), "{k:?}");
        }
        // A label, jump or call between: the constant is not in the same run.
        let bounds = [alloc::vec![MachOp::Label(9)], alloc::vec![MachOp::Jmp { label: 9 }, MachOp::Label(9)], alloc::vec![MachOp::CallFunc { func: 0, safepoint: NONE }]];
        for b in bounds {
            assert_eq!(go(&mut ar, &body(b.clone()), &[(0, 0)], &[]).err(), Some(ERR_PACKED_MFA), "{b:?}");
        }
        // Ops that leave it: fine.
        let ok = [MachOp::MovRI { dst: 7, imm: 1 }, MachOp::Store { src: 6, base: 4, off: 0 }, MachOp::MovRR { dst: 7, src: 6 }, MachOp::CmpRI { a: 6, imm: 0 }];
        for k in ok {
            assert!(go(&mut ar, &body(alloc::vec![k.clone()]), &[], &[]).is_ok(), "{k:?}");
        }
        // The latest constant wins.
        let o2 = go(&mut ar, &body(alloc::vec![MachOp::MovRI { dst: 6, imm: 9 | (1 << 32) }]), &[], &[]).unwrap();
        assert_eq!(barrier(&o2).1, alloc::vec![9, 0]);
        // An unresolved `CallInd`, a `CallInd` past the x registers.
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::CallInd { reg: 0, safepoint: NONE }, MachOp::Ret], 0, 0, 1, Vec::new()), &[], &[]).err(), Some(ERR_CALLIND_UNRESOLVED));
        let big = pf(alloc::vec![MachOp::MovRI { dst: 6, imm: 17 << 32 }, MachOp::CallFunc { func: APPLY, safepoint: NONE }, MachOp::CallInd { reg: 0, safepoint: NONE }, MachOp::Ret], 0, 0, 1, Vec::new());
        assert_eq!(go(&mut ar, &big, &[], &[]).err(), Some(ERR_ARGS_BEYOND_X));
        let max = pf(alloc::vec![MachOp::MovRI { dst: 6, imm: 16 << 32 }, MachOp::CallFunc { func: APPLY, safepoint: NONE }, MachOp::CallInd { reg: 0, safepoint: NONE }, MachOp::Ret], 0, 0, 1, Vec::new());
        assert_eq!(barrier(&go(&mut ar, &max, &[], &[]).unwrap()).2.len(), 16);
    }

    fn tail_mfa(cmp: MachOp, jcc_label: u32, exit: MachOp, tail: MachOp) -> PhysMachFunction {
        let packed = 5u64 | (6 << 16) | (2 << 32);
        pf(
            alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::MovRI { dst: 6, imm: packed },
                MachOp::CallFunc { func: APPLY, safepoint: 0 },
                cmp,
                MachOp::Jcc { cond: Cond::Eq, label: jcc_label },
                exit,
                tail,
                MachOp::Label(9),
                MachOp::MovRI { dst: 0, imm: NV },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
                MachOp::Label(10),
                MachOp::MovRI { dst: 0, imm: 0 },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
            ],
            16,
            0,
            1,
            alloc::vec![sp(alloc::vec![reg_root(2)])],
        )
    }

    #[test]
    fn tail_mfa_shape() {
        let mut ar = Arena::new();
        let good = tail_mfa(MachOp::CmpRI { a: 0, imm: 0 }, 9, MachOp::FrameExit { frame: 16 }, MachOp::TailJmpInd { reg: 0 });
        let o = go(&mut ar, &good, &[], &[]).unwrap();
        let (op, imm, args, roots, ws) = barrier(&o);
        assert_eq!((op, imm), (B_CALL_BIF, alloc::vec![5, 6]));
        let want: Vec<u32> = (0..2).map(|i| xr(&mut ar, i)).collect();
        assert_eq!(args, want);
        assert_eq!(roots, alloc::vec![Loc::Reg(12)]);
        assert_eq!(ws, clob(&mut ar, &[0]));
        let r0 = r(&mut ar, 0);
        assert_eq!(ret_of(&o, 0), Some(alloc::vec![r0]));
        assert!(!has_branch(&o));
        // Every near miss is not `TailMfa`: the walk goes on and meets the `TailJmpInd`.
        let misses = [
            tail_mfa(MachOp::CmpRI { a: 1, imm: 0 }, 9, MachOp::FrameExit { frame: 16 }, MachOp::TailJmpInd { reg: 0 }),
            tail_mfa(MachOp::CmpRI { a: 0, imm: 1 }, 9, MachOp::FrameExit { frame: 16 }, MachOp::TailJmpInd { reg: 0 }),
            tail_mfa(MachOp::CmpRI { a: 0, imm: 0 }, 10, MachOp::FrameExit { frame: 16 }, MachOp::TailJmpInd { reg: 0 }),
            tail_mfa(MachOp::CmpRI { a: 0, imm: 0 }, 9, MachOp::MovRI { dst: 1, imm: 0 }, MachOp::TailJmpInd { reg: 0 }),
            tail_mfa(MachOp::CmpRI { a: 0, imm: 0 }, 9, MachOp::FrameExit { frame: 16 }, MachOp::TailJmpInd { reg: 1 }),
            tail_mfa(MachOp::CmpRR { a: 0, b: 1 }, 9, MachOp::FrameExit { frame: 16 }, MachOp::TailJmpInd { reg: 0 }),
        ];
        for (i, m) in misses.iter().enumerate() {
            assert_eq!(go(&mut ar, m, &[], &[]).err(), Some(ERR_OP), "miss {i}");
        }
        // The shape is found by position from the call (here at 3, not 2): an op before the
        // call changes nothing.
        let mut later = good.clone();
        later.ops.insert(1, MachOp::MovRI { dst: 3, imm: 0 });
        let o2 = go(&mut ar, &later, &[], &[]).unwrap();
        assert!(!has_branch(&o2));
        assert_eq!(barrier(&o2).0, B_CALL_BIF);
        assert_eq!(ret_of(&o2, 0), Some(alloc::vec![r0]));
        let mut jne = good.clone();
        jne.ops[4] = MachOp::Jcc { cond: Cond::Ne, label: 9 };
        assert_eq!(go(&mut ar, &jne, &[], &[]).err(), Some(ERR_OP));
        let mut tj = good.clone();
        tj.ops[6] = MachOp::Ret;
        assert!(go(&mut ar, &tj, &[], &[]).is_ok());
        // The shape cut short at the end of the function: not `TailMfa` (and no read past it).
        let short = pf(alloc::vec![MachOp::MovRI { dst: 6, imm: 2 << 32 }, MachOp::CallFunc { func: APPLY, safepoint: NONE }, MachOp::CmpRI { a: 0, imm: 0 }, MachOp::Jcc { cond: Cond::Eq, label: 9 }, MachOp::FrameExit { frame: 16 }], 16, 0, 1, Vec::new());
        assert_eq!(go(&mut ar, &short, &[], &[]).err(), Some(ERR_MISSING_LABEL));
    }

    /// T11: a call's exception check folds exactly when the compared value is the call's
    /// exception result and the target is exactly the propagation block.
    #[test]
    fn propagation_fold() {
        let sigs = [(0u32, 1u32)];
        let mk = |call: Vec<MachOp>, k: i32, block: Vec<MachOp>, framed: bool| {
            let mut ops = Vec::new();
            if framed {
                ops.push(MachOp::FrameEnter { frame: 16 });
            }
            ops.extend(call);
            ops.push(MachOp::CmpRI { a: 0, imm: k });
            ops.push(MachOp::Jcc { cond: Cond::Eq, label: 9 });
            if framed {
                ops.push(MachOp::FrameExit { frame: 16 });
            }
            ops.push(MachOp::Ret);
            ops.push(MachOp::Label(9));
            ops.extend(block);
            pf(ops, if framed { 16 } else { 0 }, 0, 1, Vec::new())
        };
        let prop = |framed: bool| {
            let mut b = alloc::vec![MachOp::MovRI { dst: 0, imm: NV }];
            if framed {
                b.push(MachOp::FrameExit { frame: 16 });
            }
            b.push(MachOp::Ret);
            b
        };
        let direct = alloc::vec![MachOp::CallFunc { func: 0, safepoint: NONE }];
        let send = alloc::vec![MachOp::CallRt { sym: RtSym::Send, safepoint: NONE }];
        let apply = alloc::vec![MachOp::MovRI { dst: 6, imm: 0 }, MachOp::CallFunc { func: APPLY, safepoint: NONE }];
        let ind = alloc::vec![MachOp::MovRI { dst: 6, imm: 0 }, MachOp::CallFunc { func: APPLY, safepoint: NONE }, MachOp::CallInd { reg: 0, safepoint: NONE }];
        let nv = NV as i32;
        let mut ar = Arena::new();
        let mut folded = |m: PhysMachFunction| -> bool {
            let o = go(&mut ar, &m, &sigs, &[]).unwrap();
            !has_branch(&o)
        };
        for framed in [false, true] {
            assert!(folded(mk(direct.clone(), nv, prop(framed), framed)), "direct {framed}");
            assert!(folded(mk(send.clone(), nv, prop(framed), framed)), "send {framed}");
            assert!(folded(mk(apply.clone(), 0, prop(framed), framed)), "apply {framed}");
            assert!(folded(mk(ind.clone(), nv, prop(framed), framed)), "ind {framed}");
            // The wrong exception value for the call.
            assert!(!folded(mk(direct.clone(), 0, prop(framed), framed)));
            assert!(!folded(mk(send.clone(), 0, prop(framed), framed)));
            assert!(!folded(mk(apply.clone(), nv, prop(framed), framed)));
            assert!(!folded(mk(ind.clone(), 0, prop(framed), framed)));
            // Not right after a call.
            assert!(!folded(mk(alloc::vec![MachOp::MovRI { dst: 1, imm: 0 }], nv, prop(framed), framed)));
            assert!(!folded(mk(alloc::vec![MachOp::CallFunc { func: 0, safepoint: NONE }, MachOp::MovRI { dst: 1, imm: 0 }], nv, prop(framed), framed)));
            // The block: another value, register, an extra op, a missing or other frame exit.
            assert!(!folded(mk(direct.clone(), nv, alloc::vec![MachOp::MovRI { dst: 0, imm: 0 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret], framed)));
            assert!(!folded(mk(direct.clone(), nv, alloc::vec![MachOp::MovRI { dst: 1, imm: NV }, MachOp::FrameExit { frame: 16 }, MachOp::Ret], framed)));
            let mut extra = alloc::vec![MachOp::MovRI { dst: 1, imm: 0 }];
            extra.extend(prop(framed));
            assert!(!folded(mk(direct.clone(), nv, extra, framed)));
            assert!(!folded(mk(direct.clone(), nv, alloc::vec![MachOp::MovRI { dst: 0, imm: NV }, MachOp::FrameExit { frame: 8 }, MachOp::Ret], framed)));
            assert!(!folded(mk(direct.clone(), nv, alloc::vec![MachOp::MovRI { dst: 0, imm: NV }, MachOp::FrameExit { frame: 16 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret], framed)));
            assert!(!folded(mk(direct.clone(), nv, alloc::vec![MachOp::MovRI { dst: 0, imm: NV }, MachOp::MovRI { dst: 0, imm: NV }, MachOp::Ret], framed)));
            // A non-cut label inside the block is no instruction.
            let mut lab = alloc::vec![MachOp::Label(11)];
            lab.extend(prop(framed));
            assert!(folded(mk(direct.clone(), nv, lab, framed)));
        }
        // A framed function's block must exit the frame; a frameless one must not.
        assert!(!folded(mk(direct.clone(), nv, prop(false), true)));
        // A cut label inside the block: not the block.
        let mut ar2 = Arena::new();
        let mut m = mk(direct.clone(), nv, alloc::vec![MachOp::Label(1), MachOp::MovRI { dst: 0, imm: NV }, MachOp::Ret], false);
        m.ops.push(MachOp::Label(12));
        let o = produce(&mut ar2, &m, Target::LinuxX86_64, 2, &sigs, &[]).unwrap();
        assert!(has_branch(&o));
        // The `Ne` jump and a block at a missing label are no fold either.
        let mut ne = mk(direct.clone(), nv, prop(false), false);
        ne.ops[2] = MachOp::Jcc { cond: Cond::Ne, label: 9 };
        assert!(!folded(ne));
    }

    #[test]
    fn exception_check_diagnostics() {
        let sigs = [(0u32, 1u32)];
        let mut ar = Arena::new();
        let mut excs = |pre: Vec<MachOp>, cond: Cond| -> usize {
            let mut ops = pre;
            ops.push(MachOp::Jcc { cond, label: 9 });
            ops.push(MachOp::Ret);
            ops.push(MachOp::Label(9));
            ops.push(MachOp::Ret);
            let o = go(&mut ar, &pf(ops, 0, 0, 1, Vec::new()), &sigs, &[]).unwrap();
            assert!(has_branch(&o));
            o.exc_branches[0].len()
        };
        let nv = NV as i32;
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 0, imm: nv }], Cond::Eq), 1);
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 0, imm: 0 }], Cond::Eq), 1);
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 1, imm: 0 }], Cond::Eq), 0);
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 1, imm: nv }], Cond::Eq), 0);
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 0, imm: 1 }], Cond::Eq), 0);
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 0, imm: nv }], Cond::Ne), 0);
        assert_eq!(excs(alloc::vec![MachOp::Load { dst: 10, base: 15, off: 8 }, MachOp::CmpRI { a: 10, imm: 0 }], Cond::Ne), 1);
        assert_eq!(excs(alloc::vec![MachOp::Load { dst: 10, base: 4, off: 8 }, MachOp::CmpRI { a: 10, imm: 0 }], Cond::Ne), 0);
        assert_eq!(excs(alloc::vec![MachOp::Load { dst: 10, base: 15, off: 8 }, MachOp::CmpRI { a: 10, imm: 1 }], Cond::Ne), 0);
        assert_eq!(excs(alloc::vec![MachOp::Load { dst: 11, base: 15, off: 8 }, MachOp::CmpRI { a: 11, imm: 0 }], Cond::Ne), 0);
        assert_eq!(excs(alloc::vec![MachOp::CmpRI { a: 10, imm: 0 }], Cond::Ne), 0);
        assert_eq!(excs(alloc::vec![MachOp::CmpRR { a: 0, b: 1 }], Cond::Eq), 0);
    }

    /// T8 `call_bif_direct`: the key's module atom, the first atom the table maps to its id,
    /// operands from the third argument register on.
    #[test]
    fn direct_bif_call() {
        let atoms: Vec<String> = ["foo", "erlang", "length", "element", "length"].iter().map(|s| s.to_string()).collect();
        let limit = crate::abi_names::direct_bif::MODULE_LIMIT;
        assert_eq!(direct_bif_fun(&atoms, 13 * limit + 1), Ok((1, 2, 1)));
        assert_eq!(direct_bif_fun(&atoms, 35 * limit + 1), Ok((1, 3, 2)));
        assert_eq!(direct_bif_fun(&atoms, 36 * limit + 1), Err(ERR_DIRECT_BIF_ATOM));
        assert_eq!(direct_bif_fun(&atoms, 13 * limit), Err(ERR_DIRECT_BIF_ATOM));
        assert_eq!(direct_bif_fun(&atoms, 13 * limit + 5), Err(ERR_DIRECT_BIF_ID));
        assert_eq!(direct_bif_fun(&atoms, 13 * limit + 4), Err(ERR_DIRECT_BIF_ATOM));
        let mk = |key: Option<u64>| {
            let mut ops = Vec::new();
            if let Some(k) = key {
                ops.push(MachOp::MovRI { dst: 6, imm: k });
            }
            ops.push(MachOp::CallFunc { func: BIFD, safepoint: 0 });
            ops.push(MachOp::Ret);
            pf(ops, 0, 0, 1, alloc::vec![sp(alloc::vec![reg_root(0)])])
        };
        let mut ar = Arena::new();
        let o = go(&mut ar, &mk(Some((35 * limit + 1) as u64)), &[], &atoms).unwrap();
        let (op, imm, args, roots, ws) = barrier(&o);
        assert_eq!((op, imm), (B_CALL_BIF, alloc::vec![1, 3]));
        let want = alloc::vec![r(&mut ar, 2), r(&mut ar, 1)];
        assert_eq!(args, want);
        assert_eq!(roots, alloc::vec![Loc::Reg(3)]);
        assert_eq!(ws, clob(&mut ar, &[0]));
        assert_eq!(go(&mut ar, &mk(None), &[], &atoms).err(), Some(ERR_DIRECT_BIF_KEY));
        assert_eq!(go(&mut ar, &mk(Some((36 * limit + 1) as u64)), &[], &atoms).err(), Some(ERR_DIRECT_BIF_ATOM));
    }

    /// T9 `Send`, T13 `BifCmp`, and the runtime calls that collect.
    #[test]
    fn runtime_calls() {
        let sps = alloc::vec![sp(alloc::vec![reg_root(1), slot_root(0)])];
        let mut ar = Arena::new();
        let send = pf(alloc::vec![MachOp::CallRt { sym: RtSym::Send, safepoint: 0 }, MachOp::Ret], 0, 0, 1, sps.clone());
        let o = go(&mut ar, &send, &[], &[]).unwrap();
        let (op, imm, args, roots, ws) = barrier(&o);
        assert_eq!((op, imm), (B_SEND, Vec::new()));
        let want = alloc::vec![r(&mut ar, 6), r(&mut ar, 2)];
        assert_eq!(args, want);
        let s0 = spn(&mut ar, 0);
        assert_eq!(roots, alloc::vec![Loc::Reg(5), Loc::Mem { addr: s0, width: 8 }]);
        assert_eq!(ws, clob(&mut ar, &[0]));
        // `Yield` with its safepoint: every caller-saved register clobbered, then one `Gc`.
        let y = pf(alloc::vec![MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 }, MachOp::Ret], 0, 0, 1, sps.clone());
        let oy = go(&mut ar, &y, &[], &[]).unwrap();
        let (gsp, groots, room, before) = gc_step(&oy);
        assert_eq!((gsp, room), (0, 0));
        assert_eq!(groots, alloc::vec![Loc::Reg(5), Loc::Mem { addr: s0, width: 8 }]);
        let mut all = alloc::vec![wr(0, NONE), wr(1, NONE), wr(2, NONE), wr(6, NONE), wr(7, NONE), wr(8, NONE), wr(9, NONE)];
        all.push(fl());
        assert_eq!(before, all);
        // A `GrowStack` call (no safepoint): the argument registers are kept and are the roots.
        for g in [MachOp::GrowStack { frame: 16 }, MachOp::CallRt { sym: RtSym::GrowStack, safepoint: NONE }] {
            let m = pf(alloc::vec![g.clone(), MachOp::Ret], 0, 0, 1, Vec::new());
            let og = go(&mut ar, &m, &[], &[]).unwrap();
            let (gsp, groots, _, before) = gc_step(&og);
            assert_eq!(gsp, NONE, "{g:?}");
            assert_eq!(groots, [7u32, 6, 2, 1, 8, 9].iter().map(|&x| Loc::Reg(x)).collect::<Vec<_>>());
            if matches!(g, MachOp::GrowStack { .. }) {
                assert_eq!(before, alloc::vec![wr(0, NONE), fl()]);
            } else {
                assert_eq!(before, all);
            }
        }
        assert_eq!(go(&mut ar, &pf(alloc::vec![MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 1 }, MachOp::Ret], 0, 0, 1, sps.clone()), &[], &[]).err(), Some(ERR_GC_ROOTS));
        assert!(go(&mut ar, &pf(alloc::vec![MachOp::CallRt { sym: RtSym::GrowStack, safepoint: 1 }, MachOp::Ret], 0, 0, 1, sps.clone()), &[], &[]).is_ok());
        // `BifCmp`: `exact` must be the constant 0 or 1.
        let cmp = |x: Option<u64>| {
            let mut ops = alloc::vec![MachOp::MovRR { dst: 6, src: 7 }];
            if let Some(v) = x {
                ops.push(MachOp::MovRI { dst: 1, imm: v });
            }
            ops.push(MachOp::CallRt { sym: RtSym::BifCmp, safepoint: NONE });
            ops.push(MachOp::Ret);
            pf(ops, 0, 0, 1, Vec::new())
        };
        for e in [0u64, 1] {
            let oc = go(&mut ar, &cmp(Some(e)), &[], &[]).unwrap();
            let st = &oc.segs[0].steps[2];
            let (a, b) = (r(&mut ar, 6), r(&mut ar, 2));
            let mut want = clob(&mut ar, &[0]);
            want[0].val = ar.intern(term_cmp_seg(e as u32, a, b));
            assert_eq!(st.writes, want);
        }
        assert_eq!(go(&mut ar, &cmp(Some(2)), &[], &[]).err(), Some(ERR_BIFCMP_EXACT));
        assert_eq!(go(&mut ar, &cmp(None), &[], &[]).err(), Some(ERR_BIFCMP_EXACT));
    }

    /// `FrameEnter` / `FrameExit` with saved CSRs (T5).
    #[test]
    fn frame_saves_and_restores_csrs() {
        let mut ar = Arena::new();
        let m = pf(alloc::vec![MachOp::FrameEnter { frame: 32 }, MachOp::FrameExit { frame: 32 }, MachOp::Ret], 32, 0b101, 1, Vec::new());
        let o = go(&mut ar, &m, &[], &[]).unwrap();
        let enter = &o.segs[0].steps[0].writes;
        let a = |ar: &mut Arena, d: i64| spn(ar, d);
        let (m32, m24, m16, m8) = (a(&mut ar, -32), a(&mut ar, -24), a(&mut ar, -16), a(&mut ar, -8));
        let (r3, r12) = (r(&mut ar, 3), r(&mut ar, 12));
        assert_eq!(
            enter,
            &alloc::vec![fl(), Write { loc: Loc::Mem { addr: m32, width: 8 }, val: NONE }, Write { loc: Loc::Mem { addr: m24, width: 8 }, val: NONE }, Write { loc: Loc::Mem { addr: m16, width: 8 }, val: r3 }, Write { loc: Loc::Mem { addr: m8, width: 8 }, val: r12 }]
        );
        let exit = &o.segs[0].steps[1].writes;
        let (l16, l8) = (ar.intern(crate::certcheck_mach::in_mem(m16, 8)), ar.intern(crate::certcheck_mach::in_mem(m8, 8)));
        assert_eq!(exit, &alloc::vec![fl(), wr(3, l16), wr(12, l8)]);
    }

    /// `Jcc Ugt L9` over a cold stub at `L9` that jumps back to `L8` (`mov rax, rdi; ret`).
    fn stub_fn(stub: Vec<MachOp>, pre: Vec<MachOp>) -> PhysMachFunction {
        let mut ops = alloc::vec![MachOp::FrameEnter { frame: 16 }];
        ops.extend(pre);
        ops.extend(alloc::vec![MachOp::Jcc { cond: Cond::Ugt, label: 9 }, MachOp::Label(8), MachOp::MovRR { dst: 0, src: 7 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret, MachOp::Label(9)]);
        ops.extend(stub);
        pf(ops, 16, 0, 1, alloc::vec![sp(alloc::vec![reg_root(1)])])
    }

    fn cmp_pre() -> Vec<MachOp> {
        alloc::vec![MachOp::CmpRR { a: 10, b: 11 }]
    }

    /// T6: the stub shapes that fold into one `Gc`, and every near miss that does not.
    #[test]
    fn stub_shapes() {
        let st7 = MachOp::Store { src: 7, base: 4, off: 0 };
        let ld7 = MachOp::Load { dst: 7, base: 4, off: 0 };
        let words = MachOp::MovRI { dst: 6, imm: 3 };
        let ctx = MachOp::MovRR { dst: 7, src: 15 };
        let call = MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 };
        let back = MachOp::Jmp { label: 8 };
        let folds = |stub: Vec<MachOp>| -> Option<(Vec<Loc>, u32)> {
            let mut ar = Arena::new();
            let o = go(&mut ar, &stub_fn(stub, cmp_pre()), &[], &[]).ok()?;
            if has_branch(&o) {
                None
            } else {
                let (_, roots, room, _) = gc_step(&o);
                Some((roots, room))
            }
        };
        let good = alloc::vec![st7.clone(), ctx.clone(), words.clone(), call.clone(), ld7.clone(), back.clone()];
        assert_eq!(folds(good.clone()), Some((alloc::vec![Loc::Reg(7), Loc::Reg(5)], 0)));
        // Other legal shapes: `Yield`; a stack-growth call; a slot at the frame's top. (A jump
        // back before any restore is taken as a hop into a shared restore tail, so a stub with
        // no saves does not fold: it scans on into the code after `L8`.)
        assert!(folds(alloc::vec![words.clone(), call.clone(), back.clone()]).is_none());
        assert!(folds(alloc::vec![st7.clone(), MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 }, ld7.clone(), back.clone()]).is_some());
        assert!(folds(alloc::vec![st7.clone(), MachOp::CallRt { sym: RtSym::GrowStack, safepoint: NONE }, ld7.clone(), back.clone()]).is_some());
        assert!(folds(alloc::vec![st7.clone(), MachOp::GrowStack { frame: 16 }, ld7.clone(), back.clone()]).is_some());
        assert!(folds(alloc::vec![MachOp::Store { src: 7, base: 4, off: 8 }, call.clone(), MachOp::Load { dst: 7, base: 4, off: 8 }, back.clone()]).is_some());
        // A stub that folds (a save, a restore, the jump back) but whose collecting call has no
        // valid safepoint is refused (`ERR_GC_ROOTS`), not given the argument registers as roots
        // kept across the collection; a stack-growth call without one folds (it does not collect).
        let no_sp = |sym: RtSym, safepoint: u32| {
            let mut ar = Arena::new();
            go(&mut ar, &stub_fn(alloc::vec![st7.clone(), MachOp::CallRt { sym, safepoint }, ld7.clone(), back.clone()], cmp_pre()), &[], &[]).err()
        };
        assert_eq!(no_sp(RtSym::Yield, NONE), Some(ERR_GC_ROOTS));
        assert_eq!(no_sp(RtSym::GcAlloc, NONE), Some(ERR_GC_ROOTS));
        assert_eq!(no_sp(RtSym::Yield, 7), Some(ERR_GC_ROOTS));
        assert_eq!(no_sp(RtSym::GrowStack, NONE), None);
        assert_eq!(no_sp(RtSym::Yield, 0), None);
        let misses: Vec<(&str, Vec<MachOp>)> = alloc::vec![
            ("store after the call", alloc::vec![words.clone(), call.clone(), st7.clone(), ld7.clone(), back.clone()]),
            ("store off the frame base", alloc::vec![MachOp::Store { src: 7, base: 13, off: 0 }, call.clone(), ld7.clone(), back.clone()]),
            ("store below the frame", alloc::vec![MachOp::Store { src: 7, base: 4, off: -8 }, call.clone(), MachOp::Load { dst: 7, base: 4, off: -8 }, back.clone()]),
            ("store past the frame", alloc::vec![MachOp::Store { src: 7, base: 4, off: 16 }, call.clone(), MachOp::Load { dst: 7, base: 4, off: 16 }, back.clone()]),
            ("move into a non-argument register", alloc::vec![st7.clone(), MachOp::MovRR { dst: 0, src: 15 }, call.clone(), ld7.clone(), back.clone()]),
            ("move after the call", alloc::vec![st7.clone(), call.clone(), ctx.clone(), ld7.clone(), back.clone()]),
            ("constant into a non-argument register", alloc::vec![st7.clone(), MachOp::MovRI { dst: 0, imm: 3 }, call.clone(), ld7.clone(), back.clone()]),
            ("constant after the call", alloc::vec![st7.clone(), call.clone(), words.clone(), ld7.clone(), back.clone()]),
            ("a non-runtime call", alloc::vec![st7.clone(), MachOp::CallRt { sym: RtSym::Send, safepoint: 0 }, ld7.clone(), back.clone()]),
            ("two calls", alloc::vec![st7.clone(), call.clone(), call.clone(), ld7.clone(), back.clone()]),
            ("stack growth after a call", alloc::vec![st7.clone(), call.clone(), MachOp::GrowStack { frame: 16 }, ld7.clone(), back.clone()]),
            ("a call after stack growth", alloc::vec![st7.clone(), MachOp::GrowStack { frame: 16 }, call.clone(), ld7.clone(), back.clone()]),
            ("restore before the call", alloc::vec![st7.clone(), ld7.clone(), call.clone(), back.clone()]),
            ("restore off the frame base", alloc::vec![st7.clone(), call.clone(), MachOp::Load { dst: 7, base: 13, off: 0 }, back.clone()]),
            ("jump back before the call", alloc::vec![st7.clone(), ld7.clone(), back.clone()]),
            ("another op", alloc::vec![st7.clone(), MachOp::AluRR { op: AluOp::Add, dst: 6, src: 7 }, call.clone(), ld7.clone(), back.clone()]),
            ("restore from another slot", alloc::vec![st7.clone(), call.clone(), MachOp::Load { dst: 7, base: 4, off: 8 }, back.clone()]),
            ("restore into another register", alloc::vec![st7.clone(), call.clone(), MachOp::Load { dst: 6, base: 4, off: 0 }, back.clone()]),
            ("a save not restored", alloc::vec![st7.clone(), call.clone(), back.clone()]),
            ("a restore without a save", alloc::vec![call.clone(), ld7.clone(), back.clone()]),
            ("no jump back", alloc::vec![st7.clone(), call.clone(), ld7.clone(), MachOp::Ret]),
        ];
        let mut bad = Vec::new();
        for (what, stub) in misses {
            if folds(stub).is_some() {
                bad.push(what);
            }
        }
        assert!(bad.is_empty(), "folded: {bad:?}");
        // Longer than the scan's bound (64 ops): not a stub.
        let mut long = alloc::vec![st7.clone()];
        long.extend(alloc::vec![words.clone(); 70]);
        long.extend(alloc::vec![call.clone(), ld7.clone(), back.clone()]);
        assert!(folds(long).is_none());
        let mut ok_len = alloc::vec![st7.clone()];
        ok_len.extend(alloc::vec![words.clone(); 58]);
        ok_len.extend(alloc::vec![call.clone(), ld7.clone(), back.clone()]);
        assert!(folds(ok_len).is_some());
        // A shared restore tail (one hop, before any restore), as OTP code has.
        let shared = |extra_hop: bool| {
            let mut ops = alloc::vec![st7.clone(), words.clone(), call.clone(), MachOp::Jmp { label: 12 }];
            if extra_hop {
                ops.extend(alloc::vec![MachOp::Label(12), MachOp::Jmp { label: 13 }, MachOp::Label(13), ld7.clone(), back.clone()]);
            } else {
                ops.extend(alloc::vec![MachOp::Label(12), ld7.clone(), back.clone()]);
            }
            ops
        };
        assert!(folds(shared(false)).is_some());
        assert!(folds(shared(true)).is_none());
        // A cut label inside the stub: not a stub.
        let mut ar = Arena::new();
        let m = stub_fn(alloc::vec![st7.clone(), words.clone(), MachOp::Label(1), call.clone(), ld7.clone(), back.clone()], cmp_pre());
        let o = produce(&mut ar, &m, Target::LinuxX86_64, 2, &[], &[]).unwrap();
        assert!(has_branch(&o));
    }

    /// The heap room a `GcAlloc` stub guarantees: exactly the inline check `lea t, [heap + n];
    /// load l, [ctx + HEAP_LIMIT]; cmp t, l; ja stub` with the stub asking for `n / 8` words.
    #[test]
    fn gc_alloc_heap_room() {
        let lim = crate::abi::CTX_OFF_HEAP_LIMIT;
        let check = |base: u8, off: i32, c: u8, l_off: i32, a: u8, b: u8| alloc::vec![MachOp::Lea { dst: 1, base, off }, MachOp::Load { dst: 2, base: c, off: l_off }, MachOp::CmpRR { a, b }];
        let stub = |n: Option<u64>| {
            let mut s = Vec::new();
            if let Some(n) = n {
                s.push(MachOp::MovRI { dst: 6, imm: n });
            }
            s.extend(alloc::vec![MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 }, MachOp::Load { dst: 7, base: 4, off: 0 }, MachOp::Jmp { label: 8 }]);
            s.insert(0, MachOp::Store { src: 7, base: 4, off: 0 });
            s
        };
        let room = |pre: Vec<MachOp>, n: Option<u64>| -> u32 {
            let mut ar = Arena::new();
            let o = go(&mut ar, &stub_fn(stub(n), pre), &[], &[]).unwrap();
            assert!(!has_branch(&o));
            gc_step(&o).2
        };
        assert_eq!(room(check(13, 24, 15, lim, 1, 2), Some(3)), 24);
        assert_eq!(room(check(13, 24, 15, lim, 1, 2), Some(2)), 0);
        assert_eq!(room(check(13, 24, 15, lim, 1, 2), None), 0);
        assert_eq!(room(check(12, 24, 15, lim, 1, 2), Some(3)), 0);
        assert_eq!(room(check(13, 24, 12, lim, 1, 2), Some(3)), 0);
        assert_eq!(room(check(13, 24, 15, lim + 8, 1, 2), Some(3)), 0);
        assert_eq!(room(check(13, 24, 15, lim, 2, 1), Some(3)), 0);
        assert_eq!(room(check(13, 24, 15, lim, 1, 3), Some(3)), 0);
        assert_eq!(room(check(13, 0, 15, lim, 1, 2), Some(0)), 0);
        assert_eq!(room(alloc::vec![MachOp::Load { dst: 2, base: 15, off: lim }, MachOp::CmpRR { a: 1, b: 2 }], Some(3)), 0);
        assert_eq!(room(alloc::vec![MachOp::CmpRR { a: 1, b: 2 }], Some(3)), 0);
        // The check found by position relative to the `Jcc` (at 5 and 6 here, not 4): one or two
        // ops before it change nothing; an op between its parts is not the check.
        let mut pre = alloc::vec![MachOp::MovRI { dst: 3, imm: 0 }];
        pre.extend(check(13, 24, 15, lim, 1, 2));
        assert_eq!(room(pre.clone(), Some(3)), 24);
        pre.insert(0, MachOp::MovRI { dst: 3, imm: 1 });
        assert_eq!(room(pre, Some(3)), 24);
        let mut gap = check(13, 24, 15, lim, 1, 2);
        gap.insert(1, MachOp::MovRI { dst: 3, imm: 0 });
        assert_eq!(room(gap, Some(3)), 0);
        let mut gap2 = check(13, 24, 15, lim, 1, 2);
        gap2.insert(2, MachOp::MovRI { dst: 3, imm: 0 });
        assert_eq!(room(gap2, Some(3)), 0);
        // A `Yield` stub asks for no words: no room even after the check.
        let mut ar = Arena::new();
        let y = alloc::vec![MachOp::Store { src: 7, base: 4, off: 0 }, MachOp::MovRI { dst: 6, imm: 3 }, MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 }, MachOp::Load { dst: 7, base: 4, off: 0 }, MachOp::Jmp { label: 8 }];
        let o = go(&mut ar, &stub_fn(y, check(13, 24, 15, lim, 1, 2)), &[], &[]).unwrap();
        assert_eq!(gc_step(&o).2, 0);
    }
}
