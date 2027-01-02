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
//! | T8 BIF call | `call_bif_direct` thunk, `ApplyMfaPacked` + `CallInd`, `TailMfa` | `Barrier(B_CALL_BIF, [m, f], args)` (`TailMfa`: then `Return`); `[m, f, 1]` when the code checks a `call_bif_direct` for its exception itself (`own_check`) |
//! | T8 dynamic apply | `CallRt ApplyMfa`, `CmpRI cret, 0`, `Jcc Eq`, `CallInd cret` | `Barrier(B_CALL_APPLY, [], [m, f, args])` |
//! | T8 dynamic tail apply | `CallRt ApplyMfa` in the `TailMfa` shape | `Barrier(B_TAIL_APPLY, [], [m, f, args])`, then `Return` |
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

use crate::abi::{GcLocKind, StackMapRoot, CTX_OFF_X_REGS, CTX_X_REG_COUNT, TERM_THE_NON_VALUE};
use crate::certcheck_mach::{csr_slots_of, in_flags, in_mem, in_reg, term_cmp_seg};
use crate::mach::{reg_info, AluOp, Cond, MachOp, PhysMachFunction, PhysMachProgram, RegInfo, RtSym, SymRef, X86_CSR};
use crate::opt_verify::seg::{Callee, Loc, SegEnd, Segment, StepKind, SymStep, Write, NONE};
use crate::ssa_sym::sym::{cond_code, Arena, Node};
use crate::Target;

/// Barrier ops (`certcheck_mach::barrier_key`).
pub const B_CALL_DIRECT: u32 = 1;
pub const B_CALL_BIF: u32 = 2;
/// A dynamic call, `m:f(args)` with `m`, `f` words (`CallApply`); no immediate.
pub const B_CALL_APPLY: u32 = 3;
pub const B_SEND: u32 = 4;
/// A dynamic tail apply, `m:f(args)` with `m`, `f` words (`TailCallApply`); no immediate.
pub const B_TAIL_APPLY: u32 = 8;
/// A call of a fun, `fun(args)` with `fun` a word (`CallFun`); no immediate.
pub const B_CALL_FUN: u32 = 5;
/// A tail call of a fun (`TailCallFun`); no immediate.
pub const B_TAIL_FUN: u32 = 11;
/// `CallRt BifCmp` (`beamrt_bif_cmp`): a runtime call on the scheduler's OS stack that may write
/// the process context (`MachEv.osBodyRow`) but does not collect: a target-only epoch boundary
/// carrying the comparison's result (BIFCMP-FLOAT-NOT-BARRIER, P1 12-16 11:39). Paired with no
/// source event.
pub const B_BIFCMP: u32 = 16;
/// `CallRt BifAdd` / `CallRt BifSub`: the slow path of a term `+` / `-`, paired with the source row.
/// It does not collect: its last argument is the stack pointer at the call, above
/// which the frame is kept (`certcheck_mach::barrier_keeps_frame`).
pub const B_ADD: u32 = 9;
pub const B_SUB: u32 = 10;
/// `CallRt BifMul`: the slow path of a term `*` (`trapping_arith_helper!` / `blocking_thunk!`).
/// Modeled with `collects: true, suspends: true` so it carries safepoint roots and does not pass `sp`.
pub const B_MUL: u32 = 12;
/// `CallRt BsStartMatch` (`beamrt_bs_start_match_thunk`): initializes the caller's 32-byte
/// `BsMatchState` stack slot (`writtenSlots = [(arg 1, 32)]`). Non-collecting, non-suspending.
pub const B_BS_START: u32 = 13;
/// `CallRt BsMatch` (`beamrt_bs_match_thunk`): runs a `BSM_*` step on the caller's 32-byte
/// `BsMatchState` stack slot (`writtenSlots = [(arg 1, 32)]`). May collect and allocate.
pub const B_BS_MATCH: u32 = 14;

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
/// The frame is not paired (P1 12-16 09:20, V2's option A): a `FrameEnter` not of the function's
/// frame size or not at stack offset 0, a `FrameExit` not of the frame size or not at offset
/// `-frame_size`, or a function that saves CSRs with no frame.
pub const ERR_FRAME: u16 = 23;
/// The non-tail packed-MFA resolver to a target that is not an admitted builtin (`f0_builtin` of
/// the constant MFA): an export's callee runs at the `CallInd`, under its own safepoint, which
/// the folded barrier does not describe (E2-APPLYMFA-RESTATE, Fable 12-18 01:31); refused.
pub const ERR_PACKED_MFA_NONTAIL: u16 = 24;
/// An op writes a register outside the target's register roles (`RegInfo`: the allocatable and
/// scratch GPRs / FP registers, `heap`, `reds`): a register the call clobbers (`call_clobbers`)
/// and the runtime row (`MachEv.RowSat`) do not account for. On x86-64 the roles cover every GPR and
/// XMM register, so selection never emits one (BAR-NC-KEEP, lead 12-20 14:25).
pub const ERR_REG_ROLE: u16 = 25;
/// The packed-MFA resolver's tail call to a target that is not an admitted builtin: the model
/// answers `undef` or the export's entry there, not the source call's BIF (RULES (d)); refused.
pub const ERR_PACKED_MFA_TAIL: u16 = 26;
/// A `CallRt Raise` not followed by a `Jmp` to the propagation block: what runs after the
/// runtime call returns is not the exception's exit.
pub const ERR_RAISE_TAIL: u16 = 27;
/// Op 0 is a `Label` that is no cut. The entry's cut is at op 0, so a jump back there would leave
/// the machine at a cut point the walk goes over (CUT-LABELS). Merging a tail that starts at op 0
/// of a frameless function makes one (`peephole.rs` `shared_tail_label`).
pub const ERR_ENTRY_LABEL: u16 = 28;
/// A `Label` id at or above `num_labels` or bound twice, or a label count that reaches `NONE`
/// (`produce`'s labels checks).
pub const ERR_LABELS: u16 = 29;
/// A direct BIF call to a target that is not an admitted builtin (`f0_builtin`), as the packed
/// resolver's (`ERR_PACKED_MFA_NONTAIL`): the runtime gate stops the instance there, or, at an
/// argument row, runs a call FETCH-APART is not claimed of (R-RT-BIF-GATE); refused.
pub const ERR_DIRECT_BIF_ADMIT: u16 = 30;
/// A term arithmetic call whose exception check (`restored_check`) does not go to the propagation block.
pub const ERR_ARITH_CHECK: u16 = 31;
/// A dynamic call whose resolver and `CallInd` have different roots (`apply_mfa_call`).
pub const ERR_APPLY_ROOTS: u16 = 32;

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
        ERR_FRAME => "frame-unpaired",
        ERR_PACKED_MFA_NONTAIL => "packed-mfa-nontail-export",
        ERR_PACKED_MFA_TAIL => "packed-mfa-tail-not-admitted",
        ERR_RAISE_TAIL => "raise-tail",
        ERR_REG_ROLE => "write-outside-reg-roles",
        ERR_ENTRY_LABEL => "entry-label-not-a-cut",
        ERR_LABELS => "labels",
        ERR_DIRECT_BIF_ADMIT => "direct-bif-not-admitted",
        ERR_ARITH_CHECK => "arith-check",
        ERR_APPLY_ROOTS => "apply-roots",
        _ => "op",
    }
}

/// The producer's output: one segment per cut label (ascending), and per segment the `Branch`
/// steps that are a call's unfolded exception check (diagnostics).
pub struct SegOut {
    pub cut_labels: Vec<u32>,
    /// The SSA block each cut starts (the entry and the label after the prologue both start
    /// block 0).
    pub cut_blocks: Vec<u32>,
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
    /// The save slots (`[sp + off]`, 8 bytes each).
    slots: Vec<i32>,
}

/// The register conventions the producer reads (`mach::RegInfo`, owned).
#[derive(Clone)]
struct Regs {
    pool: Vec<u8>,
    /// Allocatable FP registers (`mach::RegInfo::falloc`).
    falloc: Vec<u8>,
    args: Vec<u8>,
    rets: Vec<u8>,
    s0: u8,
    s1: u8,
    sp: u8,
    ctx: u8,
    reds: u8,
    heap: u8,
    cret: u8,
    fs0: u8,
    fs1: u8,
}

fn regs_of(ri: &RegInfo) -> Regs {
    Regs {
        pool: ri.alloc.to_vec(),
        falloc: ri.falloc.to_vec(),
        args: ri.args.to_vec(),
        rets: ri.rets.to_vec(),
        s0: ri.s0,
        s1: ri.s1,
        sp: ri.sp,
        ctx: ri.ctx,
        reds: ri.reds,
        heap: ri.heap,
        cret: ri.cret,
        fs0: ri.fs0,
        fs1: ri.fs1,
    }
}

/// The producer's state (owned; the inputs `mf`, `sigs`, `atoms` are passed alongside).
struct Prod {
    ri: Regs,
    label_pos: Vec<usize>,
    /// The cut a jump to each label ends at (`NONE`: not a cut). Every label a branch can
    /// reach in the walk is its own cut, at that label's op. The entry is cut 0 at op 0, before
    /// the prologue; a label whose id is the entry's gets a fresh cut id past every label (the
    /// label is a different program point from the entry).
    cut_of: Vec<u32>,
    /// The function's frame size (`FrameEnter`), if it has a frame.
    frame: Option<u32>,
    steps: Vec<SymStep>,
    ends: Vec<(u32, SegEnd)>,
    resolved: Option<(u32, u32, u32)>,
    /// The op position of the resolver (`ApplyMfaPacked` or a `Resolver` row) whose call the
    /// barrier at that position stands for; `NOPOS` once its `CallInd` has taken it. A `CallInd` uses it
    /// only at exactly `resolver; CmpRI cret, 0; Jcc Eq; CallInd cret`.
    resolver_pos: usize,
    /// The op position of the last `CallInd` that produced its barrier (its exception check,
    /// `call_exc_value`).
    last_callind: usize,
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
///
/// `cuts`: the certificate's cuts (label first), which choose the block labels to cut at. It is not
/// trusted: only a bound label of the function's blocks becomes a cut, and only in ascending order
/// after the entry's cut; the caller compares `cut_labels` with the list
/// (`certcheck_mach::cut_labels_match`), so a list with anything else in it is refused. A label left
/// out is walked through. A loop with no cut in it is refused (`ERR_INTERNAL_LOOP`: a label met
/// twice on one path).
pub fn produce(ar: &mut Arena, mf: &PhysMachFunction, target: Target, nblocks: usize, cuts: &[(u32, u32)], sigs: &[(u32, u32)], atoms: &[String]) -> Result<SegOut, u16> {
    if target != Target::LinuxX86_64 {
        return Err(ERR_TARGET);
    }
    if nblocks == 0 {
        return Err(ERR_NO_BLOCKS);
    }
    // A function that saves CSRs has a frame (their save slots are in it).
    if mf.saved_csr_mask != 0 && mf.frame_size == 0 {
        return Err(ERR_FRAME);
    }
    // A nonzero frame holds all saved CSR slots, fits in 31 bits and is a whole number of words
    // (`MachEv.Prog.FrameFits` on x86-64, no LR slot; the only target `produce` accepts).
    if mf.frame_size != 0 && !frame_fits(mf) {
        return Err(ERR_FRAME);
    }
    let nl = if (mf.num_labels as usize) > nblocks { mf.num_labels as usize } else { nblocks };
    // Every label id, and block 0's fresh id `nl`, is a `u32` other than `NONE`.
    if nl >= NONE as usize {
        return Err(ERR_LABELS);
    }
    let mut label_pos: Vec<usize> = Vec::new();
    label_pos.resize(nl + 1, NOPOS);
    // `ProgOk.labels` on the cut route (fail-closed, as `cert::check_func_cert` why 54 on the
    // linear route): every `Label l` is below `num_labels` and bound once (E2-SEGSOUND-PREMISES
    // (1) `LabelsBelow`, (2) `LabelsUnique`; the cut route does not run `check_func_cert`).
    let mut labels_ok = true;
    let mut i = 0;
    while i < mf.ops.len() {
        if let MachOp::Label(l) = mf.ops[i] {
            if (l as usize) >= (mf.num_labels as usize) || label_pos[l as usize] != NOPOS {
                labels_ok = false;
            } else {
                label_pos[l as usize] = i;
            }
        }
        i += 1;
    }
    if !labels_ok {
        return Err(ERR_LABELS);
    }
    let mut cut_of: Vec<u32> = Vec::new();
    cut_of.resize(label_pos.len(), NONE);
    // The entry: cut 0 at op 0, before the prologue.
    let mut cut_labels: Vec<u32> = Vec::new();
    let mut cut_blocks: Vec<u32> = Vec::new();
    cut_labels.push(0);
    cut_blocks.push(0);
    // Every block label in the code that the certificate lists is its own cut, at that label's op
    // (ascending ids; `cut_labels.len()` is the place of the next one in the list). Block 0's
    // label (after the prologue) cannot take id 0, the entry's: it takes the fresh id `nl`, past
    // every label, so it comes last. It is always a cut.
    let mut b = 1;
    while b < nblocks {
        if label_pos[b] != NOPOS && cut_at(cuts, cut_labels.len(), b as u32) {
            cut_of[b] = b as u32;
            cut_labels.push(b as u32);
            cut_blocks.push(b as u32);
        }
        b += 1;
    }
    if label_pos[0] != NOPOS {
        cut_of[0] = nl as u32;
        label_pos[nl] = label_pos[0];
        cut_labels.push(nl as u32);
        cut_blocks.push(0);
    }
    if entry_label_uncut(mf, &cut_of) {
        return Err(ERR_ENTRY_LABEL);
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
        cut_of,
        frame,
        steps: Vec::new(),
        ends: Vec::new(),
        resolved: None,
        resolver_pos: NOPOS,
        last_callind: NOPOS,
        exc_branches: Vec::new(),
    };
    let (segs, excs) = all_segs(&mut p, mf, sigs, atoms, ar, &starts, &sps)?;
    Ok(SegOut { cut_labels, cut_blocks, segs, exc_branches: excs })
}

/// Is label `l` the `i`-th cut of the certificate's list `cuts`?
fn cut_at(cuts: &[(u32, u32)], i: usize, l: u32) -> bool {
    if i < cuts.len() {
        cuts[i].0 == l
    } else {
        false
    }
}

/// Op 0 is a `Label` the cut table `cut_of` has no cut for.
fn entry_label_uncut(mf: &PhysMachFunction, cut_of: &[u32]) -> bool {
    if mf.ops.is_empty() {
        return false;
    }
    match mf.ops[0] {
        MachOp::Label(l) => {
            if (l as usize) < cut_of.len() {
                cut_of[l as usize] == NONE
            } else {
                true
            }
        }
        _ => false,
    }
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
    if !is_role_reg(p, r) {
        return Err(ERR_REG_ROLE);
    }
    Ok(Write { loc: Loc::Reg(r as u32), val: v })
}

/// The registers a segment may read or write on `target` (`certcheck_mach::Abi::reg_roles`, the
/// checker's `reg_leaves_ok`): the register roles `is_role_reg` admits. Not `sp` / `ctx`: a segment
/// reads them as `SpEntry + d` / `Ctx` (`reg`) and never writes them (`ERR_WRITE_SP_CTX`), so the
/// walk's register file holds no node in either, and a frame op may move `sp` unseen. One
/// source with `is_role_reg`: `regs_of(reg_info(target))` copies these fields of `reg_info(target)`.
pub fn reg_roles(target: Target) -> Vec<u32> {
    let ri = reg_info(target);
    let gprs: &[u8] = ri.alloc;
    let falloc: &[u8] = ri.falloc;
    let mut out: Vec<u32> = Vec::new();
    let n = gprs.len();
    let mut j = 0;
    while j < n {
        out.push(gprs[j] as u32);
        j += 1;
    }
    let m = falloc.len();
    let mut k = 0;
    while k < m {
        out.push(falloc[k] as u32);
        k += 1;
    }
    out.push(ri.s0 as u32);
    out.push(ri.s1 as u32);
    out.push(ri.fs0 as u32);
    out.push(ri.fs1 as u32);
    out.push(ri.heap as u32);
    out.push(ri.reds as u32);
    out
}

/// A register of the target's roles that a step may write: an allocatable GPR or FP register,
/// a scratch one (`s0` / `s1`, `fs0` / `fs1`), `heap` or `reds` (`push_caller_saved_none` clobbers
/// each of them but the callee-saved GPRs).
fn is_role_reg(p: &Prod, r: u8) -> bool {
    let mut found = false;
    if r == p.ri.s0 || r == p.ri.s1 {
        found = true;
    }
    if r == p.ri.fs0 || r == p.ri.fs1 {
        found = true;
    }
    if r == p.ri.heap || r == p.ri.reds {
        found = true;
    }
    let mut j = 0;
    while j < p.ri.pool.len() {
        if p.ri.pool[j] == r {
            found = true;
        }
        j += 1;
    }
    let mut k = 0;
    while k < p.ri.falloc.len() {
        if p.ri.falloc[k] == r {
            found = true;
        }
        k += 1;
    }
    found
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

/// What a call leaves NONE in: every register the callee may change, except `keep`: the
/// caller-saved allocatable GPRs, the scratch GPRs `s0` / `s1`, the allocatable FP registers and
/// the FP scratch registers `fs0` / `fs1` (System V: all of xmm0..15 are caller-saved), and, unless
/// `pinned_kept`, the pinned `heap` (r13) and `reds` (r14): compiled code and allocating runtime
/// entries return with them changed. `pinned_kept` only for an entry whose row is shown to return
/// them unchanged (today `BifCmp`, BIFCMP-ROW-TRUSTED 4). Never written: the callee-saved
/// registers, `sp` and `ctx`. RULES.md `CALL-CLOBBERS-ALL-CALLER-SAVED`: the checker keeps across
/// a step every register the step does not write.
fn push_caller_saved_none(p: &Prod, ws: &mut Vec<Write>, keep: &[u32], pinned_kept: bool) {
    let mut j = 0;
    while j < p.ri.pool.len() {
        let r = p.ri.pool[j] as u32;
        if !is_csr(r) && !has_u32(keep, r) {
            ws.push(Write { loc: Loc::Reg(r), val: NONE });
        }
        j += 1;
    }
    let s0 = p.ri.s0 as u32;
    if !has_u32(keep, s0) {
        ws.push(Write { loc: Loc::Reg(s0), val: NONE });
    }
    let s1 = p.ri.s1 as u32;
    if !has_u32(keep, s1) {
        ws.push(Write { loc: Loc::Reg(s1), val: NONE });
    }
    let mut k = 0;
    while k < p.ri.falloc.len() {
        let r = p.ri.falloc[k] as u32;
        if !has_u32(keep, r) {
            ws.push(Write { loc: Loc::Reg(r), val: NONE });
        }
        k += 1;
    }
    let f0 = p.ri.fs0 as u32;
    if !has_u32(keep, f0) {
        ws.push(Write { loc: Loc::Reg(f0), val: NONE });
    }
    let f1 = p.ri.fs1 as u32;
    if !has_u32(keep, f1) {
        ws.push(Write { loc: Loc::Reg(f1), val: NONE });
    }
    if !pinned_kept {
        ws.push(Write { loc: Loc::Reg(p.ri.heap as u32), val: NONE });
        ws.push(Write { loc: Loc::Reg(p.ri.reds as u32), val: NONE });
    }
}

/// One `Float` step before a runtime yield / GC / stack-growth call: the C call clobbers every
/// caller-saved register (`push_caller_saved_none`) but `keep` (the ones the stub restores, or stack growth's
/// argument registers) and the flags, whatever they hold (a GC keeps only roots; an `I64` in a
/// caller-saved register is overwritten too).
fn push_rt_clobbers(p: &mut Prod, first: &mut u32, prev: &mut u32, keep: &[u32]) -> Result<(), u16> {
    let mut ws: Vec<Write> = Vec::new();
    // `heap` / `reds` are not written here: the `Gc` step that follows (the stub's call) saves
    // only the callee-saved registers, so it rebinds them fresh itself, and this Float step is
    // checked by `apply_writes`, where a `heap` write must rise (`heap_reg_rises`).
    push_caller_saved_none(p, &mut ws, keep, true);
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
        let mut roots = Vec::new();
        if !collects_where_framed(mf, 0, s) {
            roots.push(Loc::Reg(NONE));
        }
        roots
    } else {
        gc_roots(p, mf, ar, sp, s)
    }
}

/// A call's writes: `rets` take the barrier's results, every other caller-saved register
/// (`push_caller_saved_none`: allocatable, scratch, GP and FP) and the flags are clobbered.
fn call_clobbers(p: &Prod, ar: &mut Arena, rets: &[u32]) -> Vec<Write> {
    let mut ws = Vec::new();
    let placeholder = ar.imm(0);
    let mut i = 0;
    while i < rets.len() {
        ws.push(Write { loc: Loc::Reg(rets[i]), val: placeholder });
        i += 1;
    }
    push_caller_saved_none(p, &mut ws, rets, false);
    ws.push(flags_none());
    ws
}

/// `call_clobbers` for an entry whose row returns `heap` / `reds` unchanged (today only `BifCmp`,
/// BIFCMP-ROW-TRUSTED 4): the same writes but those two.
fn call_clobbers_pinned_kept(p: &Prod, ar: &mut Arena, rets: &[u32]) -> Vec<Write> {
    let mut ws = Vec::new();
    let placeholder = ar.imm(0);
    let mut i = 0;
    while i < rets.len() {
        ws.push(Write { loc: Loc::Reg(rets[i]), val: placeholder });
        i += 1;
    }
    push_caller_saved_none(p, &mut ws, rets, true);
    ws.push(flags_none());
    ws
}

/// Is a collection at stack offset `sp` (from the entry SP; 0 until `FrameEnter`) where the
/// checker's home rule places it (`certcheck_mach::csr_home_slot`, by the step's kind): the
/// stack-growth one (`safepoint == NONE`) outside the frame, every other one inside the frame of
/// a function that has one (`MachEv.CallSiteOk`: `s.entered ∨ frameSize = 0`). Otherwise
/// the producer refuses it (`Reg(NONE)` roots, `check_segment`): RULES.md `SEGPROD-GROW-UNENTERED`.
fn collects_where_framed(mf: &PhysMachFunction, safepoint: u32, sp: i64) -> bool {
    if safepoint == NONE {
        sp == 0
    } else {
        sp != 0 || mf.frame_size == 0
    }
}

/// The op after a `FrameExit` at `pos` ends the path (`Ret`, `TailJmpFunc`, `TailJmpInd`), as
/// selection emits it: no step, so no collection and no `Edge`, runs between the frame's exit
/// and the path's end. With `FrameEnter` only of a nonzero frame, the stack offset is nonzero from
/// `FrameEnter` to `FrameExit`, so a stack growth (offset 0) never runs after `FrameEnter` on a
/// path (`SEGPROD-GROW-UNENTERED` (a); Fable 12-16, P1 / lead 14:25).
fn ends_after_exit(mf: &PhysMachFunction, pos: usize) -> bool {
    if pos + 1 >= mf.ops.len() {
        return false;
    }
    #[allow(clippy::match_like_matches_macro)] // An explicit `match` (no macro) for the extraction.
    let ends = match mf.ops[pos + 1] {
        MachOp::Ret => true,
        MachOp::TailJmpFunc { .. } => true,
        MachOp::TailJmpInd { .. } => true,
        _ => false,
    };
    ends
}

/// The GC roots of safepoint `sp` as locations: frame slots, and callee-saved registers by
/// their CSR index (`X86_CSR`). `NONE` (stack growth): the argument registers; an index out of
/// range: `[Reg(NONE)]` (refused).
fn gc_roots(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, safepoint: u32, sp: i64) -> Vec<Loc> {
    let mut roots = Vec::new();
    if !collects_where_framed(mf, safepoint, sp) {
        roots.push(Loc::Reg(NONE));
        return roots;
    }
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

/// Is `o` one of the save slots' offsets?
fn has_off(slots: &Vec<i32>, o: i64) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < slots.len() {
        if slots[k] as i64 == o {
            found = true;
        }
        k += 1;
    }
    found
}

/// `gc_roots` at a stub's safepoint without the row's stack slots at a save slot's offset (the
/// stub overwrites them, so no word is carried there): compared by offset, so the roots left are
/// apart from every save slot (`stub_slots_ok`).
fn stub_row_roots(mf: &PhysMachFunction, ar: &mut Arena, safepoint: u32, sp: i64, slots: &Vec<i32>) -> Vec<Loc> {
    let mut roots = Vec::new();
    if !collects_where_framed(mf, safepoint, sp) {
        roots.push(Loc::Reg(NONE));
        return roots;
    }
    if safepoint == NONE || safepoint as usize >= mf.safepoints.len() {
        roots.push(Loc::Reg(NONE));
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
                if (r.reg_or_slot as i64) < 0 {
                    roots.push(Loc::Reg(NONE));
                } else if !has_off(slots, r.reg_or_slot as i64) {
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

/// Looking back from a call for the op that set `r`: may `op` write `r`, or end the straight-line
/// run? Fail-closed: only the ops known to leave every general register alone (`Store`, the
/// compares, `Jcc`) and the single-destination ops whose `dst` is not `r` let the look-back pass;
/// every other op (labels, jumps, calls, frame changes, `DivRem`, `FloatNeg`'s scratch, and any op
/// added later) stops it.
fn may_write(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::Store { .. } | MachOp::CmpRR { .. } | MachOp::CmpRI { .. } | MachOp::FloatCmp { .. } | MachOp::Jcc { .. } => false,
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
        | MachOp::FloatToInt { dst, .. } => *dst == r,
        _ => true,
    }
}

/// The immediate the last `MovRI` before op `pos` (in the same straight-line run) put in `r`;
/// `None` when any other op that may write `r` comes first (`may_write`).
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
            _ => {
                if may_write(&mf.ops[i], r) {
                    done = true;
                }
            }
        }
    }
    out
}

/// The source of the register copy into `r` that `op` is, if it is one.
fn copy_src(op: &MachOp, r: u8) -> Option<u8> {
    match op {
        MachOp::MovRR { dst, src } => {
            if *dst == r {
                Some(*src)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The constant count in `r` at the call `ops[pos]`: `const_before`, read through a register copy right
/// before the call. The peephole writes an immediate that another register already holds as a copy
/// (`MovRI rdx, 1; MovRR rcx, rdx; CallRt MakeFun`); `closure_rows::make_fun_site` reads the same copy.
fn count_before(mf: &PhysMachFunction, pos: usize, r: u8) -> Option<u64> {
    if pos == 0 {
        return None;
    }
    match copy_src(&mf.ops[pos - 1], r) {
        Some(src) => const_before(mf, pos - 1, src),
        None => const_before(mf, pos, r),
    }
}

/// The code at label `l` is exactly the propagation block (T11): `MovRI cret, THE_NON_VALUE`,
/// `FrameExit { frame }` with the function's own frame (none in a frameless function), `Ret`;
/// non-cut labels between them are not instructions.
fn prop_block(p: &Prod, mf: &PhysMachFunction, l: u32) -> bool {
    let at = if (l as usize) < p.label_pos.len() { p.label_pos[l as usize] } else { NOPOS };
    if at == NOPOS {
        return false;
    }
    prop_from(p, mf, at + 1)
}

/// The ops from `at` on are the propagation block (`prop_block`, past its label).
/// After `MovRI cret, THE_NON_VALUE`, follows at most one tail-merged `Jmp`
/// (forward or backward) (`CUT-RAISE-PROP-CHAIN`: `MovRI cret, THE_NON_VALUE; Jmp l` to `[FrameExit]; Ret`).
fn prop_from(p: &Prod, mf: &PhysMachFunction, at: usize) -> bool {
    let cret = p.ri.cret;
    // 0: want the `MovRI`, 1: the `FrameExit`, 2: the `Ret`, 3: matched, 4: not.
    let mut state: u8 = 0;
    let mut i = at;
    let mut hopped = false;
    while state < 3 && i < mf.ops.len() {
        match mf.ops[i] {
            MachOp::Label(x) => {
                if cut_of(p, x) != NONE {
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
            MachOp::Jmp { label } => {
                let tgt = if (label as usize) < p.label_pos.len() { p.label_pos[label as usize] } else { NOPOS };
                if !hopped && state > 0 && tgt != NOPOS && tgt != i && tgt < mf.ops.len() {
                    hopped = true;
                    i = tgt;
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

/// The op after the `CallRt Raise` at `pos` is a `Jmp` to the propagation block (`prop_block`): the
/// function returns `THE_NON_VALUE` out of its own frame, not a value.
fn raise_leaves(p: &Prod, mf: &PhysMachFunction, pos: usize) -> bool {
    if pos + 1 >= mf.ops.len() {
        return false;
    }
    match mf.ops[pos + 1] {
        MachOp::Jmp { label } => prop_block(p, mf, label),
        _ => false,
    }
}

/// **T11 / E2-PPROP**: the `CmpRI cret, k` at `pos - 1` and `Jcc Eq label` at `pos`, right
/// after a call, is that call's exception check: `k = THE_NON_VALUE` after a direct call,
/// `call_bif_direct`, the `CallInd` to a resolved MFA or `Send`; `k = 0` after the
/// `ApplyMfaPacked` or `ApplyMfa` resolver; and `label` is exactly the propagation block (`prop_block`).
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
        MachOp::CallInd { .. } => k == nv && p.last_callind == at,
        MachOp::CallRt { sym: RtSym::Send, .. } => k == nv,
        // A runtime-table row's failure sentinel (T14); through the shared primitive thunk, the
        // primitive's (`prim_exc_value`).
        MachOp::CallRt { sym, .. } => rt_exc_value(p, mf, at, sym, k),
        _ => false,
    }
}

/// The runtime call `CallRt sym` at `at` signals an exception by result `k`: its row's failure
/// sentinel; for a `PrimDispatch` row (the shared primitive thunk) the sentinel of the primitive
/// its descriptor names, not the thunk's (a `Query`'s answer is `cret`, `0` included).
fn rt_exc_value(p: &Prod, mf: &PhysMachFunction, at: usize, sym: RtSym, k: u64) -> bool {
    use crate::mach_verify::linear::table::{rt_row, RtResult};
    match rt_row(crate::abi_names::native_thunk::NativeThunk::from_rt(sym)) {
        Some(row) => match row.result {
            RtResult::PrimDispatch => prim_exc_value(p, mf, at, k),
            _ => row.fail_sentinel == Some(k),
        },
        None => false,
    }
}

/// The `CallRt Prim` at `at` signals an exception by result `k`: the admitted primitive its
/// descriptor names has failure sentinel `k` (`table::prim_fail_sentinel`). No descriptor or no
/// row: false (the call itself is refused, `ERR_CALLRT`).
fn prim_exc_value(p: &Prod, mf: &PhysMachFunction, at: usize, k: u64) -> bool {
    match prim_desc_before(mf, at, p.ri.args[1]) {
        Some((code, _)) => match crate::mach_verify::linear::table::prim_row(code) {
            Some(r) => {
                if matches!(r.result, crate::mach_verify::linear::table::PrimResult::XRegsTail) {
                    if let Some(raw) = count_before(mf, at, p.ri.args[2]) {
                        if (raw & crate::abi_names::PRIM_BRANCH_ONLY) != 0 {
                            return false;
                        }
                    }
                }
                crate::mach_verify::linear::table::prim_fail_sentinel(r) == Some(k)
            }
            None => false,
        },
        None => false,
    }
}

/// `FrameExitPost` at stack offset `s` with frame `f`: the flags are unknown and each saved
/// CSR is reloaded from its slot.
fn frame_exit_writes(mf: &PhysMachFunction, ar: &mut Arena, s: i64, f: i64) -> Vec<Write> {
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
    ws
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
    /// An argument move was seen: a later save would save the argument, not the value.
    moved: bool,
    gc_alloc: bool,
    collects: bool,
    has_words: bool,
    words: u64,
    sp: u32,
    back: u32,
    saves: Vec<(u32, i32)>,
    loads: Vec<(u32, i32)>,
}

/// Is `r` an x86-64 callee-saved register (`X86_CSR`)? A stub saves none: they survive the call, and a
/// register root of the safepoint row is one, which the collection relocates in place (a restore
/// from a slot the collection does not relocate would put the stale word back).
fn is_x86_csr(r: u8) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < X86_CSR.len() {
        if X86_CSR[k] == r {
            found = true;
        }
        k += 1;
    }
    found
}

/// One op of the stub scan (`stub_at`) at `sc.i`.
#[allow(clippy::manual_is_multiple_of, clippy::match_like_matches_macro)] // `%` and explicit `match` for Aeneas extraction.
fn stub_scan_op(p: &Prod, mf: &PhysMachFunction, frame: i64, sc: &mut StubScan) {
    sc.steps += 1;
    let op = mf.ops[sc.i].clone();
    match op {
        MachOp::Store { src, base, off } => {
            // A save slot is a whole word of the frame (8-aligned: the collector's stack scan, and
            // `RowSat`'s stack clause, are per aligned word).
            let in_frame = (off as i64) >= 0 && (off as i64) + 8 <= frame && (off as i64) % 8 == 0;
            // A save after an argument move would save the argument, not the value it restores;
            // `sp` and `ctx` are pinned across the collection, so a stub saves neither. Nor `heap`
            // and `reds`, which the runtime call sets: a restore would put the old heap top back,
            // while the `Gc` step takes the register's word after it as the new one.
            if sc.called || sc.moved || base != p.ri.sp || !in_frame || src == p.ri.sp || src == p.ri.ctx || src == p.ri.heap || src == p.ri.reds || is_x86_csr(src) {
                sc.ok = false;
            } else {
                sc.saves.push((src as u32, off));
            }
        }
        MachOp::MovRR { dst, .. } => {
            if sc.called || !is_arg_reg(p, dst) {
                sc.ok = false;
            }
            sc.moved = true;
            // The word count is no immediate any more.
            if dst == p.ri.args[1] {
                sc.has_words = false;
            }
        }
        MachOp::MovRI { dst, imm } => {
            if sc.called || !is_arg_reg(p, dst) {
                sc.ok = false;
            }
            sc.moved = true;
            if dst == p.ri.args[1] {
                sc.has_words = true;
                sc.words = imm;
            }
        }
        MachOp::CallRt { sym, safepoint } => {
            // `CallRt GrowStack` is never lowered (stack growth is `MachOp::GrowStack`, row R-GROW) and has
            // no MachEv row: it is not a stub call.
            let rt = sym == RtSym::Yield || sym == RtSym::GcAlloc;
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
            // The growth's `Gc` step keeps every argument register at the word it had at the branch
            // and has no saved register: a move or a save before it is no growth stub.
            if sc.called || sc.moved || !sc.saves.is_empty() {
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
            let hop_ok = if !sc.saves.is_empty() {
                true
            } else if to != NOPOS && to + 1 < mf.ops.len() {
                match mf.ops[to + 1] {
                    MachOp::Jmp { .. } => true,
                    _ => false,
                }
            } else {
                false
            };
            if !sc.called {
                sc.ok = false;
            } else if !sc.hopped && sc.loads.is_empty() && cut_of(p, label) == NONE && to != NOPOS && hop_ok {
                // Into another stub's shared restore tail (once): the scan goes on there.
                sc.hopped = true;
                sc.i = to;
            } else {
                sc.back = label;
            }
        }
        // A label inside the stub (another stub's shared restore tail): not an instruction.
        MachOp::Label(x) => {
            if cut_of(p, x) != NONE {
                sc.ok = false;
            }
        }
        _ => sc.ok = false,
    }
    sc.i += 1;
}

/// **T6**: the cold stub at label `l`: saves (`Store r, [sp + off]`: each register once, in an
/// 8-aligned slot in the frame; never sp, ctx, heap, reds or a callee-saved one), argument moves
/// (`MovRR` / `MovRI` into argument registers), one runtime yield / GC / stack growth (a growth
/// with no save and no move before it), restores (`Load`) that undo the saves exactly (same
/// registers, same slots), `Jmp back`. Else: no stub.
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
        moved: false,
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
    // A stub that jumps back to its own label is a loop: the branch taken is at `back` already, and
    // the machine goes on there before the runtime call, which the `Gc` step says was made.
    if !ok || back == NONE || back == l || saves.len() != loads.len() {
        return None;
    }
    // The save slots are pairwise apart: two saves into one slot would restore the first
    // register with the second's word.
    let mut a = 0;
    while a < saves.len() && ok {
        let mut b = a + 1;
        while b < saves.len() {
            // Each register is saved once: its restore then reads the one slot it went to.
            if slot_overlaps(saves[a].1 as i64, saves[b].1 as i64) || saves[a].0 == saves[b].0 {
                ok = false;
            }
            b += 1;
        }
        a += 1;
    }
    if !ok {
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
    let mut slots: Vec<i32> = Vec::new();
    let mut k = 0;
    while k < saves.len() {
        slots.push(saves[k].1);
        k += 1;
    }
    if ok {
        Some(Stub { sp, collects, regs, back, alloc_words: if gc_alloc { words } else { None }, slots })
    } else {
        None
    }
}

/// Does `[a, a + 8)` overlap `[b, b + 8)`?
fn slot_overlaps(a: i64, b: i64) -> bool {
    a - b < 8 && b - a < 8
}

/// A stub's save slots against the frame (T6, STUB-SLOT): each lies below the CSR save slots at
/// the top of the frame, and a stack-slot root of its safepoint row either is a save slot or is
/// apart from every one (the stub writes its save slots behind the `Gc` step's back, so its
/// `roots` leave them out: the checker carries no word there).
fn stub_slots_ok(mf: &PhysMachFunction, stub: &Stub) -> bool {
    let csr_lo = (mf.frame_size as i64) - 8 * (saved_csrs(mf).len() as i64);
    let mut ok = true;
    let mut k = 0;
    while k < stub.slots.len() {
        if (stub.slots[k] as i64) + 8 > csr_lo {
            ok = false;
        }
        k += 1;
    }
    if stub.sp != NONE && (stub.sp as usize) < mf.safepoints.len() {
        let rs = &mf.safepoints[stub.sp as usize].roots;
        let mut i = 0;
        while i < rs.len() {
            if let GcLocKind::StackSlot = rs[i].loc_kind {
                let q = rs[i].reg_or_slot as i64;
                let mut j = 0;
                while j < stub.slots.len() {
                    let o = stub.slots[j] as i64;
                    if q != o && slot_overlaps(q, o) {
                        ok = false;
                    }
                    j += 1;
                }
            }
            i += 1;
        }
    }
    ok
}

/// Is `[sp + off]` a stack-slot root of safepoint row `sp`?
fn row_has_slot(mf: &PhysMachFunction, sp: u32, off: i32) -> bool {
    let mut hit = false;
    if (sp as usize) < mf.safepoints.len() {
        let rs = &mf.safepoints[sp as usize].roots;
        let mut i = 0;
        while i < rs.len() {
            if let GcLocKind::StackSlot = rs[i].loc_kind {
                if rs[i].reg_or_slot as i64 == off as i64 {
                    hit = true;
                }
            }
            i += 1;
        }
    }
    hit
}

/// A stub's saved registers at its safepoint (T6, STUB-SLOT): a register whose save slot is a
/// stack-slot root of the row is a root (the collector relocates the slot, the stub restores the
/// register from it); any other (an unboxed scalar, a constant) is `kept`, so the boundary keeps a
/// GC-stable word and rebinds any other. A stack growth (`NONE`) has neither.
fn stub_reg_split(mf: &PhysMachFunction, stub: &Stub) -> (Vec<Loc>, Vec<Loc>) {
    let mut roots: Vec<Loc> = Vec::new();
    let mut kept: Vec<Loc> = Vec::new();
    if stub.sp != NONE {
        let mut i = 0;
        while i < stub.regs.len() {
            if i < stub.slots.len() && row_has_slot(mf, stub.sp, stub.slots[i]) {
                roots.push(Loc::Reg(stub.regs[i]));
            } else {
                kept.push(Loc::Reg(stub.regs[i]));
            }
            i += 1;
        }
    }
    (roots, kept)
}

/// A stub's `Gc` roots: for a stack growth (`NONE`) the argument registers (`gc_roots NONE`), at
/// a safepoint `stub_gc_roots`.
fn stub_roots(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, s: i64, stub: &Stub, reg_roots: Vec<Loc>) -> Vec<Loc> {
    if stub.sp == NONE {
        gc_roots(p, mf, ar, NONE, s)
    } else {
        stub_gc_roots(mf, ar, s, stub, reg_roots)
    }
}

/// A stub's `Gc` roots at a safepoint: its root registers (`stub_reg_split`), then the safepoint's
/// own roots in their order (`stub_row_roots`: without the row's slots at a save slot's offset),
/// without the stub's registers and without duplicates.
fn stub_gc_roots(mf: &PhysMachFunction, ar: &mut Arena, s: i64, stub: &Stub, reg_roots: Vec<Loc>) -> Vec<Loc> {
    let mut rs = reg_roots;
    let more = stub_row_roots(mf, ar, stub.sp, s, &stub.slots);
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
}

/// The registers of an inline heap check `Lea t, [heap + n]; Load l, [ctx + HEAP_LIMIT]; CmpRR t, l`:
/// `t` and `l` are two registers (else the limit is compared with itself), neither is `heap` (else
/// the check has moved the heap top it is about) nor `ctx`.
fn heap_check_regs(p: &Prod, t: u8, l: u8) -> bool {
    t != l && t != p.ri.heap && l != p.ri.heap && t != p.ri.ctx && l != p.ri.ctx
}

/// The heap room a `GcAlloc` stub's `Gc` step guarantees (T6): the inline heap check before the
/// `Jcc Ugt stub` at `pos` is exactly `Lea t, [heap + n]; Load l, [ctx + HEAP_LIMIT];
/// CmpRR t, l`, and the stub asks `GcAlloc` for `n / 8` words. Then on either path, after the
/// step, `heap_top + n <= heap_limit` (the compare not taken, or the runtime's `GcAlloc`
/// contract). Anything else: 0 (no room known), as when the check does not compare the new heap top
/// with the limit (`heap_check_regs`).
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
                        && heap_check_regs(p, t, l)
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

/// The conditions a `SetCC` may read (`one_op`): every compare condition, not the multiply overflow
/// nor a `FloatCmp` parity condition.
#[allow(clippy::match_like_matches_macro)] // An explicit `match` (no macro) for the extraction.
fn setcc_cond_ok(c: &Cond) -> bool {
    match c {
        Cond::MulOvf | Cond::Unord | Cond::Ord => false,
        _ => true,
    }
}

/// `MachEv.Prog.FrameFits` for a nonzero frame on x86-64: `8 * |saved CSRs| <= frame_size`,
/// `frame_size < 2^31`, and `frame_size % 8 == 0`.
#[allow(clippy::manual_is_multiple_of)] // `%`, which Aeneas translates (`is_multiple_of` it does not).
fn frame_fits(mf: &PhysMachFunction) -> bool {
    let n = saved_csrs(mf).len() as u64;
    let f = mf.frame_size as u64;
    8 * n <= f && f < (1u64 << 31) && f % 8 == 0
}

/// The stack offset segment `block` starts at (`produce`'s `sps`): 0 for the entry, the frame's
/// `-frame_size` for every other cut of a function that enters a frame, else 0. A segment ending
/// `Edge { block }` must reach it at that offset, else `ERR_FRAME` (P1 12-16 10:00, V2).
fn edge_offset(p: &Prod, mf: &PhysMachFunction, block: u32) -> i64 {
    if block == 0 || p.frame.is_none() {
        0
    } else {
        -(mf.frame_size as i64)
    }
}

/// `SegEnd::Edge { block }` at stack offset `s`, refused (`ERR_FRAME`) when `s` is not the offset
/// the segment of `block` starts at (`edge_offset`).
fn push_edge(p: &mut Prod, mf: &PhysMachFunction, block: u32, s: i64) -> Result<u32, u16> {
    if s != edge_offset(p, mf, block) {
        return Err(ERR_FRAME);
    }
    push_end(p, SegEnd::Edge { block, args: Vec::new() })
}

/// The cut a jump to label `l` ends at, or `NONE`.
fn cut_of(p: &Prod, l: u32) -> u32 {
    if (l as usize) < p.cut_of.len() {
        p.cut_of[l as usize]
    } else {
        NONE
    }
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
            let c = cut_of(p, *l);
            if pos != start && c != NONE {
                let e = push_edge(p, mf, c, s)?;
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
            let fl = ar.intern(Node::Mul(a, b));
            Ok(Op::Step(StepKind::Float, two(reg_write(p, *dst, r)?, Write { loc: Loc::Flags, val: fl })))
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
            // The resolver's failure check (E2-APPLYMFA-RESTATE) is part of the call its barrier
            // stands for, as the folded `Jcc` and the `CallInd` are: no step. The barrier leaves
            // the flags unknown (`call_clobbers`), as the machine does after the `CallInd`.
            if after_packed_resolver(mf, pos) && (resolver_call_at(p, mf, pos - 1) || resolver_handler_call_at(p, mf, pos - 1)) {
                return Ok(Op::Goto(pos + 1));
            }
            let x = reg(p, ar, *a, s);
            let y = ar.imm(*imm as i64 as u64);
            let fl = ar.intern(Node::Sub(x, y));
            Ok(Op::Step(StepKind::Float, one(Write { loc: Loc::Flags, val: fl })))
        }
        MachOp::SetCC { cond, dst } => {
            // The `SetCC` node reads compare flags only: the multiply overflow (`MulOvf`, which
            // lowering reads only through `Jcc`) and the `FloatCmp` parity conditions are refused
            // (E2-SEGSOUND-PREMISES (3), `OpPrem.setcc`).
            if !setcc_cond_ok(cond) {
                return Err(ERR_OP);
            }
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
            // other frame words are unconstrained; the flags are unknown. Only the function's own
            // frame, entered at offset 0 (`ERR_FRAME`).
            if *frame != mf.frame_size || *frame == 0 || s != 0 {
                return Err(ERR_FRAME);
            }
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
            // flags are unknown. Only the function's own frame, left at offset `-frame_size`
            // (`ERR_FRAME`): the offset is back at 0 after it.
            if *frame != mf.frame_size || s != -(mf.frame_size as i64) || !ends_after_exit(mf, pos) {
                return Err(ERR_FRAME);
            }
            let f = *frame as i64;
            let ws = frame_exit_writes(mf, ar, s, f);
            *sp = s + f;
            Ok(Op::Step(StepKind::Float, ws))
        }
        MachOp::GrowStack { .. } => {
            let args: Vec<u32> = arg_regs(p);
            push_rt_clobbers(p, first, prev, &args)?;
            let roots = gc_roots(p, mf, ar, NONE, s);
            Ok(Op::Step(StepKind::Gc { sp: NONE, roots, kept: Vec::new(), room: 0 }, Vec::new()))
        }
        MachOp::CallRt { sym: RtSym::Yield | RtSym::GcAlloc, safepoint } => {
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
            p.resolver_pos = pos;
            if tail_mfa_at(p, mf, pos) {
                // `TailMfa`: one `B_CALL_BIF` barrier on the X registers, then the return of
                // its result.
                let (m, f, n) = match p.resolved {
                    Some(x) => x,
                    None => (0, 0, 0),
                };
                // Its `FrameExit` leaves the function's own frame, as a plain one does (`ERR_FRAME`), so
                // the tail jump runs at the entry stack pointer.
                if !own_frame_exit(mf, pos + 3, s) {
                    return Err(ERR_FRAME);
                }
                let r0 = p.ri.rets[0] as u32;
                let ws = call_clobbers(p, ar, &[r0]);
                let roots = call_roots(p, mf, ar, pos, s);
                let b = if admitted_builtin(atoms, m, f, n) {
                    let args = xreg_words(ar, n)?;
                    push_step(p, StepKind::Barrier { op: B_CALL_BIF, imm: two(m as u64, f as u64), args, roots }, ws)?
                } else {
                    if !packed_tail_apply_ok(atoms, m, f, n) {
                        return Err(ERR_PACKED_MFA_TAIL);
                    }
                    let args = xreg_words(ar, n)?;
                    push_step(p, StepKind::Barrier { op: B_TAIL_APPLY, imm: two(m as u64, f as u64), args, roots }, ws)?
                };
                link(p, first, *prev, b);
                *prev = b;
                // The `FrameExit` before the `TailJmpInd`: each saved CSR is reloaded from its
                // slot (as a plain `FrameExit`), so the exit hands back the slot's word.
                if let MachOp::FrameExit { frame } = mf.ops[pos + 3] {
                    let ws = frame_exit_writes(mf, ar, s, frame as i64);
                    let x = push_step(p, StepKind::Float, ws)?;
                    link(p, first, *prev, x);
                    *prev = x;
                }
                let v = ar.intern(in_reg(r0));
                let e = push_end(p, SegEnd::Return { vals: one(v) })?;
                link(p, first, *prev, e);
                return Ok(Op::Done);
            }
            // The non-tail resolver (E2-APPLYMFA-RESTATE): `ApplyMfaPacked; CmpRI cret, 0; Jcc Eq;
            // CallInd cret` is one call. On a cache hit the resolver runs the BIF / NIF itself and
            // returns `beamc_xret` (the `CallInd` only hands back `x_regs[0]`); otherwise it
            // returns the callee's x-entry and the `CallInd` runs it. Either way the source call is
            // the whole span: one `B_CALL_BIF [m, f]` barrier here, on the X registers; the
            // `CallInd` adds no step (`call_ind`).
            if !resolver_call_at(p, mf, pos) {
                return Err(ERR_CALLIND_UNRESOLVED);
            }
            let (m, f, n) = match p.resolved {
                Some(x) => x,
                None => (0, 0, 0),
            };
            // Only an admitted builtin target (the constant MFA in `ADMITTED`, `f0_builtin`: the
            // model's builtin branch, `RowSem.applyMfa`'s `F0Builtin`, and the runtime gate's
            // list, R-RT-BIF-GATE; every row is an OTP BIF, resolved before the exports): the call
            // runs inside the resolver, collecting under the resolver's safepoint, and the
            // `CallInd` goes to `beamc_xret`. An export (its callee runs at the `CallInd`) or an
            // unknown target (`undef`): refused.
            if !admitted_builtin(atoms, m, f, n) {
                return packed_export_call(p, mf, ar, pos, s, atoms, m, f, n);
            }
            let args = xreg_words(ar, n)?;
            let r0 = p.ri.rets[0] as u32;
            let ws = call_clobbers(p, ar, &[r0]);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: B_CALL_BIF, imm: two(m as u64, f as u64), args, roots }, ws))
        }
        MachOp::CallInd { reg, .. } => call_ind(p, mf, pos, *reg),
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
            let imm = direct_imm(*func, own_check(p, mf, pos));
            Ok(Op::Step(StepKind::Barrier { op: B_CALL_DIRECT, imm, args, roots }, ws))
        }
        // T4.
        MachOp::Jmp { label } => {
            let at = label_at(p, *label);
            if at == NOPOS {
                return Err(ERR_MISSING_LABEL);
            }
            let c = cut_of(p, *label);
            if c != NONE {
                let e = push_edge(p, mf, c, s)?;
                link(p, first, *prev, e);
                return Ok(Op::Done);
            }
            Ok(Op::Goto(at))
        }
        MachOp::Jcc { cond, label } => {
            if arith_check(&mf.ops, p.ri.cret, pos) {
                return past_check(p, mf, pos, *label);
            }
            if pos >= 2 && p.resolver_pos == pos - 2 && resolver_handler_call_at(p, mf, pos - 2) {
                return Ok(Op::Goto(pos + 1));
            }
            jcc(p, mf, ar, pos, s, *cond, *label, on_path, first, prev, sub)
        }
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
            // C ABI (ctx, class, reason): the exception leaves the function. The runtime call returns
            // to the next op, which must go on to the propagation block.
            if !raise_leaves(p, mf, pos) {
                return Err(ERR_RAISE_TAIL);
            }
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
        // `b` (`exact`: `=:=`). The call runs on the scheduler's OS stack and may write the
        // process context (`MachEv.osBodyRow`, R-RT-OSBODY) but does not collect: one
        // `Barrier { B_BIFCMP, [exact], [a, b, e] }` (`e` the flag register's word), a target-only
        // epoch boundary (BIFCMP-FLOAT-NOT-BARRIER); its writes: `cret` the comparison
        // (`TermCmp`, resolved before the boundary), the other caller-saved registers and the
        // flags clobbered, `heap` / `reds` kept (`call_clobbers_pinned_kept`, BIFCMP-ROW-TRUSTED 4).
        MachOp::CallRt { sym: RtSym::BifCmp, .. } => {
            let exact = match const_before(mf, pos, p.ri.args[3]) {
                Some(0) => 0,
                Some(1) => 1,
                _ => return Err(ERR_BIFCMP_EXACT),
            };
            let a = reg(p, ar, p.ri.args[1], s);
            let b = reg(p, ar, p.ri.args[2], s);
            // The flag register's node too, so the flag can be read off the segment's state.
            let e = reg(p, ar, p.ri.args[3], s);
            let cret = p.ri.cret as u32;
            let mut ws = call_clobbers_pinned_kept(p, ar, &[cret]);
            ws[0].val = ar.intern(term_cmp_seg(exact, a, b));
            let mut args = Vec::new();
            args.push(a);
            args.push(b);
            args.push(e);
            // The stack pointer at the call (NONCOLLECT-FRAME-CARRY: the frame above it is kept).
            args.push(sp_node(ar, s));
            Ok(Op::Step(StepKind::Barrier { op: B_BIFCMP, imm: one(exact as u64), args, roots: Vec::new() }, ws))
        }
        // T14: a runtime entry whose row in the runtime-entry table (`RT_ENTRIES`) is a producer
        // pattern (`CallRt sym ⇒ Barrier{row}`).
        MachOp::CallRt { sym: RtSym::ApplyMfa, .. } => {
            if resolver_call_at(p, mf, pos) {
                apply_call(p, mf, ar, pos, s, B_CALL_APPLY, 2)
            } else if resolver_handler_call_at(p, mf, pos) {
                apply_handler_call(p, mf, ar, pos, s, B_CALL_APPLY, 2)
            } else {
                apply_tail(p, mf, ar, pos, s, first, prev, B_TAIL_APPLY, 2)
            }
        }
        MachOp::CallRt { sym: RtSym::ApplyFun, .. } => {
            if resolver_call_at(p, mf, pos) {
                apply_call(p, mf, ar, pos, s, B_CALL_FUN, 1)
            } else {
                apply_tail(p, mf, ar, pos, s, first, prev, B_TAIL_FUN, 1)
            }
        }
        MachOp::CallRt { sym: RtSym::BsStartMatch, .. } => bs_call(p, mf, ar, pos, s, B_BS_START, false),
        MachOp::CallRt { sym: RtSym::BsMatch, .. } => bs_call(p, mf, ar, pos, s, B_BS_MATCH, true),
        MachOp::CallRt { sym, .. } => rt_row_call(p, mf, sigs, ar, pos, s, *sym),
        _ => Err(ERR_OP),
    }
}

/// Op `at` is a `FrameExit` of the function's frame, at stack offset `-frame_size` (`sp`).
fn own_frame_exit(mf: &PhysMachFunction, at: usize, sp: i64) -> bool {
    match mf.ops[at] {
        MachOp::FrameExit { frame } => frame == mf.frame_size && sp == -(mf.frame_size as i64),
        _ => false,
    }
}

/// `CallRt ApplyMfa` or `CallRt ApplyFun` at `pos` with the resolver's tail shape (`tail_mfa_at`):
/// `ctx`, the target's `lead` words (`m, f`, or the fun) and `n` in the argument registers, the call's
/// arguments in the X registers. One barrier `op` (`B_TAIL_APPLY`, `B_TAIL_FUN`) at the
/// resolver, then the exit's reloads and the return of its result, as `TailMfa`. The resolver answers
/// `beamc_xret` after running a builtin, whose value the jump returns; or an export's x-entry, which
/// the jump enters in this function's place: there the source's row is the tail call itself, made at
/// the `End`. `erlang:apply/2,3` may be the target: the resolver unwraps it, as the source's row does, and
/// may then answer a local fun's x-entry, entered the same way, as does a call of a local fun.
#[allow(clippy::too_many_arguments)]
fn apply_tail(p: &mut Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64, first: &mut u32, prev: &mut u32, op: u32, lead: usize) -> Result<Op, u16> {
    let n = match count_before(mf, pos, p.ri.args[lead + 1]) {
        Some(k) => k,
        None => return Err(ERR_CALLRT),
    };
    if n > CTX_X_REG_COUNT as u64 {
        return Err(ERR_CALLRT);
    }
    if !tail_mfa_at(p, mf, pos) {
        return Err(ERR_CALLRT);
    }
    if !own_frame_exit(mf, pos + 3, s) {
        return Err(ERR_FRAME);
    }
    let args = apply_words(p, ar, lead, n as u32, s)?;
    let r0 = p.ri.rets[0] as u32;
    let ws = call_clobbers(p, ar, &[r0]);
    let roots = call_roots(p, mf, ar, pos, s);
    let b = push_step(p, StepKind::Barrier { op, imm: Vec::new(), args, roots }, ws)?;
    link(p, first, *prev, b);
    let ws = frame_exit_writes(mf, ar, s, mf.frame_size as i64);
    let x = push_step(p, StepKind::Float, ws)?;
    link(p, first, b, x);
    *prev = x;
    let v = ar.intern(in_reg(r0));
    let e = push_end(p, SegEnd::Return { vals: one(v) })?;
    link(p, first, x, e);
    Ok(Op::Done)
}

/// A non-tail packed-MFA call whose target is not an admitted builtin: emitted as a `B_CALL_APPLY`
/// barrier with constant encoded `[m, f]` lead words and the `n` X-register arguments, reusing
/// `apply_call`'s `same_safepoint` invariant (`CallInd` adds no step). An atom outside `atoms` or
/// `erlang:apply/2,3` is still refused (`ERR_PACKED_MFA_NONTAIL`, matching `MachEv.resolveMfaPre`
/// and `xWritesX0`).
fn is_erlang_apply(module: &str, function: &str, n: u32) -> bool {
    (n == 2 || n == 3)
        && crate::beam::keys::cmp_bytes(module.as_bytes(), b"erlang") == 0
        && crate::beam::keys::cmp_bytes(function.as_bytes(), b"apply") == 0
}

fn packed_export_call(
    p: &mut Prod,
    mf: &PhysMachFunction,
    ar: &mut Arena,
    pos: usize,
    s: i64,
    atoms: &[String],
    m: u32,
    f: u32,
    n: u32,
) -> Result<Op, u16> {
    if (m as usize) >= atoms.len() || (f as usize) >= atoms.len() {
        return Err(ERR_PACKED_MFA_NONTAIL);
    }
    if is_erlang_apply(&atoms[m as usize], &atoms[f as usize], n) {
        return Err(ERR_PACKED_MFA_NONTAIL);
    }
    // `MachEv.resolveMfa` takes the builtin branch for `F0Builtin ∨ F0ArgBuiltin`, so a non-tail
    // `B_CALL_APPLY` export call must also exclude argument-row builtins.
    if crate::mach_verify::linear::table::arg_row_from(
        &atoms[m as usize],
        &atoms[f as usize],
        n as usize,
        0,
    )
    .is_some()
    {
        return Err(ERR_PACKED_MFA_NONTAIL);
    }
    if !same_safepoint(mf, call_safepoint(mf, pos), call_safepoint(mf, pos + 3)) {
        return Err(ERR_APPLY_ROOTS);
    }
    let mut args: Vec<u32> = Vec::new();
    args.push(ar.imm(crate::abi::encode_atom(m)));
    args.push(ar.imm(crate::abi::encode_atom(f)));
    let xs = xreg_words(ar, n)?;
    let mut i = 0;
    while i < xs.len() {
        args.push(xs[i]);
        i += 1;
    }
    let r0 = p.ri.rets[0] as u32;
    let ws = call_clobbers(p, ar, &[r0]);
    let roots = call_roots(p, mf, ar, pos, s);
    Ok(Op::Step(StepKind::Barrier { op: B_CALL_APPLY, imm: Vec::new(), args, roots }, ws))
}

/// `CallRt ApplyMfa` or `CallRt ApplyFun` at `pos` with the resolver's call shape (`resolver_call_at`):
/// the registers as `apply_tail`'s. One barrier `op` (`B_CALL_APPLY`, `B_CALL_FUN`) at the
/// resolver for the whole call, as the packed resolver's (`call_ind` adds no step). The resolver runs a
/// builtin itself and answers `beamc_xret`; or it answers an export's x-entry, which the `CallInd` runs.
/// So the call collects under two safepoints, the resolver's and the `CallInd`'s: one barrier has one
/// list of roots, so they must be the same.
fn apply_call(p: &mut Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64, op: u32, lead: usize) -> Result<Op, u16> {
    let n = match count_before(mf, pos, p.ri.args[lead + 1]) {
        Some(k) => k,
        None => return Err(ERR_CALLRT),
    };
    if n > CTX_X_REG_COUNT as u64 {
        return Err(ERR_CALLRT);
    }
    if !same_safepoint(mf, call_safepoint(mf, pos), call_safepoint(mf, pos + 3)) {
        return Err(ERR_APPLY_ROOTS);
    }
    let args = apply_words(p, ar, lead, n as u32, s)?;
    p.resolved = None;
    p.resolver_pos = pos;
    let r0 = p.ri.rets[0] as u32;
    let ws = call_clobbers(p, ar, &[r0]);
    let roots = call_roots(p, mf, ar, pos, s);
    Ok(Op::Step(StepKind::Barrier { op, imm: Vec::new(), args, roots }, ws))
}

/// `CallRt ApplyMfa` at `pos` inside a `try/catch` handler: the resolver's failure jump branches
/// to a cold trampoline `l_rerr: MovRI cret, TERM_THE_NON_VALUE; Jmp l_chk` that converges at
/// `Label(l_chk)` right before the `CallInd`'s `CmpRI cret, THE_NON_VALUE; Jcc Eq, h1` check
/// into the non-propagation handler label `h1`.
fn resolver_handler_call_at(p: &Prod, mf: &PhysMachFunction, pos: usize) -> bool {
    if pos + 6 >= mf.ops.len() {
        return false;
    }
    let cmp0_ok = match mf.ops[pos + 1] {
        MachOp::CmpRI { a, imm } => a == p.ri.cret && imm == 0,
        _ => false,
    };
    let l_rerr = match mf.ops[pos + 2] {
        MachOp::Jcc { cond: Cond::Eq, label } => label,
        _ => NONE,
    };
    let call_ok = match mf.ops[pos + 3] {
        MachOp::CallInd { reg, .. } => reg == p.ri.cret,
        _ => false,
    };
    let l_chk = match mf.ops[pos + 4] {
        MachOp::Label(label) => label,
        _ => NONE,
    };
    let cmp1_ok = match mf.ops[pos + 5] {
        MachOp::CmpRI { a, imm } => a == p.ri.cret && (imm as i64 as u64) == TERM_THE_NON_VALUE,
        _ => false,
    };
    let h1 = match mf.ops[pos + 6] {
        MachOp::Jcc { cond: Cond::Eq, label } => label,
        _ => NONE,
    };
    let tramp_ok = if l_rerr != NONE && l_chk != NONE && (l_rerr as usize) < p.label_pos.len() {
        let at = p.label_pos[l_rerr as usize];
        if at != NOPOS && at + 2 < mf.ops.len() {
            let mov_ok = match mf.ops[at + 1] {
                MachOp::MovRI { dst, imm } => dst == p.ri.rets[0] && imm == TERM_THE_NON_VALUE,
                _ => false,
            };
            let jmp_ok = match mf.ops[at + 2] {
                MachOp::Jmp { label } => label == l_chk,
                _ => false,
            };
            mov_ok && jmp_ok
        } else {
            false
        }
    } else {
        false
    };
    let not_stub = match stub_at(p, mf, h1) {
        None => true,
        Some(_) => false,
    };
    let rerr_not_stub = match stub_at(p, mf, l_rerr) {
        None => true,
        Some(_) => false,
    };
    let h1_is_cut = cut_of(p, h1) != NONE;
    let rerr_not_cut = cut_of(p, l_rerr) == NONE;
    let chk_not_cut = cut_of(p, l_chk) == NONE;
    cmp0_ok
        && call_ok
        && cmp1_ok
        && tramp_ok
        && h1 != NONE
        && h1_is_cut
        && rerr_not_cut
        && chk_not_cut
        && !prop_block(p, mf, h1)
        && not_stub
        && rerr_not_stub
}

/// Emits one `B_CALL_APPLY` barrier with `imm = [1]` (handler-edge mode) for a `try/catch`
/// `ApplyMfa` call sequence, recording `resolver_pos` so the following `CmpRI 0`, `Jcc Eq`, and
/// `CallInd` are absorbed individually as `Goto(pos + 1)` (preserving `goto_op` / `goto_next`).
#[allow(clippy::too_many_arguments)]
fn apply_handler_call(
    p: &mut Prod,
    mf: &PhysMachFunction,
    ar: &mut Arena,
    pos: usize,
    s: i64,
    op: u32,
    lead: usize,
) -> Result<Op, u16> {
    let n = match count_before(mf, pos, p.ri.args[lead + 1]) {
        Some(k) => k,
        None => return Err(ERR_CALLRT),
    };
    if n > CTX_X_REG_COUNT as u64 {
        return Err(ERR_CALLRT);
    }
    if !same_safepoint(mf, call_safepoint(mf, pos), call_safepoint(mf, pos + 3)) {
        return Err(ERR_APPLY_ROOTS);
    }
    let args = apply_words(p, ar, lead, n as u32, s)?;
    p.resolved = None;
    p.resolver_pos = pos;
    let r0 = p.ri.rets[0] as u32;
    let ws = call_clobbers(p, ar, &[r0]);
    let roots = call_roots(p, mf, ar, pos, s);
    Ok(Op::Step(StepKind::Barrier { op, imm: one(1), args, roots }, ws))
}

/// The words a dynamic call reads: its target's `lead` words (`m`, `f`, or the fun), and the X registers
/// of its `n` arguments.
fn apply_words(p: &Prod, ar: &mut Arena, lead: usize, n: u32, s: i64) -> Result<Vec<u32>, u16> {
    let mut args: Vec<u32> = Vec::new();
    args.push(reg(p, ar, p.ri.args[1], s));
    if lead == 2 {
        args.push(reg(p, ar, p.ri.args[2], s));
    }
    let xs = xreg_words(ar, n)?;
    let mut i = 0;
    while i < xs.len() {
        args.push(xs[i]);
        i += 1;
    }
    Ok(args)
}

/// Safepoints `a` and `b` have the same roots, in the same order.
fn same_safepoint(mf: &PhysMachFunction, a: u32, b: u32) -> bool {
    if (a as usize) >= mf.safepoints.len() || (b as usize) >= mf.safepoints.len() {
        return false;
    }
    let xs = &mf.safepoints[a as usize].roots;
    let ys = &mf.safepoints[b as usize].roots;
    let mut eq = xs.len() == ys.len();
    let mut i = 0;
    while i < xs.len() && eq {
        eq = same_root(&xs[i], &ys[i]);
        i += 1;
    }
    eq
}

fn same_root(a: &StackMapRoot, b: &StackMapRoot) -> bool {
    a.loc_kind == b.loc_kind && a.root_kind == b.root_kind && a.reg_or_slot == b.reg_or_slot
}

/// `m:f/n` (atom indices) is a builtin of the admitted table (`f0_builtin`).
fn admitted_builtin(atoms: &[String], m: u32, f: u32, n: u32) -> bool {
    if (m as usize) >= atoms.len() || (f as usize) >= atoms.len() {
        false
    } else {
        crate::mach_verify::linear::table::f0_builtin(&atoms[m as usize], &atoms[f as usize], n as usize)
    }
}

/// `m:f/n` (atom indices) may use `B_TAIL_APPLY`: both atoms are in the program's table, arity fits
/// the X registers, it is not `erlang:apply/2,3`, and it has no argument row (`ARG_ADMITTED`: the
/// proof's `BifLink` and `F0FetchApart` cover `f0_builtin` only).
#[allow(clippy::if_same_then_else)] // Separate branches for the extraction.
fn packed_tail_apply_ok(atoms: &[String], m: u32, f: u32, n: u32) -> bool {
    if (m as usize) >= atoms.len() || (f as usize) >= atoms.len() || n > CTX_X_REG_COUNT as u32 {
        false
    } else if atoms[m as usize] == "erlang" && atoms[f as usize] == "apply" && (n == 2 || n == 3) {
        false
    } else {
        crate::mach_verify::linear::table::arg_row_from(&atoms[m as usize], &atoms[f as usize], n as usize, 0).is_none()
    }
}

/// Is `ops[pos - 1]` an MFA resolver (the packed one, or `ApplyMfa`)?
fn after_packed_resolver(mf: &PhysMachFunction, pos: usize) -> bool {
    if pos == 0 {
        return false;
    }
    match mf.ops[pos - 1] {
        MachOp::CallFunc { func, .. } => func == THUNK_APPLY_MFA_PACKED,
        MachOp::CallRt { sym: RtSym::ApplyMfa | RtSym::ApplyFun, .. } => true,
        _ => false,
    }
}

/// `resolver; CmpRI cret, 0; Jcc Eq; CallInd cret` from the resolver at `pos`: the shape a
/// resolver's call has (E2-APPLYMFA-RESTATE). The `Jcc` is the resolver's failure check, folded
/// by `p_prop` (its failure is the call's).
fn resolver_call_at(p: &Prod, mf: &PhysMachFunction, pos: usize) -> bool {
    if pos + 3 >= mf.ops.len() {
        return false;
    }
    let cmp_ok = match mf.ops[pos + 1] {
        MachOp::CmpRI { a, imm } => a == p.ri.cret && imm == 0,
        _ => false,
    };
    // The failure branch goes exactly to the propagation block (the call's raise, `p_prop`).
    let jcc_ok = match mf.ops[pos + 2] {
        MachOp::Jcc { cond: Cond::Eq, label } => prop_block(p, mf, label),
        _ => false,
    };
    let call_ok = match mf.ops[pos + 3] {
        MachOp::CallInd { reg, .. } => reg == p.ri.cret,
        _ => false,
    };
    cmp_ok && jcc_ok && call_ok
}

/// `CallInd reg` at `pos`: the end of the call the resolver at `pos - 3` stands for (its barrier
/// is at the resolver), taken (cleared) here; no step. Only `resolver; CmpRI cret, 0; Jcc Eq;
/// CallInd cret` qualifies: the call's target is the resolver's result in `cret`, written by
/// nothing in between.
fn call_ind(p: &mut Prod, mf: &PhysMachFunction, pos: usize, reg: u8) -> Result<Op, u16> {
    let at = p.resolver_pos;
    if reg != p.ri.cret || at == NOPOS || pos < 3 || at != pos - 3 || (!resolver_call_at(p, mf, at) && !resolver_handler_call_at(p, mf, at)) {
        return Err(ERR_CALLIND_UNRESOLVED);
    }
    p.resolved = None;
    p.resolver_pos = NOPOS;
    p.last_callind = pos;
    Ok(Op::Goto(pos + 1))
}

/// The slow path of a term `+` / `-` / `*` at `pos`: the barrier `op` (`B_ADD` / `B_SUB` / `B_MUL`).
/// Non-collecting `B_ADD` / `B_SUB` pass the stack pointer as a 3rd arg with no roots;
/// collecting/suspending `B_MUL` carries safepoint roots with no `sp` arg.
/// Its exception check is folded (`past_check`): a failure leaves the function, as the source's does.
fn arith_call(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64, row: crate::mach_verify::linear::table::RtEntry) -> Result<Op, u16> {
    if s == 0 && mf.frame_size != 0 {
        return Err(ERR_CALLRT);
    }
    let j = restored_check(&mf.ops, p.ri.cret, pos);
    if j == NOPOS || !fails_out(p, mf, pos, j) {
        return Err(ERR_ARITH_CHECK);
    }
    let a = reg(p, ar, p.ri.args[1], s);
    let b = reg(p, ar, p.ri.args[2], s);
    let cret = p.ri.cret as u32;
    let ws = call_clobbers(p, ar, &[cret]);
    let mut args = Vec::new();
    args.push(a);
    args.push(b);
    let roots = if row.collects || row.suspends {
        call_roots(p, mf, ar, pos, s)
    } else {
        args.push(sp_node(ar, s));
        Vec::new()
    };
    Ok(Op::Step(StepKind::Barrier { op: row.barrier, imm: Vec::new(), args, roots }, ws))
}

/// `CallRt BsStartMatch` / `CallRt BsMatch` at `pos`: verifies the frame is set up and emits
/// `Barrier { B_BS_START | B_BS_MATCH, [], args, roots }`. `B_BS_MATCH` collects (`call_roots`);
/// `B_BS_START` does not. Both write the caller's 32-byte `BsMatchState` slot at `arg 1`.
fn bs_call(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64, op: u32, collects: bool) -> Result<Op, u16> {
    if s == 0 && mf.frame_size != 0 {
        return Err(ERR_CALLRT);
    }
    let ms = reg(p, ar, p.ri.args[1], s);
    let mut args = Vec::new();
    args.push(ms);
    if collects {
        args.push(reg(p, ar, p.ri.args[2], s));
        args.push(reg(p, ar, p.ri.args[3], s));
        args.push(reg(p, ar, p.ri.args[4], s));
    } else {
        args.push(reg(p, ar, p.ri.args[2], s));
    }
    let cret = p.ri.cret as u32;
    let ws = call_clobbers(p, ar, &[cret]);
    let roots = if collects {
        call_roots(p, mf, ar, pos, s)
    } else {
        Vec::new()
    };
    Ok(Op::Step(StepKind::Barrier { op, imm: Vec::new(), args, roots }, ws))
}

/// The `Jcc Eq` at `j`, on whether the word before it is `THE_NON_VALUE`, goes to the propagation block. No
/// path of the segment ends there, so the ops between the call at `pos` and the branch must leave the
/// caller's registers alone (`leaves_regs`).
fn fails_out(p: &Prod, mf: &PhysMachFunction, pos: usize, j: usize) -> bool {
    if !leaves_regs(p, mf, pos + 1, j) {
        return false;
    }
    prop_block(p, mf, eq_target(&mf.ops[j]))
}

/// The moves and loads from `from` up to `to` write only registers a function may leave with any word
/// (`free_reg`), and the loads read the frame, as a cold stub's do (T6).
fn leaves_regs(p: &Prod, mf: &PhysMachFunction, from: usize, to: usize) -> bool {
    let mut ok = true;
    let mut i = from;
    while i < to {
        if !op_leaves_regs(p, mf.saved_csr_mask, &mf.ops[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn op_leaves_regs(p: &Prod, mask: u8, op: &MachOp) -> bool {
    match op {
        MachOp::MovRR { dst, .. } => free_reg(p, mask, *dst),
        MachOp::Load { dst, base, .. } => {
            if *base != p.ri.sp {
                false
            } else {
                free_reg(p, mask, *dst)
            }
        }
        _ => true,
    }
}

/// `r` is no pinned register (`sp`, `ctx`, `heap`, `reds`), and no callee-saved register the frame does not
/// save (`csr_slots_of` of its `mask`, where `csr_homes_ok` at the call looks too; `FrameExit` puts the saved
/// ones back).
fn free_reg(p: &Prod, mask: u8, r: u8) -> bool {
    if r == p.ri.sp || r == p.ri.ctx || r == p.ri.heap || r == p.ri.reds {
        return false;
    }
    if !is_x86_csr(r) {
        return true;
    }
    let slots = csr_slots_of(mask);
    let mut saved = false;
    let mut k = 0;
    while k < slots.len() {
        if slots[k].0 == r as u32 {
            saved = true;
        }
        k += 1;
    }
    saved
}

/// The branch at `at` is the exception check of the term `+` / `-` before it (`restored_check`).
fn arith_check(ops: &[MachOp], cret: u8, at: usize) -> bool {
    let mut i = at;
    while i > 0 && is_restore(&ops[i - 1]) {
        i -= 1;
    }
    i > 0 && is_arith_call(&ops[i - 1]) && restored_check(ops, cret, i - 1) == at
}

/// An op `restored_check` goes over.
fn is_restore(op: &MachOp) -> bool {
    matches!(op, MachOp::MovRR { .. } | MachOp::Load { .. } | MachOp::CmpRI { .. })
}

/// The walk goes on past the folded check at `pos` (`arith_check`) of a call that returned; the branch's
/// `label` is the propagation block (`fails_out` asked the same at the call).
fn past_check(p: &Prod, mf: &PhysMachFunction, pos: usize, label: u32) -> Result<Op, u16> {
    if !prop_block(p, mf, label) {
        return Err(ERR_ARITH_CHECK);
    }
    Ok(Op::Goto(pos + 1))
}

/// The registers a cold call saved are reloaded before its exception check: from the call at `at`,
/// `[MovRR r, cret]; Load ..; CmpRI r, THE_NON_VALUE; Jcc Eq` (`r` is `cret` with no move),
/// where no load writes `r`. The position of the `Jcc`, `NOPOS` for any other shape.
fn restored_check(ops: &[MachOp], cret: u8, at: usize) -> usize {
    let mut i = at + 1;
    let mut r = cret;
    if i < ops.len() {
        let d = move_of(&ops[i], cret);
        if d != u8::MAX {
            r = d;
            i += 1;
        }
    }
    while i < ops.len() && is_reload(&ops[i], r) {
        i += 1;
    }
    if i + 1 >= ops.len() || !is_cmp_value(&ops[i], r, TERM_THE_NON_VALUE) || eq_target(&ops[i + 1]) == NONE {
        return NOPOS;
    }
    i + 1
}

/// The register `op` copies `src` into; `u8::MAX` for every other op.
fn move_of(op: &MachOp, from: u8) -> u8 {
    match op {
        MachOp::MovRR { dst, src } => {
            if *src == from {
                *dst
            } else {
                u8::MAX
            }
        }
        _ => u8::MAX,
    }
}

/// `op` loads a register other than `r`.
fn is_reload(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::Load { dst, .. } => *dst != r,
        _ => false,
    }
}

/// **T14**: `CallRt sym` by the runtime-entry table's row for `sym`
/// (`mach_verify::linear::table::RT_ENTRIES`): a `Resolver` row is a clobbering step that
/// records its barrier, leading operands (the machine arguments) and x-register count for the
/// `CallInd` that follows; a `Fresh` row (`MakeFun`) is the barrier itself, its immediate the
/// callee read off the `LeaSym` of the x-entry, its operands the x registers. No row, or an
/// `Own` row (an entry with its own rule above): `ERR_CALLRT`. A `PrimDispatch` row (the shared
/// primitive thunk) is the row of the primitive its descriptor names (`ADMITTED_PRIMS`): a
/// `Query` primitive is the barrier `BAR_PRIM` (`prim_query_call`); an unadmitted one,
/// `ERR_CALLRT`.
fn rt_row_call(p: &mut Prod, mf: &PhysMachFunction, sigs: &[(u32, u32)], ar: &mut Arena, pos: usize, s: i64, sym: RtSym) -> Result<Op, u16> {
    use crate::mach_verify::linear::table::{rt_row, RtResult};
    let row = match rt_row(crate::abi_names::native_thunk::NativeThunk::from_rt(sym)) {
        Some(r) => r,
        None => return Err(ERR_CALLRT),
    };
    let na = row.args as usize;
    // A row that may switch the process out (`suspends`, K2's `call_suspends` thunk half) is
    // not a barrier, except `BifMul` (`RtResult::Arith`), whose `blocking_thunk!` traps with
    // `Y_YIELD` and resumes internally to return its result with safepoint roots kept.
    if row.barrier == 0 || (row.suspends && row.result != RtResult::Arith) || na == 0 || na >= p.ri.args.len() {
        return Err(ERR_CALLRT);
    }
    match row.result {
        // A `Resolver` row (`ApplyMfa`, `ApplyFun`) has its own rule: `apply_tail`, `apply_call`.
        RtResult::Resolver => Err(ERR_CALLRT),
        RtResult::Fresh => {
            // Arguments `ctx, x-entry, k, n`: the callee, an immediate, the x-register count.
            let callee = match xentry_before(mf, pos, p.ri.args[1]) {
                Some(f) => f,
                None => return Err(ERR_CALLRT),
            };
            let n = match count_before(mf, pos, p.ri.args[na]) {
                Some(k) if k <= 0xFFFF => k as u32,
                _ => return Err(ERR_CALLRT),
            };
            // The user arity `k` (`args[2]`): the runtime builds the closure with it
            // (`make_fun_impl(ctx, xentry, arity, nfree)`), so it must be the callee's parameter
            // count minus its free variables (`mach.rs` `sel_make_fun`: `total - free.len()`);
            // the barrier's source key carries no arity (B 12-18 04:29).
            let k = match const_before(mf, pos, p.ri.args[2]) {
                Some(k) => k,
                None => return Err(ERR_CALLRT),
            };
            if (callee as usize) >= sigs.len() {
                return Err(ERR_CALLRT);
            }
            let np = sigs[callee as usize].0;
            if np < n || k != (np - n) as u64 {
                return Err(ERR_CALLRT);
            }
            let args = xreg_words(ar, n)?;
            let cret = p.ri.cret as u32;
            let ws = call_clobbers(p, ar, &[cret]);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: row.barrier, imm: one(callee as u64), args, roots }, ws))
        }
        RtResult::PrimDispatch => {
            // Arguments `ctx, desc, n`: the primitive's descriptor, the x-register count.
            let (code, key) = match prim_desc_before(mf, pos, p.ri.args[1]) {
                Some(c) => c,
                None => return Err(ERR_CALLRT),
            };
            let prow = match crate::mach_verify::linear::table::prim_row(code) {
                Some(r) => r,
                None => return Err(ERR_CALLRT),
            };
            let raw_n = match count_before(mf, pos, p.ri.args[na]) {
                Some(k) => k,
                None => return Err(ERR_CALLRT),
            };
            let branch_only = (raw_n & crate::abi_names::PRIM_BRANCH_ONLY) != 0;
            let n_masked = raw_n & !crate::abi_names::PRIM_BRANCH_ONLY;
            if n_masked > 0xFFFF {
                return Err(ERR_CALLRT);
            }
            let n = n_masked as u32;
            prim_query_call(p, mf, ar, pos, s, prow, key, n, branch_only)
        }
        RtResult::Own => Err(ERR_CALLRT),
        RtResult::Arith => arith_call(p, mf, ar, pos, s, row),
    }
}

/// A `CallRt Prim` running admitted primitive row `row` (descriptor key `key`,
/// `encode::prim_key`: the opcode and its payload; `n` x-register operands; `branch_only` when
/// `PRIM_BRANCH_ONLY` is set in the argument count): a `Query` row is the barrier itself
/// (`BAR_PRIM`, its immediate the key, its operands the x registers, its result `cret`).
#[allow(clippy::too_many_arguments)]
fn prim_query_call(p: &Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64,
        row: crate::mach_verify::linear::table::AdmittedPrim, key: Vec<u64>, n: u32, branch_only: bool) -> Result<Op, u16> {
    use crate::mach_verify::linear::table::PrimResult;
    match row.result {
        PrimResult::Query => {
            if row.barrier == 0 || branch_only || (row.code == 2 && n != 2) || (row.code == 49 && n != 3) {
                return Err(ERR_CALLRT);
            }
            let args = xreg_words(ar, n)?;
            let cret = p.ri.cret as u32;
            let ws = call_clobbers(p, ar, &[cret]);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: row.barrier, imm: key, args, roots }, ws))
        }
        PrimResult::XRegs(nr) => {
            // The failure is folded unless `PRIM_BRANCH_ONLY` is set: in that mode `beamrt`
            // returns `0` without writing `CTX_EXC`, so the caller branches directly to mismatch
            // and `cret` is exposed as result 0 before `x_regs[0..nr]`. Only rows marked
            // `branch_only` may skip `exc_folds` and expose `cret`.
            if row.barrier == 0 || nr as usize > CTX_X_REG_COUNT {
                return Err(ERR_CALLRT);
            }
            if branch_only {
                if !row.branch_only {
                    return Err(ERR_CALLRT);
                }
            } else if !exc_folds(p, mf, pos, 0) {
                return Err(ERR_CALLRT);
            }
            let args = xreg_words(ar, n)?;
            let cret = p.ri.cret as u32;
            let ws = if branch_only {
                call_clobbers(p, ar, &[cret])
            } else {
                call_clobbers(p, ar, &[])
            };
            let ws = xreg_results(ar, ws, nr);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: row.barrier, imm: key, args, roots }, ws))
        }
        PrimResult::XRegsTail => {
            if n < 2 {
                return Err(ERR_CALLRT);
            }
            let nr = n - 1;
            if row.barrier == 0 || nr as usize > CTX_X_REG_COUNT {
                return Err(ERR_CALLRT);
            }
            if branch_only {
                if !row.branch_only {
                    return Err(ERR_CALLRT);
                }
            } else if !exc_folds(p, mf, pos, 0) {
                return Err(ERR_CALLRT);
            }
            let args = xreg_words(ar, n)?;
            let cret = p.ri.cret as u32;
            let ws = if branch_only {
                call_clobbers(p, ar, &[cret])
            } else {
                call_clobbers(p, ar, &[])
            };
            let ws = xreg_results(ar, ws, nr);
            let roots = call_roots(p, mf, ar, pos, s);
            Ok(Op::Step(StepKind::Barrier { op: row.barrier, imm: key, args, roots }, ws))
        }
    }
}

/// `ws` and a result write to each of `ctx.x_regs[0..n]` (the value is a placeholder, as a result
/// register's: `finish_barrier` binds the shared result nodes).
fn xreg_results(ar: &mut Arena, ws: Vec<Write>, n: u32) -> Vec<Write> {
    let mut out = ws;
    let c = ar.intern(Node::Ctx);
    let placeholder = ar.imm(0);
    let mut i = 0;
    while i < n as usize {
        let k = ar.imm((CTX_OFF_X_REGS + 8 * i as i32) as u32 as u64);
        let addr = ar.add(c, k, false);
        out.push(Write { loc: Loc::Mem { addr, width: 8 }, val: placeholder });
        i += 1;
    }
    out
}

/// The ops right after the call at `pos` are `CmpRI cret, k; Jcc Eq` to the propagation block: the
/// producer folds the check, so the function goes on only when the call answered otherwise.
fn exc_folds(p: &Prod, mf: &PhysMachFunction, pos: usize, k: u64) -> bool {
    if pos + 2 < mf.ops.len() && is_cmp_value(&mf.ops[pos + 1], p.ri.cret, k) {
        let t = eq_target(&mf.ops[pos + 2]);
        t != NONE && prop_block(p, mf, t)
    } else {
        false
    }
}

/// The opcode and pairing key (`encode::prim_key`: opcode, then payload) of the primitive whose
/// descriptor `PrimDesc r, local` sets `r` to on the straight line before `pos`
/// (`PhysMachFunction::prims[local]`, coded by `encode::serialize_prim`, the one coding); `None`
/// when any other op that may write `r` comes first (`may_write`).
fn prim_desc_before(mf: &PhysMachFunction, pos: usize, r: u8) -> Option<(u32, Vec<u64>)> {
    let mut out: Option<(u32, Vec<u64>)> = None;
    let mut done = false;
    let mut i = pos;
    while i > 0 && !done {
        i -= 1;
        match &mf.ops[i] {
            MachOp::PrimDesc { dst, local } => {
                if *dst == r {
                    if (*local as usize) < mf.prims.len() {
                        out = Some(crate::encode::prim_key(&mf.prims[*local as usize]));
                    }
                    done = true;
                }
            }
            op => {
                if may_write(op, r) {
                    done = true;
                }
            }
        }
    }
    out
}

/// The x-entry `LeaSym r, XEntry(f)` sets `r` to on the straight line before `pos`; `None` when
/// any other op that may write `r` comes first (`may_write`).
fn xentry_before(mf: &PhysMachFunction, pos: usize, r: u8) -> Option<u32> {
    let mut out: Option<u32> = None;
    let mut done = false;
    let mut i = pos;
    while i > 0 && !done {
        i -= 1;
        match &mf.ops[i] {
            MachOp::LeaSym { dst, sym } => {
                if *dst == r {
                    if let SymRef::XEntry(f) = sym {
                        out = Some(*f);
                    }
                    done = true;
                }
            }
            op => {
                if may_write(op, r) {
                    done = true;
                }
            }
        }
    }
    out
}

fn float_un(p: &Prod, ar: &mut Arena, code: u32, dst: u8, src: u8, s: i64) -> Result<Op, u16> {
    let a = reg(p, ar, src, s);
    let r = ar.intern(Node::Opaque(code, a, NONE));
    Ok(Op::Step(StepKind::Float, one(reg_write(p, dst, r)?)))
}

/// `call_direct` (T8): key in `args[1]` (a constant) of an admitted builtin, operands from `args[2]`,
/// result in `cret`.
fn call_bif_direct(p: &Prod, mf: &PhysMachFunction, atoms: &[String], ar: &mut Arena, pos: usize, s: i64) -> Result<Op, u16> {
    let key = match const_before(mf, pos, p.ri.args[1]) {
        Some(k) => {
            // The machine reads the key from the whole register: a wider constant is no key.
            if k > u32::MAX as u64 {
                return Err(ERR_DIRECT_BIF_KEY);
            }
            k as u32
        }
        None => return Err(ERR_DIRECT_BIF_KEY),
    };
    let (m, f, n) = direct_bif_fun(atoms, key)?;
    if !admitted_builtin(atoms, m, f, n as u32) {
        return Err(ERR_DIRECT_BIF_ADMIT);
    }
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
    let imm = bif_imm(m, f, own_check(p, mf, pos));
    Ok(Op::Step(StepKind::Barrier { op: B_CALL_BIF, imm, args, roots }, ws))
}

/// The immediates of a `B_CALL_BIF` barrier: the module and function atoms, then `1` when the
/// call's exception is handled inside the function (`own`: the src row has an exception edge, the
/// target its own check). Both sides build it here, so a paired call's exception goes the same way
/// on both (U1-EXC-KEY).
pub fn bif_imm(m: u32, f: u32, own: bool) -> Vec<u64> {
    let mut imm = two(m as u64, f as u64);
    if own {
        imm.push(1);
    }
    imm
}

/// The immediates of a `B_CALL_DIRECT` barrier: the callee function id, then `1` when the
/// call's exception is handled inside the function (`own`: the src row has an exception edge, the
/// target its own check). Both sides build it here, so a paired call's exception goes the same way
/// on both (U1-EXC-KEY).
pub fn direct_imm(func: u32, own: bool) -> Vec<u64> {
    let mut imm = one(func as u64);
    if own {
        imm.push(1);
    }
    imm
}

/// The code checks the `call_bif_direct` at `pos` for an exception itself: right after it
/// `CmpRI cret, THE_NON_VALUE; Jcc Eq l`, `l` not the propagation block, so the check is not folded
/// (T11) and the walk takes both its arms.
#[allow(clippy::needless_bool)] // `!prop_block(..)` here is outside the Aeneas subset
fn own_check(p: &Prod, mf: &PhysMachFunction, pos: usize) -> bool {
    if own_check_at(&mf.ops, p.ri.cret, pos) {
        if prop_block(p, mf, eq_target(&mf.ops[pos + 2])) {
            false
        } else {
            true
        }
    } else {
        false
    }
}

/// Right after the call at `at`: `CmpRI cret, THE_NON_VALUE; Jcc Eq`, to any label.
fn own_check_at(ops: &[MachOp], cret: u8, at: usize) -> bool {
    if at + 2 >= ops.len() {
        return false;
    }
    is_cmp_value(&ops[at + 1], cret, TERM_THE_NON_VALUE) && eq_target(&ops[at + 2]) != NONE
}

/// The direct-BIF key `key`'s `(module atom, function atom, arity)`: the module atom from the
/// key, and the first atom `f` and arity `n` that `abi_names::direct_bif::lookup` maps, with
/// that module, to the key's id (the `MFAS` entry `id`, found through the table lookup the Mach
/// side already uses rather than through its strings). An atom table with an index at or above
/// `NONE` is refused, so `f` is the index itself.
pub fn direct_bif_fun(atoms: &[String], key: u32) -> Result<(u32, u32, u8), u16> {
    if atoms.len() > NONE as usize {
        return Err(ERR_DIRECT_BIF_ATOM);
    }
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

/// Does a branch at `pos` that is not taken go on at `l`: the op right after it is `Label(l)`, or
/// `Jmp l` (tail merging leaves that when the code after the branch is another block's tail).
fn falls_to(mf: &PhysMachFunction, pos: usize, l: u32) -> bool {
    if pos + 1 < mf.ops.len() {
        match &mf.ops[pos + 1] {
            MachOp::Label(x) => *x == l,
            MachOp::Jmp { label } => *label == l,
            _ => false,
        }
    } else {
        false
    }
}

/// `Jcc cond label` at `pos` (T4, T6, T11).
fn jcc(p: &mut Prod, mf: &PhysMachFunction, ar: &mut Arena, pos: usize, s: i64, cond: Cond, label: u32, on_path: &Vec<u32>, first: &mut u32, prev: &mut u32, sub: &mut Vec<Task>) -> Result<Op, u16> {
    if let Some(stub) = stub_at(p, mf, label) {
        // A collecting stub (`Yield`, `GcAlloc`) needs its safepoint's root set.
        if stub.collects && (stub.sp == NONE || stub.sp as usize >= mf.safepoints.len()) {
            return Err(ERR_GC_ROOTS);
        }
        if !stub_slots_ok(mf, &stub) {
            return Err(ERR_GC_ROOTS);
        }
        // Both ways go on at `stub.back` below: the stub jumps there, and the branch not taken must
        // go straight there too, else the ops between are in no segment.
        if !falls_to(mf, pos, stub.back) {
            return Err(ERR_MISSING_LABEL);
        }
        // T6: one one-sided `Gc` (taken on every path: an over-approximation of the hot path
        // that skips it), then the code it jumps back to.
        let (reg_roots, kept) = stub_reg_split(mf, &stub);
        let roots = stub_roots(p, mf, ar, s, &stub, reg_roots);
        let keep: Vec<u32> = if stub.sp == NONE { arg_regs(p) } else { stub.regs.clone() };
        push_rt_clobbers(p, first, prev, &keep)?;
        let room = heap_room(p, mf, pos, &stub);
        let g = push_step(p, StepKind::Gc { sp: stub.sp, roots, kept, room }, Vec::new())?;
        link(p, first, *prev, g);
        *prev = g;
        let c = cut_of(p, stub.back);
        if c != NONE {
            let e = push_edge(p, mf, c, s)?;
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
    let c = cut_of(p, label);
    if c != NONE {
        let then_id = push_edge(p, mf, c, s)?;
        if let StepKind::Branch { then_step, .. } = &mut p.steps[b as usize].kind {
            *then_step = then_id;
        }
    } else {
        sub.push(Task { pos: tp, sp: s, start: NOPOS, on_path: on_path.clone(), fix_step: b, fix_then: true });
    }
    sub.push(Task { pos: pos + 1, sp: s, start: NOPOS, on_path: on_path.clone(), fix_step: b, fix_then: false });
    Ok(Op::Done)
}

// ---------------------------------------------------------------------------------------------
// CALL-PROP-CHECK: whether every call's exception reaches the caller. Read over the whole selected
// program, by `certcheck_mach::check_program_cut` (`CUT_CALL_PROP`); `produce` does not change.
// ---------------------------------------------------------------------------------------------

/// A runtime call `mach_nothrow` lets a function make: it leaves no exception behind it.
fn rt_quiet(sym: RtSym) -> bool {
    matches!(sym, RtSym::Yield | RtSym::GcAlloc | RtSym::GrowStack | RtSym::BifCmp | RtSym::MakeFun)
}

/// `func` is a function of the program with its bit in `nt` (a native thunk's id has none).
fn quiet_callee(nt: &[bool], func: u32) -> bool {
    if (func as usize) < nt.len() {
        nt[func as usize]
    } else {
        false
    }
}

/// `op` transfers control to no other code: no call, no jump out of the function. Every `MachOp` is
/// named, so a new one is decided here before `quiet_op` and `exc_value` let it pass: what is not
/// plain may raise.
fn plain_op(op: &MachOp) -> bool {
    match op {
        MachOp::CallFunc { .. }
        | MachOp::CallRt { .. }
        | MachOp::CallInd { .. }
        | MachOp::TailJmpFunc { .. }
        | MachOp::TailJmpInd { .. } => false,
        MachOp::Label(_)
        | MachOp::MovRR { .. }
        | MachOp::MovRI { .. }
        | MachOp::Load { .. }
        | MachOp::Store { .. }
        | MachOp::Lea { .. }
        | MachOp::AluRR { .. }
        | MachOp::AluRI { .. }
        | MachOp::MulOvf { .. }
        | MachOp::Shift { .. }
        | MachOp::CmpRR { .. }
        | MachOp::CmpRI { .. }
        | MachOp::SetCC { .. }
        | MachOp::Jmp { .. }
        | MachOp::Jcc { .. }
        | MachOp::DivRem { .. }
        | MachOp::GrowStack { .. }
        | MachOp::FrameEnter { .. }
        | MachOp::FrameExit { .. }
        | MachOp::Ret
        | MachOp::Trap
        | MachOp::LeaSym { .. }
        | MachOp::PrimDesc { .. }
        | MachOp::LoadIdx { .. }
        | MachOp::Bswap { .. }
        | MachOp::RorRI { .. }
        | MachOp::FloatBin { .. }
        | MachOp::FloatSqrt { .. }
        | MachOp::FloatNeg { .. }
        | MachOp::IntToFloat { .. }
        | MachOp::FloatToInt { .. }
        | MachOp::FloatCmp { .. } => true,
    }
}

/// Op `op` cannot raise when every function with its bit in `nt` cannot.
fn quiet_op(op: &MachOp, nt: &[bool]) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => quiet_callee(nt, *func),
        MachOp::TailJmpFunc { func } => quiet_callee(nt, *func),
        MachOp::CallRt { sym, .. } => rt_quiet(*sym),
        // `CallInd` and `TailJmpInd` go anywhere.
        _ => plain_op(op),
    }
}

fn quiet_ops(ops: &[MachOp], nt: &[bool]) -> bool {
    let mut k = 0;
    let mut ok = true;
    while k < ops.len() && ok {
        ok = quiet_op(&ops[k], nt);
        k += 1;
    }
    ok
}

/// The functions of `mach` whose machine code cannot raise, from all of them down: function `i` stays
/// while each of its ops is a `quiet_op` (dead code included). Not trusted: `nothrow_closed`
/// checks what came out.
pub fn mach_nothrow(mach: &PhysMachProgram) -> Vec<bool> {
    let n = mach.functions.len();
    let mut nt: Vec<bool> = Vec::new();
    nt.resize(n, true);
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds <= n {
        changed = false;
        let mut i = 0;
        while i < n {
            if nt[i] && !quiet_ops(&mach.functions[i].ops, &nt) {
                nt[i] = false;
                changed = true;
            }
            i += 1;
        }
        rounds += 1;
    }
    nt
}

/// `nt` is closed: every function with its bit has only `quiet_op`s under `nt` itself, its direct
/// callees and tail callees among them. This is all the soundness of `calls_checked` needs of `nt`.
fn nothrow_closed(mach: &PhysMachProgram, nt: &[bool]) -> bool {
    let mut i = 0;
    let mut ok = nt.len() == mach.functions.len();
    while i < mach.functions.len() && ok {
        if nt[i] {
            ok = quiet_ops(&mach.functions[i].ops, nt);
        }
        i += 1;
    }
    ok
}

/// The value of `cret` by which the call `op` says it raised: 0 for the resolvers and the admitted primitives,
/// `THE_NON_VALUE` for every other call. `None`: no call, a runtime call that leaves no exception (`rt_quiet`), `Raise`,
/// whose exit the producer checks (`ERR_RAISE_TAIL`), or a tail jump, whose callee answers this function's caller.
/// A receive's calls have no such value and never raise, and a `Query` primitive answers 0 for false: `check_mach`
/// admits neither, and refuses a program with one. Whoever admits one gives it an arm, a primitive's read off its
/// descriptor (`table::prim_fail_sentinel`), not off `RtSym::Prim` alone.
fn exc_value(op: &MachOp) -> Option<u64> {
    match op {
        MachOp::CallFunc { func, .. } => {
            if *func == THUNK_APPLY_MFA_PACKED {
                Some(0)
            } else {
                Some(TERM_THE_NON_VALUE)
            }
        }
        MachOp::CallInd { .. } => Some(TERM_THE_NON_VALUE),
        MachOp::CallRt { sym, .. } => match sym {
            RtSym::Raise => None,
            RtSym::ApplyFun => Some(0),
            RtSym::ApplyMfa => Some(0),
            RtSym::Prim => Some(0),
            _ => {
                if rt_quiet(*sym) {
                    None
                } else {
                    Some(TERM_THE_NON_VALUE)
                }
            }
        },
        MachOp::TailJmpFunc { .. } => None,
        MachOp::TailJmpInd { .. } => None,
        _ => {
            if plain_op(op) {
                None
            } else {
                Some(TERM_THE_NON_VALUE)
            }
        }
    }
}

// One-op tests, each its own function: Aeneas joins no `let` over a `match` with calls or `&&` in it.
fn is_cmp_value(op: &MachOp, r: u8, k: u64) -> bool {
    match op {
        MachOp::CmpRI { a, imm } => *a == r && *imm as i64 as u64 == k,
        _ => false,
    }
}

fn is_mov_value(op: &MachOp, r: u8, k: u64) -> bool {
    match op {
        MachOp::MovRI { dst, imm } => *dst == r && *imm == k,
        _ => false,
    }
}

fn is_exit_of(op: &MachOp, f: u32) -> bool {
    match op {
        MachOp::FrameExit { frame } => *frame == f,
        _ => false,
    }
}

fn is_ret(op: &MachOp) -> bool {
    matches!(op, MachOp::Ret)
}

fn is_label_op(op: &MachOp) -> bool {
    matches!(op, MachOp::Label(_))
}

/// The label an `Eq` branch goes to; `NONE` for every other op.
fn eq_target(op: &MachOp) -> u32 {
    match op {
        MachOp::Jcc { cond, label } => {
            if *cond == Cond::Eq {
                *label
            } else {
                NONE
            }
        }
        _ => NONE,
    }
}

/// From op `at` the function `ops` of frame size `frame` leaves with `cret` as it is:
/// `FrameExit { frame }; Ret`, or `Ret` in a function with no frame.
fn leaves_at(ops: &[MachOp], frame: u32, at: usize) -> bool {
    if frame == 0 {
        return at < ops.len() && is_ret(&ops[at]);
    }
    if at >= ops.len() || at + 1 >= ops.len() {
        return false;
    }
    is_exit_of(&ops[at], frame) && is_ret(&ops[at + 1])
}

/// The label `op` binds; `NONE` for every other op (no table has that many labels).
fn bound_label(op: &MachOp) -> u32 {
    match op {
        MachOp::Label(l) => *l,
        _ => NONE,
    }
}

/// The position of each label of `ops` (`NOPOS`: not bound). The structural checks have refused a
/// label bound twice or past `nlabels` (reason 54).
fn label_table(ops: &[MachOp], nlabels: usize) -> Vec<usize> {
    let mut at: Vec<usize> = Vec::new();
    at.resize(nlabels, NOPOS);
    let mut k = 0;
    while k < ops.len() {
        let l = bound_label(&ops[k]) as usize;
        if l < at.len() {
            at[l] = k;
        }
        k += 1;
    }
    at
}

/// `op` is a label the producer never cuts at: not one of the `nblocks` block labels. It may walk
/// through a block label too (`cut_at`); `calls_checked` counts none of those as plain, on purpose,
/// and so only refuses more.
fn is_plain_label(op: &MachOp, nblocks: usize) -> bool {
    match op {
        MachOp::Label(l) => (*l as usize) >= nblocks,
        _ => false,
    }
}

/// The first op from `at` on that is not a plain label (`ops.len()` or `at` when there is none).
fn past_labels(ops: &[MachOp], nblocks: usize, at: usize) -> usize {
    let mut k = at;
    while k < ops.len() && is_plain_label(&ops[k], nblocks) {
        k += 1;
    }
    k
}

/// Label `l` is the propagation block, as `prop_block` reads it when every block label is a cut: `MovRI cret, THE_NON_VALUE`,
/// `FrameExit { frame }` in a function with a frame, `Ret`, with plain labels between them.
fn prop_at(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, frame: u32, l: u32) -> bool {
    if l as usize >= labels.len() || labels[l as usize] >= ops.len() {
        return false;
    }
    prop_ops(ops, labels, nblocks, cret, frame, labels[l as usize] + 1)
}

fn jmp_target(op: &MachOp) -> u32 {
    match op {
        MachOp::Jmp { label } => *label,
        _ => NONE,
    }
}

/// The ops from `at` on are the propagation block (`prop_at`, past its label).
/// After `MovRI cret, THE_NON_VALUE`, follows at most one tail-merged `Jmp`
/// (forward or backward) (`CUT-RAISE-PROP-CHAIN`).
fn prop_ops(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, frame: u32, at: usize) -> bool {
    let m = past_labels(ops, nblocks, at);
    if m >= ops.len() || !is_mov_value(&ops[m], cret, TERM_THE_NON_VALUE) {
        return false;
    }
    let e0 = past_labels(ops, nblocks, m + 1);
    if e0 >= ops.len() {
        return false;
    }
    let jl = jmp_target(&ops[e0]);
    let e = if jl != NONE {
        let tgt = if (jl as usize) < labels.len() { labels[jl as usize] } else { NOPOS };
        if tgt == NOPOS || tgt == e0 || tgt >= ops.len() {
            return false;
        }
        past_labels(ops, nblocks, tgt + 1)
    } else {
        e0
    };
    if frame == 0 {
        return e < ops.len() && is_ret(&ops[e]);
    }
    if e >= ops.len() || !is_exit_of(&ops[e], frame) {
        return false;
    }
    let r = past_labels(ops, nblocks, e + 1);
    r < ops.len() && is_ret(&ops[r])
}

/// Right after the call at `at`: `CmpRI cret, k; Jcc Eq` to the propagation block, the exception check
/// the producer folds into the call's barrier (T11).
fn check_follows(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, frame: u32, k: u64, at: usize) -> bool {
    if at + 2 >= ops.len() {
        return false;
    }
    is_cmp_value(&ops[at + 1], cret, k) && prop_at(ops, labels, nblocks, cret, frame, eq_target(&ops[at + 2]))
}

/// The call at `at` is `call_bif_direct` and its answer is the function's own: after at most one
/// label, `leaves_at`. An exception's `THE_NON_VALUE` goes to the caller as it came. Only this
/// thunk: the packed resolver answers 0, and a compiled callee's frame must return to a check.
fn returned_as_is(ops: &[MachOp], frame: u32, at: usize) -> bool {
    if !is_bif_direct(&ops[at]) || at + 1 >= ops.len() {
        return false;
    }
    if is_label_op(&ops[at + 1]) {
        return leaves_at(ops, frame, at + 2);
    }
    leaves_at(ops, frame, at + 1)
}

/// The function sees the exception of the call at `at`: the folded check follows (`check_follows`), or
/// its own (`own_checked`).
fn exc_checked(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, frame: u32, k: u64, at: usize) -> bool {
    check_follows(ops, labels, nblocks, cret, frame, k, at)
        || own_checked(ops, labels, cret, at)
        || arith_checked(ops, labels, nblocks, cret, frame, at)
        || handler_checked(ops, labels, nblocks, cret, at)
}

fn is_apply_mfa(op: &MachOp) -> bool {
    matches!(op, MachOp::CallRt { sym: RtSym::ApplyMfa, .. })
}

fn is_call_ind_of(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::CallInd { reg, .. } => *reg == r,
        _ => false,
    }
}

fn label_of(op: &MachOp) -> u32 {
    match op {
        MachOp::Label(l) => *l,
        _ => NONE,
    }
}

/// `CallRt ApplyMfa` at `pos` inside a `try/catch` handler: the cold trampoline redirects resolver
/// failure (`0`) to `l_rerr: MovRI cret, THE_NON_VALUE; Jmp l_chk` and both paths converge at
/// `Label(l_chk); CmpRI cret, THE_NON_VALUE; Jcc Eq, h1` into a non-propagation label `h1`.
fn handler_tramp_at(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, pos: usize) -> bool {
    if pos + 6 >= ops.len() {
        return false;
    }
    if !is_apply_mfa(&ops[pos])
        || !is_cmp_value(&ops[pos + 1], cret, 0)
        || !is_call_ind_of(&ops[pos + 3], cret)
        || !is_cmp_value(&ops[pos + 5], cret, TERM_THE_NON_VALUE)
    {
        return false;
    }
    let l_rerr = eq_target(&ops[pos + 2]);
    let l_chk = label_of(&ops[pos + 4]);
    let h1 = eq_target(&ops[pos + 6]);
    if l_rerr == NONE
        || l_chk == NONE
        || h1 == NONE
        || (l_rerr as usize) < nblocks
        || (l_chk as usize) < nblocks
        || (l_rerr as usize) >= labels.len()
    {
        return false;
    }
    let lr = labels[l_rerr as usize];
    if lr == NOPOS || lr + 2 >= ops.len() {
        return false;
    }
    is_mov_value(&ops[lr + 1], cret, TERM_THE_NON_VALUE)
        && jmp_target(&ops[lr + 2]) == l_chk
        && not_prop(ops, labels, cret, h1)
}

/// Either `CallRt ApplyMfa` at `at` or its paired `CallInd cret` at `at` (with `ApplyMfa` at `at - 3`)
/// is checked by the `try/catch` cold trampoline.
fn handler_checked(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, at: usize) -> bool {
    if handler_tramp_at(ops, labels, nblocks, cret, at) {
        true
    } else if at >= 3 && is_call_ind_of(&ops[at], cret) {
        handler_tramp_at(ops, labels, nblocks, cret, at - 3)
    } else {
        false
    }
}

/// The call at `at` is a term `+` / `-` whose folded check follows the reloads (`restored_check`). What
/// those write (`leaves_regs`) is not asked again: `produce` takes the call by `arith_call` alone, and the
/// program is accepted only with every function produced.
fn arith_checked(ops: &[MachOp], labels: &[usize], nblocks: usize, cret: u8, frame: u32, at: usize) -> bool {
    if !is_arith_call(&ops[at]) {
        return false;
    }
    let j = restored_check(ops, cret, at);
    if j == NOPOS {
        return false;
    }
    prop_at(ops, labels, nblocks, cret, frame, eq_target(&ops[j]))
}

fn is_arith_call(op: &MachOp) -> bool {
    matches!(op, MachOp::CallRt { sym: RtSym::BifAdd | RtSym::BifSub | RtSym::BifMul, .. })
}

/// The call at `at` is `call_bif_direct` or a compiled `CallFunc` with an exception check after it
/// that the producer does not fold (`not_prop`). The barrier's key says so (`own_check`), and only
/// a source row with an exception edge pairs with that key.
#[allow(clippy::collapsible_if)]
fn own_checked(ops: &[MachOp], labels: &[usize], cret: u8, at: usize) -> bool {
    if !is_bif_direct(&ops[at]) {
        if !is_compiled_call(&ops[at]) {
            return false;
        }
    }
    if !own_check_at(ops, cret, at) {
        return false;
    }
    not_prop(ops, labels, cret, eq_target(&ops[at + 2]))
}

fn is_compiled_call(op: &MachOp) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => *func < 0xFFFF_FF00,
        _ => false,
    }
}

/// Label `l` is bound, and the first op after it that is no label is not `MovRI cret, THE_NON_VALUE`.
/// So `prop_block` refuses it whatever its cuts and frame are: a check that is folded passes by
/// `check_follows` only.
#[allow(clippy::needless_bool)] // `!is_mov_value(..)` here is outside the Aeneas subset
fn not_prop(ops: &[MachOp], labels: &[usize], cret: u8, l: u32) -> bool {
    if l as usize >= labels.len() || labels[l as usize] >= ops.len() {
        return false;
    }
    let m = past_labels(ops, 0, labels[l as usize] + 1);
    if m >= ops.len() {
        return false;
    }
    if is_mov_value(&ops[m], cret, TERM_THE_NON_VALUE) {
        false
    } else {
        true
    }
}

fn is_bif_direct(op: &MachOp) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => *func == THUNK_CALL_BIF_DIRECT,
        _ => false,
    }
}

/// `op` calls no function of the program whose result is not one term: such a result can be the word
/// `THE_NON_VALUE` with nothing raised, so comparing it is no check.
fn term_result(low: &crate::lower_rt::LowProgram, op: &MachOp) -> bool {
    match op {
        MachOp::CallFunc { func, .. } => {
            if (*func as usize) < low.functions.len() {
                one_term(&low.functions[*func as usize].ssa.ret_types)
            } else {
                true
            }
        }
        _ => true,
    }
}

fn one_term(tys: &[crate::ssa::ValType]) -> bool {
    tys.len() == 1 && tys[0] == crate::ssa::ValType::Term
}

/// The op after the call at `at` compares the answer with `k`: with a `Jcc Eq` next, the producer folds
/// the two away as the call's exception check (T11), whatever the callee.
fn compared_next(ops: &[MachOp], cret: u8, k: u64, at: usize) -> bool {
    if at + 1 >= ops.len() {
        return false;
    }
    is_cmp_value(&ops[at + 1], cret, k)
}

/// A `CallRt Prim` at `at` is checked according to its admitted primitive row:
/// `Query` rows never raise; `XRegs` rows require `check_follows`; `XRegsTail` rows allow a
/// branch-only `CmpRI cret, 0; Jcc Eq, label` check when `PRIM_BRANCH_ONLY` is set in `nargs`.
#[allow(clippy::too_many_arguments)]
fn prim_call_checked(mf: &PhysMachFunction, labels: &[usize], nblocks: usize, arg1: u8, arg2: u8, cret: u8, frame: u32, at: usize) -> bool {
    let (code, _) = match prim_desc_before(mf, at, arg1) {
        Some(c) => c,
        None => return false,
    };
    let prow = match crate::mach_verify::linear::table::prim_row(code) {
        Some(r) => r,
        None => return check_follows(&mf.ops, labels, nblocks, cret, frame, 0, at),
    };
    match crate::mach_verify::linear::table::prim_fail_sentinel(prow) {
        None => true,
        Some(k) => {
            if check_follows(&mf.ops, labels, nblocks, cret, frame, k, at) {
                return true;
            }
            if prow.branch_only {
                let branch_only = match count_before(mf, at, arg2) {
                    Some(raw) => (raw & crate::abi_names::PRIM_BRANCH_ONLY) != 0,
                    None => false,
                };
                if branch_only && at + 2 < mf.ops.len() {
                    let l = eq_target(&mf.ops[at + 2]);
                    return is_cmp_value(&mf.ops[at + 1], cret, k)
                        && (l as usize) < labels.len()
                        && labels[l as usize] < mf.ops.len();
                }
            }
            false
        }
    }
}

/// The call at `at` (if `ops[at]` is one) cannot raise, or its exception leaves the function, or the
/// function checks for it itself.
#[allow(clippy::too_many_arguments)]
fn call_checked(low: &crate::lower_rt::LowProgram, nt: &[bool], mf: &PhysMachFunction, labels: &[usize], nblocks: usize, arg1: u8, arg2: u8, cret: u8, frame: u32, at: usize) -> bool {
    let ops = &mf.ops;
    if matches!(&ops[at], MachOp::CallRt { sym: RtSym::Prim, .. }) {
        return prim_call_checked(mf, labels, nblocks, arg1, arg2, cret, frame, at);
    }
    match exc_value(&ops[at]) {
        None => true,
        Some(k) => {
            if quiet_op(&ops[at], nt) {
                if compared_next(ops, cret, k, at) {
                    term_result(low, &ops[at])
                } else {
                    true
                }
            } else if returned_as_is(ops, frame, at) {
                true
            } else {
                term_result(low, &ops[at]) && exc_checked(ops, labels, nblocks, cret, frame, k, at)
            }
        }
    }
}

/// `call_checked` at every op of `mf`, whose source function has `nblocks` blocks.
fn fn_calls_checked(low: &crate::lower_rt::LowProgram, nt: &[bool], mf: &PhysMachFunction, nblocks: usize, arg1: u8, arg2: u8, cret: u8) -> bool {
    let labels = label_table(&mf.ops, mf.num_labels as usize);
    let mut k = 0;
    let mut ok = true;
    while k < mf.ops.len() && ok {
        ok = call_checked(low, nt, mf, &labels, nblocks, arg1, arg2, cret, mf.frame_size, k);
        k += 1;
    }
    ok
}

/// **CALL-PROP-CHECK**: the first function of the selected program `prog` (of `low`) with a call whose
/// exception does not leave it; the number of functions when there is none, 0 when the nothrow
/// set is not closed (`nothrow_closed`) or the programs differ in length. At each call:
/// 1. the folded check follows (`check_follows`), and the callee's result is one term; or
/// 2. the callee is in `mach_nothrow`, and its result is one term or not compared with the exception
///    value (`compared_next`: the producer would fold the comparison away, and it could hold); or
/// 3. the call is `call_bif_direct` and its answer is returned as it is (`returned_as_is`); or
/// 4. the call is `call_bif_direct` and a check that is not folded follows (`own_checked`).
///
/// 1 and 3 say where the exception goes in a call with no handler, 4 in one with a handler; the
/// barrier's key keeps the two apart (`bif_imm`, U1-EXC-KEY). The source walk refuses every other call
/// with a handler (`CC_END`, `CC_UNDEF`). A check merged into another block's tail, or by `exc_class`, is refused.
// `prog`, not `mach`: the parameter would hide the module `mach` in the extracted Lean.
pub fn calls_checked(low: &crate::lower_rt::LowProgram, prog: &PhysMachProgram, target: Target) -> usize {
    let nt = mach_nothrow(prog);
    if low.functions.len() != prog.functions.len() || !nothrow_closed(prog, &nt) {
        return 0;
    }
    let ri = reg_info(target);
    let cret = ri.cret;
    let arg1 = ri.args[1];
    let arg2 = ri.args[2];
    let mut fi = 0;
    let mut ok = true;
    while fi < prog.functions.len() && ok {
        let nblocks = low.functions[fi].ssa.blocks.len();
        ok = fn_calls_checked(low, &nt, &prog.functions[fi], nblocks, arg1, arg2, cret);
        if ok {
            fi += 1;
        }
    }
    fi
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::{RegAllocSource, MachSafepoint};
    use crate::ssa::FuncId;
    use crate::witness::FuncRegAllocWitness;

    /// Every bound block label below `nblocks`, as a certificate lists them.
    fn every_cut(mf: &PhysMachFunction, nblocks: usize) -> Vec<(u32, u32)> {
        let mut c = alloc::vec![(0, 0)];
        for b in 1..nblocks as u32 {
            if mf.ops.contains(&MachOp::Label(b)) {
                c.push((b, b));
            }
        }
        c
    }

    /// `produce` with a cut at every block label.
    fn produce(ar: &mut Arena, mf: &PhysMachFunction, target: Target, nblocks: usize, sigs: &[(u32, u32)], atoms: &[String]) -> Result<SegOut, u16> {
        super::produce(ar, mf, target, nblocks, &every_cut(mf, nblocks), sigs, atoms)
    }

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
    fn bif_cmp_is_a_bifcmp_barrier_with_the_comparison() {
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
                            // A `B_BIFCMP` barrier (BIFCMP-FLOAT-NOT-BARRIER): `[exact]`, the two
                            // operands and the flag register's word, no roots.
                            match &st.kind {
                                StepKind::Barrier { op, imm, args, roots } => {
                                    assert_eq!(*op, B_BIFCMP);
                                    assert_eq!(imm, &alloc::vec![1u64]);
                                    assert_eq!(args.len(), 4);
                                    assert!(roots.is_empty());
                                }
                                k => panic!("{k:?}"),
                            }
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

    /// `FrameEnter 16; mov [rsp], r8; <args>; call sym; <after>; mov rax, r11; FrameExit; Ret`, then the
    /// propagation block at label 5.
    fn arith_fn(sym: RtSym, after: Vec<MachOp>) -> PhysMachFunction {
        let ri = reg_info(Target::LinuxX86_64);
        let mut ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::Store { src: 8, base: ri.sp, off: 0 },
            MachOp::MovRR { dst: ri.args[1], src: 7 },
            MachOp::MovRR { dst: ri.args[2], src: 7 },
            MachOp::CallRt { sym, safepoint: 0 },
        ];
        ops.extend(after);
        ops.extend(alloc::vec![
            MachOp::MovRR { dst: 0, src: 11 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(5),
            MachOp::MovRI { dst: 0, imm: TERM_THE_NON_VALUE },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ]);
        mf(ops, 16, 1, Vec::new())
    }

    /// The slow path of `+` / `-`: one `B_ADD` / `B_SUB` barrier on the operands and the stack pointer, with no
    /// roots; its exception check, after the reloads of the saved registers, is folded.
    #[test]
    fn term_arithmetic_is_a_barrier_and_its_check_is_folded() {
        let sp = reg_info(Target::LinuxX86_64).sp;
        let mov = MachOp::MovRR { dst: 11, src: 0 };
        let load = |dst| MachOp::Load { dst, base: sp, off: 0 };
        let cmp = |a, imm| MachOp::CmpRI { a, imm };
        let je = |label| MachOp::Jcc { cond: Cond::Eq, label };
        let nv = TERM_THE_NON_VALUE as i32;
        let good = alloc::vec![mov.clone(), load(8), load(0), cmp(11, nv), je(5)];
        for (sym, key) in [(RtSym::BifAdd, B_ADD), (RtSym::BifSub, B_SUB)] {
            let mut ar = Arena::new();
            let out = produce(&mut ar, &arith_fn(sym, good.clone()), Target::LinuxX86_64, 1, &[(1, 1)], &[]).unwrap();
            let seg = &out.segs[0];
            let mut n = 0;
            for st in &seg.steps {
                assert!(!matches!(st.kind, StepKind::Branch { .. }));
                if let StepKind::Barrier { op, imm, args, roots } = &st.kind {
                    assert_eq!((*op, imm.len(), args.len()), (key, 0, 3));
                    let row = crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::from_rt(sym)).unwrap();
                    assert_eq!((row.barrier, row.args), (key, 2));
                    assert_eq!(args[2], sp_node(&mut ar, -16));
                    assert!(roots.is_empty());
                    n += 1;
                }
            }
            assert_eq!(n, 1);
            assert!(crate::opt_verify::seg::check_segment(&ar, seg));
        }
        let bad = |after: Vec<MachOp>| run(&arith_fn(RtSym::BifAdd, after)).err();
        // No check, another value, another register, a check that does not leave the function, a reload
        // over the result, an op in between.
        assert_eq!(bad(alloc::vec![mov.clone()]), Some(ERR_ARITH_CHECK));
        assert_eq!(bad(alloc::vec![mov.clone(), cmp(11, 0), je(5)]), Some(ERR_ARITH_CHECK));
        assert_eq!(bad(alloc::vec![mov.clone(), cmp(0, nv), je(5)]), Some(ERR_ARITH_CHECK));
        assert_eq!(bad(alloc::vec![mov.clone(), cmp(11, nv), je(6), MachOp::Label(6)]), Some(ERR_ARITH_CHECK));
        assert_eq!(bad(alloc::vec![mov.clone(), load(11), cmp(11, nv), je(5)]), Some(ERR_ARITH_CHECK));
        assert_eq!(bad(alloc::vec![mov.clone(), MachOp::MovRI { dst: 8, imm: 0 }, cmp(11, nv), je(5)]), Some(ERR_ARITH_CHECK));
        // The result or a reload in a register the caller finds as the failure leaves it: pinned, or
        // callee-saved and not saved by this frame (fine once it is).
        let ri = reg_info(Target::LinuxX86_64);
        let moved = |r| alloc::vec![MachOp::MovRR { dst: r, src: 0 }, cmp(r, nv)];
        let loaded = |r| alloc::vec![mov.clone(), load(r), cmp(11, nv)];
        let eq = |ops: Vec<MachOp>| [ops, alloc::vec![je(5)]].concat();
        let csrs = X86_CSR.to_vec();
        for r in [csrs.clone(), alloc::vec![ri.sp, ri.ctx, ri.heap, ri.reds]].concat() {
            for after in [eq(moved(r)), eq(loaded(r))] {
                assert_eq!(bad(after), Some(ERR_ARITH_CHECK), "{r}");
            }
        }
        for (k, r) in csrs.into_iter().enumerate() {
            for after in [eq(moved(r)), eq(loaded(r))] {
                let mut f = arith_fn(RtSym::BifAdd, after);
                f.saved_csr_mask = 1 << k;
                assert!(run(&f).is_ok(), "{r}");
                // Saving another one does not help.
                f.saved_csr_mask = 1 << ((k + 1) % 3);
                assert_eq!(run(&f).err(), Some(ERR_ARITH_CHECK), "{r}");
            }
        }
        // A reload reads the frame and nothing else.
        let from = |base| alloc::vec![mov.clone(), MachOp::Load { dst: 8, base, off: 0 }, cmp(11, nv)];
        assert_eq!(bad(eq(from(ri.sp))), None);
        for base in [ri.ctx, ri.heap, ri.reds, 0, 7, 11] {
            assert_eq!(bad(eq(from(base))), Some(ERR_ARITH_CHECK), "{base}");
        }
        // The branch the other way, over the propagation block, is not that check.
        let turned = alloc::vec![
            mov.clone(), load(8), cmp(11, nv), MachOp::Jcc { cond: Cond::Ne, label: 6 },
            MachOp::MovRI { dst: 0, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame: 16 }, MachOp::Ret, MachOp::Label(6),
        ];
        assert_eq!(bad(turned), Some(ERR_ARITH_CHECK));
        // `BifDiv` may yield: no row.
        assert_eq!(run(&arith_fn(RtSym::BifDiv, good)).err(), Some(ERR_CALLRT));
    }

    /// A `Label` at op 0 without a cut is refused; block 0's own label there has one.
    #[test]
    fn entry_label_without_a_cut_is_refused() {
        let at0 = |l: u32| {
            mf(
                alloc::vec![MachOp::Label(l), MachOp::MovRR { dst: 0, src: 7 }, MachOp::Jmp { label: l }],
                0,
                1,
                Vec::new(),
            )
        };
        assert_eq!(run(&at0(5)).err(), Some(ERR_ENTRY_LABEL));
        // A label out of range: refused by the labels check, before the cut table.
        assert_eq!(run(&at0(100)).err(), Some(ERR_LABELS));
        assert_eq!(run(&at0(0)).unwrap().cut_labels, alloc::vec![0, 8]);
    }

    /// Block 0's label after the prologue is its own cut (fresh id `num_labels`, block 0),
    /// apart from the entry at op 0: the entry segment ends there, and a jump back to label 0
    /// (a self tail call) ends at the same cut, not at the entry.
    #[test]
    fn block0_label_is_its_own_cut() {
        let m = mf(
            alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::MovRR { dst: 3, src: 7 },
                MachOp::Label(0),
                MachOp::MovRR { dst: 7, src: 3 },
                MachOp::Jmp { label: 0 },
            ],
            16,
            1,
            Vec::new(),
        );
        let out = run(&m).unwrap();
        assert_eq!(out.cut_labels, alloc::vec![0, 8]);
        assert_eq!(out.cut_blocks, alloc::vec![0, 0]);
        // The entry: FrameEnter, the move, then the end at the label's cut.
        assert!(matches!(out.segs[0].ends[0].1, SegEnd::Edge { block: 8, .. }));
        // From the label: the move, then the jump back ends at the same cut.
        assert_eq!(out.segs[1].ends.len(), 1);
        assert!(matches!(out.segs[1].ends[0].1, SegEnd::Edge { block: 8, .. }));
    }

    #[test]
    fn straight_ops_and_return() {
        let m = mf(alloc::vec![MachOp::MovRR { dst: 0, src: 7 }, MachOp::Ret], 0, 1, Vec::new());
        let out = run(&m).unwrap();
        assert_eq!(out.segs.len(), 1);
        assert_eq!(kinds(&out.segs[0]), alloc::vec![0, 6]);
        assert!(matches!(out.segs[0].ends[0].1, SegEnd::Return { .. }));
    }

    /// U1-EXC-KEY: after a `call_bif_direct`, a check that leads to the function's own code is in the
    /// barrier's key. A folded check (the exception leaves the function) followed by a branch that is
    /// never taken gives the same steps, so only the key keeps the two apart.
    #[test]
    fn a_bif_checked_by_its_own_function_has_another_key() {
        let nv = TERM_THE_NON_VALUE;
        let ri = reg_info(Target::LinuxX86_64);
        let atoms = [String::from("erlang"), String::from("monotonic_time")];
        let id = crate::abi_names::direct_bif::lookup("erlang", "monotonic_time", 1).unwrap() as u32;
        let key = (id * crate::abi_names::direct_bif::MODULE_LIMIT) as u64;
        let cmp = || MachOp::CmpRI { a: ri.cret, imm: nv as i32 };
        let j = |label| MachOp::Jcc { cond: Cond::Eq, label };
        let go = |between: Vec<MachOp>| {
            let mut ops = alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::MovRI { dst: ri.args[1], imm: key },
                MachOp::CallFunc { func: THUNK_CALL_BIF_DIRECT, safepoint: 0 },
            ];
            ops.extend(between);
            ops.extend(alloc::vec![
                MachOp::MovRI { dst: 0, imm: 139 },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
                MachOp::Label(3),
                MachOp::MovRI { dst: 0, imm: 155 },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
                MachOp::Label(5),
                MachOp::Label(6),
                MachOp::MovRI { dst: 0, imm: nv },
                MachOp::MovRI { dst: 1, imm: 0 },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
                MachOp::Label(9),
                MachOp::MovRI { dst: 0, imm: nv },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
            ]);
            let mut m = mf(ops.clone(), 16, 1, Vec::new());
            m.num_labels = 20;
            let mut ar = Arena::new();
            let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[(0, 1)], &atoms).unwrap();
            let imm = out.segs[0].steps.iter().find_map(|st| if let StepKind::Barrier { imm, .. } = &st.kind { Some(imm.clone()) } else { None }).unwrap();
            (imm, kinds(&out.segs[0]), refused(alloc::vec![ops]))
        };
        let own = go(alloc::vec![cmp(), j(3)]);
        assert_eq!((own.0.len(), own.0[2], own.2), (3, 1, None));
        // Folded, then a branch on the same flags.
        let forged = go(alloc::vec![cmp(), j(9), j(3)]);
        assert_eq!((forged.0.len(), &forged.1, forged.2), (2, &own.1, None));
        // The same with the comparison made again; the folded check alone.
        assert_eq!(go(alloc::vec![cmp(), j(9), cmp(), j(3)]).0.len(), 2);
        assert_eq!(go(alloc::vec![cmp(), j(9)]).0.len(), 2);
        // Not folded, to code that begins as the propagation block does: refused (`not_prop`).
        let near = go(alloc::vec![cmp(), j(5)]);
        assert_eq!((near.0.len(), near.2), (3, Some(0)));
        // Another word, no check: no key of its own, and the program is refused.
        for between in [alloc::vec![MachOp::CmpRI { a: ri.cret, imm: 0 }, j(3)], Vec::new()] {
            let x = go(between);
            assert_eq!((x.0.len(), x.2), (2, Some(0)));
        }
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
        // Another frame size in the block: not folded, and the unpaired `FrameExit` is refused
        // (`ERR_FRAME`).
        let frame = alloc::vec![MachOp::MovRI { dst: 0, imm: nv }, MachOp::FrameExit { frame: 8 }, MachOp::Ret];
        assert!(matches!(run(&call_then(frame)), Err(ERR_FRAME)));
    }

    /// `SetCC` reads compare flags only: `MulOvf` and the `FloatCmp` parity conditions are
    /// refused (`ERR_OP`), every compare condition is produced.
    #[test]
    fn setcc_refuses_mulovf_and_parity() {
        let setcc = |cond: Cond| mf(alloc::vec![MachOp::SetCC { cond, dst: 0 }, MachOp::Ret], 0, 1, Vec::new());
        for cond in [Cond::MulOvf, Cond::Unord, Cond::Ord] {
            assert_eq!(run(&setcc(cond)).map(|_| ()), Err(ERR_OP), "{cond:?}");
        }
        for cond in [Cond::Eq, Cond::Ne, Cond::Lt, Cond::Ule, Cond::Ovf, Cond::NoOvf] {
            assert!(run(&setcc(cond)).is_ok(), "{cond:?}");
        }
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

    /// `FrameEnter; cmp; ja L9; <between>; L1: mov rax, rdi; FrameExit; ret; L9: <stub>`, the stub
    /// jumping back to `L1`, which is a cut when the function has two blocks.
    fn stub_back_fn(between: Vec<MachOp>) -> PhysMachFunction {
        let mut ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 9 },
        ];
        ops.extend(between);
        ops.extend(alloc::vec![
            MachOp::Label(1),
            MachOp::MovRR { dst: 0, src: 7 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(9),
            MachOp::Store { src: 7, base: 4, off: 0 },
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            MachOp::Load { dst: 7, base: 4, off: 0 },
            MachOp::Jmp { label: 1 },
        ]);
        let mut m = mf(ops, 16, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]);
        m.num_labels = 10;
        m
    }

    #[test]
    fn stub_branch_not_taken_must_go_on_at_the_stubs_back_label() {
        let go = |m: &PhysMachFunction, nblocks: usize| {
            let mut ar = Arena::new();
            produce(&mut ar, m, Target::LinuxX86_64, nblocks, &[], &[]).err()
        };
        // `L1` a plain label (one block) and a cut (two): both exits of the stub arm.
        for nblocks in [1, 2] {
            assert_eq!(go(&stub_back_fn(Vec::new()), nblocks), None);
            // An op the untaken branch would run, in no segment.
            let skipped = alloc::vec![MachOp::MovRI { dst: 7, imm: 0 }];
            assert_eq!(go(&stub_back_fn(skipped), nblocks), Some(ERR_MISSING_LABEL));
            // A jump to the stub's back label is no other code; a jump elsewhere is.
            let jmp = |label| alloc::vec![MachOp::Jmp { label }, MachOp::Label(3)];
            assert_eq!(go(&stub_back_fn(jmp(1)), nblocks), None);
            assert_eq!(go(&stub_back_fn(jmp(3)), nblocks), Some(ERR_MISSING_LABEL));
            // Another label there: not the stub's.
            assert_eq!(go(&stub_back_fn(alloc::vec![MachOp::Label(3)]), nblocks), Some(ERR_MISSING_LABEL));
        }
        // The branch is the function's last op.
        let mut m = stub_back_fn(Vec::new());
        let tail = m.ops.split_off(3);
        let head = core::mem::take(&mut m.ops);
        m.ops.push(MachOp::Jmp { label: 5 });
        m.ops.extend(tail);
        m.ops.push(MachOp::Label(5));
        m.ops.extend(head);
        assert_eq!(go(&m, 1), Some(ERR_MISSING_LABEL));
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
        // Roots: rbp (CSR index 1). The saved register's slot is no root of the row, so the
        // register is `kept` (a GC-stable word survives, a pointer is rebound), not a root.
        if let StepKind::Gc { roots, kept, .. } = &gc.kind {
            assert_eq!(roots, &alloc::vec![Loc::Reg(5)]);
            assert_eq!(kept, &alloc::vec![Loc::Reg(7)]);
        }
        // A restore into another register: not the stub pattern, an explicit branch.
        let out2 = run(&stub_fn(stub(1), csr)).unwrap();
        assert!(kinds(&out2.segs[0]).contains(&4));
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
    /// `SEGPROD-GROW-UNENTERED`: a collection the checker's home rule would place on the wrong
    /// side of the frame is refused (`Reg(NONE)` roots, `check_segment`). In a function that saves
    /// a CSR (Fable's #1754 counterexample: a `Csr(r)` store with no `FrameEnter`), a collecting
    /// call before `FrameEnter`; the stack growth after it. The same code without saved CSRs, and
    /// the growth before `FrameEnter`, are produced.
    /// `ERR_FRAME`: a frame not paired with the function's (`FrameEnter` at an offset other than 0,
    /// a `FrameExit` of another size) or a CSR-saving function without a frame is refused.
    #[test]
    fn unpaired_frames_are_refused() {
        let run_m = |ops: Vec<MachOp>, frame: u32, mask: u8| {
            let mut m = mf(ops, frame, 1, Vec::new());
            m.saved_csr_mask = mask;
            let mut ar = Arena::new();
            produce(&mut ar, &m, Target::LinuxX86_64, 1, &[(0, 1)], &[]).map(|_| ())
        };
        let paired = || alloc::vec![MachOp::FrameEnter { frame: 16 }, MachOp::MovRR { dst: 0, src: 3 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret];
        assert_eq!(run_m(paired(), 16, 1), Ok(()));
        let twice = alloc::vec![MachOp::FrameEnter { frame: 16 }, MachOp::FrameEnter { frame: 16 }, MachOp::FrameExit { frame: 16 }, MachOp::Ret];
        assert_eq!(run_m(twice, 16, 1), Err(ERR_FRAME), "FrameEnter at offset -16");
        let other = alloc::vec![MachOp::FrameEnter { frame: 16 }, MachOp::MovRR { dst: 0, src: 3 }, MachOp::FrameExit { frame: 32 }, MachOp::Ret];
        assert_eq!(run_m(other, 16, 1), Err(ERR_FRAME), "FrameExit of another size");
        assert_eq!(run_m(alloc::vec![MachOp::MovRR { dst: 0, src: 3 }, MachOp::Ret], 0, 1), Err(ERR_FRAME), "saves CSRs, no frame");
        // A frame smaller than its CSR save slots (two saved, 8 bytes), or not a whole number of
        // words: refused.
        let small = alloc::vec![MachOp::FrameEnter { frame: 8 }, MachOp::MovRR { dst: 0, src: 3 }, MachOp::FrameExit { frame: 8 }, MachOp::Ret];
        assert_eq!(run_m(small, 8, 3), Err(ERR_FRAME), "frame below its save slots");
        let odd = alloc::vec![MachOp::FrameEnter { frame: 20 }, MachOp::MovRR { dst: 0, src: 3 }, MachOp::FrameExit { frame: 20 }, MachOp::Ret];
        assert_eq!(run_m(odd, 20, 1), Err(ERR_FRAME), "frame not a multiple of 8");
        // A jump to a non-entry cut label before `FrameEnter` (offset 0, the label's segment
        // starts at -16): refused.
        let mut m = mf(alloc::vec![
            MachOp::Jmp { label: 1 },
            MachOp::Label(1),
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            // Unreachable: only makes the function a framed one.
            MachOp::Label(2),
            MachOp::FrameEnter { frame: 16 },
            MachOp::Ret,
        ], 16, 1, Vec::new());
        m.saved_csr_mask = 1;
        let mut ar = Arena::new();
        assert!(matches!(produce(&mut ar, &m.clone(), Target::LinuxX86_64, 2, &[(0, 1)], &[]), Err(ERR_FRAME)), "edge at offset 0 into a framed cut");
        // The same with the jump after `FrameEnter` (offset -16): produced.
        let mut ok_m = m;
        ok_m.ops.insert(0, MachOp::FrameEnter { frame: 16 });
        let mut ar2 = Arena::new();
        assert!(produce(&mut ar2, &ok_m, Target::LinuxX86_64, 2, &[(0, 1)], &[]).is_ok());
    }

    /// B 12-22: a `CallRt Raise` returns to the next op, which must be a `Jmp` to the propagation
    /// block; otherwise the function could return a value where its certificate says it raised.
    #[test]
    fn a_raise_goes_on_to_the_propagation_block() {
        let raise = MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 };
        let nv = MachOp::MovRI { dst: 0, imm: TERM_THE_NON_VALUE };
        let exit = MachOp::FrameExit { frame: 16 };
        let run = |after: Vec<MachOp>, block: Vec<MachOp>| {
            let mut ops = alloc::vec![MachOp::FrameEnter { frame: 16 }, raise.clone()];
            ops.extend(after);
            ops.push(MachOp::Label(1));
            ops.extend(block);
            ops.push(MachOp::Label(2));
            ops.push(MachOp::Trap);
            let sps = alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }];
            let mut ar = Arena::new();
            produce(&mut ar, &mf(ops, 16, 1, sps), Target::LinuxX86_64, 1, &[(0, 1)], &[]).map(|_| ())
        };
        let jmp = |label: u32| alloc::vec![MachOp::Jmp { label }];
        let block = || alloc::vec![nv.clone(), exit.clone(), MachOp::Ret];
        assert_eq!(run(jmp(1), block()), Ok(()));
        // A value returned after the raise.
        let ret15 = alloc::vec![MachOp::MovRI { dst: 0, imm: 15 }, exit.clone(), MachOp::Ret];
        assert_eq!(run(ret15.clone(), block()), Err(ERR_RAISE_TAIL));
        assert_eq!(run(jmp(1), ret15), Err(ERR_RAISE_TAIL));
        // Another label, no jump, and one more write of `rax` before the block's code.
        assert_eq!(run(jmp(2), block()), Err(ERR_RAISE_TAIL));
        assert_eq!(run(Vec::new(), block()), Err(ERR_RAISE_TAIL));
        let more = alloc::vec![MachOp::MovRI { dst: 0, imm: 15 }, nv.clone(), exit.clone(), MachOp::Ret];
        assert_eq!(run(jmp(1), more), Err(ERR_RAISE_TAIL));
        // The block leaving another frame.
        assert_eq!(run(jmp(1), alloc::vec![nv.clone(), MachOp::FrameExit { frame: 32 }, MachOp::Ret]), Err(ERR_RAISE_TAIL));
        // Tail-merged propagation block: one forward `Jmp` after `MovRI cret, NV` is accepted.
        let merged = alloc::vec![nv.clone(), MachOp::Jmp { label: 3 }, MachOp::Trap, MachOp::Label(3), exit.clone(), MachOp::Ret];
        assert_eq!(run(jmp(1), merged), Ok(()));
        // Two `Jmp`s (chain longer than one hop) are refused.
        let two_jmps = alloc::vec![nv.clone(), MachOp::Jmp { label: 3 }, MachOp::Label(3), MachOp::Jmp { label: 4 }, MachOp::Label(4), exit.clone(), MachOp::Ret];
        assert_eq!(run(jmp(1), two_jmps), Err(ERR_RAISE_TAIL));
        // A `Jmp` before `MovRI cret, NV` is refused.
        let early_jmp = alloc::vec![MachOp::Jmp { label: 3 }, MachOp::Label(3), nv.clone(), exit.clone(), MachOp::Ret];
        assert_eq!(run(jmp(1), early_jmp), Err(ERR_RAISE_TAIL));
        // A backward `Jmp` to an earlier shared `FrameExit; Ret` is also accepted (one hop only).
        let back_ops = alloc::vec![MachOp::FrameEnter { frame: 16 }, raise.clone(), MachOp::Jmp { label: 1 }, MachOp::Label(3), exit.clone(), MachOp::Ret, MachOp::Label(1), nv.clone(), MachOp::Jmp { label: 3 }];
        let mut ar_b = Arena::new();
        assert_eq!(produce(&mut ar_b, &mf(back_ops, 16, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]), Target::LinuxX86_64, 1, &[(0, 1)], &[]).map(|_| ()), Ok(()));
        // A self-loop `Jmp` is refused.
        let self_ops = alloc::vec![MachOp::FrameEnter { frame: 16 }, raise.clone(), MachOp::Jmp { label: 1 }, MachOp::Label(1), nv.clone(), MachOp::Label(3), MachOp::Jmp { label: 3 }];
        let mut ar_s = Arena::new();
        assert_eq!(produce(&mut ar_s, &mf(self_ops, 16, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]), Target::LinuxX86_64, 1, &[(0, 1)], &[]).map(|_| ()), Err(ERR_RAISE_TAIL));
    }

    #[test]
    fn stack_growth_after_frame_exit_is_refused() {
        // Fable 12-16 (#1754 adc52b93): after `FrameExit` the offset is 0 again; a stack growth
        // there would be "unentered" to the checker (`Reg r` home) while `MachEv` has entered
        // the frame (save-slot home). `FrameExit` must be followed by the path's end.
        let run_m = |ops: Vec<MachOp>, frame: u32| {
            let mut m = mf(ops, frame, 1, Vec::new());
            m.saved_csr_mask = 1;
            let mut ar = Arena::new();
            produce(&mut ar, &m, Target::LinuxX86_64, 1, &[(0, 1)], &[]).map(|_| ())
        };
        let grow_after = alloc::vec![
            MachOp::GrowStack { frame: 16 },
            MachOp::FrameEnter { frame: 16 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::GrowStack { frame: 16 },
            MachOp::Ret,
        ];
        assert_eq!(run_m(grow_after, 16), Err(ERR_FRAME), "stack growth after FrameExit");
        let grow_before = alloc::vec![
            MachOp::GrowStack { frame: 16 },
            MachOp::FrameEnter { frame: 16 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        assert_eq!(run_m(grow_before, 16), Ok(()), "stack growth before FrameEnter");
        // `FrameEnter` of an empty frame leaves the offset at 0: refused.
        let mut empty = mf(alloc::vec![MachOp::FrameEnter { frame: 0 }, MachOp::GrowStack { frame: 16 }, MachOp::FrameExit { frame: 0 }, MachOp::Ret], 0, 1, Vec::new());
        empty.saved_csr_mask = 0;
        let mut ar = Arena::new();
        assert_eq!(produce(&mut ar, &empty, Target::LinuxX86_64, 1, &[(0, 1)], &[]).map(|_| ()), Err(ERR_FRAME), "FrameEnter of frame 0");
    }

    #[test]
    fn collections_stay_on_their_side_of_the_frame() {
        use crate::abi::{GcRootKind, StackMapRoot};
        use crate::opt_verify::seg::check_segment;
        let sp0 = || alloc::vec![MachSafepoint { line: 0, roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 8 }] }];
        let checked = |ops: Vec<MachOp>, mask: u8| {
            let mut m = mf(ops, 16, 1, sp0());
            m.saved_csr_mask = mask;
            let mut ar = Arena::new();
            let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
            out.segs.iter().all(|s| check_segment(&ar, s))
        };
        let early_gc = || alloc::vec![
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::FrameEnter { frame: 16 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        assert!(!checked(early_gc(), 1), "a collection before FrameEnter in a CSR-saving function");
        // `MachEv.CallSiteOk` (`entered ∨ frameSize = 0`): a framed function collects only
        // inside its frame, whether or not it saves CSRs; a frameless one anywhere.
        assert!(!checked(early_gc(), 0), "a collection before FrameEnter in a framed function");
        let frameless = alloc::vec![
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::Ret,
        ];
        let mut m0 = mf(frameless, 0, 1, sp0());
        m0.saved_csr_mask = 0;
        let mut ar0 = Arena::new();
        let out0 = produce(&mut ar0, &m0, Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
        assert!(out0.segs.iter().all(|s| check_segment(&ar0, s)), "a collection in a frameless function");
        let late_grow = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::GrowStack { frame: 16 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        assert!(!checked(late_grow, 1), "a stack growth after FrameEnter");
        let early_grow = alloc::vec![
            MachOp::GrowStack { frame: 16 },
            MachOp::FrameEnter { frame: 16 },
            MachOp::MovRR { dst: 0, src: 3 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        assert!(checked(early_grow, 1));
    }

    /// CSR-HOMES (B 12-22): a collection is refused unless every callee-saved register's entry
    /// word is in its home (`certcheck_mach::csr_homes_ok`).
    #[test]
    fn collections_need_csr_homes() {
        use crate::certcheck_mach::{csr_home_nodes, csr_slots_of, finish_barrier, next_event, reg_set, Cursor, Ev, MState, CM_ALIAS};
        // The last event of the walk of `ops` from label 0, `declared` the callee-saved registers
        // the start contract gives as `EntryWord`; `else_arm`: the arm every branch takes.
        let run = |ops: Vec<MachOp>, frame: u32, mask: u8, declared: &[u8], else_arm: u32| -> Ev {
            let sps = alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }];
            let mut m = mf(ops, frame, 1, sps);
            m.saved_csr_mask = mask;
            let mut ar = Arena::new();
            let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[(0, 1)], &[]).unwrap();
            let mut st = MState::new();
            st.stack_lo = 64;
            st.stack_hi = 64;
            st.csr_homes = csr_home_nodes(&mut ar, &csr_slots_of(mask));
            for r in declared {
                let c = ar.intern(Node::Csr(*r));
                reg_set(&mut st, *r as u32, c);
            }
            let mut cur = Cursor { step: 0, choice: 0 };
            let mut gcs = 0;
            let mut ev = Ev::Bad(0);
            for _ in 0..32 {
                ev = next_event(&mut ar, &out.segs[0], &mut st, &[else_arm; 8], &mut cur);
                match ev {
                    Ev::Gc { .. } => gcs += 1,
                    Ev::Branch { .. } => {}
                    // A call: `finish_barrier` collects (`barrier_gc_step`).
                    Ev::Barrier { step, .. } => {
                        let res = ar.fresh();
                        if !finish_barrier(&mut ar, &out.segs[0], &mut st, step, &[res], &[res], &mut cur) {
                            ev = Ev::Bad(CM_ALIAS);
                            break;
                        }
                        gcs += 1;
                    }
                    _ => break,
                }
            }
            assert!(gcs > 0 || matches!(ev, Ev::Bad(_)), "the walk collects: {ev:?}");
            ev
        };
        let all = crate::mach::X86_CSR;
        let gc = || [MachOp::MovRI { dst: 6, imm: 3 }, MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 }];
        let cat = |parts: &[&[MachOp]]| -> Vec<MachOp> { parts.iter().flat_map(|p| p.iter().cloned()).collect() };
        let refused = Ev::Bad(CM_ALIAS);

        // (1) `rbx` is never written nor saved, and the start does not declare it: both reads would
        // be one word across the move.
        let test_bit = |label: u32| [MachOp::CmpRI { a: 3, imm: 1 }, MachOp::Jcc { cond: Cond::Eq, label }];
        let bits = cat(&[&test_bit(1), &gc(), &test_bit(1), &[MachOp::MovRI { dst: 0, imm: 15 }, MachOp::Ret, MachOp::Label(1), MachOp::Trap]]);
        assert_eq!(run(bits.clone(), 0, 0, &[5, 12], 1), refused, "an undeclared callee-saved register");
        assert!(matches!(run(bits, 0, 0, &all, 1), Ev::End { .. }), "the same, declared");

        // (2) `rbx` is written and not saved, and the function never returns.
        let clobber = cat(&[&[MachOp::MovRI { dst: 3, imm: 15 }], &gc(), &[MachOp::Trap]]);
        assert_eq!(run(clobber, 0, 0, &all, 0), refused, "an unsaved register written before a collection");

        // (3) / (4) the save slot of `rbx` (`rsp + 24` of a 32-byte frame) is overwritten, directly
        // and through a derived address.
        let enter = [MachOp::FrameEnter { frame: 32 }, MachOp::MovRI { dst: 1, imm: 15 }];
        let direct = cat(&[&enter, &[MachOp::Store { src: 1, base: 4, off: 24 }], &gc(), &[MachOp::Trap]]);
        assert_eq!(run(direct, 32, 1, &all, 0), refused, "the save slot overwritten");
        let lea = [MachOp::Lea { dst: 2, base: 4, off: 24 }, MachOp::Store { src: 1, base: 2, off: 0 }];
        let derived = cat(&[&enter, &lea, &gc(), &[MachOp::Trap]]);
        assert_eq!(run(derived, 32, 1, &all, 0), refused, "the save slot overwritten through a derived address");

        // A function that saved `rbx` collects inside its frame, `rbx` holding its own word.
        let leave = [MachOp::MovRI { dst: 0, imm: 15 }, MachOp::FrameExit { frame: 32 }, MachOp::Ret];
        let saved = cat(&[&enter, &[MachOp::MovRI { dst: 3, imm: 31 }, MachOp::Store { src: 1, base: 4, off: 8 }], &gc(), &leave]);
        assert!(matches!(run(saved.clone(), 32, 1, &all, 0), Ev::End { .. }), "a saved register");
        // The same function without the save.
        assert_eq!(run(saved, 32, 0, &all, 0), refused, "the same register, not saved");

        // The same two at a collecting call (`barrier_gc_step`).
        let call = [MachOp::CallFunc { func: 0, safepoint: 0 }];
        let through = |mask: u8| {
            let ops = cat(&[&enter, &[MachOp::MovRI { dst: 3, imm: 31 }], &call, &leave]);
            run(ops, 32, mask, &all, 0)
        };
        assert!(matches!(through(1), Ev::End { .. }), "a saved register across a call");
        assert_eq!(through(0), refused, "an unsaved register written before a call");

        // A stack growth collects before the frame is entered: every home is the register.
        let grow = |first: &[MachOp]| cat(&[first, &[MachOp::GrowStack { frame: 32 }], &enter, &leave]);
        assert!(matches!(run(grow(&[]), 32, 1, &all, 0), Ev::End { .. }), "a stack growth");
        assert_eq!(run(grow(&[MachOp::MovRI { dst: 3, imm: 15 }]), 32, 1, &all, 0), refused, "a growth after the register is written");

        // A loop that never returns still declares every entry word at its head.
        let looping = cat(&[&[MachOp::Label(0)], &gc(), &[MachOp::Jmp { label: 0 }]]);
        assert!(matches!(run(looping.clone(), 0, 0, &all, 0), Ev::End { .. }), "a non-returning loop");
        assert_eq!(run(looping, 0, 0, &[3, 5], 0), refused, "the loop with one entry word undeclared");
    }

    #[test]
    fn stub_gc_keeps_frame_slot_roots() {
        use crate::abi::{GcRootKind, StackMapRoot};
        use crate::certcheck_mach::{next_event, reg_set, Cursor, Ev, MState};
        use crate::opt_verify::seg::check_segment;
        let slot_root = MachSafepoint { line: 0, roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 8 }] };
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::Store { src: 1, base: 4, off: 8 },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 1 },
            MachOp::Label(2),
            MachOp::Load { dst: 1, base: 4, off: 8 },
            MachOp::MovRR { dst: 0, src: 1 },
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
        // The walk: the term value in `rcx` goes to the slot, through the collection, back to
        // `rax` (a root keeps a `Term`-lane value node: `v` is in `st.terms`, as a Term-lane start
        // value is on a real path).
        let walk = |ar: &mut Arena, s: &Segment| -> Ev {
            let v = ar.val(0);
            let mut st = MState::new();
            // The stack bounds `check_mach` takes from the ABI (STORE-REGION: a frame slot is
            // `RG_STACK` only inside them).
            st.stack_lo = 64;
            st.stack_hi = 64;
            for r in crate::mach::X86_CSR {
                let c = ar.intern(Node::Csr(r));
                reg_set(&mut st, r as u32, c);
            }
            reg_set(&mut st, 1, v);
            st.terms.push(v);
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

    /// STUB-SLOT (T6): a stub's own save slot is not a `Gc` root (the stub overwrites it behind
    /// the step's back; its register root stands for the value), the stub register is; the
    /// save slot must lie below the CSR save slots, and a safepoint slot root that overlaps a
    /// save slot without being it is refused.
    #[test]
    fn stub_save_slots_are_not_carried() {
        use crate::abi::{GcRootKind, StackMapRoot};
        let slot = |q: i16| MachSafepoint {
            line: 0,
            roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: q }],
        };
        let stub = alloc::vec![
            MachOp::Store { src: 7, base: 4, off: 8 },
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Load { dst: 7, base: 4, off: 8 },
            MachOp::Jmp { label: 2 },
        ];
        let out = run(&stub_fn(stub.clone(), slot(8))).unwrap();
        let gc = out.segs[0].steps.iter().find(|s| matches!(s.kind, StepKind::Gc { .. })).unwrap();
        if let StepKind::Gc { roots, kept, .. } = &gc.kind {
            assert_eq!(roots, &alloc::vec![Loc::Reg(7)]);
            assert!(kept.is_empty());
        }
        // A slot root overlapping the save slot without being it: refused.
        assert!(matches!(run(&stub_fn(stub.clone(), slot(4))), Err(ERR_GC_ROOTS)));
        // A save slot in the CSR save slots (one CSR saved: the top 8 bytes of the 16-byte frame).
        let mut m = stub_fn(stub, slot(8));
        m.saved_csr_mask = 1;
        assert!(matches!(run(&m), Err(ERR_GC_ROOTS)));
    }

    /// STUB-SLOT (a), (b): two saves into overlapping slots, a save after an argument move, a
    /// register saved twice, or a save of `sp` / `ctx` is no stub (the `Jcc` becomes an explicit
    /// branch, or the walk refuses it).
    #[test]
    fn stub_saves_apart_and_before_moves() {
        use crate::abi::{GcRootKind, StackMapRoot};
        let csr = MachSafepoint {
            line: 0,
            roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::PhysReg, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 1 }],
        };
        let shape = |saves: Vec<MachOp>, loads: Vec<MachOp>| {
            let mut v = saves;
            v.push(MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 });
            v.extend(loads);
            v.push(MachOp::Jmp { label: 2 });
            v
        };
        let ok = shape(
            alloc::vec![MachOp::Store { src: 7, base: 4, off: 0 }, MachOp::Store { src: 0, base: 4, off: 8 }],
            alloc::vec![MachOp::Load { dst: 7, base: 4, off: 0 }, MachOp::Load { dst: 0, base: 4, off: 8 }],
        );
        assert!(!kinds(&run(&stub_fn(ok, csr.clone())).unwrap().segs[0]).contains(&4));
        let same = shape(
            alloc::vec![MachOp::Store { src: 7, base: 4, off: 0 }, MachOp::Store { src: 3, base: 4, off: 4 }],
            alloc::vec![MachOp::Load { dst: 7, base: 4, off: 0 }, MachOp::Load { dst: 3, base: 4, off: 4 }],
        );
        assert!(kinds(&run(&stub_fn(same, csr.clone())).unwrap().segs[0]).contains(&4));
        let moved = shape(
            alloc::vec![MachOp::MovRR { dst: 6, src: 7 }, MachOp::Store { src: 6, base: 4, off: 0 }],
            alloc::vec![MachOp::Load { dst: 6, base: 4, off: 0 }],
        );
        assert!(kinds(&run(&stub_fn(moved, csr.clone())).unwrap().segs[0]).contains(&4));
        // One register saved twice, or `sp` saved: no stub either.
        let twice = shape(
            alloc::vec![MachOp::Store { src: 7, base: 4, off: 0 }, MachOp::Store { src: 7, base: 4, off: 8 }],
            alloc::vec![MachOp::Load { dst: 7, base: 4, off: 0 }, MachOp::Load { dst: 7, base: 4, off: 8 }],
        );
        assert!(kinds(&run(&stub_fn(twice, csr.clone())).unwrap().segs[0]).contains(&4));
        // A callee-saved register saved (rbx): no stub.
        let saves_csr = shape(
            alloc::vec![MachOp::Store { src: 3, base: 4, off: 0 }],
            alloc::vec![MachOp::Load { dst: 3, base: 4, off: 0 }],
        );
        assert!(kinds(&run(&stub_fn(saves_csr, csr.clone())).unwrap().segs[0]).contains(&4));
        // `heap` (r13) or `reds` (r14) saved: no stub, at a `GcAlloc` as at a `Yield`.
        for pinned in [13u8, 14] {
            for sym in [RtSym::GcAlloc, RtSym::Yield] {
                let mut saves = shape(
                    alloc::vec![MachOp::Store { src: pinned, base: 4, off: 0 }],
                    alloc::vec![MachOp::Load { dst: pinned, base: 4, off: 0 }],
                );
                for op in saves.iter_mut() {
                    if let MachOp::CallRt { sym: s, .. } = op {
                        *s = sym;
                    }
                }
                assert!(kinds(&run(&stub_fn(saves, csr.clone())).unwrap().segs[0]).contains(&4));
            }
        }
        // A save slot off the 8-byte grid: no stub.
        let unaligned = shape(
            alloc::vec![MachOp::Store { src: 7, base: 4, off: 4 }],
            alloc::vec![MachOp::Load { dst: 7, base: 4, off: 4 }],
        );
        assert!(kinds(&run(&stub_fn(unaligned, csr.clone())).unwrap().segs[0]).contains(&4));
        let sp_saved = shape(
            alloc::vec![MachOp::Store { src: 4, base: 4, off: 0 }],
            alloc::vec![MachOp::Load { dst: 4, base: 4, off: 0 }],
        );
        assert!(run(&stub_fn(sp_saved, csr)).map(|o| kinds(&o.segs[0]).contains(&4)).unwrap_or(true));
    }

    /// A stack growth's stub is the growth alone: its `Gc` step keeps every argument register, so one
    /// that moves into an argument register, or saves a register, before it is no stub.
    #[test]
    fn grow_stub_moves_no_argument() {
        let f = |before: &[MachOp], after: &[MachOp]| {
            let mut ops = alloc::vec![
                MachOp::CmpRI { a: 7, imm: 0 },
                MachOp::Jcc { cond: Cond::Eq, label: 1 },
                MachOp::Label(2),
                MachOp::Jmp { label: 3 },
                MachOp::Label(1),
            ];
            ops.extend_from_slice(before);
            ops.push(MachOp::GrowStack { frame: 8 });
            ops.extend_from_slice(after);
            ops.extend([
                MachOp::Jmp { label: 4 },
                MachOp::Label(4),
                MachOp::Jmp { label: 2 },
                MachOp::Label(3),
                MachOp::FrameEnter { frame: 8 },
                MachOp::MovRR { dst: 0, src: 7 },
                MachOp::FrameExit { frame: 8 },
                MachOp::Ret,
            ]);
            mf(ops, 8, 1, Vec::new())
        };
        // A stub's `Jcc` is no branch step; without a stub the growth is on the branch's own arm.
        let branches = |before: &[MachOp], after: &[MachOp]| kinds(&run(&f(before, after)).unwrap().segs[0]).contains(&4);
        assert!(!branches(&[], &[]));
        assert!(branches(&[MachOp::MovRI { dst: 7, imm: 5 }], &[]));
        assert!(branches(&[MachOp::MovRR { dst: 7, src: 6 }], &[]));
        assert!(branches(&[MachOp::Store { src: 7, base: 4, off: 0 }], &[MachOp::Load { dst: 7, base: 4, off: 0 }]));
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
    fn gc_alloc_stub_without_saves_keeps_heap_room() {
        // Zero saved registers: `Jmp L2` returns to the hot path rather than hopping into a
        // shared restore tail, so `stub_at` recognizes the stub and keeps `room = 24`.
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 32 },
            MachOp::Lea { dst: 10, base: 13, off: 24 },
            MachOp::Load { dst: 11, base: 15, off: crate::abi::CTX_OFF_HEAP_LIMIT },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 1 },
            MachOp::Label(2),
            MachOp::Store { src: 0, base: 13, off: 0 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRR { dst: 7, src: 15 },
            MachOp::MovRI { dst: 6, imm: 3 },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 },
            MachOp::Jmp { label: 2 },
        ];
        let m = mf(ops, 32, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]);
        let out = run(&m).unwrap();
        assert_eq!(gc_room(&out), Some(24));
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

    /// `TailMfa` (`ApplyMfaPacked; cmp rax, 0; je L1; FrameExit; jmp *rax`) in a frame that saved
    /// rbx and rbp: after the BIF barrier, the `FrameExit` reloads both from their slots before
    /// the `Return` end, so the exit hands back the slots' words (not the registers' copies).
    #[test]
    fn tail_mfa_reloads_the_saved_csrs_before_its_end() {
        let nv = TERM_THE_NON_VALUE;
        // `erlang:display/1`.
        let packed: u64 = (1 << 16) | (1 << 32);
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 32 },
            MachOp::MovRI { dst: 6, imm: packed },
            MachOp::CallFunc { func: THUNK_APPLY_MFA_PACKED, safepoint: 0 },
            MachOp::CmpRI { a: 0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::FrameExit { frame: 32 },
            MachOp::TailJmpInd { reg: 0 },
            MachOp::Label(1),
            MachOp::MovRI { dst: 0, imm: nv },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let mut m = mf(ops, 32, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]);
        m.saved_csr_mask = 0b011;
        let mut ar = Arena::new();
        let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[], &mfa_atoms()).unwrap();
        let seg = &out.segs[0];
        let k = kinds(seg);
        let n = k.len();
        // ..., the barrier, the `FrameExit` reload, the `Return` end.
        assert!(n >= 3);
        assert_eq!(&k[n - 3..], &[2, 0, 6]);
        assert!(matches!(seg.ends[0].1, SegEnd::Return { .. }));
        let reload = &seg.steps[n - 2];
        let s16 = sp_node(&mut ar, -16);
        let s8 = sp_node(&mut ar, -8);
        let rbx = ar.intern(in_mem(s16, 8));
        let rbp = ar.intern(in_mem(s8, 8));
        assert!(reload.writes.contains(&Write { loc: Loc::Reg(3), val: rbx }));
        assert!(reload.writes.contains(&Write { loc: Loc::Reg(5), val: rbp }));
        // The tail's `FrameExit` of another size, or with no frame entered: refused.
        let run = |m: &PhysMachFunction| produce(&mut Arena::new(), m, Target::LinuxX86_64, 1, &[], &mfa_atoms());
        let mut other_size = m.clone();
        other_size.ops[5] = MachOp::FrameExit { frame: 16 };
        assert!(matches!(run(&other_size), Err(ERR_FRAME)));
        let mut not_entered = m.clone();
        not_entered.ops[0] = MachOp::MovRI { dst: 1, imm: 0 };
        assert!(run(&not_entered).is_err());
        // A target in the table that is not an admitted builtin (`m:f/1`) emits `B_TAIL_APPLY` with `[m, f]`.
        m.ops[1] = MachOp::MovRI { dst: 6, imm: 2 | (3 << 16) | (1 << 32) };
        let out_ta = produce(&mut Arena::new(), &m, Target::LinuxX86_64, 1, &[], &mfa_atoms()).unwrap();
        let seg_ta = &out_ta.segs[0];
        let k_ta = kinds(seg_ta);
        assert_eq!(&k_ta[k_ta.len() - 3..], &[2, 0, 6]);
        match &seg_ta.steps[k_ta.len() - 3].kind {
            StepKind::Barrier { op, imm, args, .. } => {
                assert_eq!(*op, B_TAIL_APPLY);
                assert_eq!(imm.as_slice(), &[2, 3]);
                assert_eq!(args.len(), 1);
            }
            _ => panic!("expected B_TAIL_APPLY barrier"),
        }
        // An atom outside the table, or `erlang:apply/2,3`: still refused.
        let bad_atoms: Vec<String> = ["", "erlang", "apply"].iter().map(|s| String::from(*s)).collect();
        for (other, atoms) in [
            (9 | (1 << 16) | (1 << 32), mfa_atoms()),
            (1 | (2 << 16) | (2 << 32), bad_atoms.clone()),
            (1 | (2 << 16) | (3 << 32), bad_atoms),
        ] {
            m.ops[1] = MachOp::MovRI { dst: 6, imm: other };
            let r = produce(&mut Arena::new(), &m, Target::LinuxX86_64, 1, &[], &atoms);
            assert!(matches!(r, Err(ERR_PACKED_MFA_TAIL)));
        }
    }

    /// The non-tail packed-MFA resolver outside its call shape (`ApplyMfaPacked` then `CallInd`
    /// with no failure check between) is refused (E2-APPLYMFA-RESTATE: only `resolver; CmpRI
    /// cret, 0; Jcc Eq; CallInd cret` is one call).
    #[test]
    fn nontail_packed_mfa_resolver_needs_its_call_shape() {
        let packed: u64 = 1 | (2 << 16);
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::MovRI { dst: 6, imm: packed },
            MachOp::CallFunc { func: THUNK_APPLY_MFA_PACKED, safepoint: 0 },
            MachOp::CallInd { reg: 0, safepoint: 0 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        let m = mf(ops, 16, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]);
        let mut ar = Arena::new();
        assert_eq!(produce(&mut ar, &m, Target::LinuxX86_64, 1, &[], &[]).err(), Some(ERR_CALLIND_UNRESOLVED));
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

    /// The limit compared with itself is no heap check.
    #[test]
    fn heap_check_needs_two_registers() {
        let mut f = heap_check_fn(3);
        f.ops[2] = MachOp::Load { dst: 10, base: 15, off: crate::abi::CTX_OFF_HEAP_LIMIT };
        f.ops[3] = MachOp::CmpRR { a: 10, b: 10 };
        assert_eq!(gc_room(&run(&f).unwrap()), Some(0));
    }

    /// The check's target is the heap register itself: the room would be claimed above the new top.
    #[test]
    fn heap_check_keeps_the_heap_register() {
        let mut f = heap_check_fn(3);
        f.ops[1] = MachOp::Lea { dst: 13, base: 13, off: 24 };
        f.ops[3] = MachOp::CmpRR { a: 13, b: 11 };
        assert_eq!(gc_room(&run(&f).unwrap()), Some(0));
    }

    /// A move into the word-count register after its immediate: the stub asks for another size.
    #[test]
    fn heap_check_word_count_is_the_last_write() {
        let mut f = heap_check_fn(3);
        f.ops.insert(11, MachOp::MovRR { dst: 6, src: 0 });
        assert_eq!(gc_room(&run(&f).unwrap()), Some(0));
    }

    /// A stub that jumps back to its own label is no stub: its branch is a branch step.
    #[test]
    fn stub_back_to_itself_is_no_stub() {
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 16 },
            MachOp::CmpRR { a: 10, b: 11 },
            MachOp::Jcc { cond: Cond::Ugt, label: 1 },
            MachOp::Label(1),
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            MachOp::Jmp { label: 1 },
        ];
        let f = mf(ops, 16, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]);
        let mut ar = Arena::new();
        let out = produce(&mut ar, &f, Target::LinuxX86_64, 2, &[], &[]).unwrap();
        assert!(kinds(&out.segs[0]).contains(&4));
    }

    /// `FrameEnter; <body>; FrameExit; ret; L1: mov rax, NV; FrameExit; ret` (L1: the exact
    /// propagation block every exception check folds into).
    fn dyn_fn(body: Vec<MachOp>) -> PhysMachFunction {
        let nv = TERM_THE_NON_VALUE;
        let mut ops = alloc::vec![MachOp::FrameEnter { frame: 16 }];
        ops.extend(body);
        ops.extend(alloc::vec![
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: 0, imm: nv },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ]);
        mf(ops, 16, 1, Vec::new())
    }

    /// The atoms of the packed-MFA tests: `erlang:display/1` is an admitted builtin, `m:f/2` is not.
    fn mfa_atoms() -> Vec<String> {
        alloc::vec![String::from("erlang"), String::from("display"), String::from("m"), String::from("f")]
    }

    fn run_atoms(m: &PhysMachFunction) -> Result<SegOut, u16> {
        let mut ar = Arena::new();
        produce(&mut ar, m, Target::LinuxX86_64, 1, &[(0, 1)], &mfa_atoms())
    }

    /// `mod:fun/n` (atom indices) through the packed-MFA resolver: the resolver, its check, the
    /// `CallInd`, its check.
    fn packed_call(m: u64, f: u64, n: u64) -> Vec<MachOp> {
        let ri = reg_info(Target::LinuxX86_64);
        let nv = TERM_THE_NON_VALUE;
        alloc::vec![
            MachOp::MovRI { dst: ri.args[1], imm: m | (f << 16) | (n << 32) },
            MachOp::CallFunc { func: THUNK_APPLY_MFA_PACKED, safepoint: 0 },
            MachOp::CmpRI { a: ri.cret, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::CallInd { reg: ri.cret, safepoint: 0 },
            MachOp::CmpRI { a: ri.rets[0], imm: nv as i32 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
        ]
    }

    /// `erlang:display/1`, an admitted builtin.
    fn builtin_call() -> Vec<MachOp> {
        packed_call(0, 1, 1)
    }

    fn barrier_ops(s: &Segment) -> Vec<u32> {
        let mut out = Vec::new();
        for st in &s.steps {
            if let StepKind::Barrier { op, .. } = st.kind {
                out.push(op);
            }
        }
        out
    }

    /// E2-APPLYMFA-RESTATE: a non-tail packed call to a builtin is one `B_CALL_BIF [m, f]`
    /// barrier at the resolver; its `CallInd` adds no step; each call is its own barrier.
    #[test]
    fn packed_builtin_call_is_one_barrier_at_the_resolver() {
        let out = run_atoms(&dyn_fn(builtin_call())).unwrap();
        let seg = &out.segs[0];
        assert_eq!(barrier_ops(seg), alloc::vec![B_CALL_BIF]);
        let b = seg.steps.iter().find(|st| matches!(st.kind, StepKind::Barrier { .. })).unwrap();
        if let StepKind::Barrier { imm, args, .. } = &b.kind {
            assert_eq!(imm, &alloc::vec![0, 1]);
            assert_eq!(args.len(), 1);
        }
        let mut two = builtin_call();
        two.extend(builtin_call());
        assert_eq!(barrier_ops(&run_atoms(&dyn_fn(two)).unwrap().segs[0]), alloc::vec![B_CALL_BIF, B_CALL_BIF]);
    }

    /// The resolver's `CmpRI cret, 0` adds no step (the machine compares the resolver's answer, not
    /// the call's result): the barrier leaves the flags unknown, and the next step is the call's own
    /// exception check, after the `CallInd`.
    #[test]
    fn the_resolver_check_adds_no_step() {
        let mut ar = Arena::new();
        let out = produce(&mut ar, &dyn_fn(builtin_call()), Target::LinuxX86_64, 1, &[(1, 1)], &mfa_atoms()).unwrap();
        let seg = &out.segs[0];
        let b = seg.steps.iter().position(|st| matches!(st.kind, StepKind::Barrier { .. })).unwrap();
        assert!(seg.steps[b].writes.contains(&flags_none()));
        let next = &seg.steps[seg.steps[b].next as usize].writes;
        assert!(next.len() == 1 && next[0].loc == Loc::Flags);
        let nv = ar.imm(TERM_THE_NON_VALUE);
        assert!(matches!(ar.get(next[0].val), Node::Sub(_, k) if k == nv));
    }

    /// An export (`m:f/2`) emits a `B_CALL_APPLY` barrier with constant encoded `[m, f]` lead
    /// words when both safepoints match; a mismatched safepoint is refused with `ERR_APPLY_ROOTS`;
    /// an atom outside the table is still refused with `ERR_PACKED_MFA_NONTAIL`.
    #[test]
    fn packed_call_to_an_export_is_call_apply() {
        let mut ar = Arena::new();
        let mut exp_fn = dyn_fn(packed_call(2, 3, 2));
        exp_fn.safepoints.push(MachSafepoint { line: 0, roots: Vec::new() });
        let out = produce(&mut ar, &exp_fn, Target::LinuxX86_64, 1, &[(1, 1)], &mfa_atoms()).unwrap();
        let seg = &out.segs[0];
        assert_eq!(barrier_ops(seg), alloc::vec![B_CALL_APPLY]);
        let b = seg.steps.iter().find(|st| matches!(st.kind, StepKind::Barrier { .. })).unwrap();
        if let StepKind::Barrier { imm, args, .. } = &b.kind {
            assert!(imm.is_empty());
            assert_eq!(args.len(), 4);
            assert_eq!(ar.imm_of(args[0]), Some(crate::abi::encode_atom(2)));
            assert_eq!(ar.imm_of(args[1]), Some(crate::abi::encode_atom(3)));
        }
        assert!(matches!(run_atoms(&dyn_fn(packed_call(9, 1, 1))), Err(ERR_PACKED_MFA_NONTAIL)));
        let apply_atoms = alloc::vec![String::from("erlang"), String::from("apply")];
        let mut app2 = dyn_fn(packed_call(0, 1, 2));
        app2.safepoints.push(MachSafepoint { line: 0, roots: Vec::new() });
        assert!(matches!(
            produce(&mut Arena::new(), &app2, Target::LinuxX86_64, 1, &[(1, 1)], &apply_atoms),
            Err(ERR_PACKED_MFA_NONTAIL)
        ));
        let mut diff_sp = exp_fn;
        diff_sp.safepoints.push(MachSafepoint { line: 0, roots: alloc::vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: crate::abi::GcRootKind::TaggedTerm, reg_or_slot: -8 }] });
        for op in &mut diff_sp.ops {
            if let MachOp::CallInd { safepoint, .. } = op {
                *safepoint = 1;
            }
        }
        assert!(matches!(run_atoms(&diff_sp), Err(ERR_APPLY_ROOTS)));
    }

    /// `MakeFun` (T14 `Fresh`): the user-arity immediate (`args[2]`) must be the callee's
    /// parameter count minus the free variables (B 12-18 04:29); else refused.
    #[test]
    fn make_fun_checks_the_user_arity() {
        use crate::mach_verify::linear::table::BAR_MAKE_FUN;
        let ri = reg_info(Target::LinuxX86_64);
        let body = |k: u64| {
            alloc::vec![
                MachOp::LeaSym { dst: ri.args[1], sym: SymRef::XEntry(0) },
                MachOp::MovRI { dst: ri.args[2], imm: k },
                MachOp::MovRI { dst: ri.args[3], imm: 1 },
                MachOp::CallRt { sym: RtSym::MakeFun, safepoint: 0 },
            ]
        };
        // Callee 0 takes 3 parameters, 1 of them free: user arity 2.
        let run3 = |m: &PhysMachFunction| {
            let mut ar = Arena::new();
            produce(&mut ar, m, Target::LinuxX86_64, 1, &[(3, 1)], &mfa_atoms())
        };
        assert_eq!(barrier_ops(&run3(&dyn_fn(body(2))).unwrap().segs[0]), alloc::vec![BAR_MAKE_FUN]);
        assert!(matches!(run3(&dyn_fn(body(3))), Err(ERR_CALLRT)));
        assert!(matches!(run3(&dyn_fn(body(1))), Err(ERR_CALLRT)));
        // A wrong capture count (2 free: user arity 1, not 2).
        let mut two_free = body(2);
        two_free[2] = MachOp::MovRI { dst: ri.args[3], imm: 2 };
        assert!(matches!(run3(&dyn_fn(two_free)), Err(ERR_CALLRT)));
        // The count equals the arity and is a copy of its register, as the peephole writes it.
        let copy = MachOp::MovRR { dst: ri.args[3], src: ri.args[2] };
        let run2 = |m: &PhysMachFunction| {
            let mut ar = Arena::new();
            produce(&mut ar, m, Target::LinuxX86_64, 1, &[(2, 1)], &mfa_atoms())
        };
        let mut copied = body(1);
        copied[2] = copy.clone();
        assert_eq!(barrier_ops(&run2(&dyn_fn(copied.clone())).unwrap().segs[0]), alloc::vec![BAR_MAKE_FUN]);
        // The copied count is checked like an immediate one: 3 parameters less 1 free is not arity 1.
        assert!(matches!(run3(&dyn_fn(copied.clone())), Err(ERR_CALLRT)));
        // The copied register must hold a constant at the copy.
        let mut changed = copied.clone();
        changed.insert(2, MachOp::Shift { op: crate::mach::ShiftOp::Shl, dst: ri.args[2], amt: 1 });
        assert!(matches!(run2(&dyn_fn(changed)), Err(ERR_CALLRT)));
        // Only a copy right before the call is read.
        let mut early = copied.clone();
        early.insert(3, MachOp::CmpRI { a: ri.args[2], imm: 0 });
        assert!(matches!(run2(&dyn_fn(early)), Err(ERR_CALLRT)));
        // A non-constant arity (no `MovRI` into `args[2]`).
        let no_k = alloc::vec![
            MachOp::LeaSym { dst: ri.args[1], sym: SymRef::XEntry(0) },
            MachOp::MovRI { dst: ri.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint: 0 },
        ];
        assert!(matches!(run3(&dyn_fn(no_k)), Err(ERR_CALLRT)));
    }

    /// The look-back for a call's constant (`const_before`) or x-entry (`xentry_before`) stops at
    /// every op that may write the register, not only at the moves it lists (Fable 12-18, #1750
    /// review): `MovRI rdx, 2; Shift rdx; CallRt MakeFun` is not `k = 2`.
    #[test]
    fn look_back_stops_at_every_writer() {
        use crate::mach::ShiftOp;
        let ri = reg_info(Target::LinuxX86_64);
        let body = alloc::vec![
            MachOp::LeaSym { dst: ri.args[1], sym: SymRef::XEntry(0) },
            MachOp::MovRI { dst: ri.args[2], imm: 2 },
            MachOp::MovRI { dst: ri.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint: 0 },
        ];
        let run3 = |m: &PhysMachFunction| {
            let mut ar = Arena::new();
            produce(&mut ar, m, Target::LinuxX86_64, 1, &[(3, 1)], &mfa_atoms())
        };
        assert!(run3(&dyn_fn(body.clone())).is_ok());
        let writers = alloc::vec![
            (1, MachOp::PrimDesc { dst: ri.args[1], local: 0 }),
            (1, MachOp::Bswap { dst: ri.args[1], wide: true }),
            (2, MachOp::Shift { op: ShiftOp::Shl, dst: ri.args[2], amt: 1 }),
            (2, MachOp::MulOvf { dst: ri.args[2], src: ri.args[3] }),
            (2, MachOp::SetCC { cond: Cond::Eq, dst: ri.args[2] }),
            (2, MachOp::LoadIdx { dst: ri.args[2], base: ri.args[1], index: ri.args[3], size: 1 }),
            (3, MachOp::RorRI { dst: ri.args[3], amt: 1 }),
            (2, MachOp::FloatToInt { dst: ri.args[2], src: 0 }),
            (2, MachOp::DivRem { rem: false }),
        ];
        for (at, w) in writers {
            let mut b = body.clone();
            b.insert(at, w);
            assert!(matches!(run3(&dyn_fn(b)), Err(ERR_CALLRT)), "writer at {}", at);
        }
        // An op that writes no general register lets the look-back pass.
        let mut cmp = body.clone();
        cmp.insert(2, MachOp::CmpRI { a: ri.args[2], imm: 0 });
        assert!(run3(&dyn_fn(cmp)).is_ok());
        // The packed-MFA constant.
        let mut packed = builtin_call();
        packed.insert(1, MachOp::Shift { op: ShiftOp::Shl, dst: ri.args[1], amt: 1 });
        assert!(matches!(run_atoms(&dyn_fn(packed)), Err(ERR_PACKED_MFA)));
    }

    /// The two resolvers that take the call's target in registers: the symbol, the barriers of a call and of a
    /// tail call, and how many registers the target is (`m` and `f`, or the fun).
    const DYNAMIC: [(RtSym, u32, u32, usize); 2] = [(RtSym::ApplyMfa, B_CALL_APPLY, B_TAIL_APPLY, 2), (RtSym::ApplyFun, B_CALL_FUN, B_TAIL_FUN, 1)];

    /// A dynamic call in the tail shape: one barrier on the target's words and the X registers, the
    /// exit's reload, the return. Past the X registers, an unknown count, another shape or another
    /// frame: refused.
    #[test]
    fn a_dynamic_tail_call_is_one_barrier_and_the_return() {
        for (sym, _, bar, lead) in DYNAMIC {
            dynamic_tail_call(sym, bar, lead);
        }
    }

    fn dynamic_tail_call(sym: RtSym, bar: u32, lead: usize) {
        let ri = reg_info(Target::LinuxX86_64);
        let tail = |count: MachOp, exit: u32, last: MachOp| {
            let ops = alloc::vec![
                MachOp::FrameEnter { frame: 32 },
                count,
                MachOp::CallRt { sym, safepoint: 0 },
                MachOp::CmpRI { a: ri.cret, imm: 0 },
                MachOp::Jcc { cond: Cond::Eq, label: 1 },
                MachOp::FrameExit { frame: exit },
                last,
                MachOp::Label(1),
                MachOp::MovRI { dst: ri.cret, imm: TERM_THE_NON_VALUE },
                MachOp::FrameExit { frame: 32 },
                MachOp::Ret,
            ];
            let mut m = mf(ops, 32, 1, alloc::vec![MachSafepoint { line: 0, roots: Vec::new() }]);
            m.saved_csr_mask = 0b011;
            m
        };
        let jump = MachOp::TailJmpInd { reg: ri.cret };
        let n = |imm| MachOp::MovRI { dst: ri.args[lead + 1], imm };
        for k in [0u64, 1, 2, 3, 4, CTX_X_REG_COUNT as u64] {
            let mut ar = Arena::new();
            let out = produce(&mut ar, &tail(n(k), 32, jump.clone()), Target::LinuxX86_64, 1, &[], &[]).unwrap();
            let seg = &out.segs[0];
            let ks = kinds(seg);
            assert_eq!(&ks[ks.len() - 3..], &[2, 0, 6]);
            assert!(matches!(seg.ends[0].1, SegEnd::Return { .. }));
            match &seg.steps[ks.len() - 3].kind {
                StepKind::Barrier { op, imm, args, .. } => {
                    assert_eq!((*op, imm.len(), args.len()), (bar, 0, lead + k as usize));
                    for i in 0..lead {
                        assert_eq!(args[i], ar.intern(in_reg(ri.args[i + 1] as u32)));
                    }
                }
                _ => panic!("no barrier"),
            }
        }
        assert!(matches!(run(&tail(n(CTX_X_REG_COUNT as u64 + 1), 32, jump.clone())), Err(ERR_CALLRT)));
        let unknown = MachOp::Load { dst: ri.args[lead + 1], base: ri.sp, off: 0 };
        assert!(matches!(run(&tail(unknown, 32, jump.clone())), Err(ERR_CALLRT)));
        assert!(matches!(run(&tail(n(1), 32, MachOp::TailJmpInd { reg: 1 })), Err(ERR_CALLRT)));
        assert!(matches!(run(&tail(n(1), 32, MachOp::Ret)), Err(ERR_CALLRT)));
        assert!(matches!(run(&tail(n(1), 16, jump)), Err(ERR_FRAME)));
    }

    /// A dynamic call in the call shape: one barrier on the target's words and the X registers, no step
    /// for the checks and the `CallInd`. Past the X registers, an unknown count, another shape, or a
    /// `CallInd` that collects under other roots: refused.
    #[test]
    fn a_dynamic_call_is_one_barrier() {
        for (sym, bar, _, lead) in DYNAMIC {
            dynamic_call(sym, bar, lead);
        }
    }

    fn dynamic_call(sym: RtSym, bar: u32, lead: usize) {
        let ri = reg_info(Target::LinuxX86_64);
        let nv = TERM_THE_NON_VALUE;
        let call = |count: MachOp, target: u8, sp2: u32| {
            let ops = alloc::vec![
                MachOp::FrameEnter { frame: 32 },
                count,
                MachOp::CallRt { sym, safepoint: 0 },
                MachOp::CmpRI { a: ri.cret, imm: 0 },
                MachOp::Jcc { cond: Cond::Eq, label: 1 },
                MachOp::CallInd { reg: target, safepoint: sp2 },
                MachOp::CmpRI { a: ri.rets[0], imm: nv as i32 },
                MachOp::Jcc { cond: Cond::Eq, label: 1 },
                MachOp::FrameExit { frame: 32 },
                MachOp::Ret,
                MachOp::Label(1),
                MachOp::MovRI { dst: ri.cret, imm: nv },
                MachOp::FrameExit { frame: 32 },
                MachOp::Ret,
            ];
            let slot = |k| MachSafepoint { line: 0, roots: k };
            mf(ops, 32, 1, alloc::vec![slot(Vec::new()), slot(Vec::new()), slot(alloc::vec![crate::abi::StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: crate::abi::GcRootKind::TaggedTerm, reg_or_slot: 8 }])])
        };
        let n = |imm| MachOp::MovRI { dst: ri.args[lead + 1], imm };
        for k in [0u64, 1, 2, 3, 4, CTX_X_REG_COUNT as u64] {
            let mut ar = Arena::new();
            let out = produce(&mut ar, &call(n(k), ri.cret, 1), Target::LinuxX86_64, 1, &[], &[]).unwrap();
            let seg = &out.segs[0];
            let bars: Vec<&StepKind> = seg.steps.iter().map(|x| &x.kind).filter(|k| matches!(k, StepKind::Barrier { .. })).collect();
            assert_eq!(bars.len(), 1);
            match bars[0] {
                StepKind::Barrier { op, imm, args, .. } => {
                    assert_eq!((*op, imm.len(), args.len()), (bar, 0, lead + k as usize));
                    for i in 0..lead {
                        assert_eq!(args[i], ar.intern(in_reg(ri.args[i + 1] as u32)));
                    }
                }
                _ => panic!("no barrier"),
            }
        }
        assert!(matches!(run(&call(n(CTX_X_REG_COUNT as u64 + 1), ri.cret, 1)), Err(ERR_CALLRT)));
        let unknown = MachOp::Load { dst: ri.args[lead + 1], base: ri.sp, off: 0 };
        assert!(matches!(run(&call(unknown, ri.cret, 1)), Err(ERR_CALLRT)));
        assert!(matches!(run(&call(n(1), 1, 1)), Err(ERR_CALLRT)));
        assert!(matches!(run(&call(n(1), ri.cret, 2)), Err(ERR_APPLY_ROOTS)));
    }

    #[test]
    fn dynamic_apply_handler_call() {
        let ri = reg_info(Target::LinuxX86_64);
        let nv = TERM_THE_NON_VALUE;
        let ops = alloc::vec![
            MachOp::FrameEnter { frame: 32 },
            MachOp::MovRI { dst: ri.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::ApplyMfa, safepoint: 0 },
            MachOp::CmpRI { a: ri.cret, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::CallInd { reg: ri.cret, safepoint: 1 },
            MachOp::Label(3),
            MachOp::CmpRI { a: ri.cret, imm: nv as i32 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.cret, imm: 0 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: nv },
            MachOp::Jmp { label: 3 },
        ];
        let slot = || MachSafepoint { line: 0, roots: Vec::new() };
        let m = mf(ops, 32, 1, alloc::vec![slot(), slot()]);
        let mut ar_nocut = Arena::new();
        assert_eq!(produce(&mut ar_nocut, &m, Target::LinuxX86_64, 1, &[], &[]).err(), Some(ERR_CALLRT));
        let mut ar = Arena::new();
        let out = produce(&mut ar, &m, Target::LinuxX86_64, 2, &[(1, 1)], &[]).unwrap();
        let seg = &out.segs[0];
        let bars: Vec<&StepKind> = seg.steps.iter().map(|x| &x.kind).filter(|k| matches!(k, StepKind::Barrier { .. })).collect();
        assert_eq!(bars.len(), 1);
        match bars[0] {
            StepKind::Barrier { op, imm, args, .. } => {
                assert_eq!((*op, imm.as_slice(), args.len()), (B_CALL_APPLY, &[1u64][..], 3));
            }
            _ => panic!("no barrier"),
        }
        let br_then = seg
            .steps
            .iter()
            .find_map(|x| match x.kind {
                StepKind::Branch { then_step, .. } => Some(then_step),
                _ => None,
            })
            .expect("handler branch");
        assert!(matches!(seg.steps[br_then as usize].kind, StepKind::End));
        // Both CallRt ApplyMfa and CallInd must pass CALL-PROP-CHECK (`calls_checked`).
        assert_eq!(refused(alloc::vec![m.ops.clone()]), None);
        // Breaking the trampoline (wrong MovRI immediate) must be refused.
        let mut bad_imm = m.ops.clone();
        bad_imm[16] = MachOp::MovRI { dst: ri.rets[0], imm: 0 };
        assert_eq!(refused(alloc::vec![bad_imm]), Some(0));
        // Pointing h1 to a propagation block (`MovRI cret, nv`) must be refused.
        let mut bad_prop = m.ops.clone();
        bad_prop[12] = MachOp::MovRI { dst: ri.cret, imm: nv };
        assert_eq!(refused(alloc::vec![bad_prop]), Some(0));
    }

    #[test]
    fn callind_needs_the_resolver_right_before() {
        let ri = reg_info(Target::LinuxX86_64);
        let nv = TERM_THE_NON_VALUE;
        // A second `CallInd` with no resolver of its own.
        let mut bare = builtin_call();
        bare.extend(alloc::vec![
            MachOp::CallInd { reg: ri.cret, safepoint: 0 },
            MachOp::CmpRI { a: ri.rets[0], imm: nv as i32 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
        ]);
        assert!(matches!(run_atoms(&dyn_fn(bare)), Err(ERR_CALLIND_UNRESOLVED)));
        // `cret` rewritten between the check and the call.
        let mut moved = builtin_call();
        moved.insert(4, MachOp::MovRI { dst: ri.cret, imm: 5 });
        assert!(matches!(run_atoms(&dyn_fn(moved)), Err(ERR_CALLIND_UNRESOLVED)));
        // The call through another register.
        let mut other = builtin_call();
        other[4] = MachOp::CallInd { reg: 1, safepoint: 0 };
        assert!(matches!(run_atoms(&dyn_fn(other)), Err(ERR_CALLIND_UNRESOLVED)));
        // The pattern itself is accepted.
        assert_eq!(barrier_ops(&run_atoms(&dyn_fn(builtin_call())).unwrap().segs[0]).len(), 1);
    }

    /// The two ops between the resolver and its `CallInd`, changed in place (the distance stays
    /// 3): the check must be `CmpRI cret, 0` and the branch `Jcc Eq` to the propagation block,
    /// else refused.
    #[test]
    fn callind_checks_the_compare_and_the_branch_in_place() {
        let ri = reg_info(Target::LinuxX86_64);
        let other = if ri.cret == 1 { 2 } else { 1 };
        let cases = [
            (2, MachOp::MovRI { dst: ri.cret, imm: 5 }),
            (2, MachOp::CmpRI { a: ri.cret, imm: 1 }),
            (2, MachOp::CmpRI { a: other, imm: 0 }),
            (3, MachOp::Jcc { cond: Cond::Ne, label: 1 }),
        ];
        for (k, op) in cases {
            let mut body = builtin_call();
            body[k] = op;
            assert!(matches!(run_atoms(&dyn_fn(body)), Err(ERR_CALLIND_UNRESOLVED)), "op {k} changed in place");
        }
    }

    /// `CallRt Prim` with descriptor `local` and `n` x-register operands.
    fn prim_call(prims: Vec<crate::ssa::PrimOp>, n: u64) -> PhysMachFunction {
        let ri = reg_info(Target::LinuxX86_64);
        let mut m = mf(alloc::vec![
            MachOp::PrimDesc { dst: ri.args[1], local: 0 },
            MachOp::MovRI { dst: ri.args[2], imm: n },
            MachOp::CallRt { sym: RtSym::Prim, safepoint: 0 },
            MachOp::Ret,
        ], 0, 0, Vec::new());
        m.prims = prims;
        m
    }

    #[test]
    fn prim_dispatch_refuses_an_unadmitted_primitive() {
        use crate::mach_verify::linear::table::{prim_row, rt_row, RtResult, BAR_PRIM};
        use crate::abi_names::native_thunk::NativeThunk;
        let row = rt_row(NativeThunk::Prim).expect("the primitive thunk has a row");
        assert_eq!(row.result, RtResult::PrimDispatch);
        assert_eq!(row.barrier, BAR_PRIM);
        // `certcheck_mach::path_check::B_PRIM`.
        assert_eq!(BAR_PRIM, 7);
        assert!(prim_row(19).is_none());
        // `CatchValue` (opcode 19) is not admitted: no barrier.
        let m = prim_call(alloc::vec![crate::ssa::PrimOp::CatchValue], 1);
        assert!(matches!(run(&m), Err(ERR_CALLRT)));
        // No descriptor before the call.
        let ri = reg_info(Target::LinuxX86_64);
        let bare = mf(alloc::vec![MachOp::MovRI { dst: ri.args[2], imm: 1 }, MachOp::CallRt { sym: RtSym::Prim, safepoint: 0 }, MachOp::Ret], 0, 0, Vec::new());
        assert!(matches!(run(&bare), Err(ERR_CALLRT)));
    }

    /// An `XRegs(n)` primitive is a `B_PRIM` barrier that writes `ctx.x_regs[0..n]` and gives no
    /// register a value. Its exception check must be there, folded into the propagation block.
    #[test]
    fn an_xregs_primitive_writes_the_ctx_x_registers() {
        use crate::ssa::PrimOp;
        let ri = reg_info(Target::LinuxX86_64);
        let call = |op: &PrimOp, n: u64, check: Vec<MachOp>| {
            let mut body = alloc::vec![
                MachOp::PrimDesc { dst: ri.args[1], local: 0 },
                MachOp::MovRI { dst: ri.args[2], imm: n },
                MachOp::CallRt { sym: RtSym::Prim, safepoint: 0 },
            ];
            body.extend(check);
            let mut m = dyn_fn(body);
            m.prims = alloc::vec![op.clone()];
            m
        };
        let cmp = |a, imm| MachOp::CmpRI { a, imm };
        let jcc = |cond| MachOp::Jcc { cond, label: 1 };
        for (op, n, res) in [(PrimOp::GetException, 0u64, 3usize), (PrimOp::ReRaise, 2, 0)] {
            let mut ar = Arena::new();
            let m = call(&op, n, alloc::vec![cmp(ri.cret, 0), jcc(Cond::Eq)]);
            let out = produce(&mut ar, &m, Target::LinuxX86_64, 1, &[], &[]).unwrap();
            let stp = out.segs[0].steps.iter().find(|x| matches!(x.kind, StepKind::Barrier { .. })).unwrap();
            match &stp.kind {
                StepKind::Barrier { op: b, imm, args, .. } => {
                    assert_eq!((*b, args.len()), (crate::mach_verify::linear::table::BAR_PRIM, n as usize), "{op:?}");
                    assert_eq!(imm, &crate::encode::prim_key(&op).1);
                }
                _ => unreachable!(),
            }
            let c = ar.intern(Node::Ctx);
            let want: Vec<Loc> = (0..res)
                .map(|i| {
                    let k = ar.imm((CTX_OFF_X_REGS + 8 * i as i32) as u64);
                    Loc::Mem { addr: ar.add(c, k, false), width: 8 }
                })
                .collect();
            let got: Vec<Loc> = stp.writes.iter().filter(|w| w.val != NONE).map(|w| w.loc.clone()).collect();
            assert_eq!(got, want, "{op:?}");
            // No check, a check of another word or register, or the other branch: refused.
            let bad = [
                Vec::new(),
                alloc::vec![cmp(ri.cret, 1), jcc(Cond::Eq)],
                alloc::vec![cmp(ri.args[1], 0), jcc(Cond::Eq)],
                alloc::vec![cmp(ri.cret, 0), jcc(Cond::Ne)],
            ];
            for check in bad {
                assert!(matches!(run(&call(&op, n, check.clone())), Err(ERR_CALLRT)), "{op:?} {check:?}");
            }
        }
    }

    #[test]
    fn prim_key_carries_the_payload() {
        use crate::ssa::{PrimOp, TypeTest};
        let (ca, ka) = crate::encode::prim_key(&PrimOp::TypeTest(TypeTest::Atom));
        let (ci, ki) = crate::encode::prim_key(&PrimOp::TypeTest(TypeTest::Integer));
        // Same opcode (one `ADMITTED_PRIMS` row), different keys: never paired.
        assert_eq!(ca, ci);
        assert_ne!(ka, ki);
        assert_eq!(ka[0], ca as u64);
        // A payload-free primitive's key is its opcode alone.
        assert_eq!(crate::encode::prim_key(&PrimOp::IsFunctionArity), (2, alloc::vec![2u64]));
    }

    #[test]
    fn a_query_answer_of_zero_is_not_an_exception_check() {
        use crate::mach_verify::linear::table::{rt_row, prim_fail_sentinel, AdmittedPrim, PrimResult, BAR_PRIM};
        use crate::abi_names::native_thunk::NativeThunk;
        // The thunk row has no sentinel of its own; a `Query` primitive has none.
        assert_eq!(rt_row(NativeThunk::Prim).expect("row").fail_sentinel, None);
        let q = AdmittedPrim { code: 2, result: PrimResult::Query, collects: false, barrier: BAR_PRIM, branch_only: false };
        assert_eq!(prim_fail_sentinel(q), None);
        let ri = reg_info(Target::LinuxX86_64);
        let m = prim_call(alloc::vec![crate::ssa::PrimOp::IsFunctionArity], 2);
        let p = Prod {
            ri: regs_of(&ri),
            label_pos: Vec::new(),
            cut_of: Vec::new(),
            frame: None,
            steps: Vec::new(),
            ends: Vec::new(),
            resolved: None,
            resolver_pos: NOPOS,
            last_callind: NOPOS,
            exc_branches: Vec::new(),
        };
        assert!(!call_exc_value(&p, &m, 2, 0));
        assert!(!call_exc_value(&p, &m, 2, TERM_THE_NON_VALUE));
    }

    #[test]
    fn prim_desc_before_reads_the_descriptor_opcode() {
        let ri = reg_info(Target::LinuxX86_64);
        let m = prim_call(alloc::vec![crate::ssa::PrimOp::IsFunctionArity], 2);
        assert_eq!(prim_desc_before(&m, 2, ri.args[1]), Some((2, alloc::vec![2u64])));
        // A later write to the register hides it.
        let mut w = m.clone();
        w.ops.insert(1, MachOp::MovRI { dst: ri.args[1], imm: 0 });
        assert_eq!(prim_desc_before(&w, 3, ri.args[1]), None);
        // So does any other op that may write it (LOOKBACK-WRITERS: `may_write`), and one that
        // writes no general register does not.
        let mut sh = m.clone();
        sh.ops.insert(1, MachOp::Bswap { dst: ri.args[1], wide: true });
        assert_eq!(prim_desc_before(&sh, 3, ri.args[1]), None);
        let mut c = m.clone();
        c.ops.insert(1, MachOp::CmpRI { a: ri.args[1], imm: 0 });
        assert_eq!(prim_desc_before(&c, 3, ri.args[1]), Some((2, alloc::vec![2u64])));
        // A descriptor index past `prims`.
        let mut o = m.clone();
        o.prims = Vec::new();
        assert_eq!(prim_desc_before(&o, 2, ri.args[1]), None);
    }

    #[test]
    fn a_query_primitive_is_the_prim_barrier() {
        use crate::mach_verify::linear::table::{AdmittedPrim, PrimResult, BAR_PRIM};
        let m = prim_call(alloc::vec![crate::ssa::PrimOp::IsFunctionArity], 2);
        let mut ar = Arena::new();
        let ri = reg_info(Target::LinuxX86_64);
        let mut p = Prod {
            ri: regs_of(&ri),
            label_pos: Vec::new(),
            cut_of: Vec::new(),
            frame: None,
            steps: Vec::new(),
            ends: Vec::new(),
            resolved: None,
            resolver_pos: NOPOS,
            last_callind: NOPOS,
            exc_branches: Vec::new(),
        };
        let row = AdmittedPrim { code: 2, result: PrimResult::Query, collects: false, barrier: BAR_PRIM, branch_only: false };
        match prim_query_call(&p, &m, &mut ar, 2, 0, row, alloc::vec![2u64], 2, false) {
            Ok(Op::Step(StepKind::Barrier { op, imm, args, .. }, ws)) => {
                assert_eq!(op, BAR_PRIM);
                assert_eq!(imm, one(2u64));
                assert_eq!(args.len(), 2);
                assert!(ws.iter().any(|w| w.loc == Loc::Reg(p.ri.cret as u32) && w.val != NONE));
            }
            Ok(_) => panic!("not a barrier step"),
            Err(e) => panic!("refused: {e}"),
        }
        // A query row with `branch_only` is refused.
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, row, alloc::vec![2u64], 2, true), Err(ERR_CALLRT)));
        // A row with no barrier is refused.
        let zero = AdmittedPrim { barrier: 0, ..row };
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, zero, alloc::vec![2u64], 2, false), Err(ERR_CALLRT)));
        // A query row for `IsFunctionArity` takes exactly two operands.
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, row, alloc::vec![2u64], 1, false), Err(ERR_CALLRT)));
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, row, alloc::vec![2u64], 3, false), Err(ERR_CALLRT)));
        // A query row for `NifStart` takes exactly three operands.
        let nif = AdmittedPrim { code: 49, result: PrimResult::Query, collects: false, barrier: BAR_PRIM, branch_only: false };
        match prim_query_call(&p, &m, &mut ar, 2, 0, nif, alloc::vec![49u64], 3, false) {
            Ok(Op::Step(StepKind::Barrier { op, imm, args, .. }, ws)) => {
                assert_eq!(op, BAR_PRIM);
                assert_eq!(imm, one(49u64));
                assert_eq!(args.len(), 3);
                assert!(ws.iter().any(|w| w.loc == Loc::Reg(p.ri.cret as u32) && w.val != NONE));
            }
            Ok(_) => panic!("not a barrier step"),
            Err(e) => panic!("refused: {e}"),
        }
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, nif, alloc::vec![49u64], 3, true), Err(ERR_CALLRT)));
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, nif, alloc::vec![49u64], 0, false), Err(ERR_CALLRT)));
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, nif, alloc::vec![49u64], 2, false), Err(ERR_CALLRT)));
        assert!(matches!(prim_query_call(&p, &m, &mut ar, 2, 0, nif, alloc::vec![49u64], 4, false), Err(ERR_CALLRT)));
        // More operands than the x registers.
        assert!(prim_query_call(&p, &m, &mut ar, 2, 0, row, alloc::vec![2u64], 17, false).is_err());
        let _ = &mut p;
    }

    #[test]
    fn refusals() {
        let m = mf(alloc::vec![MachOp::Ret], 0, 0, Vec::new());
        let mut ar = Arena::new();
        assert!(matches!(produce(&mut ar, &m, Target::LinuxAArch64, 1, &[], &[]), Err(ERR_TARGET)));
        // A label met twice on one path (not at op 0, where it is refused as an entry label).
        let lp = mf(alloc::vec![MachOp::MovRR { dst: 1, src: 6 }, MachOp::Label(3), MachOp::MovRR { dst: 0, src: 7 }, MachOp::Jmp { label: 3 }], 0, 1, Vec::new());
        assert!(matches!(run(&lp), Err(ERR_INTERNAL_LOOP)));
        // An unknown runtime call.
        let rt = mf(alloc::vec![MachOp::CallRt { sym: RtSym::ApplyMfa, safepoint: 0 }, MachOp::Ret], 0, 0, Vec::new());
        assert!(matches!(run(&rt), Err(ERR_CALLRT)));
        // `CallRt GrowStack` has no row (growth is `MachOp::GrowStack`).
        let gs = mf(alloc::vec![MachOp::CallRt { sym: RtSym::GrowStack, safepoint: 0 }, MachOp::Ret], 0, 0, Vec::new());
        assert!(matches!(run(&gs), Err(ERR_CALLRT)));
    }

    // CALL-PROP-CHECK (`calls_checked`).

    /// A program of `fns` (ids in order, no frame unless the ops have one) and its lowered side, whose
    /// functions return one `ret`.
    fn call_prog(fns: Vec<Vec<MachOp>>, ret: crate::ssa::ValType) -> (crate::lower_rt::LowProgram, PhysMachProgram) {
        use crate::ssa::{BlockId, CallConv, SsaBlock, SsaFunction, SsaTerm};
        let mut functions = Vec::new();
        let mut lows = Vec::new();
        for (i, ops) in fns.into_iter().enumerate() {
            let frame = ops.iter().find_map(|o| if let MachOp::FrameEnter { frame } = o { Some(*frame) } else { None });
            let mut m = mf(ops, frame.unwrap_or(0), 1, Vec::new());
            m.id = FuncId(i as u32);
            m.num_labels = 20;
            functions.push(m);
            let ssa = SsaFunction {
                id: FuncId(i as u32),
                mod_atom: 0,
                fun_atom: 0,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: Vec::new(),
                ret_types: alloc::vec![ret],
                // Labels 0 and 1 are block labels.
                blocks: (0..2).map(|b| SsaBlock { id: BlockId(b), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable }).collect(),
                val_types: Vec::new(),
            };
            lows.push(crate::lower_rt::LowFunction { ssa, safepoints: Vec::new() });
        }
        let low = crate::lower_rt::LowProgram {
            atom_table: Vec::new(),
            functions: lows,
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let mach = PhysMachProgram {
            atom_table: Vec::new(),
            functions,
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        (low, mach)
    }

    /// `calls_checked` on `fns`: `None` when it takes the program.
    fn refused(fns: Vec<Vec<MachOp>>) -> Option<usize> {
        let n = fns.len();
        let (low, mach) = call_prog(fns, crate::ssa::ValType::Term);
        Some(calls_checked(&low, &mach, Target::LinuxX86_64)).filter(|&i| i < n)
    }

    const NV: i32 = TERM_THE_NON_VALUE as i32;

    /// `FrameEnter 8; call; between; FrameExit 8; Ret`, then the propagation block at label 9.
    fn caller(call: MachOp, between: Vec<MachOp>) -> Vec<MachOp> {
        let mut ops = alloc::vec![MachOp::FrameEnter { frame: 8 }, call];
        ops.extend(between);
        ops.extend(alloc::vec![
            MachOp::FrameExit { frame: 8 },
            MachOp::Ret,
            MachOp::Label(9),
            MachOp::MovRI { dst: 0, imm: TERM_THE_NON_VALUE },
            MachOp::FrameExit { frame: 8 },
            MachOp::Ret,
        ]);
        ops
    }

    fn check(k: i32) -> Vec<MachOp> {
        alloc::vec![MachOp::CmpRI { a: 0, imm: k }, MachOp::Jcc { cond: Cond::Eq, label: 9 }]
    }

    /// Then a value of its own is returned (so that no call's answer is returned as it is).
    fn ok_after(mut ops: Vec<MachOp>) -> Vec<MachOp> {
        ops.push(MachOp::MovRI { dst: 0, imm: 139 });
        ops
    }

    fn call(func: u32) -> MachOp {
        MachOp::CallFunc { func, safepoint: 0 }
    }

    /// A function that raises: `CallRt Raise; Jmp` to its propagation block.
    fn raiser() -> Vec<MachOp> {
        alloc::vec![
            MachOp::FrameEnter { frame: 8 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::Jmp { label: 9 },
            MachOp::Label(9),
            MachOp::MovRI { dst: 0, imm: TERM_THE_NON_VALUE },
            MachOp::FrameExit { frame: 8 },
            MachOp::Ret,
        ]
    }

    #[test]
    fn a_call_that_may_raise_needs_its_check() {
        // Function 1 raises.
        let go = |between: Vec<MachOp>| refused(alloc::vec![caller(call(1), between), raiser()]);
        assert_eq!(go(ok_after(check(NV))), None);
        assert_eq!(go(ok_after(Vec::new())), Some(0));
        // A compiled callee's answer returned as it is: no arm takes it.
        assert_eq!(go(Vec::new()), Some(0));
        // Another value, another register, another condition, a label in between.
        assert_eq!(go(ok_after(check(0))), Some(0));
        let cmp = |a, cond, label| alloc::vec![MachOp::CmpRI { a, imm: NV }, MachOp::Jcc { cond, label }];
        assert_eq!(go(ok_after(cmp(7, Cond::Eq, 9))), Some(0));
        assert_eq!(go(ok_after(cmp(0, Cond::Ne, 9))), Some(0));
        let mut late = alloc::vec![MachOp::Label(3)];
        late.extend(check(NV));
        assert_eq!(go(ok_after(late)), Some(0));
        // A branch to a label that is bound to non-propagation code passes `own_checked` for a
        // compiled call (its barrier carries `own = 1`); unbound or out-of-range labels are refused.
        {
            let mut ops = cmp(0, Cond::Eq, 3);
            ops.push(MachOp::Label(3));
            assert_eq!(go(ok_after(ops)), None);
        }
        for label in [4, 77, NONE] {
            let mut ops = cmp(0, Cond::Eq, label);
            ops.push(MachOp::Label(3));
            assert_eq!(go(ok_after(ops)), Some(0));
        }
        // The runtime calls and the indirect call that raise.
        for c in [MachOp::CallRt { sym: RtSym::Send, safepoint: 0 }, MachOp::CallRt { sym: RtSym::BifAdd, safepoint: 0 }, MachOp::CallInd { reg: 0, safepoint: 0 }] {
            assert_eq!(refused(alloc::vec![caller(c.clone(), ok_after(check(NV)))]), None);
            assert_eq!(refused(alloc::vec![caller(c.clone(), ok_after(Vec::new()))]), Some(0));
            assert_eq!(refused(alloc::vec![caller(c, Vec::new())]), Some(0));
        }
        // A primitive's check follows its descriptor (`ADMITTED_PRIMS`, `prim_fail_sentinel`).
        let prim = MachOp::CallRt { sym: RtSym::Prim, safepoint: 0 };
        assert_eq!(refused(alloc::vec![caller(prim.clone(), ok_after(check(0)))]), Some(0));
        let prim_call = |op: crate::ssa::PrimOp, nargs: u64, between: Vec<MachOp>| {
            let mut ops = caller(prim.clone(), between);
            let ri = reg_info(Target::LinuxX86_64);
            ops.insert(1, MachOp::PrimDesc { dst: ri.args[1], local: 0 });
            ops.insert(2, MachOp::MovRI { dst: ri.args[2], imm: nargs });
            let (low, mut mach) = call_prog(alloc::vec![ops], crate::ssa::ValType::Term);
            mach.functions[0].prims.push(op);
            let n = mach.functions.len();
            let at = calls_checked(&low, &mach, Target::LinuxX86_64);
            if at == n { None } else { Some(at) }
        };
        assert_eq!(prim_call(crate::ssa::PrimOp::MapPutAssoc, 3, ok_after(check(0))), None);
        assert_eq!(prim_call(crate::ssa::PrimOp::MapPutAssoc, 3, ok_after(check(NV))), Some(0));
        assert_eq!(prim_call(crate::ssa::PrimOp::MapPutAssoc, 3, ok_after(Vec::new())), Some(0));
        assert_eq!(prim_call(crate::ssa::PrimOp::HasMapFields, 2, ok_after(Vec::new())), None);
        let branch_get = alloc::vec![MachOp::CmpRI { a: 0, imm: 0 }, MachOp::Jcc { cond: Cond::Eq, label: 3 }, MachOp::Label(3)];
        assert_eq!(prim_call(crate::ssa::PrimOp::MapGetElements, 2 | crate::abi_names::PRIM_BRANCH_ONLY, ok_after(branch_get.clone())), None);
        assert_eq!(prim_call(crate::ssa::PrimOp::MapGetElements, 2, ok_after(branch_get)), Some(0));
        for sym in [RtSym::Yield, RtSym::GcAlloc, RtSym::BifCmp, RtSym::MakeFun] {
            assert_eq!(refused(alloc::vec![caller(MachOp::CallRt { sym, safepoint: 0 }, ok_after(Vec::new()))]), None);
        }
    }

    /// The check of a term `+` / `-` may come after the reloads of the saved registers; of no other call.
    #[test]
    fn an_arithmetic_check_may_follow_the_reloads() {
        let after = alloc::vec![
            MachOp::MovRR { dst: 11, src: 0 },
            MachOp::Load { dst: 8, base: 4, off: 0 },
            MachOp::CmpRI { a: 11, imm: NV },
            MachOp::Jcc { cond: Cond::Eq, label: 9 },
        ];
        let go = |sym, after: Vec<MachOp>| refused(alloc::vec![caller(MachOp::CallRt { sym, safepoint: 0 }, ok_after(after))]);
        assert_eq!(go(RtSym::BifAdd, after.clone()), None);
        assert_eq!(go(RtSym::BifSub, after.clone()), None);
        assert_eq!(go(RtSym::BifDiv, after.clone()), Some(0));
        // The branch the other way, over the propagation block, is not that check.
        let mut turned = after.clone();
        turned[3] = MachOp::Jcc { cond: Cond::Ne, label: 3 };
        turned.extend(alloc::vec![MachOp::MovRI { dst: 0, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame: 8 }, MachOp::Ret, MachOp::Label(3)]);
        assert_eq!(go(RtSym::BifAdd, turned), Some(0));
        assert_eq!(go(RtSym::Send, after.clone()), Some(0));
        let mut other = after;
        other[3] = MachOp::Jcc { cond: Cond::Eq, label: 3 };
        other.push(MachOp::Label(3));
        assert_eq!(go(RtSym::BifAdd, other), Some(0));
    }

    #[test]
    fn a_propagation_block_leaves_the_functions_own_frame() {
        let go = |change: fn(&mut Vec<MachOp>)| {
            let mut c = caller(call(1), ok_after(check(NV)));
            change(&mut c);
            refused(alloc::vec![c, raiser()])
        };
        assert_eq!(go(|_| {}), None);
        // The block ends the function: its last three ops are `MovRI; FrameExit; Ret`.
        assert_eq!(go(|c| { let n = c.len(); c[n - 2] = MachOp::FrameExit { frame: 16 }; }), Some(0));
        // For a compiled call, changing `MovRI 0, NV` makes `not_prop` true (it becomes an `own`
        // handler check, not a propagation block); test the `prop_block` rejection via `CallInd`.
        let go_ind = |change: fn(&mut Vec<MachOp>)| {
            let mut c = caller(MachOp::CallInd { reg: 0, safepoint: 0 }, ok_after(check(NV)));
            change(&mut c);
            refused(alloc::vec![c])
        };
        assert_eq!(go_ind(|c| { let n = c.len(); c[n - 3] = MachOp::MovRI { dst: 0, imm: 139 }; }), Some(0));
        assert_eq!(go_ind(|c| { let n = c.len(); c[n - 3] = MachOp::MovRI { dst: 7, imm: TERM_THE_NON_VALUE }; }), Some(0));
        assert_eq!(go(|c| { let n = c.len(); c[n - 1] = MachOp::Trap; }), Some(0));
        assert_eq!(go(|c| { let n = c.len(); *c = c[..n - 1].to_vec(); }), Some(0));
        // Labels inside it: a plain one is no instruction, a block's label is refused (cut there or not).
        for back in 1..4 {
            for (l, r) in [(3, None), (1, Some(0))] {
                let mut c = caller(call(1), ok_after(check(NV)));
                let n = c.len();
                c.insert(n - back, MachOp::Label(l));
                assert_eq!(refused(alloc::vec![c, raiser()]), r);
            }
        }
        assert_eq!(go(|c| { let n = c.len(); *c = [&c[..n - 2], &c[n - 1..]].concat(); }), Some(0));
    }

    #[test]
    fn mach_nothrow_follows_calls_and_tail_calls() {
        let quiet = alloc::vec![MachOp::MovRI { dst: 0, imm: 139 }, MachOp::Ret];
        let tail = |func| alloc::vec![MachOp::TailJmpFunc { func }];
        let go = |callee: Vec<MachOp>, last: Vec<MachOp>| refused(alloc::vec![caller(call(1), ok_after(Vec::new())), callee, last]);
        assert_eq!(go(quiet.clone(), quiet.clone()), None);
        // It raises only by its tail call, or by the callee of a checked call.
        assert_eq!(go(tail(2), quiet.clone()), None);
        assert_eq!(go(tail(2), raiser()), Some(0));
        assert_eq!(go(caller(call(2), ok_after(check(NV))), quiet.clone()), None);
        assert_eq!(go(caller(call(2), ok_after(check(NV))), raiser()), Some(0));
        // Functions that only call each other cannot raise.
        assert_eq!(go(tail(2), tail(1)), None);
        // An indirect jump or call, a thunk, a runtime call that may raise, no such function.
        for op in [
            MachOp::TailJmpInd { reg: 0 },
            MachOp::CallInd { reg: 0, safepoint: 0 },
            call(THUNK_CALL_BIF_DIRECT),
            call(THUNK_APPLY_MFA_PACKED),
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::CallRt { sym: RtSym::Send, safepoint: 0 },
            MachOp::CallRt { sym: RtSym::RecvPeek, safepoint: 0 },
            MachOp::TailJmpFunc { func: 3 },
        ] {
            assert_eq!(go(alloc::vec![op, MachOp::Ret], quiet.clone()), Some(0));
        }
        // A function whose BIF call is taken as returned as it is may raise: its caller checks.
        let bif = caller(call(THUNK_CALL_BIF_DIRECT), Vec::new());
        assert_eq!(refused(alloc::vec![bif.clone()]), None);
        assert_eq!(go(bif, quiet), Some(0));
    }

    #[test]
    fn a_set_that_is_not_closed_is_refused() {
        let (_, mach) = call_prog(alloc::vec![alloc::vec![MachOp::TailJmpFunc { func: 1 }], raiser()], crate::ssa::ValType::Term);
        assert_eq!(mach_nothrow(&mach), alloc::vec![false, false]);
        assert!(nothrow_closed(&mach, &[false, false]));
        assert!(!nothrow_closed(&mach, &[true, false]) && !nothrow_closed(&mach, &[false, true]) && !nothrow_closed(&mach, &[true, true]));
        assert!(!nothrow_closed(&mach, &[false]) && !nothrow_closed(&mach, &[false, false, false]));
    }

    #[test]
    fn only_a_direct_bif_answer_is_returned_as_it_is() {
        let bif = call(THUNK_CALL_BIF_DIRECT);
        let go = |c: &MachOp, between: Vec<MachOp>| refused(alloc::vec![caller(c.clone(), between)]);
        assert_eq!(go(&bif, Vec::new()), None);
        assert_eq!(go(&bif, alloc::vec![MachOp::Label(3)]), None);
        assert_eq!(go(&bif, ok_after(check(NV))), None);
        // Anything else before the exit, a second label included.
        assert_eq!(go(&bif, alloc::vec![MachOp::Label(3), MachOp::Label(4)]), Some(0));
        assert_eq!(go(&bif, ok_after(Vec::new())), Some(0));
        assert_eq!(go(&bif, ok_after(alloc::vec![MachOp::Label(3)])), Some(0));
        assert_eq!(go(&bif, alloc::vec![MachOp::MovRR { dst: 0, src: 7 }]), Some(0));
        assert_eq!(go(&bif, alloc::vec![MachOp::Jmp { label: 3 }, MachOp::Label(3)]), Some(0));
        // Another frame size; no frame; the code ends.
        let mut c = caller(bif.clone(), Vec::new());
        c[2] = MachOp::FrameExit { frame: 16 };
        assert_eq!(refused(alloc::vec![c]), Some(0));
        assert_eq!(refused(alloc::vec![alloc::vec![bif.clone(), MachOp::Ret]]), None);
        assert_eq!(refused(alloc::vec![alloc::vec![bif.clone(), MachOp::Label(3), MachOp::Ret]]), None);
        assert_eq!(refused(alloc::vec![alloc::vec![bif.clone()]]), Some(0));
        assert_eq!(refused(alloc::vec![alloc::vec![bif, MachOp::Label(3)]]), Some(0));
        // The packed resolver answers 0: never as it is, and its check is against 0.
        let packed = call(THUNK_APPLY_MFA_PACKED);
        assert_eq!(go(&packed, Vec::new()), Some(0));
        assert_eq!(go(&packed, ok_after(check(0))), None);
        assert_eq!(go(&packed, ok_after(check(NV))), Some(0));
    }

    /// A callee whose result is not a term can answer the word `THE_NON_VALUE` with nothing raised: the
    /// comparison is no check of it. One that cannot raise needs none, and may not have one: the
    /// producer would fold it.
    #[test]
    fn a_result_that_is_not_a_term_is_not_checked_by_value() {
        let quiet = alloc::vec![MachOp::MovRI { dst: 0, imm: 139 }, MachOp::Ret];
        let go = |between: Vec<MachOp>, callee: Vec<MachOp>| {
            let (low, mach) = call_prog(alloc::vec![caller(call(1), between), callee], crate::ssa::ValType::I64);
            calls_checked(&low, &mach, Target::LinuxX86_64)
        };
        assert_eq!(go(ok_after(check(NV)), raiser()), 0);
        assert_eq!(go(ok_after(Vec::new()), quiet.clone()), 2);
        assert_eq!(go(ok_after(check(NV)), quiet), 0);
    }

    /// A callee that cannot raise and answers one term may have a check: a term is never the word.
    #[test]
    fn a_check_after_a_term_that_cannot_raise_is_accepted() {
        let quiet = alloc::vec![MachOp::MovRI { dst: 0, imm: 139 }, MachOp::Ret];
        let (low, mach) = call_prog(alloc::vec![caller(call(1), ok_after(check(NV))), quiet], crate::ssa::ValType::Term);
        assert_eq!(calls_checked(&low, &mach, Target::LinuxX86_64), 2);
    }

    #[test]
    fn labels_out_of_range_or_bound_twice_refused() {
        let with = |ops: Vec<MachOp>, num_labels: u32| PhysMachFunction { num_labels, ..mf(ops, 0, 0, Vec::new()) };
        assert!(run(&with(alloc::vec![MachOp::Label(0), MachOp::Label(7), MachOp::Ret], 8)).is_ok());
        assert!(matches!(run(&with(alloc::vec![MachOp::Label(0), MachOp::Label(8), MachOp::Ret], 8)), Err(ERR_LABELS)));
        assert!(matches!(run(&with(alloc::vec![MachOp::Label(0), MachOp::Label(0), MachOp::Ret], 8)), Err(ERR_LABELS)));
        // A label count that reaches `NONE`: refused before the tables are allocated.
        assert!(matches!(run(&with(alloc::vec![MachOp::Label(0), MachOp::Ret], NONE)), Err(ERR_LABELS)));
    }

    /// `erlang:Function/Arity`'s direct call with key `high << 32 | key`, its module and function the two atoms.
    fn direct_call(function: &str, arity: u8, high: u64) -> Result<SegOut, u16> {
        let rows = &crate::abi_names::direct_bif::MFA_ROWS;
        let id = rows.iter().position(|r| r.module == "erlang" && r.function == function && r.arity == arity).unwrap();
        let key = (id as u64) * crate::abi_names::direct_bif::MODULE_LIMIT as u64;
        let m = mf(
            alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::MovRI { dst: 6, imm: high << 32 | key },
                call(THUNK_CALL_BIF_DIRECT),
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
            ],
            16,
            1,
            Vec::new(),
        );
        let atoms = [String::from("erlang"), String::from(function)];
        produce(&mut Arena::new(), &m, Target::LinuxX86_64, 1, &[(0, 1)], &atoms)
    }

    #[test]
    fn direct_bif_key_wider_than_u32_refused() {
        // The same low 32 bits with a high bit set are refused.
        assert!(direct_call("monotonic_time", 1, 0).is_ok());
        assert!(matches!(direct_call("monotonic_time", 1, 1), Err(ERR_DIRECT_BIF_KEY)));
        assert!(matches!(direct_call("monotonic_time", 1, u32::MAX as u64), Err(ERR_DIRECT_BIF_KEY)));
    }

    /// The direct table is wider than `ADMITTED`: a call of a name outside it is refused, a pure one too.
    #[test]
    fn direct_bif_not_admitted_refused() {
        assert!(matches!(direct_call("process_flag", 2, 0), Err(ERR_DIRECT_BIF_ADMIT)));
        assert!(matches!(direct_call("exit", 2, 0), Err(ERR_DIRECT_BIF_ADMIT)));
        // One that may yield part-way is admitted like any other.
        assert!(direct_call("length", 1, 0).is_ok());
    }

    /// The certificate's list chooses the cuts: a block label left out is walked through, and
    /// whatever else the list holds is not taken, so `cut_labels` differs from it.
    #[test]
    fn listed_block_labels_are_the_cuts() {
        // `if a == 0 { b1 } else { b2 }`, both returning.
        let m = mf(
            alloc::vec![
                MachOp::CmpRI { a: 0, imm: 0 },
                MachOp::Jcc { cond: Cond::Eq, label: 2 },
                MachOp::Label(1),
                MachOp::Ret,
                MachOp::Label(2),
                MachOp::Ret,
            ],
            0,
            1,
            Vec::new(),
        );
        let go = |cuts: &[(u32, u32)]| super::produce(&mut Arena::new(), &m, Target::LinuxX86_64, 3, cuts, &[], &[]).unwrap();
        for (cuts, got) in [
            (&[(0, 0), (1, 1), (2, 2)][..], &[0, 1, 2][..]),
            (&[(0, 0), (2, 2)], &[0, 2]),
            (&[(0, 0), (1, 1)], &[0, 1]),
            (&[(0, 0)], &[0]),
            // No list, out of order, twice, not a bound block label: never a cut.
            (&[], &[0]),
            (&[(0, 0), (2, 2), (1, 1)], &[0, 2]),
            (&[(0, 0), (1, 1), (1, 1), (2, 2)], &[0, 1]),
            (&[(0, 0), (1, 1), (5, 5)], &[0, 1]),
        ] {
            let out = go(cuts);
            assert_eq!(out.cut_labels, got, "{cuts:?}");
            assert_eq!(out.segs.len(), got.len());
        }
        // Without cuts one segment holds both returns.
        assert_eq!(go(&[(0, 0)]).segs[0].ends.len(), 2);
    }

    /// A loop must have a cut in it: walked without one, its label is met twice on a path.
    #[test]
    fn a_loop_without_a_cut_is_refused() {
        let run = |ops: Vec<MachOp>, nb: usize, cuts: &[(u32, u32)]| super::produce(&mut Arena::new(), &mf(ops, 0, 1, Vec::new()), Target::LinuxX86_64, nb, cuts, &[], &[]).map(|o| o.cut_labels);
        let one = alloc::vec![
            MachOp::MovRI { dst: 0, imm: 0 },
            MachOp::Label(1),
            MachOp::CmpRI { a: 0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::Ret,
        ];
        assert_eq!(run(one.clone(), 2, &[(0, 0), (1, 1)]), Ok(alloc::vec![0, 1]));
        assert_eq!(run(one, 2, &[(0, 0)]), Err(ERR_INTERNAL_LOOP));
        // Two labels in the loop: either is enough. The loop has no step at all.
        let two = alloc::vec![
            MachOp::MovRI { dst: 0, imm: 0 },
            MachOp::Label(1),
            MachOp::Jmp { label: 2 },
            MachOp::Label(2),
            MachOp::Jmp { label: 1 },
        ];
        assert_eq!(run(two.clone(), 3, &[(0, 0), (1, 1)]), Ok(alloc::vec![0, 1]));
        assert_eq!(run(two.clone(), 3, &[(0, 0), (2, 2)]), Ok(alloc::vec![0, 2]));
        assert_eq!(run(two, 3, &[(0, 0)]), Err(ERR_INTERNAL_LOOP));
    }

    #[test]
    fn packed_tail_apply_ok_refuses_arg_admitted() {
        let atoms = alloc::vec![
            String::from("erlang"),
            String::from("apply"),
            String::from("finish_loading"),
            String::from("process_flag"),
            String::from("foo"),
        ];
        assert!(!super::packed_tail_apply_ok(&atoms, 0, 1, 2));
        assert!(!super::packed_tail_apply_ok(&atoms, 0, 1, 3));
        assert!(!super::packed_tail_apply_ok(&atoms, 0, 2, 1));
        assert!(!super::packed_tail_apply_ok(&atoms, 0, 3, 2));
        assert!(super::packed_tail_apply_ok(&atoms, 0, 4, 2));
        assert!(super::packed_tail_apply_ok(&atoms, 0, 1, 1));
    }
}
