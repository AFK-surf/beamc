//! `cut_cert`: the untrusted producer of the Route B certificates (`certfmt::Cert`, one per
//! function) the certified build checks with `certcheck_mach::check_mach` (CUT-SWITCH).
//!
//! Outside the TCB (AGENTS.md §1.4): core rebuilds the segments itself with
//! `mach_verify::segprod::produce` and accepts a function only if `check_mach` returns `VALID`
//! on them with this certificate; a wrong or missing certificate only makes core refuse the
//! function. This is the search the headline census ran (`beamc-bench` `machcut`, its E2
//! producer path), moved here:
//! * **cuts**: the entry and every SSA block whose label survives in the final Mach (the
//!   producer's `cut_labels`);
//! * **contracts**: the values live into the cut block at their register-allocation locations
//!   (`PhysMachFunction::regalloc`), the entry's parameters at the BEAM argument locations, plus
//!   the copies the Mach keeps of a pass-through value on every path into a cut;
//! * **paths**: every branch choice sequence of each segment; for each, an SSA path from the cut
//!   block found by search, with barrier pairs in order and decisions searched among the word
//!   rules and the path's target literals.
//!
//! x86-64 only, as the producer.

#![allow(
    clippy::ptr_arg,
    clippy::manual_pattern_char_comparison,
    clippy::unnecessary_sort_by,
    clippy::type_complexity,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::collapsible_match,
    clippy::if_same_then_else
)]

use beamc_core::abi::{CTX_OFF_X_REGS, CTX_X_REG_COUNT};
use beamc_core::certcheck::{
    CC_CTX, CC_DECIDE, CC_END, CC_ENTRY, CC_FACT, CC_FORMAT, CC_RANK, CC_STRUCTURE, CC_SYNC,
    CC_UNDEF, CC_UNLISTED, CC_WORK,
};
use beamc_core::certcheck_mach::{
    barrier_key, check_mach, check_mach_listed, instr_sym_mach, CM_ALIAS, CM_CHOICE, CM_DEPTH,
    CM_SEGMENT,
};

use beamc_core::certcheck_word::{
    W_EXACT_EQ_IMM, W_I64_ARITH, W_I64_CMP, W_TERM_ADD, W_TYPE_SET, W_TERM_ORDER, W_UNBOX,
};
use beamc_core::certfmt::{
    Cert, ContractExt, Decision, LocMeaning, MachCarry, MachLoc, PathExt, WordPremise, LANE_BOOL,
    LANE_F64, LANE_I64, LANE_MATCH_CTX, LANE_TERM,
};
use beamc_core::certcheck_derive::{Step, AX_SATURATE, AX_SEED};
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{reg_info, MachOp, PhysMachFunction, PhysMachProgram, RegInfo};
use beamc_core::opt_verify::cut::{CutCert, CutInv, PathCert, PathEnd, ValExpr};
use beamc_core::opt_verify::seg::{SegEnd, Segment, StepKind, NONE};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::verify::{instr_defs, instr_edge, instr_uses, term_succs, term_uses};
use beamc_core::ssa::{SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use beamc_core::ssa_sym::ssa::{
    term_sym, Kind, TermSym, OP_ADD_I64, OP_ADD_TERM, OP_CMP, OP_EQ_I64, OP_LT_I64,
    OP_SUB_I64, OP_SUB_TERM, OP_TYPE_TEST, OP_UNBOX_I64,
};
use beamc_core::ssa_sym::sym::{Arena, Node};
use beamc_core::witness::PhysLoc;
use beamc_core::Target;

/// Bounds of the search (a function past one gets no certificate).
const MAX_TGT_PATHS: usize = 2_048;
const MAX_SRC_PATHS: usize = 64;
const MAX_TRIES: usize = 512;
/// Epochs a DERIVE decision tries (nearest to the decision first).
const MAX_DERIVE_EPOCHS: usize = 2;

type R<T> = Result<T, String>;
const MAX_SRC_DEPTH: usize = 64;

/// A short name of `check_mach` reject code `c`.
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



/// One target path of a segment: its choices, end step, literals `(step, polarity)` and
/// barrier steps.
#[derive(Debug, Clone)]
struct TgtPath {
    arms: Vec<u32>,
    end: u32,
    lits: Vec<(u32, bool)>,
    /// The checker's epoch at each literal (parallel to `lits`): a `Gc` step or a barrier starts
    /// a new one. Nondecreasing along the path, so one epoch's literals are a contiguous run.
    lit_eps: Vec<u32>,
}

/// The contiguous run `(first, count)` of `eps` holding `eps[i]`'s epoch.
fn epoch_run(eps: &[u32], i: usize) -> (u32, u32) {
    let e = eps[i];
    let mut a = i;
    while a > 0 && eps[a - 1] == e {
        a -= 1;
    }
    let mut b = i + 1;
    while b < eps.len() && eps[b] == e {
        b += 1;
    }
    (a as u32, (b - a) as u32)
}

fn tgt_paths(seg: &Segment) -> R<Vec<TgtPath>> {
    let mut out = Vec::new();
    let mut work = vec![(0u32, Vec::<u32>::new(), Vec::<(u32, bool)>::new(), Vec::<u32>::new(), 0u32)];
    while let Some((mut s, mut arms, mut lits, mut lit_eps, mut ep)) = work.pop() {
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
                    let mut e2 = lit_eps.clone();
                    e2.push(ep);
                    work.push((*else_step, a2, l2, e2, ep));
                    arms.push(0);
                    lits.push((s, true));
                    lit_eps.push(ep);
                    s = *then_step;
                }
                StepKind::End => {
                    out.push(TgtPath { arms, end: s, lits, lit_eps });
                    break;
                }
                StepKind::Gc { .. } | StepKind::Barrier { .. } => {
                    ep += 1;
                    s = st.next;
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
    /// Per decision (parallel to `decisions`): the DERIVE candidates (`derive_rows`).
    derive: Vec<DeriveCand>,
}

/// What a DERIVE certificate for one src decision can try: the conclusion rows on the goal
/// (`RULES.md` "DERIVE": `[AX_SEED, AX_SATURATE, row(goal, k)]`), the value the walk needs
/// (`holds`), and the number of src barrier rows before the decision (to order the epochs).
#[derive(Clone, Debug)]
struct DeriveCand {
    rows: Vec<u16>,
    holds: bool,
    nbar: u32,
}

/// The start of `[AX_SEED, AX_SATURATE, row(goal, holds)]` in `steps`, appended once per
/// `(row, holds)` (`row == AX_SEED`: the `⊥` prefix, count 2, shares any triple).
fn derive_triple(steps: &mut Vec<Step>, row: u16, holds: bool) -> u32 {
    let goal = |r: u16| Step { row: r, a: NONE, b: NONE, c: NONE, d: NONE, k: holds as u64 };
    let mut i = 0;
    while i + 3 <= steps.len() {
        if row == AX_SEED || (steps[i + 2].row == row && steps[i + 2].k == holds as u64) {
            return i as u32;
        }
        i += 3;
    }
    let first = steps.len() as u32;
    steps.push(goal(AX_SEED));
    steps.push(goal(AX_SATURATE));
    steps.push(goal(if row == AX_SEED { AX_SATURATE } else { row }));
    first
}

/// The DERIVE conclusion rows for a goal of operation `op` (`None`: not known here) that must
/// conclude `holds`. A term compare offers only the rows that can conclude its required value:
/// `AX_WEQ` concludes "equal", `AX_IMM_NE` / `AX_TAG_NE` / `AX_IMM_ARITH` only "not equal"
/// (`AX_TERMCMP` either). The search tries the options of a decision in order and changes the
/// first decision's option on any `DECIDE` refusal (an odometer), so a row that cannot conclude
/// the value only costs tries; with several such decisions in one path (a switch's key
/// compares) the tries multiply and the budget runs out before the right row is reached at every
/// decision (SWITCH-ROW-ORDER).
fn derive_rows(op: Option<u16>, fails: bool, holds: bool) -> Vec<u16> {
    use beamc_core::certcheck_derive::{
        AX_HDR, AX_IMM_ARITH, AX_IMM_NE, AX_PRIM, AX_SMALL_ORD, AX_TAG_NE, AX_TERMCMP, AX_TYPE,
        AX_WEQ,
    };
    use beamc_core::ssa_sym::ssa::{OP_IS_TAGGED_TUPLE, OP_TEST_ARITY};
    let cmp = |c: u16| -> Vec<u16> {
        // `=:=` (0) / `==` (2) hold when equal; `=/=` (1) / `/=` (3) hold when not.
        let equal = (c == 0 || c == 2) == holds;
        match c {
            0..=3 if equal => vec![AX_WEQ, AX_TERMCMP],
            0 | 1 => vec![AX_IMM_NE, AX_TAG_NE, AX_TERMCMP],
            2 | 3 => vec![AX_IMM_NE, AX_IMM_ARITH, AX_TERMCMP],
            _ => vec![AX_SMALL_ORD, AX_TERMCMP],
        }
    };
    match op {
        _ if fails => vec![AX_PRIM],
        Some(op) if (OP_CMP..=OP_CMP + 5).contains(&op) => cmp(op - OP_CMP),
        Some(op) if (OP_TYPE_TEST..OP_TYPE_TEST + 100).contains(&op) => vec![AX_TYPE],
        Some(op) if op == OP_TEST_ARITY || op == OP_IS_TAGGED_TUPLE => vec![AX_HDR],
        Some(op) if op == OP_EQ_I64 || op == OP_LT_I64 => vec![AX_PRIM],
        _ => vec![AX_TYPE, AX_HDR, AX_WEQ, AX_IMM_NE, AX_TAG_NE, AX_IMM_ARITH, AX_SMALL_ORD, AX_TERMCMP, AX_PRIM],
    }
}

/// The epochs a DERIVE candidate is offered over, as `(epoch, a literal step of it)`: the epochs
/// holding the most literals first (the epoch a decision's compare literals were taken in has
/// them; an epoch before the first barrier often has only the stack check), then nearest to the
/// decision's barrier count `nbar`; at most `MAX_DERIVE_EPOCHS`.
fn derive_epochs(eps: &[(u32, u32)], lit_eps: &[u32], nbar: u32) -> Vec<(u32, u32)> {
    let mut near = eps.to_vec();
    near.sort_by_key(|x| {
        let n = lit_eps.iter().filter(|&&e| e == x.0).count();
        (std::cmp::Reverse(n), (x.0 as i64 - nbar as i64).abs())
    });
    near.truncate(MAX_DERIVE_EPOCHS);
    near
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
        vec![beamc_core::certcheck_word::W_TERM_CMP]
    } else if op == OP_CMP || op == OP_CMP + 1 {
        vec![beamc_core::certcheck_word::W_TERM_CMP]
    } else if op == OP_CMP + 2 || op == OP_CMP + 3 {
        vec![beamc_core::certcheck_word::W_TERM_CMP]
    } else if (OP_TYPE_TEST..OP_TYPE_TEST + 100).contains(&op) {
        vec![beamc_core::certcheck_word::W_TYPE_SET, beamc_core::certcheck_word::W_HDR_ARITY]
    } else if op == beamc_core::ssa_sym::ssa::OP_TEST_ARITY || op == beamc_core::ssa_sym::ssa::OP_IS_TAGGED_TUPLE {
        vec![beamc_core::certcheck_word::W_HDR_ARITY]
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
                            derive: Vec::new(),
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
                                derive: Vec::new(),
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
                    let (rules, op) = match ar.get(s.fails) {
                        Node::Fails(op, _, _) => (rules_of_op(op, true), Some(op)),
                        _ => (Vec::new(), None),
                    };
                    p.decisions.push(rules);
                    // A failing row is only decided by `⊥` (`AX_PRIM` does not derive failure).
                    p.derive.push(DeriveCand {
                        rows: if takes || op.is_none() { Vec::new() } else { derive_rows(op, true, takes) },
                        holds: takes,
                        nbar: p.barrier_rows.len() as u32,
                    });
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
            for j in 0..keys {
                p.decisions.push(vec![W_EXACT_EQ_IMM, W_TYPE_SET]);
                // A key compare is `val =:= key_j` (`src_switch`).
                p.derive.push(DeriveCand {
                    rows: derive_rows(Some(OP_CMP), false, j == a),
                    holds: j == a,
                    nbar: p.barrier_rows.len() as u32,
                });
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
                    None => vec![W_I64_CMP, W_TERM_ORDER, W_EXACT_EQ_IMM, W_TYPE_SET],
                });
                // Branch: edge 0 iff `cond` (`src_term` sees the arm past the failure arms).
                let nfail = blk.instrs.iter().filter(|i| instr_edge(i).is_some()).count() as u32;
                let holds = arm.checked_sub(nfail) == Some(0);
                p.derive.push(DeriveCand {
                    rows: derive_rows(op, false, holds),
                    holds,
                    nbar: p.barrier_rows.len() as u32,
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
    f: &SsaFunction,
    abi: &beamc_core::certcheck_mach::Abi,
) -> Option<(SegEnd, beamc_core::certcheck_mach::MState)> {
    use beamc_core::certcheck_mach::{finish_barrier, next_event, reg_get, reg_set, Cursor, Ev, MState};
    // The stack region and heap register `check_mach` starts from (`path_check::path`): without
    // them a frame-slot store is outside every region and STORE-REGION refuses it.
    let mut st = MState::new();
    st.stack_lo = abi.stack_lo;
    st.stack_hi = abi.stack_hi;
    st.heap_reg = abi.heap_reg;
    // The Term-lane values, as `check_mach` seeds them (`st.terms`), so a GC boundary keeps the
    // same roots here as in the checker.
    for (u, t) in f.val_types.iter().enumerate() {
        if *t == beamc_core::ssa::ValType::Term {
            st.terms.push(ar.val(u as u32));
        }
    }
    st.csr_homes = beamc_core::certcheck_mach::csr_home_nodes(ar, &abi.csr_slots);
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
            // The caller's CSR word, as `check_mach`'s `start_loc` reads it.
            LocMeaning::EntryWord { reg } => ar.intern(Node::Csr(*reg as u8)),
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
    // The contract's memory locations are entry-memory facts, as in `check_mach`'s `path`.
    st.mem_facts = st.mem.len();
    let heap_reg = st.heap_reg;
    if heap_reg != NONE {
        let _ = reg_get(ar, &mut st, heap_reg);
    }
    st.epoch_regs = st.regs.clone();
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
                if !finish_barrier(ar, seg, &mut st, step, &res, &res, &mut cur) {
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


/// The certificate for function `fi` of `low`, whose selected code is `mf`: `Ok(cert)` when
/// `check_mach` accepts it on the segments `segprod::produce` makes of `mf` (the segments core
/// rebuilds itself, `beamc_core::cut_check`); `Err(reason)` otherwise (no certificate is emitted;
/// core then refuses the function, fail closed). `sigs`: `(nparams, nrets)` of every function of
/// the selected program.
pub fn cert_for(low: &LowProgram, fi: usize, mf: &PhysMachFunction, sigs: &[(u32, u32)], vals: &[beamc_core::witness::ValFact]) -> R<Cert> {
    let f = &low.functions[fi].ssa;
    let ri = reg_info(Target::LinuxX86_64);
    if f.blocks.is_empty() {
        return Err("no-blocks".into());
    }
    let nb = f.blocks.len();
    let mut is_cut_block = vec![false; nb];
    let framed = if mf.ops.iter().any(|o| matches!(o, MachOp::FrameEnter { .. })) {
        -(mf.frame_size as i64)
    } else {
        0
    };
    // Segments: the E2 producer in `beamc-core`, the same call core makes.
    let mut ar = Arena::new();
    let out = beamc_core::mach_verify::segprod::produce(&mut ar, mf, Target::LinuxX86_64, nb, sigs, &low.atom_table)
        .map_err(|c| String::from(beamc_core::mach_verify::segprod::err_name(c)))?;
    let cut_labels = out.cut_labels;
    for &l in &cut_labels {
        if (l as usize) < nb {
            is_cut_block[l as usize] = true;
        }
    }
    let segs = out.segs;
    let exc_sets = out.exc_branches;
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
    let np = f.blocks[0].params.len();
    let abi = beamc_core::certcheck_mach::cut_abi(Target::LinuxX86_64, &low.atom_table, mf.frame_size, np, mf.saved_csr_mask);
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
            // Every callee-saved register holds the caller's word at entry (C1 hands it back).
            for &r in beamc_core::mach::X86_CSR.iter() {
                let m = MachLoc::Reg(r as u32);
                if !ml.iter().any(|(x, _)| *x == m) {
                    ml.push((m, LocMeaning::EntryWord { reg: r as u32 }));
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
    let tps_all: Vec<Vec<TgtPath>> = segs.iter().map(tgt_paths).collect::<R<Vec<_>>>()?;
    let root = same_value_roots(f, &cx_cut_blocks(f, &cut_labels));
    let base: Vec<Vec<(MachLoc, LocMeaning)>> =
        contracts.iter().map(|c| c.mach_locs.clone()).collect();
    let walk_abi = beamc_core::certcheck_mach::cut_abi(Target::LinuxX86_64, &low.atom_table, mf.frame_size, f.blocks[0].params.len(), mf.saved_csr_mask);
    // The CSR entry words are found as a greatest fixpoint: every cut but the entry starts out
    // claiming each CSR's word at `Reg r` and at its save slot, and the rounds below keep only
    // the locations holding it on every incoming path. (Starting from nothing, a loop's back
    // edge would drop the word at its header forever.) The checker verifies whatever remains.
    for (ti, c) in contracts.iter_mut().enumerate() {
        if cut_labels[ti] == 0 {
            continue;
        }
        let mut seeds: Vec<(MachLoc, u32)> = beamc_core::mach::X86_CSR
            .iter()
            .map(|&r| (MachLoc::Reg(r as u32), r as u32))
            .collect();
        for &(r, off) in &abi.csr_slots {
            seeds.push((MachLoc::Slot(off as i32), r));
        }
        for (l, r) in seeds {
            if !c.mach_locs.iter().any(|(x, _)| *x == l) {
                c.mach_locs.push((l, LocMeaning::EntryWord { reg: r }));
            }
        }
        c.mach_locs.sort_by(|a, b| a.0.cmp(&b.0));
    }
    let rounds = (4 + 2 * cut_labels.len()).min(64);
    for _round in 0..rounds {
        // Per cut: per live value, the locations holding its word on every incoming path.
        let mut seen: Vec<Option<Vec<(u32, Vec<MachLoc>)>>> = vec![None; cut_labels.len()];
        // Per cut: per CSR whose entry word the start contract places, the locations holding
        // `Csr(r)` on every incoming path (C1 / P1 ruling 3: the save slot, or `Reg r`).
        let mut seen_csr: Vec<Option<Vec<(u32, Vec<MachLoc>)>>> = vec![None; cut_labels.len()];
        for (ci, _) in cut_labels.iter().enumerate() {
            for tp in &tps_all[ci] {
                let (end, st) = match walk_end(&mut ar, &segs[ci], &contracts[ci], tp, f, &walk_abi) {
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
                let mut here_csr: Vec<(u32, Vec<MachLoc>)> = Vec::new();
                for (_, m) in &contracts[ci].mach_locs {
                    if let LocMeaning::EntryWord { reg } = m {
                        if here_csr.iter().any(|h| h.0 == *reg) {
                            continue;
                        }
                        let w = ar.intern(Node::Csr(*reg as u8));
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
                        here_csr.push((*reg, locs));
                    }
                }
                seen_csr[ti] = Some(match seen_csr[ti].take() {
                    None => here_csr,
                    Some(prev) => prev
                        .into_iter()
                        .filter_map(|(r, ls)| {
                            here_csr
                                .iter()
                                .find(|h| h.0 == r)
                                .map(|h| (r, ls.into_iter().filter(|l| h.1.contains(l)).collect()))
                        })
                        .collect(),
                });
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
            match &seen_csr[ti] {
                Some(sc) => {
                    for (r, ls) in sc {
                        for l in ls {
                            if !ml.iter().any(|(x, _)| x == l) {
                                ml.push((*l, LocMeaning::EntryWord { reg: *r }));
                            }
                        }
                    }
                }
                // No incoming path walked to this cut (yet): nothing refutes the current CSR
                // claims, so the greatest fixpoint keeps them (the checker verifies them).
                None => {
                    for (l, m) in &contracts[ti].mach_locs {
                        if matches!(m, LocMeaning::EntryWord { .. }) && !ml.iter().any(|(x, _)| x == l) {
                            ml.push((*l, m.clone()));
                        }
                    }
                }
            }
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
    // A CSR whose save slot holds its entry word at a cut has its home there: the checker keeps
    // `Csr(r)` across a collection only at the home (P1 ruling 2), so a claim at `Reg r` as well
    // would fail on any path through a collection. The exit restores r from the slot; drop it.
    for (ti, c) in contracts.iter_mut().enumerate() {
        if cut_labels[ti] == 0 {
            continue;
        }
        let saved: Vec<u32> = abi
            .csr_slots
            .iter()
            .filter(|(r, off)| {
                c.mach_locs
                    .iter()
                    .any(|(l, m)| *l == MachLoc::Slot(*off as i32) && *m == LocMeaning::EntryWord { reg: *r })
            })
            .map(|(r, _)| *r)
            .collect();
        c.mach_locs
            .retain(|(l, m)| !matches!((l, m), (MachLoc::Reg(x), LocMeaning::EntryWord { reg }) if x == reg && saved.contains(reg)));
    }
    // The ABI core checks under (`certcheck_mach::cut_abi`), not a copy of it.
    if !beamc_core::certcheck_mach::cut_args_fit(Target::LinuxX86_64, np) {
        return Err("args-beyond-x-regs".into());
    }
    let abi = beamc_core::certcheck_mach::cut_abi(Target::LinuxX86_64, &low.atom_table, mf.frame_size, np, mf.saved_csr_mask);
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
            // The DERIVE pass's budget, over all candidates of this path (as `tries`).
            let mut dtries = 0usize;
            // Per candidate: its path certificate, barrier pairs and both passes' options.
            let mut prepared: Vec<(PathCert, Vec<(u32, u32)>, Vec<WordPremise>, Vec<Vec<Decision>>, Vec<Vec<Decision>>, Vec<Step>)> = Vec::new();
            for sp in &cands {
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
                        for (li, &s) in lit_steps.iter().enumerate() {
                            // Premises: the literals of the decision's epoch only (NODE-ID 4).
                            let (first, count) = epoch_run(&tp.lit_eps, li);
                            o.push(Decision::FromTgtWord {
                                step: s,
                                rule: r,
                                first,
                                count,
                            });
                        }
                    }
                    if o.is_empty() {
                        o.push(Decision::Const);
                    }
                    options.push(o);
                }
                // DERIVE candidates, after the word rules: per decision, the conclusion rows on the
                // goal over the fact set of an epoch with literals (the epochs with the most
                // literals first, then nearest to the decision's barrier count; at most
                // `MAX_DERIVE_EPOCHS`), then `⊥` alone.
                let mut dsteps: Vec<Step> = Vec::new();
                let mut eps: Vec<(u32, u32)> = Vec::new(); // (epoch, a literal step of it)
                for (li, &e) in tp.lit_eps.iter().enumerate() {
                    if !eps.iter().any(|x| x.0 == e) {
                        eps.push((e, tp.lits[li].0));
                    }
                }
                let mut dopts: Vec<Vec<Decision>> = vec![Vec::new(); options.len()];
                for (i, dc) in sp.derive.iter().enumerate() {
                    if i >= options.len() || eps.is_empty() {
                        break;
                    }
                    let near = derive_epochs(&eps, &tp.lit_eps, dc.nbar);
                    for &(_, step) in &near {
                        for &r in &dc.rows {
                            let first = derive_triple(&mut dsteps, r, dc.holds);
                            dopts[i].push(Decision::Derive { step, first, count: 3 });
                        }
                    }
                    let first = derive_triple(&mut dsteps, AX_SEED, false);
                    dopts[i].push(Decision::Derive { step: near[0].1, first, count: 2 });
                }
                prepared.push((pc, pairs, premises, options, dopts, dsteps));
            }
            // Two passes with their own budgets, each over every candidate in order: the word rules
            // alone (as before DERIVE, so DERIVE never costs a function its old certificate), then
            // DERIVE first per decision with the word rules after it. The DERIVE pass reaches every
            // candidate even when the word pass ran out of budget on the first ones (a target path
            // paired first with the wrong source branch: D1/D2).
            'pass: for pass in 0..2usize {
                for (pc, pairs, premises, options0, dopts, dsteps) in &prepared {
                    let options: Vec<Vec<Decision>> = if pass == 0 {
                        options0.clone()
                    } else {
                        if !dopts.iter().any(|o| !o.is_empty()) {
                            continue;
                        }
                        let mut both = dopts.clone();
                        for (i, o) in both.iter_mut().enumerate() {
                            o.extend(options0[i].iter().copied());
                        }
                        both
                    };
                    let mut idx = vec![0usize; options.len()];
                    loop {
                        if pass == 0 {
                            tries += 1;
                            if tries > MAX_TRIES {
                                continue 'pass;
                            }
                        } else {
                            dtries += 1;
                            if dtries > MAX_TRIES {
                                break 'pass;
                            }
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
                            derive_steps: if pass == 0 { Vec::new() } else { dsteps.clone() },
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
                        let code = check_mach_listed(&mut ar, f, vals, &segs, &cert, &abi);
                        if code == VALID {
                            found = Some((pc.clone(), px));
                            break 'pass;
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
            }
            match found {
                Some((pc, px)) => {
                    all_pc.push(pc);
                    all_px.push(px);
                }
                None => {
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
            return Err(format!("check_mach:{}", code_name(f.1.unwrap_or(CC_DECIDE))));
        }
        if let Some(f) = failures.iter().find(|f| !f.0) {
            return Err(if f.2 { "nomatch:cut".into() } else { "nomatch:exit".into() });
        }
        return Err("nomatch:exception-propagation".into());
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
    // Checked as core checks it: on a fresh arena and the producer's segments made there.
    let mut fresh = Arena::new();
    let again = beamc_core::mach_verify::segprod::produce(&mut fresh, mf, Target::LinuxX86_64, nb, sigs, &low.atom_table)
        .map_err(|c| String::from(beamc_core::mach_verify::segprod::err_name(c)))?;
    let code = check_mach(&mut fresh, f, vals, &again.segs, &cert, &abi);
    if code == VALID {
        Ok(cert)
    } else {
        Err(format!("check_mach:{}", code_name(code)))
    }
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


/// An empty certificate: what the witness holds for a function the search found none for
/// (core refuses it, `CUT_NO_CERT`).
fn no_cert() -> Cert {
    Cert {
        cut: CutCert {
            cuts: Vec::new(),
            paths: Vec::new(),
            inv: Vec::new(),
            pure: Vec::new(),
        },
        contracts: Vec::new(),
        paths: Vec::new(),
        cut_rank: Vec::new(),
    }
}

/// The certificates of every function of the selected program `mach` (of the lowered program
/// `low`), for `ProgramWitness::cut_certs`, and per function why the search found none
/// (`None`: found). A function past `low`'s functions gets an empty certificate.
/// `cut_certs` with all-`Any` values (no DERIVE source 4): callers that do not yet pass the
/// in-process `facts::check` values of the walked program.
pub fn cut_certs_any(low: &LowProgram, mach: &PhysMachProgram) -> (Vec<Cert>, Vec<Option<String>>) {
    let vals: Vec<Vec<beamc_core::witness::ValFact>> =
        low.functions.iter().map(|f| vec![beamc_core::witness::ValFact::Any; f.ssa.val_types.len()]).collect();
    cut_certs(low, mach, &vals)
}

pub fn cut_certs(low: &LowProgram, mach: &PhysMachProgram, vals: &[Vec<beamc_core::witness::ValFact>]) -> (Vec<Cert>, Vec<Option<String>>) {
    let sigs: Vec<(u32, u32)> = mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect();
    let mut certs = Vec::with_capacity(mach.functions.len());
    let mut why = Vec::with_capacity(mach.functions.len());
    for (i, mf) in mach.functions.iter().enumerate() {
        let r = if i < low.functions.len() {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cert_for(low, i, mf, &sigs, vals.get(i).map(|v| v.as_slice()).unwrap_or(&[]))))
                .unwrap_or_else(|_| Err("panic".into()))
        } else {
            Err("no-ssa-function".into())
        };
        match r {
            Ok(c) => {
                certs.push(c);
                why.push(None);
            }
            Err(e) => {
                certs.push(no_cert());
                why.push(Some(e));
            }
        }
    }
    (certs, why)
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::certcheck_derive::{AX_IMM_ARITH, AX_IMM_NE, AX_TAG_NE, AX_TERMCMP, AX_WEQ};

    /// SWITCH-ROW-ORDER: a compare decision is offered only rows that can conclude its required
    /// value. A switch on an atom with `n` keys has `n` decisions on the default path, each
    /// `val =:= key_j` false; the search changes the first decision's option on every refusal,
    /// so it reaches a combination where every decision has a concluding row only after
    /// (options per decision)^(decisions) tries when the first option does not conclude. With
    /// the rows filtered, the first option of every key compare is `AX_IMM_NE`, which concludes
    /// "not equal" for an immediate key, so the first assignment is the one that is accepted.
    #[test]
    fn compare_rows_conclude_the_required_value() {
        // `=:=` false and `=/=` true: "not equal" rows only, `AX_IMM_NE` first.
        for (op, holds) in [(OP_CMP, false), (OP_CMP + 1, true)] {
            let r = derive_rows(Some(op), false, holds);
            assert_eq!(r, vec![AX_IMM_NE, AX_TAG_NE, AX_TERMCMP], "op {op} holds {holds}");
        }
        // `==` false and `/=` true: the arithmetic "not equal".
        for (op, holds) in [(OP_CMP + 2, false), (OP_CMP + 3, true)] {
            assert_eq!(derive_rows(Some(op), false, holds), vec![AX_IMM_NE, AX_IMM_ARITH, AX_TERMCMP]);
        }
        // `=:=` / `==` true and `=/=` / `/=` false: "equal" rows only.
        for (op, holds) in [(OP_CMP, true), (OP_CMP + 1, false), (OP_CMP + 2, true), (OP_CMP + 3, false)] {
            assert_eq!(derive_rows(Some(op), false, holds), vec![AX_WEQ, AX_TERMCMP], "op {op} holds {holds}");
        }
        // A 13-key switch's default path: 13 decisions, every one's first row is `AX_IMM_NE`
        // (before: the full row list, `AX_TYPE` first, for every key compare).
        let keys: Vec<Vec<u16>> = (0..13).map(|_| derive_rows(Some(OP_CMP), false, false)).collect();
        assert!(keys.iter().all(|r| r[0] == AX_IMM_NE && !r.contains(&AX_WEQ)));
        // The taken key: equal, `AX_WEQ` first.
        assert_eq!(derive_rows(Some(OP_CMP), false, true)[0], AX_WEQ);
    }

    /// The epochs with the most literals come first, then the nearest to the barrier count:
    /// a switch after a call compares in the call's epoch, whose literals are the key compares,
    /// not in epoch 0 (only the stack check).
    #[test]
    fn derive_epochs_most_literals_first() {
        // Epoch 0: one literal (the stack check); epochs 1 and 2: the switch's compares.
        let lit_eps = [0, 1, 1, 1, 1, 2, 2, 2, 2, 2];
        let eps = [(0, 10), (1, 20), (2, 30)];
        // Barrier count 0 (the src saw no barrier before the switch): epoch 0 was nearest and
        // came first before; the literal-rich epochs come first now.
        let near = derive_epochs(&eps, &lit_eps, 0);
        assert_eq!(near.iter().map(|x| x.0).collect::<Vec<_>>(), vec![2, 1]);
        // Ties on the literal count: nearest to the barrier count first.
        let tie = [0, 1, 1, 2, 2];
        assert_eq!(derive_epochs(&eps, &tie, 2).iter().map(|x| x.0).collect::<Vec<_>>(), vec![2, 1]);
        assert_eq!(derive_epochs(&eps, &tie, 1).iter().map(|x| x.0).collect::<Vec<_>>(), vec![1, 2]);
    }
}
