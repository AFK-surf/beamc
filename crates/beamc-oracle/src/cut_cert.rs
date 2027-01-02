//! `cut_cert`: the untrusted producer of the Route B certificates (`certfmt::Cert`, one per
//! function) the certified build checks with `certcheck_mach::check_mach` (CUT-SWITCH).
//!
//! Outside the TCB (AGENTS.md §1.4): core rebuilds the segments itself with
//! `mach_verify::segprod::produce` and accepts a function only if `check_mach` returns `VALID`
//! on them with this certificate; a wrong or missing certificate only makes core refuse the
//! function. This is the search the headline census ran (`beamc-bench` `machcut`, its E2
//! producer path), moved here:
//! * **cuts**: the entry and every SSA block whose label survives in the final Mach
//!   (`every_label`); where that finds no certificate, without the blocks that have one way in
//!   (`joins_only`), so that what a path has tested still holds in the block it goes on to;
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
    barrier_is_boundary, barrier_key, check_mach, check_mach_listed, instr_sym_mach, CM_ALIAS, CM_CHOICE, CM_DEPTH,
    CM_SEGMENT, B_ADD, B_CALL_BIF, B_MUL, B_SUB,
};

use beamc_core::certcheck_word::{
    W_EXACT_EQ_IMM, W_FUN_ARITY, W_I64_ARITH, W_I64_CMP, W_LIT_SAME, W_PRIM_BOOL, W_TERM_ADD, W_TYPE_SET, W_TERM_ORDER, W_UNBOX,
};
use beamc_core::certfmt::{
    Cert, ContractExt, Decision, LocMeaning, MachCarry, MachLoc, PathExt, WordPremise, LANE_BOOL,
    LANE_F64, LANE_I64, LANE_MATCH_CTX, LANE_TERM,
};
use beamc_core::certcheck_derive::{Step, AX_SATURATE, AX_SEED};
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{reg_info, MachOp, PhysMachFunction, PhysMachProgram, RegInfo};
use beamc_core::mach_verify::segprod::{B_TAIL_APPLY, B_TAIL_FUN};
use beamc_core::opt_verify::cut::{CutCert, CutInv, PathCert, PathEnd, ValExpr};
use beamc_core::opt_verify::seg::{SegEnd, Segment, StepKind, NONE};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::verify::{instr_defs, instr_edge, instr_uses, term_succs, term_uses};
use beamc_core::ssa::{BlockId, SsaFunction, SsaInstr, SsaTerm, SwitchKind, ValId, ValType};
use beamc_core::ssa_sym::ssa::{
    term_sym, Kind, TermSym, OP_ADD_I64, OP_ADD_TERM, OP_CMP, OP_EQ_I64, OP_LT_I64,
    OP_MUL_I64, OP_MUL_TERM, OP_SUB_I64, OP_SUB_TERM, OP_TEST_ARITY, OP_TYPE_TEST, OP_UNBOX_I64,
};
use beamc_core::ssa_sym::sym::{Arena, Node};
use beamc_core::witness::PhysLoc;
use beamc_core::Target;

/// Bounds of the search (a function past one gets no certificate).
const MAX_TGT_PATHS: usize = 2_048;
/// Target-path cap for the entry-only fallback (`cert_for`): keeps small acyclic functions whose
/// join labels were tail-merged or folded (measured max 32 paths / 480 ms across the 21 functions
/// unlocked on OTP 29.1.2, 2026-12-30) while failing fast on wide functions (`inet_db:eq_domains/2`
/// hits 2044 paths and >5 minutes without this cap).
const ENTRY_MAX_TGT_PATHS: usize = 128;
const MAX_SRC_PATHS: usize = 64;
/// Search tries per target path (raised from 512 to 2048: unlocks 4 OTP 29.1.2 functions with no
/// extra hello88 timeouts; raising further to 4096 adds 0 gains).
const MAX_TRIES: usize = 2_048;
/// Reset the shared search arena once it exceeds a quarter of `MAX_NODES` so dead search trials
/// do not latch `ar.overflow` and reject subsequent candidate paths (`REJECT_SIZE`).
const ARENA_RESET_NODES: usize = beamc_core::ssa_sym::sym::MAX_NODES / 4;
/// The target literals a decision is first tried on (`options`).
const NEAR_LITS: usize = 4;
/// Epochs a DERIVE decision tries (nearest to the decision first; raised from 2 to 4: unlocks
/// 6 OTP 29.1.2 functions in <1s each; raising further to 8 adds 0 gains).
const MAX_DERIVE_EPOCHS: usize = 4;

type R<T> = Result<T, String>;
const MAX_SRC_DEPTH: usize = 64;
/// Per src path: at most this many term `+` / `-` rows are tried as the runtime's slow path.
const MAX_ARITH_ROWS: usize = 10;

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

fn tgt_paths(seg: &Segment, max_paths: usize) -> R<Vec<TgtPath>> {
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
        if out.len() > max_paths {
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
    /// Where the walk can be stopped between decisions, in order (`settle`).
    stops: Vec<Stop>,
}

/// A variant of a src path on which the checker reads exactly the first `end` decisions and then
/// refuses the path with a code other than `CC_DECIDE`: such a code says that all of them hold.
/// The checker reports no failing decision, so this is how the search finds it.
#[derive(Clone, Copy, Debug)]
struct Stop {
    end: usize,
    /// Position of the block on the path.
    at: usize,
    /// `None`: an arm the block's terminator does not have. `Some(k)`: its switch cut down to its
    /// first `k` keys, leaving by the default arm to no block.
    keys: Option<usize>,
}

impl SrcPath {
    /// The walk can stop here, before the terminator of block `at` (`keys`: before key `k` of its
    /// switch); nothing when no decision was added since the last stop.
    fn stop(&mut self, at: usize, keys: Option<usize>) {
        let end = self.decisions.len();
        if end > self.stops.last().map_or(0, |s| s.end) {
            self.stops.push(Stop { end, at, keys });
        }
    }
}

/// An arm no terminator has.
const NO_ARM: u32 = u32::MAX;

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

/// The DERIVE conclusion rows for a goal of operation `op` (`None`: not known here).
fn derive_rows(op: Option<u16>, fails: bool) -> Vec<u16> {
    use beamc_core::certcheck_derive::{AX_HDR, AX_IMM_NE, AX_TERMCMP, AX_TYPE, AX_WEQ};
    use beamc_core::ssa_sym::ssa::OP_IS_TAGGED_TUPLE;
    // R3 row deletion: `AX_TAG_NE`, `AX_IMM_ARITH`, `AX_SMALL_ORD`, `AX_PRIM` are gone.
    match op {
        _ if fails => vec![],
        Some(op) if (OP_CMP..=OP_CMP + 3).contains(&op) => vec![AX_WEQ, AX_IMM_NE, AX_TERMCMP],
        Some(op) if (OP_CMP..=OP_CMP + 5).contains(&op) => vec![AX_TERMCMP],
        Some(op) if (OP_TYPE_TEST..OP_TYPE_TEST + 100).contains(&op) => vec![AX_TYPE],
        Some(op) if op == OP_TEST_ARITY || op == OP_IS_TAGGED_TUPLE => vec![AX_HDR],
        Some(op) if op == OP_EQ_I64 || op == OP_LT_I64 => vec![],
        _ => vec![AX_TYPE, AX_HDR, AX_WEQ, AX_IMM_NE, AX_TERMCMP],
    }
}

fn rules_of_op(op: u16, fails: bool) -> Vec<u16> {
    if fails {
        let o = op;
        if o == OP_ADD_TERM || o == OP_SUB_TERM || o == OP_MUL_TERM {
            vec![W_TERM_ADD]
        } else if o == OP_UNBOX_I64 {
            vec![W_UNBOX]
        } else if o == OP_ADD_I64 || o == OP_SUB_I64 || o == OP_MUL_I64 {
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
    } else if op == OP_TEST_ARITY || op == beamc_core::ssa_sym::ssa::OP_IS_TAGGED_TUPLE {
        vec![beamc_core::certcheck_word::W_HDR_ARITY]
    } else {
        Vec::new()
    }
}

struct SrcCtx<'a> {
    f: &'a SsaFunction,
    is_cut_block: Vec<bool>,
    atoms: &'a [String],
}

/// SSA paths from cut block `s` to cut block `want` (`Some`) or to an exit (`None`).
fn src_paths(ar: &mut Arena, cx: &SrcCtx, s: u32, want: Option<u32>, want_ops: &[u32]) -> Vec<SrcPath> {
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
                | SsaTerm::TailCallApply { .. }
                | SsaTerm::TailCallFun { .. }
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
                    // SELF-TAIL-ENTRY (checker `self_tail_entry`): a direct tail call to the
                    // running function with one argument per entry parameter is the edge to
                    // block 0, so the path ends at the entry cut, not at an exit.
                    let self_tail = match &blk.term {
                        SsaTerm::TailCallDirect { callee, args } => {
                            callee.0 == f.id.0 && !f.blocks.is_empty() && args.len() == f.blocks[0].params.len()
                        }
                        _ => false,
                    };
                    if self_tail {
                        if want == Some(0) && cx.is_cut_block[0] {
                            out.push(SrcPath {
                                blocks: bl,
                                arms: ar2,
                                end: PathEnd::Block(0),
                                decisions: Vec::new(),
                                barrier_rows: Vec::new(),
                                derive: Vec::new(),
                                stops: Vec::new(),
                            });
                        }
                    } else if want.is_none() {
                        out.push(SrcPath {
                            blocks: bl,
                            arms: ar2,
                            end: PathEnd::Exit,
                            decisions: Vec::new(),
                            barrier_rows: Vec::new(),
                            derive: Vec::new(),
                            stops: Vec::new(),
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
                                stops: Vec::new(),
                            });
                        }
                    } else if !bl.contains(&t) {
                        work.push((t, bl, ar2));
                    }
                }
            }
        }
    }
    // A stutter: the target reaches the cut of the start block itself with no SSA step (the
    // entry's prologue into block 0's label).
    if want == Some(s) {
        out.push(SrcPath {
            blocks: Vec::new(),
            arms: Vec::new(),
            end: PathEnd::Block(s),
            decisions: Vec::new(),
            barrier_rows: Vec::new(),
            derive: Vec::new(),
            stops: Vec::new(),
        });
    }
    // A term `+` / `-` is decided by the path's branches or done by the runtime's slow path: one
    // variant per choice whose barriers are the target path's.
    let mut all = Vec::new();
    for p in out {
        let n = p.blocks.iter().zip(&p.arms).map(|(&b, &a)| arith_rows(f, b, a)).sum::<usize>().min(MAX_ARITH_ROWS);
        let has_ta_default = p.blocks.last().zip(p.arms.last()).is_some_and(|(&b, &a)| {
            let blk = &f.blocks[b as usize];
            match &blk.term {
                SsaTerm::Switch { kind: SwitchKind::TupleArity, cases, .. } => {
                    let nfail = blk.instrs.iter().filter(|i| instr_edge(i).is_some()).count() as u32;
                    a.saturating_sub(nfail) as usize == cases.len()
                }
                _ => false,
            }
        });
        let has_ifa = p.blocks.iter().zip(&p.arms).any(|(&b, &a)| has_fun_arity_row(f, b, a));
        let want_dual = want_ops.iter().filter(|o| **o == B_ADD || **o == B_SUB || **o == B_MUL || (has_ifa && **o == 7)).count();
        for slow in 0..1u32 << n {
            if n > 0 && (if has_ifa { slow.count_ones() as usize > want_dual } else { slow.count_ones() as usize != want_dual }) {
                continue;
            }
            let mut q = p.clone();
            let ops = annotate(ar, f, cx.atoms, &mut q, slow, false);
            if n == 0 || ops == want_ops {
                all.push(q);
            }
            if has_ta_default {
                let mut q2 = p.clone();
                let ops2 = annotate(ar, f, cx.atoms, &mut q2, slow, true);
                if n == 0 || ops2 == want_ops {
                    all.push(q2);
                }
            }
        }
    }
    all
}

/// The term `+` / `-` and `IsFunctionArity` rows a src path runs in block `b` when it leaves it by `arm`.
fn arith_rows(f: &SsaFunction, b: u32, arm: u32) -> usize {
    let blk = &f.blocks[b as usize];
    let fr = beamc_core::opt_verify::cut::failure_row(blk, arm);
    let n = if fr == NONE { blk.instrs.len() } else { fr as usize };
    blk.instrs[..n].iter().filter(|i| is_term_arith(f, i) || is_fun_arity_prim(i)).count()
}

fn has_fun_arity_row(f: &SsaFunction, b: u32, arm: u32) -> bool {
    let blk = &f.blocks[b as usize];
    let fr = beamc_core::opt_verify::cut::failure_row(blk, arm);
    let n = if fr == NONE { blk.instrs.len() } else { fr as usize };
    blk.instrs[..n].iter().any(is_fun_arity_prim)
}

fn is_fun_arity_prim(ins: &SsaInstr) -> bool {
    matches!(
        ins,
        SsaInstr::Prim { dsts, op: beamc_core::ssa::PrimOp::IsFunctionArity, args, fail: None }
            if dsts.len() == 1 && args.len() == 2
    )
}

fn is_term_arith(f: &SsaFunction, ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::Add { dst, overflow: None, .. }
        | SsaInstr::Sub { dst, overflow: None, .. }
        | SsaInstr::Mul { dst, overflow: None, .. } => {
            f.val_types[dst.0 as usize] == beamc_core::ssa::ValType::Term
        }
        _ => false,
    }
}

/// The decisions and barrier rows a src path needs (mirrors `certcheck_mach`'s src walk).
/// Bit `i` of `slow`: the path's `i`-th term `+` / `-` is the runtime's. The barrier ops, in order.
fn annotate(ar: &mut Arena, f: &SsaFunction, atoms: &[String], p: &mut SrcPath, slow: u32, not_tuple: bool) -> Vec<u32> {
    let mut bar_ops: Vec<u32> = Vec::new();
    let mut nth = 0u32;
    let mut defop: Vec<(u32, u16)> = Vec::new();
    let mut query_vals: Vec<u32> = Vec::new();
    let mut inline_ifa_vals: Vec<u32> = Vec::new();
    let mut row: u32 = 0;
    for bi in 0..p.blocks.len() {
        let blk = &f.blocks[p.blocks[bi] as usize];
        let arm = p.arms[bi];
        let fr = beamc_core::opt_verify::cut::failure_row(blk, arm);
        let mut left = false;
        for (k, ins) in blk.instrs.iter().enumerate() {
            let mut uses: Vec<ValId> = Vec::new();
            instr_uses(ins, &mut uses);
            let args: Vec<u32> = uses.iter().map(|_| ar.fresh()).collect();
            let s = instr_sym_mach(ar, f, ins, &args);
            let takes = fr != NONE && fr as usize == k;
            let kind = if s.kind == Kind::Raising && is_term_arith(f, ins) {
                nth += 1;
                if nth <= 32 && slow >> (nth - 1) & 1 == 1 { Kind::Raising } else { Kind::Fallible }
            } else if s.kind == Kind::Effect && is_fun_arity_prim(ins) {
                nth += 1;
                if nth <= 32 && slow >> (nth - 1) & 1 == 1 { Kind::Effect } else { Kind::Pure }
            } else {
                s.kind
            };
            match kind {
                Kind::Fallible => {
                    let (rules, op) = match ar.get(s.fails) {
                        Node::Fails(op, _, _) => (rules_of_op(op, true), Some(op)),
                        _ => (Vec::new(), None),
                    };
                    p.decisions.push(rules);
                    // A failing row is only decided by `⊥` (`AX_PRIM` does not derive failure).
                    p.derive.push(DeriveCand {
                        rows: if takes || op.is_none() { Vec::new() } else { derive_rows(op, true) },
                        holds: takes,
                        nbar: p.barrier_rows.len() as u32,
                    });
                }
                Kind::Pure => {
                    if let SsaInstr::Prim { dsts, op: beamc_core::ssa::PrimOp::IsFunctionArity, fail: None, .. } = ins {
                        if dsts.len() == 1 {
                            inline_ifa_vals.push(dsts[0].0);
                        }
                    } else if s.defs.len() == 1 {
                        if let Node::Op(op, _, _) = ar.get(s.defs[0].1) {
                            defop.push((s.defs[0].0 .0, op));
                        }
                    }
                }
                Kind::Effect | Kind::Raising => {
                    if let Some((op, ..)) = barrier_key(ins) {
                        p.barrier_rows.push(row);
                        bar_ops.push(op);
                    }
                    if let SsaInstr::Prim { dsts, op, fail: None, .. } = ins {
                        if dsts.len() == 1 {
                            let (code, _) = beamc_core::encode::prim_key(op);
                            if matches!(
                                beamc_core::mach_verify::linear::table::prim_row(code).map(|r| r.result),
                                Some(beamc_core::mach_verify::linear::table::PrimResult::Query)
                            ) {
                                query_vals.push(dsts[0].0);
                            }
                        }
                    }
                    if matches!(
                        ins,
                        SsaInstr::CallBif { exc: Some(_), .. }
                            | SsaInstr::CallDirect { exc: Some(_), .. }
                            | SsaInstr::CallApply { exc: Some(_), .. }
                            | SsaInstr::Prim { fail: Some(_), .. }
                    ) {
                        // Whether the call raised (checker `exc_decide`): the literal of its own
                        // exception check, and no DERIVE row.
                        p.decisions.push(vec![W_LIT_SAME]);
                        p.derive.push(DeriveCand {
                            rows: Vec::new(),
                            holds: takes,
                            nbar: p.barrier_rows.len() as u32,
                        });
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
        // A tail BIF call, dynamic apply or fun call: its barrier at the terminator's step, then the return.
        let tail_op = match &blk.term {
            SsaTerm::TailCallBif { mod_atom, fun_atom, args } => {
                let m = *mod_atom as usize;
                let fu = *fun_atom as usize;
                let adm = m < atoms.len() && fu < atoms.len()
                    && beamc_core::mach_verify::linear::table::f0_builtin(&atoms[m], &atoms[fu], args.len());
                Some(if adm { B_CALL_BIF } else { B_TAIL_APPLY })
            }
            SsaTerm::TailCallApply { .. } => Some(B_TAIL_APPLY),
            SsaTerm::TailCallFun { .. } => Some(B_TAIL_FUN),
            _ => None,
        };
        if let Some(op) = tail_op {
            p.barrier_rows.push(row);
            bar_ops.push(op);
        }
        if let SsaTerm::Switch { cases, kind, .. } = &blk.term {
            // One decision per key compared, up to the taken one (all keys for the default arm).
            // A tuple-arity switch first decides that the value is a tuple.
            let (rules, op) = match kind {
                SwitchKind::Exact => (vec![W_EXACT_EQ_IMM, W_TYPE_SET], None),
                SwitchKind::TupleArity => (rules_of_op(OP_TEST_ARITY, false), Some(OP_TEST_ARITY)),
            };
            p.stop(bi, None);
            if *kind == SwitchKind::TupleArity {
                let is_tuple = OP_TYPE_TEST + 12;
                p.decisions.push(vec![W_TYPE_SET]);
                p.derive.push(DeriveCand {
                    rows: derive_rows(Some(is_tuple), false),
                    holds: !not_tuple,
                    nbar: p.barrier_rows.len() as u32,
                });
            }
            let nfail = blk.instrs.iter().filter(|i| instr_edge(i).is_some()).count() as u32;
            let a = arm.saturating_sub(nfail) as usize;
            let keys = if *kind == SwitchKind::TupleArity && not_tuple {
                0
            } else if a < cases.len() {
                a + 1
            } else {
                cases.len()
            };
            for j in 0..keys {
                p.stop(bi, Some(j));
                p.decisions.push(rules.clone());
                p.derive.push(DeriveCand {
                    rows: derive_rows(op, false),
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
                let is_q = cv.is_some_and(|v| query_vals.contains(&v));
                let is_ifa_in = cv.is_some_and(|v| inline_ifa_vals.contains(&v));
                p.stop(bi, None);
                p.decisions.push(match op {
                    Some(op) => rules_of_op(op, false),
                    None if is_ifa_in => vec![W_FUN_ARITY],
                    None if is_q => vec![W_PRIM_BOOL],
                    None => vec![W_I64_CMP, W_TERM_ORDER, W_EXACT_EQ_IMM, W_TYPE_SET, W_PRIM_BOOL, W_FUN_ARITY],
                });
                // Branch: edge 0 iff `cond` (`src_term` sees the arm past the failure arms).
                let nfail = blk.instrs.iter().filter(|i| instr_edge(i).is_some()).count() as u32;
                p.derive.push(DeriveCand {
                    rows: if is_q || is_ifa_in { Vec::new() } else { derive_rows(op, false) },
                    holds: arm.checked_sub(nfail) == Some(0),
                    nbar: p.barrier_rows.len() as u32,
                });
            }
        }
        row += 1;
    }
    bar_ops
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
                    // The leaf itself is alive (WORD-ALIVE): the oracle only proposes, the
                    // checker's own `alive` decides.
                    &[v],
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

/// The SSA block each cut starts, checked against the function: one block per cut label and
/// every block inside the function. Cut ids are not block indices (`segprod` gives block 0's
/// label after the prologue its own cut id), so everything per cut is indexed by these blocks.
/// A producer output that breaks this is an `Err` (no certificate), never a panic.
fn cut_start_blocks(cut_labels: &[u32], cut_blocks: &[u32], nb: usize) -> R<Vec<u32>> {
    if cut_blocks.len() != cut_labels.len() {
        return Err("cut-blocks-len".into());
    }
    if cut_blocks.iter().any(|&b| (b as usize) >= nb) {
        return Err("cut-block-out-of-range".into());
    }
    Ok(cut_blocks.to_vec())
}

/// The block labels below `nb` bound in `mf`, each with its op, ascending; block 0's is left out (the
/// producer always cuts there).
fn bound_labels(mf: &PhysMachFunction, nb: usize) -> Vec<(u32, usize)> {
    let mut at: Vec<(u32, usize)> = mf
        .ops
        .iter()
        .enumerate()
        .filter_map(|(i, o)| match o {
            MachOp::Label(l) if *l != 0 && (*l as usize) < nb => Some((*l, i)),
            _ => None,
        })
        .collect();
    at.sort_unstable();
    at
}

/// The entry's cut, one at each of `labels`, and block 0's label (`segprod::produce`'s fresh id) if
/// it is bound: the list the producer is asked for.
fn cut_list(mf: &PhysMachFunction, nb: usize, labels: impl Iterator<Item = u32>) -> Vec<(u32, u32)> {
    let mut cuts = vec![(0, 0)];
    cuts.extend(labels.map(|l| (l, l)));
    if mf.ops.iter().any(|o| matches!(o, MachOp::Label(0))) {
        cuts.push((mf.num_labels.max(nb as u32), 0));
    }
    cuts
}

/// A cut at every bound block label.
fn every_label(mf: &PhysMachFunction, nb: usize) -> Vec<(u32, u32)> {
    cut_list(mf, nb, bound_labels(mf, nb).iter().map(|l| l.0))
}

/// `every_label` without the labels that have one way in (one jump, or the op before) and no jump
/// back to them. Code is walked once still, as such a label is on the paths of one cut only.
fn joins_only(mf: &PhysMachFunction, nb: usize) -> Vec<(u32, u32)> {
    let mut jumps: Vec<(usize, bool)> = vec![(0, false); nb];
    let labels = bound_labels(mf, nb);
    for (i, o) in mf.ops.iter().enumerate() {
        if let MachOp::Jmp { label } | MachOp::Jcc { label, .. } = o {
            if let Ok(k) = labels.binary_search_by_key(label, |l| l.0) {
                let j = &mut jumps[*label as usize];
                j.0 += 1;
                j.1 |= i > labels[k].1;
            }
        }
    }
    let falls = |at: usize| at > 0 && !matches!(mf.ops[at - 1], MachOp::Jmp { .. } | MachOp::Ret | MachOp::Trap | MachOp::TailJmpFunc { .. } | MachOp::TailJmpInd { .. });
    let joins = labels.iter().filter(|(l, at)| {
        let (n, back) = jumps[*l as usize];
        *at == 0 || back || n + usize::from(falls(*at)) != 1
    });
    cut_list(mf, nb, joins.map(|l| l.0))
}

/// The certificate for function `fi` of `low` (`cert_with_cuts`): with a cut at every block label,
/// else only where paths join, else at the entry only on `nomatch:cut` or `check_mach:DECIDE`
/// (acyclic functions where join labels were tail-merged or folded, or a peephole guard was folded
/// across a cut boundary). The first refusal is the one given.
pub fn cert_for(low: &LowProgram, fi: usize, mf: &PhysMachFunction, sigs: &[(u32, u32)], vals: &[beamc_core::witness::ValFact]) -> R<Cert> {
    let nb = low.functions[fi].ssa.blocks.len();
    let all = every_label(mf, nb);
    cert_with_cuts(low, fi, mf, &all, sigs, vals, MAX_TGT_PATHS).or_else(|why| {
        let few = joins_only(mf, nb);
        let r2 = if few == all {
            Err(why.clone())
        } else {
            cert_with_cuts(low, fi, mf, &few, sigs, vals, MAX_TGT_PATHS)
        };
        r2.or_else(|why2| {
            if why2 != "nomatch:cut" && why != "nomatch:cut" && why2 != "check_mach:DECIDE" && why != "check_mach:DECIDE" {
                return Err(why);
            }
            let entry = cut_list(mf, nb, std::iter::empty());
            if entry == all || entry == few {
                return Err(why);
            }
            cert_with_cuts(low, fi, mf, &entry, sigs, vals, ENTRY_MAX_TGT_PATHS).map_err(|_| why)
        })
    })
}

/// The certificate with cuts `want` for function `fi` of `low`, whose selected code is `mf`: `Ok(cert)` when
/// `check_mach` accepts it on the segments `segprod::produce` makes of `mf` (the segments core
/// rebuilds itself, `beamc_core::cut_check`); `Err(reason)` otherwise (no certificate is emitted;
/// core then refuses the function, fail closed). `sigs`: `(nparams, nrets)` of every function of
/// the selected program.
fn cert_with_cuts(low: &LowProgram, fi: usize, mf: &PhysMachFunction, want: &[(u32, u32)], sigs: &[(u32, u32)], vals: &[beamc_core::witness::ValFact], max_tgt_paths: usize) -> R<Cert> {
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
    let out = beamc_core::mach_verify::segprod::produce(&mut ar, mf, Target::LinuxX86_64, nb, want, sigs, &low.atom_table)
        .map_err(|c| String::from(beamc_core::mach_verify::segprod::err_name(c)))?;
    let cut_labels = out.cut_labels;
    if !want.iter().map(|c| c.0).eq(cut_labels.iter().copied()) {
        return Err("cut-list".into());
    }
    // The SSA block each cut starts (the entry and block 0's label after the prologue both
    // start block 0).
    let cut_blocks = cut_start_blocks(&cut_labels, &out.cut_blocks, nb)?;
    for &b in &cut_blocks {
        is_cut_block[b as usize] = true;
    }
    let block_of_cut = |c: u32| -> Option<u32> { cut_labels.iter().position(|&x| x == c).map(|i| cut_blocks[i]) };
    let mut segs = out.segs;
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
    let abi = beamc_core::certcheck_mach::cut_abi_lits(Target::LinuxX86_64, &low.atom_table, mf.frame_size, np, mf.saved_csr_mask, beamc_core::certcheck_mach::collect_lit_tuples(&low.literals));
    let mut contracts = Vec::new();
    let mut arg_locs = Vec::new();
    for i in 0..f.blocks[0].params.len() {
        arg_locs.push(arg_loc(&ri, i)?);
    }
    for (ci, &l) in cut_labels.iter().enumerate() {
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
            for &v in &live[cut_blocks[ci] as usize] {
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
    let tps_all: Vec<Vec<TgtPath>> = segs.iter().map(|s| tgt_paths(s, max_tgt_paths)).collect::<R<Vec<_>>>()?;
    let root = same_value_roots(f, &cx_cut_blocks(f, &cut_blocks));
    let base: Vec<Vec<(MachLoc, LocMeaning)>> =
        contracts.iter().map(|c| c.mach_locs.clone()).collect();
    let walk_abi = beamc_core::certcheck_mach::cut_abi_lits(Target::LinuxX86_64, &low.atom_table, mf.frame_size, f.blocks[0].params.len(), mf.saved_csr_mask, beamc_core::certcheck_mach::collect_lit_tuples(&low.literals));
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
        // Per cut: true when an incoming path into this cut stopped early in `walk_end`, so
        // `seen[ti]` did not intersect every incoming path and must not add non-base `Val` copies.
        let mut seen_incomplete: Vec<bool> = vec![false; cut_labels.len()];
        for (ci, _) in cut_labels.iter().enumerate() {
            for tp in &tps_all[ci] {
                let (end, st) = match walk_end(&mut ar, &segs[ci], &contracts[ci], tp, f, &walk_abi) {
                    Some(x) => x,
                    None => {
                        if let Some((_, SegEnd::Edge { block, .. })) =
                            segs[ci].ends.iter().find(|e| e.0 == tp.end)
                        {
                            if let Some(ti) = cut_labels.iter().position(|&c| c == *block) {
                                seen_incomplete[ti] = true;
                            }
                        }
                        continue;
                    }
                };
                let t = match end {
                    SegEnd::Edge { block, .. } => block,
                    _ => continue,
                };
                let ti = match cut_labels.iter().position(|&c| c == t) {
                    Some(i) => i,
                    None => continue,
                };
                // Values of the start contract that are live into `t`'s block and not its
                // parameters.
                let tb = cut_blocks[ti] as usize;
                let tparams: Vec<u32> = f.blocks[tb].params.iter().map(|p| p.0).collect();
                let mut here: Vec<(u32, Vec<MachLoc>)> = Vec::new();
                for &tu in &live[tb] {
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
                            &[vu],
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
            if let Some(sv) = sv.filter(|_| !seen_incomplete[ti]) {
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
    let abi = beamc_core::certcheck_mach::cut_abi_lits(Target::LinuxX86_64, &low.atom_table, mf.frame_size, np, mf.saved_csr_mask, beamc_core::certcheck_mach::collect_lit_tuples(&low.literals));
    let cuts: Vec<(u32, u32)> = cut_labels.iter().copied().zip(cut_blocks.iter().copied()).collect();
    let inv: Vec<CutInv> = cuts
        .iter()
        .map(|_| CutInv {
            eqs: Vec::new(),
            facts: Vec::new(),
        })
        .collect();
    // The entry ranks above every other cut: its segment may end at block 0's label after the
    // prologue with no SSA step (a stutter), which the rank rule allows only downwards.
    let cut_rank: Vec<u32> = cut_labels.iter().map(|&l| if l == 0 { 1 } else { 0 }).collect();
    let cx = SrcCtx { f, is_cut_block, atoms: &low.atom_table };
    let mut all_pc = Vec::new();
    let mut all_px = Vec::new();
    // Failed target paths: (through an exception check's taken arm, code or `None` = no SSA path).
    let mut failures: Vec<(bool, Option<u8>, bool)> = Vec::new();
    for (ci, &l) in cut_labels.iter().enumerate() {
        // Start each target path at the last matching candidate for the same target cut:
        // O(1) retries on both many-to-one (1 try) and 1-to-1 switch dispatches (2 tries).
        let mut cand_hints: std::collections::HashMap<Option<u32>, usize> = std::collections::HashMap::new();
        for tp in &tps_all[ci] {
            let want = match segs[ci].ends.iter().find(|e| e.0 == tp.end).map(|e| &e.1) {
                Some(SegEnd::Edge { block, .. }) => match block_of_cut(*block) {
                    Some(b) => Some(b),
                    None => return Err("edge-to-unknown-cut".into()),
                },
                Some(_) => None,
                None => return Err("end-not-listed".into()),
            };
            // Barrier steps on this path, in order, each with the index of the first literal after it.
            let barriers: Vec<(u32, usize)> = {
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
                        // A target-only boundary (the term compare's call) pairs with no source row.
                        StepKind::Barrier { op, .. } => {
                            if !barrier_is_boundary(*op) {
                                out.push((s, c));
                            }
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
            let ops: Vec<u32> = barriers
                .iter()
                .filter_map(|b| match &segs[ci].steps[b.0 as usize].kind {
                    StepKind::Barrier { op, .. } => Some(*op),
                    _ => None,
                })
                .collect();
            let cands = src_paths(&mut ar, &cx, cut_blocks[ci], want, &ops);
            if cands.is_empty() {
                failures.push((exc_path, None, want.is_some()));
                continue;
            }
            // The code of the first candidate whose decisions all hold, else `CC_DECIDE`.
            let mut first_code: Option<u8> = None;
            let mut found: Option<(PathCert, PathExt)> = None;
            let premises: Vec<WordPremise> = tp
                .lits
                .iter()
                .map(|&(s, pol)| WordPremise::TgtLit { step: s, polarity: pol })
                .collect();
            // The near options of every candidate first, so that a wrong candidate does not use up the
            // tries before the right one; then all options, with one budget for the target path.
            let mut open = vec![true; cands.len()];
            let hint = cand_hints.get(&want).copied().unwrap_or(0) % cands.len();
            let mut far_tries = 0usize;
            'pass: for far in [false, true] {
                for off in 0..cands.len() {
                    let cand_i = (hint + off) % cands.len();
                    let sp = &cands[cand_i];
                    let open = &mut open[cand_i];
                    if !*open || far_tries > MAX_TRIES {
                        continue;
                    }
                    if ar.overflow || ar.nodes.len() > ARENA_RESET_NODES {
                        ar = Arena::new();
                        segs = beamc_core::mach_verify::segprod::produce(&mut ar, mf, Target::LinuxX86_64, nb, &cuts, sigs, &low.atom_table)
                            .map_err(|c| String::from(beamc_core::mach_verify::segprod::err_name(c)))?
                            .segs;
                    }
                    let pairs: Vec<(u32, u32)> = barriers.iter().map(|b| b.0).zip(sp.barrier_rows.iter().copied()).collect();
                    let pc = PathCert {
                        g_blocks: vec![l],
                        g_arms: tp.arms.clone(),
                        f_blocks: sp.blocks.clone(),
                        f_arms: sp.arms.clone(),
                        end: sp.end.clone(),
                    };
                    let mut cert = Cert {
                        cut: CutCert { cuts: cuts.clone(), paths: vec![pc], inv: inv.clone(), pure: Vec::new() },
                        contracts: contracts.clone(),
                        paths: vec![PathExt {
                            pairs,
                            decisions: Vec::new(),
                            tgt_decisions: Vec::new(),
                            infeasible_fact: NONE,
                            word_premises: premises.clone(),
                            derive_steps: Vec::new(),
                        }],
                        cut_rank: cut_rank.clone(),
                    };
                    let search = Search { f, vals, segs: &segs, abi: &abi, tp, barriers: &barriers, sp };
                    let mut near_tries = 0usize;
                    let code = {
                        let c = search.settle(&mut ar, far, if far { &mut far_tries } else { &mut near_tries }, &mut cert);
                        if ar.overflow && c == beamc_core::opt_verify::REJECT_SIZE {
                            ar = Arena::new();
                            segs = beamc_core::mach_verify::segprod::produce(&mut ar, mf, Target::LinuxX86_64, nb, &cuts, sigs, &low.atom_table)
                                .map_err(|c| String::from(beamc_core::mach_verify::segprod::err_name(c)))?
                                .segs;
                            let search2 = Search { f, vals, segs: &segs, abi: &abi, tp, barriers: &barriers, sp };
                            search2.settle(&mut ar, far, if far { &mut far_tries } else { &mut near_tries }, &mut cert)
                        } else {
                            c
                        }
                    };
                    if code == VALID {
                        cand_hints.insert(want, cand_i);
                        found = Some((cert.cut.paths.remove(0), cert.paths.remove(0)));
                        break 'pass;
                    }
                    if code != CC_DECIDE {
                        // Its decisions all hold: other ones do not help.
                        *open = false;
                        first_code = first_code.or(Some(code));
                    }
                }
            }
            match found {
                Some((pc, px)) => {
                    all_pc.push(pc);
                    all_px.push(px);
                }
                None => {
                    let code = first_code.unwrap_or(CC_DECIDE);
                    // A non-exception path failure with a checker code always wins the final error.
                    if !exc_path {
                        return Err(format!("check_mach:{}", code_name(code)));
                    }
                    failures.push((exc_path, Some(code), false));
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
    let again = beamc_core::mach_verify::segprod::produce(&mut fresh, mf, Target::LinuxX86_64, nb, want, sigs, &low.atom_table)
        .map_err(|c| String::from(beamc_core::mach_verify::segprod::err_name(c)))?;
    let code = check_mach(&mut fresh, f, vals, &again.segs, &cert, &abi);
    if code == VALID {
        Ok(cert)
    } else {
        Err(format!("check_mach:{}", code_name(code)))
    }
}

/// The decisions tried for decision `di` of `sp`, with each the literal to go on from: the word
/// rules on the `NEAR_LITS` target literals from `from` on (the target mostly tests in the source's
/// order), then the derivations, then (`far`) the word rules on the other literals.
#[allow(clippy::too_many_arguments)]
fn options(tp: &TgtPath, barriers: &[(u32, usize)], sp: &SrcPath, di: usize, from: usize, far: bool, dsteps: &mut Vec<Step>) -> Vec<(Decision, usize)> {
    let rules = &sp.decisions[di];
    let dc = &sp.derive[di];
    let n = tp.lits.len();
    let konst = (Decision::Const, from);
    if rules[..] == [W_LIT_SAME] {
        // The call's check is the first literal after its barrier: nothing to search.
        let bar = barriers.get(dc.nbar as usize - 1);
        return vec![match bar.and_then(|b| tp.lits.get(b.1).map(|l| (l.0, b.1))) {
            Some((step, li)) => (Decision::FromTgtWord { step, rule: W_LIT_SAME, first: 0, count: 0 }, li + 1),
            None => konst,
        }];
    }
    let words = |ks: std::ops::Range<usize>, out: &mut Vec<(Decision, usize)>| {
        for &rule in rules {
            for li in ks.clone().map(|k| (from + k) % n) {
                // Premises: the literals of the decision's epoch only (NODE-ID 4).
                let (first, count) = epoch_run(&tp.lit_eps, li);
                // `W_TYPE_SET` reads the premises and its literal as one set: one try per epoch.
                let step = if rule == W_TYPE_SET { tp.lits[first as usize].0 } else { tp.lits[li].0 };
                let d = Decision::FromTgtWord { step, rule, first, count };
                if !out.iter().any(|o| o.0 == d) {
                    out.push((d, li + 1));
                }
            }
        }
    };
    let near = n.min(NEAR_LITS);
    let mut out = Vec::new();
    words(0..near, &mut out);
    if out.is_empty() {
        out.push(konst);
    }
    // The conclusion rows on the goal over the fact set of an epoch with literals (nearest to the
    // decision's barrier count first, at most `MAX_DERIVE_EPOCHS`), then `⊥` alone.
    let mut eps: Vec<(u32, u32)> = Vec::new(); // (epoch, a literal step of it)
    for (li, &e) in tp.lit_eps.iter().enumerate() {
        if eps.last().is_none_or(|x| x.0 != e) {
            eps.push((e, tp.lits[li].0));
        }
    }
    eps.sort_by_key(|x| (x.0 as i64 - dc.nbar as i64).abs());
    eps.truncate(MAX_DERIVE_EPOCHS);
    for &(_, step) in &eps {
        for &r in &dc.rows {
            let first = derive_triple(dsteps, r, dc.holds);
            out.push((Decision::Derive { step, first, count: 3 }, from));
        }
    }
    if let Some(&(_, step)) = eps.first() {
        let first = derive_triple(dsteps, AX_SEED, false);
        out.push((Decision::Derive { step, first, count: 2 }, from));
    }
    if far {
        words(near..n, &mut out);
    }
    out
}

/// One target path against one source path.
struct Search<'a> {
    f: &'a SsaFunction,
    vals: &'a [beamc_core::witness::ValFact],
    segs: &'a [Segment],
    abi: &'a beamc_core::certcheck_mach::Abi,
    tp: &'a TgtPath,
    barriers: &'a [(u32, usize)],
    sp: &'a SrcPath,
}

impl Search<'_> {
    /// The checker's code for `cert` with `ds` as its path's first decisions, the path cut off at
    /// stop `g` (past the stops: the whole path). `cut_f` is a copy of `f` to cut switches in.
    fn probe(&self, ar: &mut Arena, cut_f: &mut Option<SsaFunction>, cert: &mut Cert, g: usize, ds: &[(Decision, usize)], dsteps: &[Step]) -> u8 {
        let px = &mut cert.paths[0];
        px.decisions = ds.iter().map(|d| d.0).collect();
        let derived = px.decisions.iter().any(|d| matches!(d, Decision::Derive { .. }));
        px.derive_steps = if derived { dsteps.to_vec() } else { Vec::new() };
        let Some(s) = self.sp.stops.get(g) else {
            return check_mach_listed(ar, self.f, self.vals, self.segs, cert, self.abi);
        };
        let blk = &self.f.blocks[self.sp.blocks[s.at] as usize];
        let code = if let (Some(k), SsaTerm::Switch { cases, .. }) = (s.keys, &blk.term) {
            let nfail = blk.instrs.iter().filter(|i| instr_edge(i).is_some()).count();
            cert.cut.paths[0].f_arms[s.at] = (nfail + k) as u32;
            let h = cut_f.get_or_insert_with(|| self.f.clone());
            let b = self.sp.blocks[s.at] as usize;
            if let SsaTerm::Switch { cases: hc, default, .. } = &mut h.blocks[b].term {
                *hc = cases[..k].to_vec();
                *default = BlockId(NONE);
            }
            let code = check_mach_listed(ar, h, self.vals, self.segs, cert, self.abi);
            h.blocks[b].term = blk.term.clone();
            code
        } else {
            cert.cut.paths[0].f_arms[s.at] = NO_ARM;
            check_mach_listed(ar, self.f, self.vals, self.segs, cert, self.abi)
        };
        cert.cut.paths[0].f_arms[s.at] = self.sp.arms[s.at];
        code
    }

    /// Fill in the decisions of `cert`'s one path; the checker's code for the result. The
    /// decisions up to a stop hold iff the path cut off there is refused with another code than
    /// `CC_DECIDE`, and those after the last stop iff the whole path is. So: guess every decision
    /// left, find the first group (the decisions between two stops) that does not hold by
    /// bisection, try the other options of that group only, and go on after it.
    fn settle(&self, ar: &mut Arena, far: bool, tries: &mut usize, cert: &mut Cert) -> u8 {
        let mut cut_f: Option<SsaFunction> = None;
        let mut dsteps: Vec<Step> = Vec::new();
        let last = self.sp.stops.len();
        let end = |g: usize| self.sp.stops.get(g).map_or(self.sp.decisions.len(), |s| s.end);
        let mut ds: Vec<(Decision, usize)> = Vec::new();
        let mut done = 0usize; // the groups before this one hold
        loop {
            let settled = ds.len();
            while ds.len() < self.sp.decisions.len() {
                let from = ds.last().map_or(0, |d| d.1);
                let o = options(self.tp, self.barriers, self.sp, ds.len(), from, false, &mut Vec::new());
                // The first option is a literal, or `Const` where there is none: never a derivation.
                ds.push(o[0]);
            }
            *tries += 1;
            let code = self.probe(ar, &mut cut_f, cert, last, &ds, &dsteps);
            if code != CC_DECIDE {
                return code;
            }
            // The first group that does not hold is in `lo..=hi`.
            let (mut lo, mut hi) = (done, last);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                *tries += 1;
                if self.probe(ar, &mut cut_f, cert, mid, &ds[..end(mid)], &dsteps) == CC_DECIDE {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            let first = if lo == done { settled } else { end(lo - 1) };
            ds.truncate(first);
            let from = ds.last().map_or(0, |d| d.1);
            let opts: Vec<Vec<(Decision, usize)>> = (first..end(lo)).map(|di| options(self.tp, self.barriers, self.sp, di, from, far, &mut dsteps)).collect();
            let mut idx = vec![0usize; opts.len()];
            // The first options of a group of one decision are the guess that failed. Those of a
            // longer group are not: the guess looked for each decision after the one before it.
            let mut guessed = opts.len() < 2;
            loop {
                // Next assignment of the group's decisions.
                if guessed {
                    let Some(i) = (0..idx.len()).find(|&i| idx[i] + 1 < opts[i].len()) else {
                        return CC_DECIDE;
                    };
                    idx[..i].fill(0);
                    idx[i] += 1;
                }
                guessed = true;
                *tries += 1;
                if *tries > MAX_TRIES {
                    return CC_DECIDE;
                }
                ds.truncate(first);
                ds.extend(idx.iter().zip(&opts).map(|(&k, o)| o[k]));
                let code = self.probe(ar, &mut cut_f, cert, lo, &ds, &dsteps);
                if code != CC_DECIDE {
                    if lo == last {
                        return code;
                    }
                    break;
                }
            }
            done = lo + 1;
        }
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
mod cut_start_blocks_tests {
    use super::cut_start_blocks;

    /// hello88's shape: a cut id (19) past the block count (7) names block 3; everything per
    /// cut must use block 3, not 19.
    #[test]
    fn cut_ids_are_not_block_indices() {
        assert_eq!(cut_start_blocks(&[0, 19], &[0, 3], 7).unwrap(), vec![0, 3]);
    }

    #[test]
    fn block_out_of_range_is_an_error_not_a_panic() {
        assert!(cut_start_blocks(&[0, 19], &[0, 19], 7).is_err());
    }

    #[test]
    fn one_block_per_cut() {
        assert!(cut_start_blocks(&[0, 19], &[0], 7).is_err());
    }
}
