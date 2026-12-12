//! The symbolic part of the cut-point validator (R2; LV cutsim v0.2 §2, G1 with `EqRel`):
//! every path of a structurally valid `CutCert` (`cut::check_structure`) is run symbolically on
//! both sides, `g` along its blocks and `f` along its walk, and the path is accepted when `f`'s
//! run simulates `g`'s:
//!
//! * **Start state.** At the start cut `(gc, fc)` every value of `f` read before the walk
//!   defines it is `Node::Val(u)` (its value in `f`'s state at the cut), or its constant when
//!   `f` defines it by a constant instruction. A `g` value read before the path defines it is
//!   its constant when `g` defines it by a constant instruction, otherwise `⟦e⟧` of its
//!   `inv.eqs` entry `e` over `f`'s start state, otherwise `f`'s value of the same id.
//! * **Floating rows** (`instr_sym` `Pure`, and `Fallible` with an exit edge) define their
//!   symbols on their own side; they are never paired (allocation and pure computation are
//!   unobservable). A `g` path records, as *literals*, the outcome of every decision it takes:
//!   `(fails, true/false)` for its fallible rows, `(cond, arm == then)` for a `Branch`, the
//!   scrutinee, keys and arm of a `Switch`.
//! * **Decisions of `f`** must follow from the `g` path: every `f` branch arm, fallible
//!   outcome and switch arm of the walk is either decided by a `Bool` constant or is one of the
//!   `g` path's literals (same node, same polarity; for a switch, same scrutinee node, same
//!   kind and keys, same arm), or the `g` literal of the complementary term comparison of the
//!   same operands with the opposite polarity (`negated_cmp`, canon_cmps). So on every
//!   execution taking the `g` path, `f` takes the walk.
//! * **Barriers** (every other row except the markers `Line` / `RedsCheck` / `HeapCheck`,
//!   which are stutters on both sides) are paired in order: same shape modulo block ids and
//!   value ids (`shape::same_instr_shape` on edge-erased copies), equal operand symbols, the
//!   same outcome (both take their exception / failure edge, or neither); the values they
//!   define get one fresh symbol per position, shared by both sides. Both sides run the same
//!   number of barriers.
//! * **End.** `PathEnd::Exit`: both last blocks end in exit terminators of the same shape whose
//!   operand symbols are equal. `PathEnd::Block` / `SelfTail`: the end edges bind the target
//!   blocks' parameters (`SelfTail`: `f`'s self tail call binds `f` block 0's), then every
//!   non-constant value live into the `g` end cut has the symbol its invariant entry (or the
//!   same id) denotes over `f`'s end state.
//! * **Entry.** At the entry cut `(0, 0)` the invariant maps `g`'s parameters to `f`'s
//!   positionally (both are the function's arguments).
//! * **Availability** (checked once per cut, statically): every `f` value an invariant entry
//!   refers to, and the `f` value of every unlisted live `g` value, is defined at the start of
//!   the cut's `f` block on every path (a parameter of that block, a constant, or its
//!   definition dominates the block in the segment graph, `verify::avail_at_entry`), with the
//!   same value type as the `g` value for `Val` / `Const` / unlisted entries.
//!
//! `ValExpr` (R2 + R4): `Val`, `Const`, `Pure`; `UnboxI64(u)` (`g` value `I64`, `f` value
//! `Term` with a fixnum-range `SmallInt` fact at the cut), `BoxI64(u)` (`Term` of an `I64`),
//! `TupleField(u, k)` (element `k`, 0-based as `TupleGet`, of `u` with a `Tuple` fact of
//! arity `> k`), `UnboxF64(u)` (`F64` of `u` with a `Float` fact), `BoxF64(u)`, denoted by the
//! `instr_sym` operation of the same name; `MatchCtx(v)` is `Op(OP_BS_START, v)` (`bs_start`).
//! `PathEnd::Infeasible`: the failing row's source symbol is `f` value `u` at the start cut,
//! with a fixnum `SmallInt` (`UnboxI64`) or `Float` (`FloatUnbox`) fact there.
//!
//! A `g` path is acyclic (every reachable cycle of `g` passes through a cut), so `g`'s
//! environment is single-assignment along it; an `f` walk may repeat blocks (unroll), and a
//! later definition replaces the earlier one in `f`'s environment, as in `f`'s execution.

#![allow(
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::slow_vector_initialization,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::ptr_arg,
    clippy::if_same_then_else
)]

use super::cut::{block_edges, failure_row, find_cut, is_exit, CutCert, Leaf, PathCert, PathEnd, ValExpr, REJECT_INFEASIBLE};
use super::shape::{same_instr_shape, same_term_shape};
use super::{REJECT_SIZE, VALID};
use crate::ssa::verify::{avail_at_entry, avail_info, instr_defs, instr_edge, instr_uses, term_uses, AvailInfo};
use crate::ssa::{BlockId, PrimOp, SsaFunction, SsaInstr, SsaTerm, SwitchKey, SwitchKind, ValId};
use crate::ssa_sym::ssa::{instr_sym, InstrSym, Kind, OP_ADD_I64, OP_ADD_I64_WRAP, OP_BS_START, OP_CONS_HEAD, OP_CONS_TAIL, OP_EQ_I64, OP_IS_TAGGED_TUPLE, OP_LT_I64, OP_MUL_I64, OP_MUL_I64_WRAP, OP_SUB_I64, OP_SUB_I64_WRAP, OP_TEST_ARITY, OP_TYPE_TEST, OP_BOX_I64, OP_BS_ENSURE_AT_LEAST, OP_BS_ENSURE_EXACTLY, OP_BS_GET_POSITION, OP_BS_TEST_TAIL, OP_BS_TEST_UNIT, OP_LIST, OP_CMP, OP_FLOAT_BOX, OP_FLOAT_UNBOX, OP_TUPLE_GET, OP_UNBOX_I64};
use crate::opt::facts::{FIX_MAX, FIX_MIN};
use crate::ssa::ValType;
use crate::witness::ValFact;
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;

/// A live `g` value or an invariant entry refers to an `f` value not available at the cut's
/// `f` block (or of another type).
pub const REJECT_AVAIL: u8 = 18;
/// An invariant entry uses a `ValExpr` R2 does not denote, or a `Const` of a non-constant.
pub const REJECT_EXPR: u8 = 19;
/// The barriers of the two sides differ (count, shape, operands or outcome).
pub const REJECT_SYNC: u8 = 20;
/// A decision of the `f` walk does not follow from the `g` path.
pub const REJECT_DECIDE: u8 = 21;
/// The relation at the end of a path fails (end cut invariant, or exit terminators).
pub const REJECT_END: u8 = 22;
/// The entry cut's invariant does not map `g`'s parameters to `f`'s.
pub const REJECT_ENTRY: u8 = 23;
/// A row's operand has no symbol (an undefined value: `verify_code` rules this out).
pub const REJECT_UNDEF: u8 = 24;

/// Arena size after which the arena is cleared between two paths.
const ARENA_SOFT_LIMIT: usize = 1 << 16;

/// A side's symbolic environment.
struct Env {
    /// `ValId → Sym` for values defined (or looked up) on the current path, `NONE` otherwise.
    env: Vec<u32>,
    touched: Vec<u32>,
    /// `(block, row)` of the constant instruction defining a value, `(NONE, NONE)` otherwise.
    konst: Vec<(u32, u32)>,
    /// SSA copies: for a parameter `p` of a block whose only incoming edge (over every edge kind)
    /// is a `Jump` passing `a`, `copy[p] = a` (`p = a` wherever `p` is defined); `NONE` otherwise.
    copy: Vec<u32>,
}

fn env_new(fun: &SsaFunction) -> Env {
    let n = fun.val_types.len();
    let mut konst: Vec<(u32, u32)> = Vec::new();
    konst.resize(n, (NONE, NONE));
    let mut b = 0;
    while b < fun.blocks.len() {
        let mut k = 0;
        while k < fun.blocks[b].instrs.len() {
            let ins = &fun.blocks[b].instrs[k];
            if super::is_const(ins) {
                let mut d: Vec<ValId> = Vec::new();
                instr_defs(ins, &mut d);
                if d.len() == 1 && (d[0].0 as usize) < n {
                    konst[d[0].0 as usize] = (b as u32, k as u32);
                }
            }
            k += 1;
        }
        b += 1;
    }
    let mut env: Vec<u32> = Vec::new();
    env.resize(n, NONE);
    let copy = copies(fun, n);
    Env { env, touched: Vec::new(), konst, copy }
}

/// `Env::copy` of `fun` (`n` values).
fn copies(fun: &SsaFunction, n: usize) -> Vec<u32> {
    let nb = fun.blocks.len();
    let mut ins: Vec<u32> = Vec::new();
    ins.resize(nb, 0);
    // The one `Jump` into each block, if any: (source block).
    let mut via: Vec<u32> = Vec::new();
    via.resize(nb, NONE);
    let mut b = 0;
    while b < nb {
        let ts = block_edges(&fun.blocks[b]);
        let mut k = 0;
        while k < ts.len() {
            let t = ts[k] as usize;
            if t < nb {
                ins[t] += 1;
            }
            k += 1;
        }
        if let SsaTerm::Jump { target, .. } = &fun.blocks[b].term {
            if (target.0 as usize) < nb {
                via[target.0 as usize] = b as u32;
            }
        }
        b += 1;
    }
    let mut copy: Vec<u32> = Vec::new();
    copy.resize(n, NONE);
    let mut t = 0;
    while t < nb {
        if t != 0 && ins[t] == 1 && via[t] != NONE {
            if let SsaTerm::Jump { args, .. } = &fun.blocks[via[t] as usize].term {
                let ps = &fun.blocks[t].params;
                if args.len() == ps.len() {
                    let mut k = 0;
                    while k < ps.len() {
                        if (ps[k].0 as usize) < n && args[k].0 != ps[k].0 {
                            copy[ps[k].0 as usize] = args[k].0;
                        }
                        k += 1;
                    }
                }
            }
        }
        t += 1;
    }
    copy
}

/// The root of `u`'s copy chain (`Env::copy`) among values not set on the current path: a value
/// the path has (re)defined ends the chain before it, since the copy holds for the value as of
/// the path's start. At most `copy.len()` steps, so a cycle among unreachable blocks stops.
fn copy_root(s: &Env, u: u32) -> u32 {
    let mut v = u;
    let mut steps = 0;
    let mut go = (v as usize) < s.env.len() && s.env[v as usize] == NONE;
    while go && steps < s.copy.len() {
        let n = s.copy[v as usize];
        if n != NONE && (n as usize) < s.env.len() && s.env[n as usize] == NONE {
            v = n;
            steps += 1;
        } else {
            go = false;
        }
    }
    v
}

fn env_set(s: &mut Env, v: u32, sym: u32) {
    let i = v as usize;
    if i < s.env.len() {
        if s.env[i] == NONE {
            s.touched.push(v);
        }
        s.env[i] = sym;
    }
}

fn env_reset(s: &mut Env) {
    let mut i = 0;
    while i < s.touched.len() {
        s.env[s.touched[i] as usize] = NONE;
        i += 1;
    }
    s.touched = Vec::new();
}

fn is_konst(s: &Env, v: u32) -> bool {
    (v as usize) < s.konst.len() && s.konst[v as usize].0 != NONE
}

fn konst_sym(ar: &mut Arena, fun: &SsaFunction, s: &Env, v: u32) -> u32 {
    let (b, k) = s.konst[v as usize];
    super::const_sym(ar, fun, &fun.blocks[b as usize].instrs[k as usize])
}

/// `f`'s symbol of `u` at the current point of the walk (a value not set on the path stands
/// for the root of its copy chain).
fn f_sym(ar: &mut Arena, f: &SsaFunction, sf: &Env, u0: u32) -> u32 {
    let u = if (u0 as usize) < sf.env.len() { copy_root(sf, u0) } else { u0 };
    let i = u as usize;
    if i >= sf.env.len() {
        NONE
    } else if sf.env[i] != NONE {
        sf.env[i]
    } else if is_konst(sf, u) {
        konst_sym(ar, f, sf, u)
    } else {
        ar.intern(Node::Val(u))
    }
}

/// `⟦e⟧` over `f`'s current state (`NONE`: not denoted in R2).
fn denote(ar: &mut Arena, f: &SsaFunction, sf: &Env, c: &CutCert, e: &ValExpr) -> u32 {
    match e {
        ValExpr::Val(u) => f_sym(ar, f, sf, *u),
        ValExpr::Const(u) => {
            if is_konst(sf, *u) {
                konst_sym(ar, f, sf, *u)
            } else {
                NONE
            }
        }
        ValExpr::Pure(n) => denote_pure(ar, f, sf, c, *n as usize),
        ValExpr::UnboxI64(u) => {
            let x = f_sym(ar, f, sf, *u);
            ar.intern(Node::Op(OP_UNBOX_I64, x, NONE))
        }
        ValExpr::BoxI64(u) => {
            let x = f_sym(ar, f, sf, *u);
            ar.intern(Node::Op(OP_BOX_I64, x, NONE))
        }
        ValExpr::TupleField(u, k) => {
            let x = f_sym(ar, f, sf, *u);
            let i = ar.intern(Node::Int(*k as i64));
            ar.intern(Node::Op(OP_TUPLE_GET, x, i))
        }
        ValExpr::UnboxF64(u) => {
            let x = f_sym(ar, f, sf, *u);
            ar.intern(Node::Op(OP_FLOAT_UNBOX, x, NONE))
        }
        ValExpr::BoxF64(u) => {
            let x = f_sym(ar, f, sf, *u);
            ar.intern(Node::Op(OP_FLOAT_BOX, x, NONE))
        }
        ValExpr::MatchCtx(u) => {
            let x = f_sym(ar, f, sf, *u);
            start_sym(ar, x)
        }
    }
}

fn leaf_sym(ar: &mut Arena, f: &SsaFunction, sf: &Env, built: &[u32], l: &Leaf) -> u32 {
    match l {
        Leaf::FVal(u) => f_sym(ar, f, sf, *u),
        Leaf::Node(k) => built[*k as usize],
        Leaf::Int(i) => ar.intern(Node::Int(*i)),
        Leaf::Absent => NONE,
    }
}

/// Node `n` of `c.pure` (its leaves refer to earlier nodes only: `cut::inv_ok`).
fn denote_pure(ar: &mut Arena, f: &SsaFunction, sf: &Env, c: &CutCert, n: usize) -> u32 {
    let mut built: Vec<u32> = Vec::with_capacity(n + 1);
    let mut k = 0;
    while k <= n {
        let p = &c.pure[k];
        let a = leaf_sym(ar, f, sf, &built, &p.a);
        let b = leaf_sym(ar, f, sf, &built, &p.b);
        let s = if a == NONE && !matches!(p.a, Leaf::Absent) {
            NONE
        } else {
            ar.intern(Node::Op(p.op, a, b))
        };
        built.push(s);
        k += 1;
    }
    built[n]
}

/// Entry `i` of `inv.eqs` for `g` value `v`, or `NONE`.
fn find_eq(eqs: &[(u32, ValExpr)], v: u32) -> u32 {
    let mut lo = 0;
    let mut hi = eqs.len();
    let mut found = NONE;
    while lo < hi && found == NONE {
        let mid = lo + (hi - lo) / 2;
        if eqs[mid].0 == v {
            found = mid as u32;
        } else if eqs[mid].0 < v {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    found
}

/// The symbol cut `ci`'s invariant gives `g` value `v` over `f`'s current state.
fn inv_sym(ar: &mut Arena, f: &SsaFunction, sf: &Env, c: &CutCert, ci: usize, v: u32) -> u32 {
    let k = find_eq(&c.inv[ci].eqs, v);
    if k == NONE {
        f_sym(ar, f, sf, v)
    } else {
        denote(ar, f, sf, c, &c.inv[ci].eqs[k as usize].1)
    }
}

/// `g`'s symbol of `v` on a path that started at cut `ci`.
fn g_sym(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, v: u32) -> u32 {
    let i = v as usize;
    if i >= st.sg.env.len() {
        NONE
    } else if st.sg.env[i] != NONE {
        st.sg.env[i]
    } else if is_konst(&st.sg, v) {
        konst_sym(ar, g, &st.sg, v)
    } else {
        // Read before the path defines it: live into the start cut (`live`), related by the
        // invariant to `f`'s start state (`f`'s environment is still empty while `g` runs).
        let s = if has_sorted(&st.live[ci], v) { inv_sym(ar, f, &st.sf, c, ci, v) } else { NONE };
        env_set(&mut st.sg, v, s);
        s
    }
}

fn has_sorted(xs: &[u32], v: u32) -> bool {
    let mut lo = 0;
    let mut hi = xs.len();
    let mut found = false;
    while lo < hi && !found {
        let mid = lo + (hi - lo) / 2;
        if xs[mid] == v {
            found = true;
        } else if xs[mid] < v {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    found
}

/// A barrier run by `g`: the row, its operand symbols, its outcome and the fresh symbols of
/// its results.
struct Bar {
    block: u32,
    row: u32,
    /// The row's step index on the `g` path (`St::cur_step`).
    step: u32,
    args: Vec<u32>,
    raised: bool,
    outs: Vec<u32>,
}

/// A switch decision of the `g` path.
struct SwLit {
    scrut: u32,
    block: u32,
    /// The switch terminator's step index on the `g` path.
    step: u32,
    arm: u32,
}

/// Per-validation state.
struct St {
    sf: Env,
    sg: Env,
    /// Sorted non-constant `g` values live into each cut's `g` block (parallel to `cuts`).
    live: Vec<Vec<u32>>,
    lits: Vec<(u32, bool)>,
    sws: Vec<SwLit>,
    bars: Vec<Bar>,
    /// Next `g` barrier the `f` walk must pair with.
    next_bar: usize,
    /// Where the last rejection arose: (block, row, on the `f` side); `NONE` rows for ends.
    at: (u32, u32, bool),
    /// Same-exit rule (`f` only): an undecided fallible row of the current `f` block was run as
    /// not failing because the walk owes a failure exit into this block later in the same `f`
    /// block, with only floating rows (and markers) in between. `NONE` when nothing is owed.
    owe: u32,
    /// The certificate relates match contexts (`ValExpr::MatchCtx`, bsm): `BsStartMatch` with a
    /// failure edge is a fallible row (`bs_start`) instead of a barrier, under the guards below.
    bs_float: bool,
    /// `g` ran a start that succeeded on this path: no later `g` row may touch the heap.
    g_start: bool,
    /// `f` ran a heap-touching row on this path: no later `f` start may succeed.
    f_heap: bool,
    /// Per cut, per `eqs` entry: a `MatchCtx(u)` entry also claims that `f`'s `u` already is a
    /// match context there (`ctx_modes`). A claimed `u` starts its paths as the context
    /// `start_sym(Val(u))`, and every path into the cut must deliver a context symbol for it.
    ctx_mode: Vec<Vec<bool>>,
    /// A claim a path end could not establish: (cut, entry); `(NONE, NONE)` otherwise.
    demote: (u32, u32),
    /// Certificate trace (E⁺ emission, untrusted): where each entry of `lits` came from
    /// (`LIT_*`, step or contract entry), the step index of the row being run on the current
    /// side (row of the concatenated path blocks, terminators counted), the barrier pairs
    /// (`g` step, `f` step) and the `f` decisions of the current path, the decision an owed
    /// exit is still to discharge, and the traces of the accepted paths.
    lit_src: Vec<(u8, u32)>,
    cur_step: u32,
    pairs: Vec<(u32, u32)>,
    decs: Vec<Decision>,
    /// `g` rows decided by earlier `g` literals (a raising row run as not raising): (step, how).
    tdecs: Vec<(u32, Decision)>,
    owe_dec: u32,
    /// `PathEnd::Infeasible`: index of the start cut's fact that made the row unable to fail.
    inf_fact: u32,
    traces: Vec<PathTrace>,
}

/// Where a literal of `St::lits` came from.
const LIT_TGT_FAILS: u8 = 0;
const LIT_TGT_COND: u8 = 1;
const LIT_CONTRACT: u8 = 3;
const LIT_RESUME: u8 = 4;

/// `Decision::kind` (P1 `certfmt` r1 `Decision`): `a` / `b` per kind.
/// An absent step in a `Decision` (`NONE`).
pub const NONE_STEP: u32 = NONE;
pub const DEC_CONST: u8 = 0;
/// `a`: `g` step of the fallible row.
pub const DEC_TGT_FAILS: u8 = 1;
/// `a`: `g` step of the `Branch` terminator.
pub const DEC_TGT_COND: u8 = 2;
/// `a`: `g` step of the `Switch` terminator, `b`: the arm.
pub const DEC_TGT_SWITCH: u8 = 3;
/// `a`: the owed failure target block, `b`: the `f` step that discharges it.
pub const DEC_OWED: u8 = 4;
/// `a`: index of the start contract's `eqs` entry.
pub const DEC_CONTRACT: u8 = 6;
pub const DEC_RESUME: u8 = 7;

/// How one `f` decision of a path is justified (certificate trace; P1 r1 `Decision`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Decision {
    pub kind: u8,
    pub a: u32,
    pub b: u32,
    pub polarity: bool,
    pub negated: bool,
}

/// What the symbolic run of one accepted path contributes to its certificate entry: barrier
/// pairs (`g` step, `f` step) in order and the `f` decisions in walk order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathTrace {
    pub pairs: Vec<(u32, u32)>,
    pub decisions: Vec<Decision>,
    /// `PathCert.tgt_decisions` (P1 final draft): `g` steps decided on the `g` path itself.
    pub tgt_decisions: Vec<(u32, Decision)>,
    /// `PathEnd::Infeasible`: index into the start cut's `facts` of the fact the failure
    /// contradicts (`PathExt.infeasible_fact`); `NONE` for other ends.
    pub infeasible_fact: u32,
}

/// How a block's run left it.
enum Out {
    /// Along a terminator edge into `target` with argument symbols.
    Edge(u32, Vec<u32>),
    /// Along a row's failure / exception edge into `target` (no arguments).
    Fail(u32),
    /// Through the exit arm (the terminator returns, raises, tail-calls or is unreachable).
    Exit,
    /// Rejected with this code.
    Bad(u8),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    G,
    F,
}

fn sym_of(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, role: Role, v: u32) -> u32 {
    match role {
        Role::G => g_sym(ar, f, g, st, c, ci, v),
        Role::F => f_sym(ar, f, &st.sf, v),
    }
}

fn syms_of(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, role: Role, vs: &[ValId]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(vs.len());
    let mut i = 0;
    while i < vs.len() {
        out.push(sym_of(ar, f, g, st, c, ci, role, vs[i].0));
        i += 1;
    }
    out
}

fn any_none(xs: &[u32]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == NONE {
            found = true;
        }
        i += 1;
    }
    found
}

fn set_sym(st: &mut St, role: Role, v: u32, s: u32) {
    match role {
        Role::G => env_set(&mut st.sg, v, s),
        Role::F => env_set(&mut st.sf, v, s),
    }
}

/// `g` records the literal (`kind`: `LIT_TGT_FAILS` / `LIT_TGT_COND`, at `St::cur_step`); `f`
/// must find it decided (and records how).
fn literal(ar: &Arena, st: &mut St, role: Role, cond: u32, holds: bool, kind: u8) -> bool {
    match role {
        Role::G => {
            st.lits.push((cond, holds));
            st.lit_src.push((kind, st.cur_step));
            true
        }
        Role::F => {
            let (ok, d) = decide(ar, st, cond, holds);
            if ok {
                st.decs.push(d);
            }
            ok
        }
    }
}

fn decided(ar: &Arena, st: &St, cond: u32, holds: bool) -> bool {
    decide(ar, st, cond, holds).0
}

/// Is `cond == holds` decided (a constant, or a literal of the path, directly or by the
/// complementary compare), and by what?
fn decide(ar: &Arena, st: &St, cond: u32, holds: bool) -> (bool, Decision) {
    let mut d = Decision { kind: DEC_CONST, a: NONE, b: NONE, polarity: holds, negated: false };
    let mut found = match ar.get(cond) {
        Node::BoolC(b) => b == holds,
        _ => false,
    };
    let mut i = 0;
    while i < st.lits.len() && !found {
        let (n, h) = st.lits[i];
        let direct = n == cond && h == holds;
        let neg = !direct && h != holds && negated_cmp(ar.get(n), ar.get(cond));
        if direct || neg {
            found = true;
            let (k, x) = if i < st.lit_src.len() { st.lit_src[i] } else { (LIT_RESUME, NONE) };
            d.kind = match k {
                LIT_TGT_FAILS => DEC_TGT_FAILS,
                LIT_TGT_COND => DEC_TGT_COND,
                LIT_CONTRACT => DEC_CONTRACT,
                _ => DEC_RESUME,
            };
            d.a = x;
            d.polarity = h;
            d.negated = neg;
        }
        i += 1;
    }
    (found, d)
}

/// Are `a` and `b` complementary term comparisons of the same operands (`=:=` / `=/=`,
/// `==` / `/=`, `<` / `>=`: `cmp_code` pairs `2k`, `2k + 1`)? Rule `cmp_negate`:
/// `⟦Cmp(c, x, y)⟧ = ¬⟦Cmp(c ^ 1, x, y)⟧` (term order is total).
fn negated_cmp(a: Node, b: Node) -> bool {
    match (a, b) {
        (Node::Op(p, x, y), Node::Op(q, u, w)) => {
            p >= OP_CMP && q >= OP_CMP && p - OP_CMP < 6 && q - OP_CMP < 6 && (p - OP_CMP) ^ 1 == q - OP_CMP && x == u && y == w
        }
        _ => false,
    }
}

/// A copy of `ins` with its failure / exception edge (if any) redirected to block 0, for shape
/// comparison modulo block ids.
fn erase_edge(ins: &SsaInstr) -> SsaInstr {
    let mut x = ins.clone();
    match &mut x {
        SsaInstr::UnboxI64 { fail, .. } | SsaInstr::IntDiv { fail, .. } | SsaInstr::IntRem { fail, .. } => {
            *fail = BlockId(0);
        }
        SsaInstr::Add { overflow, .. } | SsaInstr::Sub { overflow, .. } | SsaInstr::Mul { overflow, .. } => {
            if overflow.is_some() {
                *overflow = Some(BlockId(0));
            }
        }
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. }
        | SsaInstr::CallFun { exc, .. } => {
            if exc.is_some() {
                *exc = Some(BlockId(0));
            }
        }
        SsaInstr::RecvWait { timeout_bb, .. } => {
            if timeout_bb.is_some() {
                *timeout_bb = Some(BlockId(0));
            }
        }
        SsaInstr::Prim { fail, .. } => {
            if fail.is_some() {
                *fail = Some(BlockId(0));
            }
        }
        _ => {}
    }
    x
}

/// A barrier of the current side: `g` records it and gives its results fresh symbols; `f`
/// pairs it with `g`'s next barrier and takes over that barrier's symbols.
fn barrier(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    role: Role,
    b: usize,
    k: usize,
    args: Vec<u32>,
    raised: bool,
) -> u8 {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let ins = &fun.blocks[b].instrs[k];
    let mut defs: Vec<ValId> = Vec::new();
    instr_defs(ins, &mut defs);
    match role {
        Role::G => {
            let mut outs: Vec<u32> = Vec::with_capacity(defs.len());
            let mut d = 0;
            while d < defs.len() {
                let o = ar.fresh();
                outs.push(o);
                if !raised {
                    env_set(&mut st.sg, defs[d].0, o);
                }
                d += 1;
            }
            let step = st.cur_step;
            st.bars.push(Bar { block: b as u32, row: k as u32, step, args, raised, outs });
            VALID
        }
        Role::F => {
            let i = st.next_bar;
            if i >= st.bars.len() {
                return REJECT_SYNC;
            }
            st.next_bar += 1;
            let gb = &st.bars[i];
            let gins = &g.blocks[gb.block as usize].instrs[gb.row as usize];
            if gb.raised != raised
                || gb.args != args
                || gb.outs.len() != defs.len()
                || !same_instr_shape(&erase_edge(ins), &erase_edge(gins))
            {
                return REJECT_SYNC;
            }
            let gstep = st.bars[i].step;
            st.pairs.push((gstep, st.cur_step));
            let mut d = 0;
            while d < defs.len() {
                if !raised {
                    env_set(&mut st.sf, defs[d].0, st.bars[i].outs[d]);
                }
                d += 1;
            }
            VALID
        }
    }
}

/// Does the certificate relate any value by `ValExpr::MatchCtx`?
fn uses_match_ctx(c: &CutCert) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < c.inv.len() && !found {
        let mut e = 0;
        while e < c.inv[i].eqs.len() && !found {
            if let ValExpr::MatchCtx(_) = &c.inv[i].eqs[e].1 {
                found = true;
            }
            e += 1;
        }
        i += 1;
    }
    found
}

/// Is `x` a match context symbol (`Op(OP_BS_START, _)`)?
fn is_start_sym(ar: &Arena, x: u32) -> bool {
    x != NONE && (x as usize) < ar.nodes.len() && matches!(ar.get(x), Node::Op(OP_BS_START, _, _))
}

/// The context a start on `x` yields: `x` itself when it already is one (a start resumes a
/// match context as-is and cannot fail on it), `Op(OP_BS_START, x)` otherwise.
fn start_sym(ar: &mut Arena, x: u32) -> u32 {
    if is_start_sym(ar, x) {
        x
    } else {
        ar.intern(Node::Op(OP_BS_START, x, NONE))
    }
}

/// `BsStartMatch` with a failure edge as a fallible row: `start_sym(x)`, failing on
/// `Fails(OP_BS_START, x)` (which `run_row` records as false when `x` already is a context).
#[allow(clippy::vec_init_then_push)]
fn bs_start(ar: &mut Arena, ins: &SsaInstr, args: &[u32]) -> Option<InstrSym> {
    match ins {
        SsaInstr::Prim { dsts, op: PrimOp::BsStartMatch, args: pargs, fail: Some(t) } if dsts.len() == 1 && pargs.len() == 1 && args.len() == 1 => {
            let s = start_sym(ar, args[0]);
            let fl = ar.intern(Node::Fails(OP_BS_START, args[0], NONE));
            let mut defs = Vec::new();
            defs.push((dsts[0], s));
            Some(InstrSym { kind: Kind::Fallible, defs, fails: fl, exit: Some(*t) })
        }
        // Without a failure edge (`bsm::resume_known_starts`): only a start on a live context
        // symbol is understood, as that context itself; any other stays a barrier.
        SsaInstr::Prim { dsts, op: PrimOp::BsStartMatch, args: pargs, fail: None }
            if dsts.len() == 1 && pargs.len() == 1 && args.len() == 1 && is_start_sym(ar, args[0]) =>
        {
            let mut defs = Vec::new();
            defs.push((dsts[0], args[0]));
            Some(InstrSym { kind: Kind::Pure, defs, fails: NONE, exit: None })
        }
        _ => None,
    }
}

/// Can the row change the process heap (allocate, collect, or run an effect)? Markers other
/// than `HeapCheck`, binary-match reads, constants and the non-allocating operations below
/// cannot; any other row is assumed to.
#[allow(clippy::manual_range_contains)]
fn touches_heap(ar: &Arena, ins: &SsaInstr, s: &InstrSym, floats: bool) -> bool {
    if let SsaInstr::HeapCheck { .. } = ins {
        return true;
    }
    if s.kind == Kind::Marker {
        return false;
    }
    if !floats || s.defs.len() != 1 {
        return true;
    }
    match ar.get(s.defs[0].1) {
        Node::Op(op, _, _) => !(op == OP_ADD_I64
            || op == OP_SUB_I64
            || op == OP_MUL_I64
            || op == OP_EQ_I64
            || op == OP_LT_I64
            || op == OP_ADD_I64_WRAP
            || op == OP_SUB_I64_WRAP
            || op == OP_MUL_I64_WRAP
            || op == OP_TUPLE_GET
            || op == OP_CONS_HEAD
            || op == OP_CONS_TAIL
            || op == OP_TEST_ARITY
            || op == OP_IS_TAGGED_TUPLE
            || op == OP_UNBOX_I64
            || op == OP_FLOAT_UNBOX
            || op == OP_BS_GET_POSITION
            || op == OP_BS_TEST_TAIL
            || op == OP_BS_TEST_UNIT
            || op == OP_BS_ENSURE_AT_LEAST
            || op == OP_BS_ENSURE_EXACTLY
            || (op >= OP_TYPE_TEST && op < OP_CMP + 100)),
        _ => false,
    }
}

/// A read-only binary-match query (`BsGetPosition`, `BsTestTail`, `BsTestUnit`,
/// `BsEnsureAtLeast`, `BsEnsureExactly`, no failure edge) as a pure row whose symbol names the context and the number of barriers (`epoch`) the
/// side has run on this path: only barriers change a match context, and barriers pair in order,
/// so two such reads with one symbol see one state.
#[allow(clippy::vec_init_then_push)]
fn bs_read(ar: &mut Arena, ins: &SsaInstr, args: &[u32], epoch: usize) -> Option<InstrSym> {
    match ins {
        SsaInstr::Prim { dsts, op, args: pargs, fail: None } if dsts.len() == 1 && pargs.len() == 1 && args.len() == 1 => {
            let (code, param, unit) = match op {
                PrimOp::BsGetPosition => (OP_BS_GET_POSITION, 0i64, NONE),
                PrimOp::BsTestTail { bits } => (OP_BS_TEST_TAIL, *bits as i64, NONE),
                PrimOp::BsTestUnit { unit } => (OP_BS_TEST_UNIT, *unit as i64, NONE),
                PrimOp::BsEnsureExactly { bits } => (OP_BS_ENSURE_EXACTLY, *bits as i64, NONE),
                PrimOp::BsEnsureAtLeast { bits, unit } => {
                    let u = ar.intern(Node::Int(*unit as i64));
                    (OP_BS_ENSURE_AT_LEAST, *bits as i64, u)
                }
                _ => return None,
            };
            let p0 = ar.intern(Node::Int(param));
            let pi = if unit == NONE { p0 } else { ar.intern(Node::Op(OP_LIST, p0, unit)) };
            let ei = ar.intern(Node::Int(epoch as i64));
            let l = ar.intern(Node::Op(OP_LIST, pi, ei));
            let s = ar.intern(Node::Op(code, args[0], l));
            let mut defs = Vec::new();
            defs.push((dsts[0], s));
            Some(InstrSym { kind: Kind::Pure, defs, fails: NONE, exit: None })
        }
        _ => None,
    }
}

/// Run row `k` of block `b` (operand symbols `args`; `takes`: the path leaves through its
/// failure edge). Returns the code and whether the block was left.
fn run_row(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    role: Role,
    b: usize,
    k: usize,
    args: Vec<u32>,
    takes: bool,
    edge_t: u32,
) -> (u8, bool) {
    let has_edge = edge_t != NONE;
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let ins = &fun.blocks[b].instrs[k];
    let epoch = match role {
        Role::G => st.bars.len(),
        Role::F => st.next_bar,
    };
    let start = if st.bs_float { bs_start(ar, ins, &args) } else { None };
    let is_start = start.is_some();
    // A start on a value that already is a context resumes it: it cannot fail.
    let resumes = is_start && args.len() == 1 && is_start_sym(ar, args[0]);
    if resumes {
        if let Some(r) = &start {
            if r.fails != NONE {
                st.lits.push((r.fails, false));
                st.lit_src.push((LIT_RESUME, NONE));
            }
        }
    }
    let s = match start {
        Some(r) => r,
        None => match bs_read(ar, ins, &args, epoch) {
            Some(r) => r,
            None => instr_sym(ar, fun, ins, &args),
        },
    };
    let one_def = s.defs.len() == 1 && s.defs[0].1 != NONE;
    let floating = match s.kind {
        Kind::Pure => s.exit.is_none() && s.fails == NONE && one_def,
        Kind::Fallible => s.exit.is_some() && s.fails != NONE && one_def,
        _ => false,
    };
    // A raising pure operation (exception propagates, no edge) whose failure predicate the `g`
    // path already knows to be false (an identical operation ran without raising: gvn) cannot
    // raise: it floats. Otherwise it is a barrier; once `g` passes it, its predicate is false.
    let raising = s.kind == Kind::Raising && s.exit.is_none() && s.fails != NONE && one_def && !has_edge;
    let guarded = raising
        && match role {
            Role::G => decided(ar, st, s.fails, false),
            Role::F => !pairs_next(g, st, ins, &args) && decided(ar, st, s.fails, false),
        };
    if guarded {
        let (_, d) = decide(ar, st, s.fails, false);
        match role {
            Role::F => st.decs.push(d),
            Role::G => {
                let step = st.cur_step;
                st.tdecs.push((step, d));
            }
        }
    }
    // bsm guards (LV G1, `matchCtx_barrier`): a `g` start that succeeded is the last heap
    // effect of its path; an `f` start that succeeds is the first one of its path.
    if st.bs_float {
        // A resuming start allocates nothing.
        let fresh = is_start && !resumes;
        let heap = !resumes && touches_heap(ar, ins, &s, floating || guarded);
        let bad = match role {
            Role::G => st.g_start && heap,
            Role::F => fresh && !takes && st.f_heap,
        };
        if bad {
            return (REJECT_EXPR, false);
        }
        match role {
            Role::G => {
                if fresh && !takes {
                    st.g_start = true;
                }
            }
            Role::F => {
                if heap {
                    st.f_heap = true;
                }
            }
        }
    }
    if s.kind == Kind::Marker && !has_edge {
        // Stutter on both sides.
        (VALID, false)
    } else if floating {
        if s.fails != NONE && !literal(ar, st, role, s.fails, takes, LIT_TGT_FAILS) {
            // Same-exit rule: `f` may run an undecided fallible row as not failing when its
            // failure edge enters the block a later row of this block leaves through.
            if role == Role::F && !takes && has_edge && (st.owe == NONE || st.owe == edge_t) {
                st.owe = edge_t;
                st.owe_dec = st.decs.len() as u32;
                st.decs.push(Decision { kind: DEC_OWED, a: edge_t, b: NONE, polarity: false, negated: false });
                set_sym(st, role, s.defs[0].0 .0, s.defs[0].1);
                (VALID, false)
            } else {
                (REJECT_DECIDE, false)
            }
        } else if takes {
            if st.owe == NONE || st.owe == edge_t {
                if st.owe != NONE && (st.owe_dec as usize) < st.decs.len() {
                    st.decs[st.owe_dec as usize].b = st.cur_step;
                }
                st.owe = NONE;
                st.owe_dec = NONE;
                (VALID, true)
            } else {
                (REJECT_DECIDE, false)
            }
        } else {
            set_sym(st, role, s.defs[0].0 .0, s.defs[0].1);
            (VALID, false)
        }
    } else if st.owe != NONE {
        // Nothing observable may run while a failure exit is owed.
        (REJECT_DECIDE, false)
    } else if guarded {
        set_sym(st, role, s.defs[0].0 .0, s.defs[0].1);
        (VALID, false)
    } else {
        let code = barrier(ar, f, g, st, role, b, k, args, takes);
        if raising && role == Role::G && code == VALID {
            st.lits.push((s.fails, false));
            st.lit_src.push((LIT_TGT_FAILS, st.cur_step));
        }
        (code, takes)
    }
}

/// Is `g`'s next unpaired barrier the same operation as `f`'s row `ins` with operands `args`?
fn pairs_next(g: &SsaFunction, st: &St, ins: &SsaInstr, args: &[u32]) -> bool {
    let i = st.next_bar;
    if i >= st.bars.len() {
        return false;
    }
    let gb = &st.bars[i];
    let gins = &g.blocks[gb.block as usize].instrs[gb.row as usize];
    gb.args == args && same_instr_shape(&erase_edge(ins), &erase_edge(gins))
}

/// Run block `b` of the current side, leaving through arm `arm`.
fn run_block(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    role: Role,
    b: usize,
    arm: u32,
    base: u32,
) -> Out {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let blk = &fun.blocks[b];
    let mut code = VALID;
    let mut out = Out::Bad(REJECT_UNDEF);
    let mut left = false;
    // Index of the next failure edge among the block's rows (arm numbering).
    let mut edge_no: u32 = 0;
    st.owe = NONE;
    let mut k = 0;
    while k < blk.instrs.len() && code == VALID && !left {
        let ins = &blk.instrs[k];
        let edge = instr_edge(ins);
        let takes = match edge {
            Some(_) => edge_no == arm,
            None => false,
        };
        if edge.is_some() {
            edge_no += 1;
        }
        let mut uses: Vec<ValId> = Vec::new();
        instr_uses(ins, &mut uses);
        let args = syms_of(ar, f, g, st, c, ci, role, &uses);
        if any_none(&args) {
            code = REJECT_UNDEF;
        } else {
            let et = match edge {
                Some(t) => t.0,
                None => NONE,
            };
            st.cur_step = base + k as u32;
            let r = run_row(ar, f, g, st, role, b, k, args, takes, et);
            code = r.0;
            left = r.1;
            if code != VALID {
                st.at = (b as u32, k as u32, role == Role::F);
            }
            if left && code == VALID {
                out = match edge {
                    Some(t) => Out::Fail(t.0),
                    None => Out::Bad(REJECT_UNDEF),
                };
            }
        }
        k += 1;
    }
    if code != VALID {
        return Out::Bad(code);
    }
    if left {
        return out;
    }
    if st.owe != NONE {
        // The owed failure exit was not taken in this block.
        st.at = (b as u32, NONE, role == Role::F);
        return Out::Bad(REJECT_DECIDE);
    }
    st.cur_step = base + blk.instrs.len() as u32;
    run_term(ar, f, g, st, c, ci, role, &blk.term, arm - edge_no)
}

fn run_term(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    role: Role,
    t: &SsaTerm,
    arm: u32,
) -> Out {
    match t {
        SsaTerm::Jump { target, args } => {
            let a = syms_of(ar, f, g, st, c, ci, role, args);
            if any_none(&a) {
                Out::Bad(REJECT_UNDEF)
            } else {
                Out::Edge(target.0, a)
            }
        }
        SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
            let cs = sym_of(ar, f, g, st, c, ci, role, cond.0);
            let (tgt, args) = if arm == 0 { (then_bb.0, then_args) } else { (else_bb.0, else_args) };
            let a = syms_of(ar, f, g, st, c, ci, role, args);
            if cs == NONE || any_none(&a) {
                Out::Bad(REJECT_UNDEF)
            } else if !literal(ar, st, role, cs, arm == 0, LIT_TGT_COND) {
                Out::Bad(REJECT_DECIDE)
            } else {
                Out::Edge(tgt, a)
            }
        }
        SsaTerm::Switch { val, cases, default, default_args, .. } => {
            let vs = sym_of(ar, f, g, st, c, ci, role, val.0);
            let (tgt, args) = if (arm as usize) < cases.len() {
                (cases[arm as usize].target.0, &cases[arm as usize].args)
            } else {
                (default.0, default_args)
            };
            let a = syms_of(ar, f, g, st, c, ci, role, args);
            if vs == NONE || any_none(&a) {
                Out::Bad(REJECT_UNDEF)
            } else if !switch_literal(g, st, role, t, vs, arm) {
                Out::Bad(REJECT_DECIDE)
            } else {
                Out::Edge(tgt, a)
            }
        }
        _ => Out::Exit,
    }
}

fn switch_literal(g: &SsaFunction, st: &mut St, role: Role, t: &SsaTerm, scrut: u32, arm: u32) -> bool {
    match role {
        Role::G => {
            // `g`'s block is recorded by the caller through `cur_block`.
            let step = st.cur_step;
            st.sws.push(SwLit { scrut, block: NONE, step, arm });
            true
        }
        Role::F => {
            let mut found = false;
            let mut step = NONE;
            let mut i = 0;
            while i < st.sws.len() && !found {
                let w = &st.sws[i];
                if w.scrut == scrut && w.arm == arm && w.block != NONE {
                    found = same_switch(t, &g.blocks[w.block as usize].term);
                    step = w.step;
                }
                i += 1;
            }
            if found {
                st.decs.push(Decision { kind: DEC_TGT_SWITCH, a: step, b: arm, polarity: true, negated: false });
            }
            found
        }
    }
}

fn kind_code(k: SwitchKind) -> u8 {
    match k {
        SwitchKind::Exact => 0,
        SwitchKind::TupleArity => 1,
    }
}

fn same_key(a: SwitchKey, b: SwitchKey) -> bool {
    match (a, b) {
        (SwitchKey::Small(x), SwitchKey::Small(y)) => x == y,
        (SwitchKey::Atom(x), SwitchKey::Atom(y)) => x == y,
        _ => false,
    }
}

/// Same switch kind and the same keys in the same order (targets and arguments aside).
fn same_switch(a: &SsaTerm, b: &SsaTerm) -> bool {
    match (a, b) {
        (SsaTerm::Switch { kind: ka, cases: ca, .. }, SsaTerm::Switch { kind: kb, cases: cb, .. }) => {
            let mut same = kind_code(*ka) == kind_code(*kb) && ca.len() == cb.len();
            let mut i = 0;
            while same && i < ca.len() {
                if !same_key(ca[i].key, cb[i].key) {
                    same = false;
                }
                i += 1;
            }
            same
        }
        _ => false,
    }
}

/// Bind `fun` block `b`'s parameters to `args` on the current side.
fn bind(fun: &SsaFunction, st: &mut St, role: Role, b: usize, args: &[u32]) -> u8 {
    let ps = &fun.blocks[b].params;
    if ps.len() != args.len() {
        return REJECT_UNDEF;
    }
    let mut i = 0;
    while i < ps.len() {
        set_sym(st, role, ps[i].0, args[i]);
        i += 1;
    }
    VALID
}

/// Run one side along `blocks` / `arms`; returns how the last block was left. Interior edges
/// bind the next block's parameters.
fn run_side(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    role: Role,
    blocks: &[u32],
    arms: &[u32],
) -> Out {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let mut last = Out::Bad(REJECT_UNDEF);
    let mut base: u32 = 0;
    let mut i = 0;
    let mut stop = false;
    while i < blocks.len() && !stop {
        let b = blocks[i] as usize;
        let n_sw = st.sws.len();
        let o = run_block(ar, f, g, st, c, ci, role, b, arms[i], base);
        base += fun.blocks[b].instrs.len() as u32 + 1;
        // Tag the switch literal `g` just recorded with its block.
        if role == Role::G && st.sws.len() > n_sw {
            st.sws[n_sw].block = b as u32;
        }
        if i + 1 < blocks.len() {
            match &o {
                Out::Edge(_, a) => {
                    let code = bind(fun, st, role, blocks[i + 1] as usize, a);
                    if code != VALID {
                        last = Out::Bad(code);
                        stop = true;
                    }
                }
                Out::Fail(_) => {}
                _ => {
                    last = o;
                    stop = true;
                }
            }
        } else {
            last = o;
        }
        i += 1;
    }
    last
}

/// The `f` values `e` refers to are available at `f` block `fb` (and, for `Val` / `Const`, of
/// `g` value `v`'s type).
fn expr_avail(
    f: &SsaFunction,
    g: &SsaFunction,
    av: &AvailInfo,
    sf: &Env,
    c: &CutCert,
    facts: &[(u32, ValFact)],
    fb: usize,
    v: u32,
    e: &ValExpr,
) -> u8 {
    match e {
        ValExpr::Val(u) => {
            if f.val_types[*u as usize] != g.val_types[v as usize] {
                REJECT_AVAIL
            } else if f_avail(f, av, sf, fb, *u) {
                VALID
            } else {
                REJECT_AVAIL
            }
        }
        ValExpr::Const(u) => {
            if is_konst(sf, *u) && f.val_types[*u as usize] == g.val_types[v as usize] {
                VALID
            } else {
                REJECT_EXPR
            }
        }
        ValExpr::Pure(n) => {
            let mut code = VALID;
            let mut k = 0;
            while k <= *n as usize && code == VALID {
                code = leaf_avail(f, av, sf, fb, &c.pure[k].a);
                if code == VALID {
                    code = leaf_avail(f, av, sf, fb, &c.pure[k].b);
                }
                k += 1;
            }
            code
        }
        ValExpr::UnboxI64(u) => {
            let ok = g.val_types[v as usize] == ValType::I64
                && f.val_types[*u as usize] == ValType::Term
                && fixnum_fact(facts, *u);
            avail_if(ok, f_avail(f, av, sf, fb, *u))
        }
        ValExpr::BoxI64(u) => {
            let ok = g.val_types[v as usize] == ValType::Term && f.val_types[*u as usize] == ValType::I64;
            avail_if(ok, f_avail(f, av, sf, fb, *u))
        }
        ValExpr::TupleField(u, k) => {
            let ok = g.val_types[v as usize] == ValType::Term
                && f.val_types[*u as usize] == ValType::Term
                && tuple_fact(facts, *u, *k);
            avail_if(ok, f_avail(f, av, sf, fb, *u))
        }
        ValExpr::UnboxF64(u) => {
            let ok = g.val_types[v as usize] == ValType::F64
                && f.val_types[*u as usize] == ValType::Term
                && fact_of(facts, *u) == ValFact::Float;
            avail_if(ok, f_avail(f, av, sf, fb, *u))
        }
        ValExpr::BoxF64(u) => {
            let ok = g.val_types[v as usize] == ValType::Term && f.val_types[*u as usize] == ValType::F64;
            avail_if(ok, f_avail(f, av, sf, fb, *u))
        }
        ValExpr::MatchCtx(u) => {
            let ok = g.val_types[v as usize] == ValType::Term && f.val_types[*u as usize] == ValType::Term;
            avail_if(ok, f_avail(f, av, sf, fb, *u))
        }
    }
}

/// `REJECT_EXPR` when the entry's typing or fact premise fails, `REJECT_AVAIL` when its `f`
/// value is not available.
fn avail_if(premise: bool, avail: bool) -> u8 {
    if !premise {
        REJECT_EXPR
    } else if !avail {
        REJECT_AVAIL
    } else {
        VALID
    }
}

/// The fact of `f` value `u` at a cut (`Any` when not listed).
fn fact_of(facts: &[(u32, ValFact)], u: u32) -> ValFact {
    let mut lo = 0;
    let mut hi = facts.len();
    let mut r = ValFact::Any;
    let mut found = false;
    while lo < hi && !found {
        let mid = lo + (hi - lo) / 2;
        if facts[mid].0 == u {
            r = facts[mid].1;
            found = true;
        } else if facts[mid].0 < u {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    r
}

/// `u` is an integer in the fixnum range at the cut (`UnboxI64` cannot fail on it).
fn fixnum_fact(facts: &[(u32, ValFact)], u: u32) -> bool {
    match fact_of(facts, u) {
        ValFact::SmallInt { lo, hi } => FIX_MIN <= lo && lo <= hi && hi <= FIX_MAX,
        _ => false,
    }
}

/// `u` is a tuple with an element `k` at the cut.
fn tuple_fact(facts: &[(u32, ValFact)], u: u32, k: u32) -> bool {
    match fact_of(facts, u) {
        ValFact::Tuple { arity } => k < arity,
        _ => false,
    }
}

fn leaf_avail(f: &SsaFunction, av: &AvailInfo, sf: &Env, fb: usize, l: &Leaf) -> u8 {
    match l {
        Leaf::FVal(u) => {
            if f_avail(f, av, sf, fb, *u) {
                VALID
            } else {
                REJECT_AVAIL
            }
        }
        _ => VALID,
    }
}

fn f_avail(f: &SsaFunction, av: &AvailInfo, sf: &Env, fb: usize, u: u32) -> bool {
    if is_konst(sf, u) {
        return true;
    }
    let ps = &f.blocks[fb].params;
    let mut found = false;
    let mut i = 0;
    while i < ps.len() {
        if ps[i].0 == u {
            found = true;
        }
        i += 1;
    }
    found || avail_at_entry(av, ValId(u), fb)
}

/// A live `g` value without an invariant entry stands for `f`'s value of the same id: it must
/// exist, have the same type and be available at `f` block `fb`.
fn live_avail(f: &SsaFunction, g: &SsaFunction, av: &AvailInfo, sf: &Env, fb: usize, eqs: &[(u32, ValExpr)], fq: &[(u32, u32)], v: u32) -> u8 {
    if find_eq(eqs, v) != NONE || feq_g(fq, v) {
        VALID
    } else if (v as usize) >= f.val_types.len() || f.val_types[v as usize] != g.val_types[v as usize] {
        REJECT_AVAIL
    } else if f_avail(f, av, sf, fb, v) {
        VALID
    } else {
        REJECT_AVAIL
    }
}

/// Static checks of every cut (module docs, Availability).
fn cuts_avail(f: &SsaFunction, g: &SsaFunction, av: &AvailInfo, st: &St, c: &CutCert) -> (u8, u32, u32) {
    let mut code = VALID;
    let mut at = (NONE, NONE);
    let mut i = 0;
    while i < c.cuts.len() && code == VALID {
        let fb = c.cuts[i].1 as usize;
        let eqs = &c.inv[i].eqs;
        let mut k = 0;
        while k < eqs.len() && code == VALID {
            code = expr_avail(f, g, av, &st.sf, c, &c.inv[i].facts, fb, eqs[k].0, &eqs[k].1);
            if code != VALID {
                at = (i as u32, eqs[k].0);
            }
            k += 1;
        }
        let live = &st.live[i];
        k = 0;
        while k < live.len() && code == VALID {
            code = live_avail(f, g, av, &st.sf, fb, eqs, &c.inv[i].feqs, live[k]);
            if code != VALID {
                at = (i as u32, live[k]);
            }
            k += 1;
        }
        i += 1;
    }
    (code, at.0, at.1)
}

/// Sorted non-constant `g` values live into each cut's `g` block: for every use outside its
/// definition's block, a backward walk over reachable predecessors up to the defining block.
fn live_at_cuts(g: &SsaFunction, sg: &Env, c: &CutCert) -> Vec<Vec<u32>> {
    let nb = g.blocks.len();
    let nv = g.val_types.len();
    // Definition block of every value; block parameters are bound on entry, so they are live
    // into their own block when used there.
    let mut defb: Vec<u32> = Vec::new();
    defb.resize(nv, NONE);
    let mut param: Vec<bool> = Vec::new();
    param.resize(nv, false);
    let mut b = 0;
    while b < nb {
        def_params(&mut defb, &mut param, &g.blocks[b].params, b as u32);
        def_rows(&mut defb, &g.blocks[b].instrs, b as u32);
        b += 1;
    }
    let mut edges: Vec<Vec<u32>> = Vec::with_capacity(nb);
    b = 0;
    while b < nb {
        edges.push(block_edges(&g.blocks[b]));
        b += 1;
    }
    let reach = reachable(&edges);
    let (npred, preds) = predecessors(&edges, &reach);
    let (ucount, ublocks) = uses_by_value(g, sg, &reach, &defb, &param);
    let mut cut_of: Vec<u32> = Vec::new();
    cut_of.resize(nb, NONE);
    let mut i = 0;
    while i < c.cuts.len() {
        let gb = c.cuts[i].0 as usize;
        cut_of[gb] = i as u32;
        i += 1;
    }
    let mut live: Vec<Vec<u32>> = Vec::with_capacity(c.cuts.len());
    i = 0;
    while i < c.cuts.len() {
        live.push(Vec::new());
        i += 1;
    }
    let mut stamp: Vec<u32> = Vec::new();
    stamp.resize(nb, NONE);
    let mut v = 0;
    while v < nv {
        let lo = ucount[v] as usize;
        let hi = ucount[v + 1] as usize;
        walk_back(&mut live, &mut stamp, &npred, &preds, &cut_of, &ublocks, lo, hi, defb[v], param[v], v as u32);
        v += 1;
    }
    live
}

fn def_params(defb: &mut Vec<u32>, param: &mut Vec<bool>, ps: &[ValId], b: u32) {
    let mut i = 0;
    while i < ps.len() {
        let v = ps[i].0 as usize;
        if v < defb.len() {
            defb[v] = b;
            param[v] = true;
        }
        i += 1;
    }
}

fn def_rows(defb: &mut Vec<u32>, rows: &[SsaInstr], b: u32) {
    let mut d: Vec<ValId> = Vec::new();
    let mut k = 0;
    while k < rows.len() {
        instr_defs(&rows[k], &mut d);
        k += 1;
    }
    let mut i = 0;
    while i < d.len() {
        let v = d[i].0 as usize;
        if v < defb.len() {
            defb[v] = b;
        }
        i += 1;
    }
}

fn reachable(edges: &[Vec<u32>]) -> Vec<bool> {
    let nb = edges.len();
    let mut reach: Vec<bool> = Vec::new();
    reach.resize(nb, false);
    let mut work: Vec<u32> = Vec::new();
    if nb > 0 {
        reach[0] = true;
        work.push(0);
    }
    let mut w = 0;
    while w < work.len() {
        let x = work[w] as usize;
        push_new(&mut reach, &mut work, &edges[x]);
        w += 1;
    }
    reach
}

fn push_new(seen: &mut Vec<bool>, work: &mut Vec<u32>, ts: &[u32]) {
    let mut e = 0;
    while e < ts.len() {
        let t = ts[e] as usize;
        if t < seen.len() && !seen[t] {
            seen[t] = true;
            work.push(t as u32);
        }
        e += 1;
    }
}

/// Predecessor lists of reachable blocks' edges: `preds[npred[t]..npred[t + 1]]`.
fn predecessors(edges: &[Vec<u32>], reach: &[bool]) -> (Vec<u32>, Vec<u32>) {
    let nb = edges.len();
    let mut npred: Vec<u32> = Vec::new();
    npred.resize(nb + 1, 0);
    let mut b = 0;
    while b < nb {
        if reach[b] {
            count_targets(&mut npred, &edges[b]);
        }
        b += 1;
    }
    prefix_sums(&mut npred);
    let mut fill: Vec<u32> = npred.clone();
    let mut preds: Vec<u32> = Vec::new();
    preds.resize(npred[nb] as usize, 0);
    b = 0;
    while b < nb {
        if reach[b] {
            place(&mut preds, &mut fill, &edges[b], b as u32);
        }
        b += 1;
    }
    (npred, preds)
}

fn count_targets(cnt: &mut Vec<u32>, ts: &[u32]) {
    let mut e = 0;
    while e < ts.len() {
        let t = ts[e] as usize;
        if t + 1 < cnt.len() {
            cnt[t + 1] += 1;
        }
        e += 1;
    }
}

fn prefix_sums(xs: &mut Vec<u32>) {
    let mut i = 1;
    while i < xs.len() {
        xs[i] += xs[i - 1];
        i += 1;
    }
}

fn place(out: &mut Vec<u32>, fill: &mut Vec<u32>, ts: &[u32], x: u32) {
    let mut e = 0;
    while e < ts.len() {
        let t = ts[e] as usize;
        if t + 1 < fill.len() {
            let at = fill[t] as usize;
            out[at] = x;
            fill[t] += 1;
        }
        e += 1;
    }
}

/// Uses of non-constant values in reachable blocks other than their defining block (or of a
/// parameter in its own block), bucketed by value: `ublocks[ucount[v]..ucount[v + 1]]`.
fn uses_by_value(g: &SsaFunction, sg: &Env, reach: &[bool], defb: &[u32], param: &[bool]) -> (Vec<u32>, Vec<u32>) {
    let nv = defb.len();
    let mut uv: Vec<u32> = Vec::new();
    let mut ub: Vec<u32> = Vec::new();
    let mut b = 0;
    while b < g.blocks.len() {
        if reach[b] {
            let us = block_uses(&g.blocks[b]);
            keep_uses(&mut uv, &mut ub, &us, sg, defb, param, b as u32);
        }
        b += 1;
    }
    let mut ucount: Vec<u32> = Vec::new();
    ucount.resize(nv + 1, 0);
    count_targets(&mut ucount, &uv);
    prefix_sums(&mut ucount);
    let mut fill: Vec<u32> = ucount.clone();
    let mut ublocks: Vec<u32> = Vec::new();
    ublocks.resize(uv.len(), 0);
    let mut i = 0;
    while i < uv.len() {
        let v = uv[i] as usize;
        let at = fill[v] as usize;
        ublocks[at] = ub[i];
        fill[v] += 1;
        i += 1;
    }
    (ucount, ublocks)
}

/// Operands of a block's rows and terminator, in order.
fn block_uses(blk: &crate::ssa::SsaBlock) -> Vec<ValId> {
    let mut us: Vec<ValId> = Vec::new();
    let mut k = 0;
    while k < blk.instrs.len() {
        instr_uses(&blk.instrs[k], &mut us);
        k += 1;
    }
    term_uses(&blk.term, &mut us);
    us
}

fn keep_uses(uv: &mut Vec<u32>, ub: &mut Vec<u32>, us: &[ValId], sg: &Env, defb: &[u32], param: &[bool], b: u32) {
    let mut i = 0;
    while i < us.len() {
        let v = us[i].0 as usize;
        if v < defb.len() && (defb[v] != b || param[v]) && !is_konst(sg, v as u32) {
            uv.push(v as u32);
            ub.push(b);
        }
        i += 1;
    }
}

/// Mark value `v` live into every block on a backward path from its use blocks `starts` to
/// its definition block `d` (included when `v` is a parameter of `d`); record it at cuts. The
/// use blocks are `ublocks[lo..hi]`.
fn walk_back(
    live: &mut Vec<Vec<u32>>,
    stamp: &mut Vec<u32>,
    npred: &[u32],
    preds: &[u32],
    cut_of: &[u32],
    ublocks: &[u32],
    lo: usize,
    hi: usize,
    d: u32,
    is_param: bool,
    v: u32,
) {
    let mut stack: Vec<u32> = Vec::new();
    let mut sp = push_at(&mut stack, 0, ublocks, lo, hi);
    while sp > 0 {
        sp -= 1;
        let x = stack[sp] as usize;
        let at_def = x as u32 == d;
        if (!at_def || is_param) && stamp[x] != v {
            stamp[x] = v;
            if cut_of[x] != NONE {
                let ci = cut_of[x] as usize;
                live[ci].push(v);
            }
            // A parameter's defining block binds it: no further back.
            if !at_def {
                sp = push_at(&mut stack, sp, preds, npred[x] as usize, npred[x + 1] as usize);
            }
        }
    }
}

/// Write `xs[lo..hi]` onto the stack at `sp` (reusing slots), returning the new top.
fn push_at(stack: &mut Vec<u32>, sp: usize, xs: &[u32], lo: usize, hi: usize) -> usize {
    let mut top = sp;
    let mut i = lo;
    while i < hi {
        if top < stack.len() {
            stack[top] = xs[i];
        } else {
            stack.push(xs[i]);
        }
        top += 1;
        i += 1;
    }
    top
}

/// The entry cut maps `g`'s parameters to `f`'s, positionally.
fn entry_ok(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &St, c: &CutCert) -> u8 {
    let ci = find_cut(&c.cuts, 0);
    if ci == NONE || f.blocks.is_empty() || g.blocks.is_empty() {
        return REJECT_ENTRY;
    }
    let gp = &g.blocks[0].params;
    let fp = &f.blocks[0].params;
    if gp.len() != fp.len() {
        return REJECT_ENTRY;
    }
    let mut code = VALID;
    let mut i = 0;
    while i < gp.len() && code == VALID {
        let v = gp[i].0;
        if has_sorted(&st.live[ci as usize], v) {
            let want = ar.intern(Node::Val(fp[i].0));
            let got = inv_sym(ar, f, &st.sf, c, ci as usize, v);
            if got != want {
                code = REJECT_ENTRY;
            }
        }
        i += 1;
    }
    code
}

/// The `f` side's end of a path into a cut: bind the end block's parameters.
fn f_end(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, p: &PathCert, o: Out) -> u8 {
    match p.end {
        PathEnd::Block(fb) => match o {
            Out::Edge(_, a) => bind(f, st, Role::F, fb as usize, &a),
            Out::Fail(_) => VALID,
            Out::Bad(x) => x,
            Out::Exit => REJECT_END,
        },
        PathEnd::SelfTail => match o {
            Out::Exit => {
                let last = p.f_blocks[p.f_blocks.len() - 1] as usize;
                match &f.blocks[last].term {
                    SsaTerm::TailCallDirect { args, .. } => {
                        let a = syms_of(ar, f, g, st, c, ci, Role::F, args);
                        if any_none(&a) {
                            REJECT_UNDEF
                        } else {
                            bind(f, st, Role::F, 0, &a)
                        }
                    }
                    _ => REJECT_END,
                }
            }
            Out::Bad(x) => x,
            _ => REJECT_END,
        },
        PathEnd::Exit | PathEnd::Infeasible => REJECT_END,
    }
}

/// Check one path (module docs).
fn path(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, p: &PathCert) -> u8 {
    let ci = find_cut(&c.cuts, p.g_blocks[0]) as usize;
    st.lits = Vec::new();
    st.lit_src = Vec::new();
    st.sws = Vec::new();
    st.bars = Vec::new();
    st.next_bar = 0;
    st.g_start = false;
    st.f_heap = false;
    st.pairs = Vec::new();
    st.decs = Vec::new();
    st.tdecs = Vec::new();
    st.owe_dec = NONE;
    // A cut relating `g`'s value to `MatchCtx(x)` of `f`'s says `f`'s start on `x` succeeds.
    let eqs = &c.inv[ci].eqs;
    let mut e = 0;
    while e < eqs.len() {
        if let ValExpr::MatchCtx(u) = &eqs[e].1 {
            let x = f_sym(ar, f, &st.sf, *u);
            let fl = ar.intern(Node::Fails(OP_BS_START, x, NONE));
            st.lits.push((fl, false));
            st.lit_src.push((LIT_CONTRACT, e as u32));
            if st.ctx_mode[ci][e] {
                // Claimed: `u` is a context, so it is its own start.
                let s = start_sym(ar, x);
                env_set(&mut st.sf, *u, s);
            }
        }
        e += 1;
    }
    seed_feqs(ar, st, c, ci);
    let go = run_side(ar, f, g, st, c, ci, Role::G, &p.g_blocks, &p.g_arms);
    if let Out::Bad(x) = go {
        return x;
    }
    if p.end == PathEnd::Infeasible {
        return infeasible(ar, f, g, st, c, ci, p);
    }
    // `g`'s end edge binds the end cut's parameters.
    let gl = p.g_blocks[p.g_blocks.len() - 1];
    let mut code = VALID;
    let mut end_cut = NONE;
    match &go {
        Out::Edge(t, a) => {
            end_cut = find_cut(&c.cuts, *t);
            code = bind(g, st, Role::G, *t as usize, a);
        }
        Out::Fail(t) => end_cut = find_cut(&c.cuts, *t),
        _ => {}
    }
    if code != VALID {
        return code;
    }
    let fo = if p.f_blocks.is_empty() {
        // Stutter: `f` stays at the start of its block.
        Out::Fail(NONE)
    } else {
        run_side(ar, f, g, st, c, ci, Role::F, &p.f_blocks, &p.f_arms)
    };
    if let Out::Bad(x) = fo {
        return x;
    }
    if st.next_bar != st.bars.len() {
        return REJECT_SYNC;
    }
    match p.end {
        PathEnd::Exit => {
            let fl = p.f_blocks[p.f_blocks.len() - 1] as usize;
            exit_ok(ar, f, g, st, c, ci, &f.blocks[fl].term, &g.blocks[gl as usize].term, &go, &fo)
        }
        _ => {
            if end_cut == NONE {
                return REJECT_END;
            }
            code = f_end(ar, f, g, st, c, ci, p, fo);
            if code != VALID {
                return code;
            }
            inv_end(ar, f, g, st, c, ci, end_cut as usize)
        }
    }
}

/// The source of an unbox row and whether it is `FloatUnbox` (`NONE` for any other row).
fn unbox_src(ins: &SsaInstr) -> (u32, bool) {
    match ins {
        SsaInstr::UnboxI64 { src, .. } => (src.0, false),
        SsaInstr::Prim { op: PrimOp::FloatUnbox, args, .. } => (single_arg(args), true),
        _ => (NONE, false),
    }
}

/// The only operand of a one-operand row (`NONE` otherwise).
fn single_arg(args: &[ValId]) -> u32 {
    if args.len() == 1 {
        args[0].0
    } else {
        NONE
    }
}

/// A `PathEnd::Infeasible` path (structure: `cut::infeasible_ok`): the failing row's source
/// is `f`'s value `u` at the start cut, and the cut's facts make the row unable to fail
/// (`UnboxI64`: an integer in the fixnum range; `FloatUnbox`: a float).
fn infeasible(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, p: &PathCert) -> u8 {
    let n = p.g_blocks.len();
    let b = p.g_blocks[n - 1] as usize;
    let row = failure_row(&g.blocks[b], p.g_arms[n - 1]);
    if row == NONE {
        return REJECT_INFEASIBLE;
    }
    let (src, float) = unbox_src(&g.blocks[b].instrs[row as usize]);
    if src == NONE {
        return REJECT_INFEASIBLE;
    }
    let sym = g_sym(ar, f, g, st, c, ci, src);
    let facts = &c.inv[ci].facts;
    let ok = match ar.get(sym) {
        Node::Val(u) => {
            if float {
                fact_of(facts, u) == ValFact::Float
            } else {
                fixnum_fact(facts, u)
            }
        }
        _ => false,
    };
    if ok {
        if let Node::Val(u) = ar.get(sym) {
            st.inf_fact = fact_index(facts, u);
        }
        VALID
    } else {
        REJECT_INFEASIBLE
    }
}

/// Index of `u`'s entry in the sorted `facts` (`NONE` when absent).
fn fact_index(facts: &[(u32, ValFact)], u: u32) -> u32 {
    let mut lo = 0;
    let mut hi = facts.len();
    let mut r = NONE;
    while lo < hi && r == NONE {
        let mid = lo + (hi - lo) / 2;
        if facts[mid].0 == u {
            r = mid as u32;
        } else if facts[mid].0 < u {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    r
}

fn exit_ok(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    tf: &SsaTerm,
    tg: &SsaTerm,
    go: &Out,
    fo: &Out,
) -> u8 {
    let both = match (go, fo) {
        (Out::Exit, Out::Exit) => true,
        _ => false,
    };
    if !both || !is_exit(tf) || !is_exit(tg) || !same_term_shape(tf, tg) {
        return REJECT_END;
    }
    let mut uf: Vec<ValId> = Vec::new();
    let mut ug: Vec<ValId> = Vec::new();
    term_uses(tf, &mut uf);
    term_uses(tg, &mut ug);
    let sf = syms_of(ar, f, g, st, c, ci, Role::F, &uf);
    let sg = syms_of(ar, f, g, st, c, ci, Role::G, &ug);
    if any_none(&sf) || sf != sg {
        REJECT_END
    } else {
        VALID
    }
}

/// Start of a path from cut `ci`: every reverse pair `(v, u)` gives `g`'s `u` a free symbol
/// and `f`'s `v` (its copy root) `BoxI64` of it.
fn seed_feqs(ar: &mut Arena, st: &mut St, c: &CutCert, ci: usize) {
    let fq = &c.inv[ci].feqs;
    let mut k = 0;
    while k < fq.len() {
        let (v, u) = fq[k];
        if (v as usize) < st.sf.env.len() && (u as usize) < st.sg.env.len() {
            let x = ar.fresh();
            env_set(&mut st.sg, u, x);
            let b = ar.intern(Node::Op(OP_BOX_I64, x, NONE));
            let r = copy_root(&st.sf, v);
            env_set(&mut st.sf, r, b);
        }
        k += 1;
    }
}

/// `f` value `v` is the `f` side of a reverse pair.
fn feq_f(fq: &[(u32, u32)], v: u32) -> bool {
    let mut k = 0;
    let mut found = false;
    while k < fq.len() && !found {
        found = fq[k].0 == v;
        k += 1;
    }
    found
}

/// `g` value `u` is the `g` side of a reverse pair.
fn feq_g(fq: &[(u32, u32)], u: u32) -> bool {
    let mut k = 0;
    let mut found = false;
    while k < fq.len() && !found {
        found = fq[k].1 == u;
        k += 1;
    }
    found
}

/// Every non-constant `g` value live into end cut `ei` has the symbol its invariant gives over
/// `f`'s end state.
fn inv_end(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, ei: usize) -> u8 {
    let mut code = VALID;
    let mut k = 0;
    while k < st.live[ei].len() && code == VALID {
        let v = st.live[ei][k];
        if !feq_g(&c.inv[ei].feqs, v) {
            let gs = g_sym(ar, f, g, st, c, ci, v);
            let want = inv_sym(ar, f, &st.sf, c, ei, v);
            if gs == NONE || want == NONE || gs != want {
                code = REJECT_END;
            }
        }
        k += 1;
    }
    // Reverse pairs of the end cut: `f`'s `v` is `BoxI64` of `g`'s `u`.
    let fq = &c.inv[ei].feqs;
    k = 0;
    while k < fq.len() && code == VALID {
        let gs = g_sym(ar, f, g, st, c, ci, fq[k].1);
        let fs = f_sym(ar, f, &st.sf, fq[k].0);
        if gs == NONE || fs == NONE || fs != ar.intern(Node::Op(OP_BOX_I64, gs, NONE)) {
            code = REJECT_END;
        }
        k += 1;
    }
    // Every context claim of the end cut holds: `f`'s value is a context symbol.
    let eqs = &c.inv[ei].eqs;
    let mut e = 0;
    while e < eqs.len() && code == VALID {
        if st.ctx_mode[ei][e] {
            if let ValExpr::MatchCtx(u) = &eqs[e].1 {
                let fs = f_sym(ar, f, &st.sf, *u);
                if !is_start_sym(ar, fs) {
                    code = REJECT_END;
                    st.demote = (ei as u32, e as u32);
                }
            }
        }
        e += 1;
    }
    code
}

/// The symbolic part (module docs) on a structurally valid certificate: `VALID` or a reject
/// code.
pub fn check_paths(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    check_paths_diag(f, g, c).code
}

/// Where `check_paths` rejected: the path (`NONE`: a per-cut or entry check), and the row
/// (`block`, `row`, on the `f` side) when a row was at fault (`NONE` otherwise).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Diag {
    pub code: u8,
    pub path: u32,
    pub block: u32,
    pub row: u32,
    pub f_side: bool,
}

/// `check_paths` with the place of a rejection (reporting only; the code is the decision).
pub fn check_paths_diag(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> Diag {
    check_paths_trace(f, g, c).0
}

/// `check_paths_diag` plus what an accepted run contributes to the E⁺ certificate (untrusted;
/// the small checker re-checks it): one `PathTrace` per path of `c` (parallel to `c.paths`,
/// complete only when the code is `VALID`), and per cut, per `eqs` entry, whether its
/// `MatchCtx` context claim survived the fixpoint (`Contract.claims`; a dropped `MatchCtx`
/// entry is a `pending` start).
pub fn check_paths_trace(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> (Diag, Vec<PathTrace>, Vec<Vec<bool>>) {
    let (d, t, m, _) = check_paths_trace_frames(f, g, c);
    (d, t, m)
}

/// `check_paths_trace` plus, per cut, `(live, avail)` (P1 checker): the sorted non-constant
/// `g` values live into the cut's `g` block (`live_at_cuts`), and the sorted non-constant `f`
/// values the cut's relation reads at its `f` block (every `f` value its `eqs` refer to, and
/// the same-numbered `f` value of every live `g` value it does not list); at the entry cut
/// `avail` is exactly `f` block 0's parameters.
pub fn check_paths_trace_frames(
    f: &SsaFunction,
    g: &SsaFunction,
    c: &CutCert,
) -> (Diag, Vec<PathTrace>, Vec<Vec<bool>>, Vec<CutFrame>) {
    let (d, t, m) = check_paths_trace_run(f, g, c);
    let sf = env_new(f);
    let sg = env_new(g);
    let live = live_at_cuts(g, &sg, c);
    let mut frames = cut_frames(f, &sf, c, live);
    if d.code == VALID {
        if let Some(av) = avail_info(f) {
            avail_closure(f, g, &sf, c, &av, &mut frames);
        }
    }
    (d, t, m, frames)
}

/// Mark `u` available at cut `s` (`f` block `fb`): `u` itself when available there, else the
/// root of its copy chain when that is (`f_sym` reads an unset value as its copy root).
fn mark_avail(f: &SsaFunction, av: &AvailInfo, sf: &Env, fb: usize, u: u32, mark: &mut [bool]) -> bool {
    let mut v = u;
    let mut steps = 0;
    let mut ok = f_avail(f, av, sf, fb, v);
    while !ok && steps < sf.copy.len() && sf.copy[v as usize] != NONE {
        v = sf.copy[v as usize];
        ok = f_avail(f, av, sf, fb, v);
        steps += 1;
    }
    let fresh = ok && !mark[v as usize];
    if ok {
        mark[v as usize] = true;
    }
    fresh
}

/// `avail` closure (E⁺, P1 checker): every `f` value a path reads before its walk defines it is
/// listed at the path's start cut, and every value listed at a path's end cut that the walk
/// does not define is listed at its start cut (least fixpoint; in SSA such a value dominates
/// the start, so it is available there). Over-approximates the reads (every row and the whole
/// terminator of each walked block): each read is dominated by its definition, so a read value
/// not defined on the walk is available at the start.
fn avail_closure(f: &SsaFunction, g: &SsaFunction, sf: &Env, c: &CutCert, av: &AvailInfo, frames: &mut [CutFrame]) {
    let n = f.val_types.len();
    let nc = c.cuts.len();
    let entry = find_cut(&c.cuts, 0);
    let ends = super::cut::path_end_cuts(g, c);
    let mut mark: Vec<Vec<bool>> = Vec::with_capacity(nc);
    let mut i = 0;
    while i < nc {
        let mut m: Vec<bool> = Vec::new();
        m.resize(n, false);
        let mut k = 0;
        while k < frames[i].1.len() {
            if (frames[i].1[k] as usize) < n {
                m[frames[i].1[k] as usize] = true;
            }
            k += 1;
        }
        mark.push(m);
        i += 1;
    }
    let mut defined: Vec<Vec<bool>> = Vec::with_capacity(c.paths.len());
    let mut starts: Vec<u32> = Vec::with_capacity(c.paths.len());
    let mut p = 0;
    while p < c.paths.len() {
        let path = &c.paths[p];
        let s = if path.g_blocks.is_empty() { NONE } else { find_cut(&c.cuts, path.g_blocks[0]) };
        starts.push(s);
        let mut def: Vec<bool> = Vec::new();
        def.resize(n, false);
        let mut uses: Vec<ValId> = Vec::new();
        let mut k = 0;
        while k < path.f_blocks.len() {
            let b = path.f_blocks[k] as usize;
            if b < f.blocks.len() {
                let blk = &f.blocks[b];
                if k > 0 {
                    let mut q = 0;
                    while q < blk.params.len() {
                        if (blk.params[q].0 as usize) < n {
                            def[blk.params[q].0 as usize] = true;
                        }
                        q += 1;
                    }
                }
                let mut r = 0;
                while r < blk.instrs.len() {
                    let mut us: Vec<ValId> = Vec::new();
                    instr_uses(&blk.instrs[r], &mut us);
                    let mut q = 0;
                    while q < us.len() {
                        if (us[q].0 as usize) < n && !def[us[q].0 as usize] {
                            uses.push(us[q]);
                        }
                        q += 1;
                    }
                    let mut ds: Vec<ValId> = Vec::new();
                    instr_defs(&blk.instrs[r], &mut ds);
                    q = 0;
                    while q < ds.len() {
                        if (ds[q].0 as usize) < n {
                            def[ds[q].0 as usize] = true;
                        }
                        q += 1;
                    }
                    r += 1;
                }
                let mut us: Vec<ValId> = Vec::new();
                term_uses(&blk.term, &mut us);
                let mut q = 0;
                while q < us.len() {
                    if (us[q].0 as usize) < n && !def[us[q].0 as usize] {
                        uses.push(us[q]);
                    }
                    q += 1;
                }
            }
            k += 1;
        }
        // The end edge binds the end block's parameters (`SelfTail`: block 0's).
        let eb = match path.end {
            PathEnd::Block(b) => b as usize,
            PathEnd::SelfTail => 0,
            _ => f.blocks.len(),
        };
        if eb < f.blocks.len() {
            let ps = &f.blocks[eb].params;
            let mut q = 0;
            while q < ps.len() {
                if (ps[q].0 as usize) < n {
                    def[ps[q].0 as usize] = true;
                }
                q += 1;
            }
        }
        if s != NONE && s != entry {
            let fb = c.cuts[s as usize].1 as usize;
            let mut q = 0;
            while q < uses.len() {
                let u = uses[q].0;
                if !is_konst(sf, u) {
                    mark_avail(f, av, sf, fb, u, &mut mark[s as usize]);
                }
                q += 1;
            }
        }
        defined.push(def);
        p += 1;
    }
    let mut changed = true;
    while changed {
        changed = false;
        let mut p = 0;
        while p < c.paths.len() {
            let s = starts[p];
            let e = ends[p];
            if s != NONE && s != entry && e != NONE && (e as usize) < nc {
                let fb = c.cuts[s as usize].1 as usize;
                let mut v = 0;
                while v < n {
                    if mark[e as usize][v] && !defined[p][v] && !mark[s as usize][v] && !is_konst(sf, v as u32) && mark_avail(f, av, sf, fb, v as u32, &mut mark[s as usize]) {
                        changed = true;
                    }
                    v += 1;
                }
            }
            p += 1;
        }
    }
    i = 0;
    while i < nc {
        let mut out: Vec<u32> = Vec::new();
        let mut v = 0;
        while v < n {
            // A reverse pair's `f` value is seeded at the cut, not read from `avail`.
            if mark[i][v] && !feq_f(&c.inv[i].feqs, v as u32) {
                out.push(v as u32);
            }
            v += 1;
        }
        frames[i].1 = out;
        i += 1;
    }
}

/// One cut's `(live g values, f values its relation reads)`, both sorted.
pub type CutFrame = (Vec<u32>, Vec<u32>);

/// `(live, avail)` per cut (`check_paths_trace_frames`).
fn cut_frames(f: &SsaFunction, sf: &Env, c: &CutCert, live: Vec<Vec<u32>>) -> Vec<CutFrame> {
    let entry = find_cut(&c.cuts, 0);
    let n = f.val_types.len();
    let mut out: Vec<CutFrame> = Vec::with_capacity(c.cuts.len());
    let mut i = 0;
    while i < c.cuts.len() {
        let mut mark: Vec<bool> = Vec::new();
        mark.resize(n, false);
        if i as u32 == entry {
            if !f.blocks.is_empty() {
                let ps = &f.blocks[0].params;
                let mut k = 0;
                while k < ps.len() {
                    if (ps[k].0 as usize) < n {
                        mark[ps[k].0 as usize] = true;
                    }
                    k += 1;
                }
            }
        } else {
            let eqs = &c.inv[i].eqs;
            let mut k = 0;
            while k < eqs.len() {
                mark_expr(sf, c, &eqs[k].1, &mut mark);
                k += 1;
            }
            if i < live.len() {
                k = 0;
                while k < live[i].len() {
                    let v = live[i][k];
                    if find_eq(eqs, v) == NONE && !feq_g(&c.inv[i].feqs, v) && (v as usize) < n && !is_konst(sf, v) {
                        mark[v as usize] = true;
                    }
                    k += 1;
                }
            }
        }
        let mut avail: Vec<u32> = Vec::new();
        let mut v = 0;
        while v < n {
            if mark[v] {
                avail.push(v as u32);
            }
            v += 1;
        }
        let lv = if i < live.len() { live[i].clone() } else { Vec::new() };
        out.push((lv, avail));
        i += 1;
    }
    out
}

/// Mark the non-constant `f` values `e` reads.
fn mark_expr(sf: &Env, c: &CutCert, e: &ValExpr, mark: &mut [bool]) {
    let u = match e {
        ValExpr::Val(u)
        | ValExpr::UnboxI64(u)
        | ValExpr::BoxI64(u)
        | ValExpr::UnboxF64(u)
        | ValExpr::BoxF64(u)
        | ValExpr::TupleField(u, _)
        | ValExpr::MatchCtx(u) => *u,
        ValExpr::Const(_) => NONE,
        ValExpr::Pure(nn) => {
            let mut k = 0;
            while k <= *nn as usize && k < c.pure.len() {
                if let Leaf::FVal(x) = &c.pure[k].a {
                    mark_val(sf, *x, mark);
                }
                if let Leaf::FVal(x) = &c.pure[k].b {
                    mark_val(sf, *x, mark);
                }
                k += 1;
            }
            NONE
        }
    };
    if u != NONE {
        mark_val(sf, u, mark);
    }
}

fn mark_val(sf: &Env, u: u32, mark: &mut [bool]) {
    if (u as usize) < mark.len() && !is_konst(sf, u) {
        mark[u as usize] = true;
    }
}

fn check_paths_trace_run(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> (Diag, Vec<PathTrace>, Vec<Vec<bool>>) {
    let mut d = Diag { code: VALID, path: NONE, block: NONE, row: NONE, f_side: false };
    let av = match avail_info(f) {
        Some(a) => a,
        None => {
            d.code = super::REJECT_VERIFY;
            return (d, Vec::new(), Vec::new());
        }
    };
    let sf = env_new(f);
    let sg = env_new(g);
    let live = live_at_cuts(g, &sg, c);
    let bs_float = uses_match_ctx(c);
    let ctx_mode = ctx_modes(c);
    let mut st = St { sf, sg, live, lits: Vec::new(), sws: Vec::new(), bars: Vec::new(), next_bar: 0, at: (NONE, NONE, false), owe: NONE, bs_float, g_start: false, f_heap: false, ctx_mode, demote: (NONE, NONE), lit_src: Vec::new(), cur_step: 0, pairs: Vec::new(), decs: Vec::new(), tdecs: Vec::new(), owe_dec: NONE, inf_fact: NONE, traces: Vec::new() };
    // A per-cut rejection reports the cut index as `block` and the `g` value as `row`.
    let (base, bad_cut, bad_val) = cuts_avail(f, g, &av, &st, c);
    if base != VALID {
        d.block = bad_cut;
        d.row = bad_val;
    }
    let mut ar = Arena::new();
    let mut code = base;
    // Context claims are an inductive invariant: assume every one, check every path, drop a
    // claim a path end refutes and check again (at most one round per `MatchCtx` entry, since
    // claims are only ever dropped).
    let mut again = true;
    while again {
        again = false;
        st.traces = Vec::new();
        code = base;
        if code == VALID {
            code = entry_ok(&mut ar, f, g, &st, c);
        }
        code = paths_all(&mut ar, f, g, &mut st, c, code, &mut d);
        if code == REJECT_END && st.demote.0 != NONE {
            st.ctx_mode[st.demote.0 as usize][st.demote.1 as usize] = false;
            st.demote = (NONE, NONE);
            again = true;
        }
    }
    if ar.overflow {
        code = REJECT_SIZE;
    }
    d.code = code;
    let traces = core::mem::take(&mut st.traces);
    let modes = core::mem::take(&mut st.ctx_mode);
    (d, traces, modes)
}

/// The initial context claims: every `MatchCtx` entry, except at the entry cut (no path
/// enters it).
fn ctx_modes(c: &CutCert) -> Vec<Vec<bool>> {
    let entry = find_cut(&c.cuts, 0);
    let mut out: Vec<Vec<bool>> = Vec::with_capacity(c.inv.len());
    let mut i = 0;
    while i < c.inv.len() {
        let mut row: Vec<bool> = Vec::with_capacity(c.inv[i].eqs.len());
        let mut e = 0;
        while e < c.inv[i].eqs.len() {
            let m = matches!(c.inv[i].eqs[e].1, ValExpr::MatchCtx(_)) && i as u32 != entry;
            row.push(m);
            e += 1;
        }
        out.push(row);
        i += 1;
    }
    out
}

/// Run every path of `c` (from `code`, which a failed earlier check leaves non-`VALID`),
/// recording where the first rejection arose in `d`.
fn paths_all(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, code0: u8, d: &mut Diag) -> u8 {
    let mut code = code0;
    let mut p = 0;
    while p < c.paths.len() && code == VALID {
        env_reset(&mut st.sf);
        env_reset(&mut st.sg);
        st.at = (NONE, NONE, false);
        st.inf_fact = NONE;
        code = path(ar, f, g, st, c, &c.paths[p]);
        if code == VALID {
            let pairs = core::mem::take(&mut st.pairs);
            let decisions = core::mem::take(&mut st.decs);
            let tgt_decisions = core::mem::take(&mut st.tdecs);
            let infeasible_fact = st.inf_fact;
            st.traces.push(PathTrace { pairs, decisions, tgt_decisions, infeasible_fact });
        }
        if code != VALID {
            d.path = p as u32;
            d.block = st.at.0;
            d.row = st.at.1;
            d.f_side = st.at.2;
        }
        // An overflowed arena answers 0 for every new node: never accept on it.
        if ar.overflow {
            code = REJECT_SIZE;
        }
        if ar.nodes.len() > ARENA_SOFT_LIMIT {
            ar.clear();
        }
        p += 1;
    }
    code
}
