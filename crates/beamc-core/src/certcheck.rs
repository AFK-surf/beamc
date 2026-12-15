//! The small checker (engine plan P1; certificate format `certfmt`, interface draft r1+).
//!
//! The only trusted judge of a certificate: engines (`opt_verify::sim`, the Mach segment engine)
//! generate certificates and are not trusted. The checker does no search: every judgement is
//! local to one path, from the start cut's contract to the end cut's, and every decision,
//! pairing, availability and liveness claim the engine derived is read from the certificate and
//! checked, not derived again.
//!
//! This file is the SSA → SSA side (`Side::SsaSsa`, C: `validate_cut`, P4 `cert.rs`). Its path
//! semantics are `opt_verify::sim`'s (module docs there) with these differences:
//! * **Decisions** (src = `f`): every `f` decision takes the next entry of `PathExt.decisions`
//!   and checks it: `Const` (the condition is that `Bool` constant), `FromTgt` (the `g` literal
//!   recorded at that step, of that kind, is the same node with the same polarity, or the
//!   complementary compare with the opposite polarity), `Owed` (same-exit rule, checked as in
//!   `sim`), `FromContract` (a `MatchCtx` eq of the start contract), `Resume` (a start on a
//!   live context). `FromFact` / `FromPath` are rejected on this side for now.
//! * **Tgt decisions** (`g` raising rows run as not raising) read `PathExt.tgt_decisions`.
//! * **Barriers** pair in order; each pair must be the certificate's next `(g step, f step)`.
//! * **Liveness**: a `g` value read before the path defines it must be listed in the start cut's
//!   `live` (and every listed value is checked at the end of every path into that cut).
//! * **Availability**: an `f` value read before the walk defines it must be a constant or listed
//!   in the start cut's `avail`; at the end of a path into cut `e`, every value of `e`'s `avail`
//!   must be defined on the walk or available at the start (a linear check per path instead of a
//!   dominator computation). The entry cut's `avail` must be `f` block 0's parameters.
//! * **Context claims** are the certificate's `IsCtx` claims (no fixpoint here).
//! * **Work**: before walking a path the checker charges its blocks' rows + terminators on both
//!   sides; over `MAX_WORK_FACTOR × (rows + blocks of f and g)` in total it rejects (`CC_WORK`).
//! * **Rank**: a path whose `f` walk is empty ends at a cut of strictly lower `cut_rank` than
//!   its start (no cycle of stutter-only cuts; one comparison per path, `CC_RANK`).

#![allow(
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::slow_vector_initialization,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::ptr_arg,
    clippy::if_same_then_else,
    clippy::nonminimal_bool,
    clippy::vec_init_then_push,
    clippy::manual_range_contains
)]

use crate::certfmt::{Cert, Claim, ContractExt, Decision, LitKind, PathExt, MAX_WORK_FACTOR};
use crate::opt_verify::cut::{
    check_structure, failure_row, find_cut, is_exit, CutCert, Leaf, PathCert, PathEnd,
    ValExpr,
};
use crate::opt_verify::shape::{same_instr_shape, same_term_shape};
use crate::opt_verify::share::{const_sym, is_const};
use crate::opt_verify::{REJECT_SIZE, VALID};
use crate::ssa::verify::{instr_defs, instr_edge, instr_uses, term_uses};
use crate::ssa::{BlockId, PrimOp, SsaFunction, SsaInstr, SsaTerm, SwitchKey, SwitchKind, ValId};
use crate::ssa_sym::ssa::{
    bif_call_key, instr_sym_ext as instr_sym, InstrSym, Kind, OP_BOX_I64, OP_BS_ENSURE_AT_LEAST, OP_BS_ENSURE_EXACTLY,
    OP_BS_GET_POSITION, OP_BS_START, OP_BS_TEST_TAIL, OP_BS_TEST_UNIT, OP_CMP, OP_FLOAT_BOX,
    OP_FLOAT_UNBOX, OP_LIST, OP_TUPLE_GET, OP_UNBOX_I64,
};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use crate::witness::ValFact;
use alloc::vec::Vec;

/// The E⁺ parts do not match the cut certificate (lengths, sorting).
pub const CC_FORMAT: u8 = 40;
/// A decision is missing, of the wrong kind, or does not justify the decision taken.
pub const CC_DECIDE: u8 = 41;
/// A barrier pair is missing or differs from the certificate's.
pub const CC_SYNC: u8 = 42;
/// A read value is neither defined on the path nor listed live / available at the start cut.
pub const CC_UNLISTED: u8 = 43;
/// The relation at the end of a path fails.
pub const CC_END: u8 = 44;
/// The entry cut's contract does not relate the parameters, or its `avail` is not `f`'s.
pub const CC_ENTRY: u8 = 45;
/// A bsm heap guard fails, or a start resumes a value not known to be a live context.
pub const CC_CTX: u8 = 46;
/// The work budget (`MAX_WORK_FACTOR`) is exhausted.
pub const CC_WORK: u8 = 47;
/// The structural check of the cut certificate failed (its code is not reported further).
pub const CC_STRUCTURE: u8 = 48;
/// An operand has no symbol.
pub const CC_UNDEF: u8 = 49;
/// A contract expression lacks the fact its denotation needs (`UnboxI64`: fixnum, `TupleField`:
/// tuple of larger arity, `UnboxF64`: float).
pub const CC_FACT: u8 = 50;
/// A path whose `f` walk is empty does not end at a cut of lower `cut_rank` than its start.
pub const CC_RANK: u8 = 51;
/// The target side is not covered: some segment's branch or failure arm, or some segment, has
/// no listed path (`check_mach`'s fail-closed target coverage), or two paths take the same arms.
pub const CC_COVER: u8 = 52;

const ARENA_SOFT_LIMIT: usize = 1 << 16;

/// Literal kinds recorded on the `g` path.
const L_FAILS: u8 = 0;
const L_COND: u8 = 1;

/// One side's symbols of the current path.
struct Env {
    env: Vec<u32>,
    touched: Vec<u32>,
    konst: Vec<(u32, u32)>,
    /// SSA copy roots, re-derived from the function alone: for a parameter `p` of a block whose
    /// only incoming edge (any kind) is a `Jump` passing `a`, `copy[p] = a`.
    copy: Vec<u32>,
}

fn copies(fun: &SsaFunction, n: usize) -> Vec<u32> {
    let nb = fun.blocks.len();
    let mut ins: Vec<u32> = Vec::new();
    ins.resize(nb, 0);
    let mut via: Vec<u32> = Vec::new();
    via.resize(nb, NONE);
    let mut b = 0;
    while b < nb {
        let ts = crate::opt_verify::cut::block_edges(&fun.blocks[b]);
        let mut k = 0;
        while k < ts.len() {
            let t = ts[k] as usize;
            if t < nb {
                ins[t] += 1;
            }
            k += 1;
        }
        let jt = match &fun.blocks[b].term {
            SsaTerm::Jump { target, .. } => target.0 as usize,
            _ => nb,
        };
        if jt < nb {
            via[jt] = b as u32;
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

/// The root of `u`'s copy chain among values not set on the current path (at most `copy.len()`
/// steps).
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

fn env_new(fun: &SsaFunction) -> Env {
    let n = fun.val_types.len();
    let mut konst: Vec<(u32, u32)> = Vec::new();
    konst.resize(n, (NONE, NONE));
    let mut b = 0;
    while b < fun.blocks.len() {
        let mut k = 0;
        while k < fun.blocks[b].instrs.len() {
            let ins = &fun.blocks[b].instrs[k];
            if is_const(ins) {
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
    Env {
        env,
        touched: Vec::new(),
        konst,
        copy,
    }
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
    const_sym(ar, fun, &fun.blocks[b as usize].instrs[k as usize])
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

fn sorted_strict(xs: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 1;
    while i < xs.len() && ok {
        if xs[i - 1] >= xs[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    G,
    F,
}

struct Bar {
    block: u32,
    row: u32,
    step: u32,
    args: Vec<u32>,
    raised: bool,
    outs: Vec<u32>,
}

/// A literal of the `g` path: node, polarity, kind (`L_*` or the switch), step.
struct Lit {
    node: u32,
    holds: bool,
    kind: u8,
    step: u32,
}

struct SwLit {
    scrut: u32,
    block: u32,
    step: u32,
    arm: u32,
}

enum Out {
    Edge(u32, Vec<u32>),
    Fail(u32),
    Exit,
    Bad(u8),
}

struct St {
    sf: Env,
    sg: Env,
    /// `f` values available on the current path (start cut's `avail`, then every definition).
    favail: Vec<bool>,
    ftouched: Vec<u32>,
    lits: Vec<Lit>,
    sws: Vec<SwLit>,
    bars: Vec<Bar>,
    next_bar: usize,
    next_pair: usize,
    next_dec: usize,
    next_tdec: usize,
    owe: u32,
    /// Index of the open `Owed` decision (its `discharged_at` is checked when it is taken).
    owe_at: u32,
    bs_float: bool,
    g_start: bool,
    f_heap: bool,
    cur_step: u32,
    /// Context symbols a successful start bound on the current path, per side.
    live_ctx_g: Vec<u32>,
    live_ctx_f: Vec<u32>,
}

/// Check certificate `cert` for pass input `f` and output `g`: `VALID` or a reject code.
pub fn check_ssa(f: &SsaFunction, g: &SsaFunction, cert: &Cert) -> u8 {
    check_ssa_work(f, g, cert, MAX_WORK_FACTOR).0
}

/// Rows + terminators of `f` and `g` (the unit of the work budget).
pub fn work_size(f: &SsaFunction, g: &SsaFunction) -> u64 {
    blocks_work(f) + blocks_work(g)
}

fn blocks_work(f: &SsaFunction) -> u64 {
    let mut n: u64 = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        n += f.blocks[b].instrs.len() as u64 + 1;
        b += 1;
    }
    n
}

fn walk_work(f: &SsaFunction, blocks: &[u32]) -> u64 {
    let mut n: u64 = 0;
    let mut i = 0;
    while i < blocks.len() {
        n += f.blocks[blocks[i] as usize].instrs.len() as u64 + 1;
        i += 1;
    }
    n
}

/// `check_ssa` with work factor `factor`; also returns the work charged (for measuring).
pub fn check_ssa_work(f: &SsaFunction, g: &SsaFunction, cert: &Cert, factor: u64) -> (u8, u64) {
    let c = &cert.cut;
    if check_structure(f, g, c) != VALID {
        return (dg!(1, CC_STRUCTURE), 0);
    }
    if cert.contracts.len() != c.inv.len()
        || cert.paths.len() != c.paths.len()
        || cert.cut_rank.len() != c.cuts.len()
    {
        return (dg!(1, CC_FORMAT), 0);
    }
    let budget = factor.saturating_mul(work_size(f, g));
    let mut work: u64 = 0;
    let fmt = contracts_ok(c, cert);
    if fmt != VALID {
        return (fmt, 0);
    }
    let mut st = St {
        sf: env_new(f),
        sg: env_new(g),
        favail: Vec::new(),
        ftouched: Vec::new(),
        lits: Vec::new(),
        sws: Vec::new(),
        bars: Vec::new(),
        next_bar: 0,
        next_pair: 0,
        next_dec: 0,
        next_tdec: 0,
        owe: NONE,
        owe_at: NONE,
        bs_float: uses_match_ctx(c),
        g_start: false,
        f_heap: false,
        cur_step: 0,
        live_ctx_g: Vec::new(),
        live_ctx_f: Vec::new(),
    };
    st.favail.resize(f.val_types.len(), false);
    let mut ar = Arena::new();
    let mut code = entry_ok(&mut ar, f, g, &mut st, cert);
    let mut p = 0;
    while p < c.paths.len() && code == VALID {
        // Charged before the walk, so an over-budget certificate costs at most one path more.
        work += walk_work(g, &c.paths[p].g_blocks) + walk_work(f, &c.paths[p].f_blocks);
        if work > budget {
            code = dg!(1, CC_WORK);
        } else {
            env_reset(&mut st.sf);
            env_reset(&mut st.sg);
            code = path(&mut ar, f, g, &mut st, cert, p);
            if ar.overflow {
                code = REJECT_SIZE;
            }
            if ar.nodes.len() > ARENA_SOFT_LIMIT {
                ar.clear();
            }
        }
        p += 1;
    }
    (code, work)
}

/// Contract lists are sorted, claims name `MatchCtx` eqs, and partial eqs have their facts.
fn contracts_ok(c: &CutCert, cert: &Cert) -> u8 {
    let mut code = VALID;
    let mut i = 0;
    while i < cert.contracts.len() && code == VALID {
        code = contract_code(c, i, &cert.contracts[i]);
        i += 1;
    }
    code
}

fn contract_code(c: &CutCert, i: usize, k: &ContractExt) -> u8 {
    if !sorted_strict(&k.avail) || !sorted_strict(&k.live) || !claims_ok(c, i, k) {
        dg!(1, CC_FORMAT)
    } else if !fact_premises(c, i) {
        dg!(1, CC_FACT)
    } else {
        VALID
    }
}

/// Claims name `f` values of the cut's `MatchCtx` eqs; the entry cut has none.
fn claims_ok(c: &CutCert, ci: usize, k: &ContractExt) -> bool {
    let entry = find_cut(&c.cuts, 0) as usize;
    let mut ok = !(ci == entry && !k.claims.is_empty());
    let mut i = 0;
    while i < k.claims.len() && ok {
        let Claim::IsCtx(u) = k.claims[i];
        let mut found = false;
        let mut e = 0;
        while e < c.inv[ci].eqs.len() {
            let hit = match &c.inv[ci].eqs[e].1 {
                ValExpr::MatchCtx(x) => *x == u,
                _ => false,
            };
            if hit {
                found = true;
            }
            e += 1;
        }
        ok = found;
        i += 1;
    }
    ok
}

fn fact_of(facts: &[(u32, ValFact)], u: u32) -> ValFact {
    let mut r = ValFact::Any;
    let mut i = 0;
    while i < facts.len() {
        if facts[i].0 == u {
            r = facts[i].1;
        }
        i += 1;
    }
    r
}

/// `fact` makes field `k` of a tuple defined.
fn tuple_field_ok(fact: ValFact, k: u32) -> bool {
    match fact {
        ValFact::Tuple { arity } => k < arity,
        _ => false,
    }
}

/// Every partial `ValExpr` of cut `ci`'s eqs has the fact that makes it defined.
fn fact_premises(c: &CutCert, ci: usize) -> bool {
    let facts = &c.inv[ci].facts;
    let mut ok = true;
    let mut e = 0;
    while e < c.inv[ci].eqs.len() && ok {
        ok = match &c.inv[ci].eqs[e].1 {
            ValExpr::UnboxI64(u) => fixnum(fact_of(facts, *u)),
            ValExpr::TupleField(u, k) => tuple_field_ok(fact_of(facts, *u), *k),
            ValExpr::UnboxF64(u) => fact_of(facts, *u) == ValFact::Float,
            _ => true,
        };
        e += 1;
    }
    ok
}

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

fn claimed(k: &ContractExt, u: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < k.claims.len() {
        let Claim::IsCtx(x) = k.claims[i];
        if x == u {
            found = true;
        }
        i += 1;
    }
    found
}

/// Entry cut: `avail` is exactly `f` block 0's parameters (sorted) and `g`'s parameters are
/// related positionally to `f`'s.
fn entry_ok(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert) -> u8 {
    let c = &cert.cut;
    let ci = find_cut(&c.cuts, 0);
    if ci == NONE || f.blocks.is_empty() || g.blocks.is_empty() {
        return dg!(1, CC_ENTRY);
    }
    let k = &cert.contracts[ci as usize];
    let fp = &f.blocks[0].params;
    let gp = &g.blocks[0].params;
    if gp.len() != fp.len() || k.avail.len() != fp.len() {
        return dg!(1, CC_ENTRY);
    }
    let mut ps: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < fp.len() {
        ps.push(fp[i].0);
        i += 1;
    }
    sort_u32(&mut ps);
    if ps != k.avail {
        return dg!(1, CC_ENTRY);
    }
    set_avail(st, &k.avail);
    let code = entry_live(ar, f, st, c, ci as usize, &k.live, gp, fp);
    clear_avail(st);
    code
}

/// Each live `g` entry param denotes the matching `f` entry param.
fn entry_live(ar: &mut Arena, f: &SsaFunction, st: &St, c: &CutCert, ci: usize, live: &[u32], gp: &[ValId], fp: &[ValId]) -> u8 {
    let mut code = VALID;
    let mut i = 0;
    while i < gp.len() && code == VALID {
        code = entry_param(ar, f, st, c, ci, live, gp[i].0, fp[i].0);
        i += 1;
    }
    code
}

fn entry_param(ar: &mut Arena, f: &SsaFunction, st: &St, c: &CutCert, ci: usize, live: &[u32], v: u32, fv: u32) -> u8 {
    if has_sorted(live, v) {
        let want = ar.intern(Node::Val(fv));
        let got = inv_sym(ar, f, st, c, ci, v);
        if got != want {
            dg!(1, CC_ENTRY)
        } else {
            VALID
        }
    } else {
        VALID
    }
}

fn sort_u32(xs: &mut Vec<u32>) {
    // Insertion sort (parameter lists are short).
    let mut i = 1;
    while i < xs.len() {
        let x = xs[i];
        let mut j = i;
        while j > 0 && xs[j - 1] > x {
            xs[j] = xs[j - 1];
            j -= 1;
        }
        xs[j] = x;
        i += 1;
    }
}

fn set_avail(st: &mut St, xs: &[u32]) {
    let mut i = 0;
    while i < xs.len() {
        let u = xs[i] as usize;
        if u < st.favail.len() && !st.favail[u] {
            st.favail[u] = true;
            st.ftouched.push(xs[i]);
        }
        i += 1;
    }
}

fn mark_avail(st: &mut St, u: u32) {
    let i = u as usize;
    if i < st.favail.len() && !st.favail[i] {
        st.favail[i] = true;
        st.ftouched.push(u);
    }
}

fn clear_avail(st: &mut St) {
    let mut i = 0;
    while i < st.ftouched.len() {
        st.favail[st.ftouched[i] as usize] = false;
        i += 1;
    }
    st.ftouched = Vec::new();
}

/// `f`'s symbol of `u`: defined on the walk, a constant, or available at the start cut.
fn f_sym(ar: &mut Arena, f: &SsaFunction, st: &St, u0: u32) -> u32 {
    if (u0 as usize) >= st.sf.env.len() {
        return NONE;
    }
    // A value not set on the walk stands for the root of its copy chain (`p = a` where `p` is
    // defined; `a` dominates `p`, so `p` available ⇒ `a` available).
    let u = copy_root(&st.sf, u0);
    let i = u as usize;
    if st.sf.env[i] != NONE {
        st.sf.env[i]
    } else if is_konst(&st.sf, u) {
        konst_sym(ar, f, &st.sf, u)
    } else if st.favail[i] || st.favail[u0 as usize] {
        ar.intern(Node::Val(u))
    } else {
        NONE
    }
}

fn start_sym(ar: &mut Arena, x: u32) -> u32 {
    if x != NONE && (x as usize) < ar.nodes.len() && matches!(ar.get(x), Node::Op(OP_BS_START, _, _)) {
        x
    } else {
        ar.intern(Node::Op(OP_BS_START, x, NONE))
    }
}

fn denote(ar: &mut Arena, f: &SsaFunction, st: &St, c: &CutCert, e: &ValExpr) -> u32 {
    match e {
        ValExpr::Val(u) => f_sym(ar, f, st, *u),
        ValExpr::Const(u) => {
            if is_konst(&st.sf, *u) {
                konst_sym(ar, f, &st.sf, *u)
            } else {
                NONE
            }
        }
        ValExpr::Pure(n) => denote_pure(ar, f, st, c, *n as usize),
        ValExpr::UnboxI64(u) => unary(ar, f, st, *u, OP_UNBOX_I64),
        ValExpr::BoxI64(u) => unary(ar, f, st, *u, OP_BOX_I64),
        ValExpr::TupleField(u, k) => {
            let x = f_sym(ar, f, st, *u);
            if x == NONE {
                NONE
            } else {
                let i = ar.intern(Node::Int(*k as i64));
                ar.intern(Node::Op(OP_TUPLE_GET, x, i))
            }
        }
        ValExpr::UnboxF64(u) => unary(ar, f, st, *u, OP_FLOAT_UNBOX),
        ValExpr::BoxF64(u) => unary(ar, f, st, *u, OP_FLOAT_BOX),
        ValExpr::MatchCtx(u) => {
            let x = f_sym(ar, f, st, *u);
            if x == NONE {
                NONE
            } else {
                start_sym(ar, x)
            }
        }
    }
}

fn unary(ar: &mut Arena, f: &SsaFunction, st: &St, u: u32, op: u16) -> u32 {
    let x = f_sym(ar, f, st, u);
    if x == NONE {
        NONE
    } else {
        ar.intern(Node::Op(op, x, NONE))
    }
}

fn leaf_sym(ar: &mut Arena, f: &SsaFunction, st: &St, built: &[u32], l: &Leaf) -> u32 {
    match l {
        Leaf::FVal(u) => f_sym(ar, f, st, *u),
        Leaf::Node(k) => {
            if (*k as usize) < built.len() {
                built[*k as usize]
            } else {
                NONE
            }
        }
        Leaf::Int(i) => ar.intern(Node::Int(*i)),
        Leaf::Absent => NONE,
    }
}

fn denote_pure(ar: &mut Arena, f: &SsaFunction, st: &St, c: &CutCert, n: usize) -> u32 {
    if n >= c.pure.len() {
        return NONE;
    }
    let mut built: Vec<u32> = Vec::with_capacity(n + 1);
    let mut k = 0;
    while k <= n {
        let p = &c.pure[k];
        let a = leaf_sym(ar, f, st, &built, &p.a);
        let b = leaf_sym(ar, f, st, &built, &p.b);
        let bad = (a == NONE && !matches!(p.a, Leaf::Absent))
            || (b == NONE && !matches!(p.b, Leaf::Absent));
        let s = if bad { NONE } else { ar.intern(Node::Op(p.op, a, b)) };
        built.push(s);
        k += 1;
    }
    built[n]
}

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

fn inv_sym(ar: &mut Arena, f: &SsaFunction, st: &St, c: &CutCert, ci: usize, v: u32) -> u32 {
    let k = find_eq(&c.inv[ci].eqs, v);
    if k == NONE {
        f_sym(ar, f, st, v)
    } else {
        denote(ar, f, st, c, &c.inv[ci].eqs[k as usize].1)
    }
}

/// `g`'s symbol of `v` on a path from cut `ci`: defined on the path, a constant, or listed live
/// at `ci` and related by the contract to `f`'s start state.
fn g_sym(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, v: u32) -> u32 {
    let i = v as usize;
    if i >= st.sg.env.len() {
        NONE
    } else if st.sg.env[i] != NONE {
        st.sg.env[i]
    } else if is_konst(&st.sg, v) {
        konst_sym(ar, g, &st.sg, v)
    } else if has_sorted(&cert.contracts[ci].live, v) {
        let s = inv_sym(ar, f, st, &cert.cut, ci, v);
        env_set(&mut st.sg, v, s);
        s
    } else {
        NONE
    }
}

fn sym_of(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, role: Role, v: u32) -> u32 {
    match role {
        Role::G => g_sym(ar, f, g, st, cert, ci, v),
        Role::F => f_sym(ar, f, st, v),
    }
}

fn syms_of(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, role: Role, vs: &[ValId]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(vs.len());
    let mut i = 0;
    while i < vs.len() {
        out.push(sym_of(ar, f, g, st, cert, ci, role, vs[i].0));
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
        Role::F => {
            env_set(&mut st.sf, v, s);
            mark_avail(st, v);
        }
    }
}

fn negated_cmp(a: Node, b: Node) -> bool {
    match (a, b) {
        (Node::Op(p, x, y), Node::Op(q, u, w)) => {
            p >= OP_CMP
                && q >= OP_CMP
                && p - OP_CMP < 6
                && q - OP_CMP < 6
                && (p - OP_CMP) ^ 1 == q - OP_CMP
                && x == u
                && y == w
        }
        _ => false,
    }
}

/// The literal of the `g` path recorded at `step` with kind `kind`.
fn lit_at(st: &St, step: u32, kind: u8) -> usize {
    let mut found = usize::MAX;
    let mut i = 0;
    while i < st.lits.len() && found == usize::MAX {
        if st.lits[i].step == step && st.lits[i].kind == kind {
            found = i;
        }
        i += 1;
    }
    found
}

/// Does decision `d` justify `cond == holds` (a fallible or branch decision)?
fn justifies(ar: &Arena, st: &St, cert: &Cert, ci: usize, d: Decision, cond: u32, holds: bool, ctx_fails: &[u32]) -> bool {
    match d {
        Decision::Const => match ar.get(cond) {
            Node::BoolC(b) => b == holds,
            _ => false,
        },
        Decision::FromTgt {
            step,
            kind,
            polarity,
            negated,
        } => {
            let k = match kind {
                LitKind::Fails => L_FAILS,
                LitKind::Cond => L_COND,
                LitKind::Switch(_) => 255,
            };
            let i = lit_at(st, step, k);
            if i == usize::MAX || st.lits[i].holds != polarity {
                false
            } else if !negated {
                st.lits[i].node == cond && polarity == holds
            } else {
                polarity != holds && negated_cmp(ar.get(st.lits[i].node), ar.get(cond))
            }
        }
        Decision::FromContract { eq } => {
            let eqs = &cert.cut.inv[ci].eqs;
            (eq as usize) < eqs.len()
                && (eq as usize) < ctx_fails.len()
                && ctx_fails[eq as usize] == cond
                && !holds
        }
        _ => false,
    }
}

/// The next `f` decision of the path (`NONE`-safe).
fn next_dec(st: &mut St, px: &PathExt) -> Option<Decision> {
    if st.next_dec < px.decisions.len() {
        let d = px.decisions[st.next_dec];
        st.next_dec += 1;
        Some(d)
    } else {
        None
    }
}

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

/// `f`'s barrier row `a` pairs with `g`'s barrier row `b`: same shape up to exit labels, or equal
/// `bif_call_key`s (a `CallBif m:n(args)` against its `Prim Bif{_, m, n}` form, either side;
/// operand symbols are compared by the caller). Both lift to the same full-SSA row
/// (`CoreToFullSsa.lean`: no edge -> `callImport m n`, edge -> `prim (callBif m n)`; the
/// `InlineBif` kind is not read), so they are the same barrier.
fn barrier_shapes_pair(a: &SsaInstr, b: &SsaInstr) -> bool {
    if same_instr_shape(&erase_edge(a), &erase_edge(b)) {
        true
    } else {
        match (bif_call_key(a), bif_call_key(b)) {
            (Some((m, n, k, e)), Some((m2, n2, k2, e2))) => m == m2 && n == n2 && k == k2 && e.is_some() == e2.is_some(),
            _ => false,
        }
    }
}

fn barrier(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, px: &PathExt, role: Role, b: usize, k: usize, args: Vec<u32>, raised: bool) -> u8 {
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
            st.bars.push(Bar {
                block: b as u32,
                row: k as u32,
                step,
                args,
                raised,
                outs,
            });
            VALID
        }
        Role::F => {
            let i = st.next_bar;
            if i >= st.bars.len() || st.next_pair >= px.pairs.len() {
                return dg!(1, CC_SYNC);
            }
            let (pg, pf) = px.pairs[st.next_pair];
            st.next_pair += 1;
            st.next_bar += 1;
            let gb = &st.bars[i];
            let gins = &g.blocks[gb.block as usize].instrs[gb.row as usize];
            if pg != gb.step
                || pf != st.cur_step
                || gb.raised != raised
                || gb.args != args
                || gb.outs.len() != defs.len()
                || !barrier_shapes_pair(ins, gins)
            {
                return dg!(1, CC_SYNC);
            }
            let mut d = 0;
            while d < defs.len() {
                if !raised {
                    let o = st.bars[i].outs[d];
                    env_set(&mut st.sf, defs[d].0, o);
                    mark_avail(st, defs[d].0);
                }
                d += 1;
            }
            VALID
        }
    }
}

fn is_start_sym(ar: &Arena, x: u32) -> bool {
    x != NONE && (x as usize) < ar.nodes.len() && matches!(ar.get(x), Node::Op(OP_BS_START, _, _))
}

fn bs_start(ar: &mut Arena, ins: &SsaInstr, args: &[u32]) -> Option<InstrSym> {
    match ins {
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsStartMatch,
            args: pargs,
            fail: Some(t),
        } if dsts.len() == 1 && pargs.len() == 1 && args.len() == 1 => {
            let s = start_sym(ar, args[0]);
            let fl = ar.intern(Node::Fails(OP_BS_START, args[0], NONE));
            let mut defs = Vec::new();
            defs.push((dsts[0], s));
            Some(InstrSym {
                kind: Kind::Fallible,
                defs,
                fails: fl,
                exit: Some(*t),
            })
        }
        // A no-fail start on a context this side already started resumes it: `Prim.eval
        // .bsStartMatch [ctx]` returns `[ctx]` and leaves the process unchanged when `getCtx` finds
        // it, and the caller rejects (CC_CTX) unless the context is live on this path. Any other
        // no-fail start stays a barrier.
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsStartMatch,
            args: pargs,
            fail: None,
        } if dsts.len() == 1 && pargs.len() == 1 && args.len() == 1 && is_start_sym(ar, args[0]) => {
            let mut defs = Vec::new();
            defs.push((dsts[0], args[0]));
            Some(InstrSym {
                kind: Kind::Pure,
                defs,
                fails: NONE,
                exit: None,
            })
        }
        _ => None,
    }
}

/// A floating row with this value node neither reads nor writes the heap.
fn heap_free_op(op: u16) -> bool {
    use crate::ssa_sym::ssa::{
        OP_ADD_I64, OP_ADD_I64_WRAP, OP_CONS_HEAD, OP_CONS_TAIL, OP_EQ_I64, OP_IS_TAGGED_TUPLE,
        OP_LT_I64, OP_MUL_I64, OP_MUL_I64_WRAP, OP_SUB_I64, OP_SUB_I64_WRAP, OP_TEST_ARITY,
        OP_TYPE_TEST,
    };
    op == OP_ADD_I64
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
        || (op >= OP_TYPE_TEST && op < OP_CMP + 100)
}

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
        Node::Op(op, _, _) => !heap_free_op(op),
        _ => false,
    }
}

/// `p0`, or `[p0, unit]` when the read has a unit.
fn param_node(ar: &mut Arena, p0: u32, unit: u32) -> u32 {
    if unit == NONE {
        p0
    } else {
        ar.intern(Node::Op(OP_LIST, p0, unit))
    }
}

fn bs_read(ar: &mut Arena, ins: &SsaInstr, args: &[u32], epoch: usize) -> Option<InstrSym> {
    match ins {
        SsaInstr::Prim {
            dsts,
            op,
            args: pargs,
            fail: None,
        } if dsts.len() == 1 && pargs.len() == 1 && args.len() == 1 => {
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
            let pi = param_node(ar, p0, unit);
            let ei = ar.intern(Node::Int(epoch as i64));
            let l = ar.intern(Node::Op(OP_LIST, pi, ei));
            let s = ar.intern(Node::Op(code, args[0], l));
            let mut defs = Vec::new();
            defs.push((dsts[0], s));
            Some(InstrSym {
                kind: Kind::Pure,
                defs,
                fails: NONE,
                exit: None,
            })
        }
        _ => None,
    }
}

fn contains(xs: &[u32], x: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == x {
            found = true;
        }
        i += 1;
    }
    found
}

/// Run row `k` of block `b`. Returns the code and whether the block was left.
fn run_row(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, px: &PathExt, ctx_fails: &[u32], role: Role, b: usize, k: usize, args: Vec<u32>, takes: bool, edge_t: u32) -> (u8, bool) {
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
    // A start resumes only a live context: claimed at the start cut, bound by a `MatchCtx` eq
    // (`g`), or bound by an earlier successful start of this side on this path.
    let resumes = is_start && args.len() == 1 && is_start_sym(ar, args[0]);
    if resumes {
        let live = match role {
            Role::G => contains(&st.live_ctx_g, args[0]),
            Role::F => contains(&st.live_ctx_f, args[0]),
        };
        if !live {
            return (dg!(1, CC_CTX), false);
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
    let raising = s.kind == Kind::Raising && s.exit.is_none() && s.fails != NONE && one_def && !has_edge;
    // A raising row floats only when the certificate says which literal guards it.
    let mut guarded = false;
    if raising {
        match role {
            Role::G => {
                if st.next_tdec < px.tgt_decisions.len() && px.tgt_decisions[st.next_tdec].0 == st.cur_step {
                    let d = px.tgt_decisions[st.next_tdec].1;
                    st.next_tdec += 1;
                    if !justifies(ar, st, cert, ci, d, s.fails, false, ctx_fails) {
                        return (dg!(1, CC_DECIDE), false);
                    }
                    guarded = true;
                }
            }
            Role::F => {
                // Guarded iff the next certificate pair is not this row.
                let pairs_here = st.next_pair < px.pairs.len() && px.pairs[st.next_pair].1 == st.cur_step;
                if !pairs_here {
                    match next_dec(st, px) {
                        Some(d) => {
                            if !justifies(ar, st, cert, ci, d, s.fails, false, ctx_fails) {
                                return (dg!(1, CC_DECIDE), false);
                            }
                            guarded = true;
                        }
                        None => return (dg!(1, CC_DECIDE), false),
                    }
                }
            }
        }
    }
    if st.bs_float {
        let fresh = is_start && !resumes;
        let heap = !resumes && touches_heap(ar, ins, &s, floating || guarded);
        let bad = match role {
            Role::G => st.g_start && heap,
            Role::F => fresh && !takes && st.f_heap,
        };
        if bad {
            return (dg!(1, CC_CTX), false);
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
        (VALID, false)
    } else if floating {
        let r = floating_row(ar, st, cert, ci, px, ctx_fails, role, &s, takes, has_edge, edge_t, resumes);
        if r.0 == VALID && !r.1 && is_start {
            // A start that succeeded binds a live context on this side.
            let sym = s.defs[0].1;
            match role {
                Role::G => st.live_ctx_g.push(sym),
                Role::F => st.live_ctx_f.push(sym),
            }
        }
        r
    } else if st.owe != NONE {
        (dg!(1, CC_DECIDE), false)
    } else if guarded {
        set_sym(st, role, s.defs[0].0 .0, s.defs[0].1);
        (VALID, false)
    } else {
        let code = barrier(ar, f, g, st, px, role, b, k, args, takes);
        if raising && role == Role::G && code == VALID {
            let step = st.cur_step;
            st.lits.push(Lit {
                node: s.fails,
                holds: false,
                kind: L_FAILS,
                step,
            });
        }
        (code, takes)
    }
}

/// A floating row (pure, or fallible with an exit edge).
fn floating_row(ar: &mut Arena, st: &mut St, cert: &Cert, ci: usize, px: &PathExt, ctx_fails: &[u32], role: Role, s: &InstrSym, takes: bool, has_edge: bool, edge_t: u32, resumes: bool) -> (u8, bool) {
    if s.fails != NONE {
        match role {
            Role::G => {
                let step = st.cur_step;
                st.lits.push(Lit {
                    node: s.fails,
                    holds: takes,
                    kind: L_FAILS,
                    step,
                });
            }
            Role::F => {
                let d = match next_dec(st, px) {
                    Some(d) => d,
                    None => return (dg!(1, CC_DECIDE), false),
                };
                match d {
                    Decision::Owed { target, discharged_at } => {
                        // Same-exit rule: an undecided fallible row run as not failing because a
                        // later row of this block fails into the same block.
                        if takes || !has_edge || target != edge_t || (st.owe != NONE && st.owe != edge_t) {
                            return (dg!(1, CC_DECIDE), false);
                        }
                        st.owe = edge_t;
                        st.owe_at = discharged_at;
                        st_set_def(st, role, s);
                        return (VALID, false);
                    }
                    Decision::Resume => {
                        if !(resumes && !takes) {
                            return (dg!(1, CC_DECIDE), false);
                        }
                    }
                    _ => {
                        if !justifies(ar, st, cert, ci, d, s.fails, takes, ctx_fails) {
                            return (dg!(1, CC_DECIDE), false);
                        }
                    }
                }
            }
        }
    }
    if takes {
        if st.owe == NONE || st.owe == edge_t {
            if st.owe != NONE && st.owe_at != st.cur_step {
                return (dg!(1, CC_DECIDE), false);
            }
            st.owe = NONE;
            st.owe_at = NONE;
            (VALID, true)
        } else {
            (dg!(1, CC_DECIDE), false)
        }
    } else {
        st_set_def(st, role, s);
        (VALID, false)
    }
}

fn st_set_def(st: &mut St, role: Role, s: &InstrSym) {
    set_sym(st, role, s.defs[0].0 .0, s.defs[0].1);
}

fn run_block(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, px: &PathExt, ctx_fails: &[u32], role: Role, b: usize, arm: u32, base: u32) -> Out {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let blk = &fun.blocks[b];
    let mut code = VALID;
    let mut out = Out::Bad(dg!(1, CC_UNDEF));
    let mut left = false;
    let mut edge_no: u32 = 0;
    st.owe = NONE;
    st.owe_at = NONE;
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
        let args = syms_of(ar, f, g, st, cert, ci, role, &uses);
        if any_none(&args) {
            code = dg!(1, CC_UNLISTED);
        } else {
            let et = match edge {
                Some(t) => t.0,
                None => NONE,
            };
            st.cur_step = base + k as u32;
            let r = run_row(ar, f, g, st, cert, ci, px, ctx_fails, role, b, k, args, takes, et);
            code = r.0;
            left = r.1;
            if left && code == VALID {
                out = match edge {
                    Some(t) => Out::Fail(t.0),
                    None => Out::Bad(dg!(1, CC_UNDEF)),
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
        return Out::Bad(dg!(1, CC_DECIDE));
    }
    if arm < edge_no {
        return Out::Bad(dg!(1, CC_UNDEF));
    }
    st.cur_step = base + blk.instrs.len() as u32;
    run_term(ar, f, g, st, cert, ci, px, ctx_fails, role, b, &blk.term, arm - edge_no)
}

fn run_term(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, px: &PathExt, ctx_fails: &[u32], role: Role, b: usize, t: &SsaTerm, arm: u32) -> Out {
    match t {
        SsaTerm::Jump { target, args } => {
            let a = syms_of(ar, f, g, st, cert, ci, role, args);
            if any_none(&a) {
                Out::Bad(dg!(1, CC_UNLISTED))
            } else {
                Out::Edge(target.0, a)
            }
        }
        SsaTerm::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let cs = sym_of(ar, f, g, st, cert, ci, role, cond.0);
            let (tgt, args) = if arm == 0 {
                (then_bb.0, then_args)
            } else {
                (else_bb.0, else_args)
            };
            let a = syms_of(ar, f, g, st, cert, ci, role, args);
            if cs == NONE || any_none(&a) {
                return Out::Bad(dg!(1, CC_UNLISTED));
            }
            match role {
                Role::G => {
                    let step = st.cur_step;
                    st.lits.push(Lit {
                        node: cs,
                        holds: arm == 0,
                        kind: L_COND,
                        step,
                    });
                }
                Role::F => {
                    let ok = match next_dec(st, px) {
                        Some(d) => justifies(ar, st, cert, ci, d, cs, arm == 0, ctx_fails),
                        None => false,
                    };
                    if !ok {
                        return Out::Bad(dg!(1, CC_DECIDE));
                    }
                }
            }
            Out::Edge(tgt, a)
        }
        SsaTerm::Switch {
            val,
            cases,
            default,
            default_args,
            ..
        } => {
            let vs = sym_of(ar, f, g, st, cert, ci, role, val.0);
            let (tgt, args) = if (arm as usize) < cases.len() {
                (cases[arm as usize].target.0, &cases[arm as usize].args)
            } else {
                (default.0, default_args)
            };
            let a = syms_of(ar, f, g, st, cert, ci, role, args);
            if vs == NONE || any_none(&a) {
                return Out::Bad(dg!(1, CC_UNLISTED));
            }
            match role {
                Role::G => {
                    let step = st.cur_step;
                    st.sws.push(SwLit {
                        scrut: vs,
                        block: b as u32,
                        step,
                        arm,
                    });
                }
                Role::F => {
                    let ok = match next_dec(st, px) {
                        Some(Decision::FromTgt {
                            step,
                            kind: LitKind::Switch(darm),
                            ..
                        }) => switch_ok(g, st, t, vs, arm, step, darm),
                        _ => false,
                    };
                    if !ok {
                        return Out::Bad(dg!(1, CC_DECIDE));
                    }
                }
            }
            Out::Edge(tgt, a)
        }
        _ => Out::Exit,
    }
}

fn switch_ok(g: &SsaFunction, st: &St, t: &SsaTerm, scrut: u32, arm: u32, step: u32, darm: u32) -> bool {
    let mut ok = false;
    let mut i = 0;
    while i < st.sws.len() {
        let w = &st.sws[i];
        if w.step == step && w.scrut == scrut && w.arm == arm && darm == arm {
            ok = same_switch(t, &g.blocks[w.block as usize].term);
        }
        i += 1;
    }
    ok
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

fn same_switch(a: &SsaTerm, b: &SsaTerm) -> bool {
    match (a, b) {
        (
            SsaTerm::Switch {
                kind: ka, cases: ca, ..
            },
            SsaTerm::Switch {
                kind: kb, cases: cb, ..
            },
        ) => {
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

fn bind(fun: &SsaFunction, st: &mut St, role: Role, b: usize, args: &[u32]) -> u8 {
    let ps = &fun.blocks[b].params;
    if ps.len() != args.len() {
        return dg!(1, CC_UNDEF);
    }
    let mut i = 0;
    while i < ps.len() {
        set_sym(st, role, ps[i].0, args[i]);
        i += 1;
    }
    VALID
}

fn run_side(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, px: &PathExt, ctx_fails: &[u32], role: Role, blocks: &[u32], arms: &[u32]) -> Out {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let mut last = Out::Bad(dg!(1, CC_UNDEF));
    let mut base: u32 = 0;
    let mut i = 0;
    let mut stop = false;
    while i < blocks.len() && !stop {
        let b = blocks[i] as usize;
        let o = run_block(ar, f, g, st, cert, ci, px, ctx_fails, role, b, arms[i], base);
        base += fun.blocks[b].instrs.len() as u32 + 1;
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

/// Check path `pi` of the certificate.
/// A `MatchCtx(u)` eq `(v, u)` of the start cut: `f`'s start on `u` succeeds (its fails node is
/// returned); a claimed `u` is a live context on `f`; `g`'s `v` is a live context on `g`.
fn ctx_eq(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, k: &ContractExt, u: u32, v: u32) -> (u8, u32) {
    let x = f_sym(ar, f, st, u);
    if x == NONE {
        (dg!(1, CC_UNLISTED), NONE)
    } else {
        let fl = ar.intern(Node::Fails(OP_BS_START, x, NONE));
        if claimed(k, u) {
            let s = start_sym(ar, x);
            env_set(&mut st.sf, u, s);
            st.live_ctx_f.push(s);
        }
        let gv = g_sym(ar, f, g, st, cert, ci, v);
        if gv != NONE {
            st.live_ctx_g.push(gv);
        }
        (VALID, fl)
    }
}

/// `f`'s side of path `p` (an empty `f` side stutters: no `f` step).
fn run_f(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, px: &PathExt, ctx_fails: &[u32], p: &PathCert) -> Out {
    if p.f_blocks.is_empty() {
        Out::Fail(NONE)
    } else {
        run_side(ar, f, g, st, cert, ci, px, ctx_fails, Role::F, &p.f_blocks, &p.f_arms)
    }
}

fn path(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, pi: usize) -> u8 {
    let c = &cert.cut;
    let p = &c.paths[pi];
    let px = &cert.paths[pi];
    let ci = find_cut(&c.cuts, p.g_blocks[0]) as usize;
    let k = &cert.contracts[ci];
    st.lits = Vec::new();
    st.sws = Vec::new();
    st.bars = Vec::new();
    st.next_bar = 0;
    st.next_pair = 0;
    st.next_dec = 0;
    st.next_tdec = 0;
    st.g_start = false;
    st.f_heap = false;
    st.live_ctx_g = Vec::new();
    st.live_ctx_f = Vec::new();
    clear_avail(st);
    set_avail(st, &k.avail);
    // `MatchCtx` eqs: `f`'s start on `u` succeeds (FromContract literal); a claimed `u` is a
    // live context; the `g` value bound by any `MatchCtx` eq is a live context on `g`.
    let eqs = &c.inv[ci].eqs;
    let mut ctx_fails: Vec<u32> = Vec::new();
    ctx_fails.resize(eqs.len(), NONE);
    let mut code = VALID;
    let mut e = 0;
    while e < eqs.len() && code == VALID {
        let u = match &eqs[e].1 {
            ValExpr::MatchCtx(u) => *u,
            _ => NONE,
        };
        if u != NONE {
            let r = ctx_eq(ar, f, g, st, cert, ci, k, u, eqs[e].0);
            ctx_fails[e] = r.1;
            code = r.0;
        }
        e += 1;
    }
    if code != VALID {
        return code;
    }
    let go = run_side(ar, f, g, st, cert, ci, px, &ctx_fails, Role::G, &p.g_blocks, &p.g_arms);
    if let Out::Bad(x) = go {
        return x;
    }
    if p.end == PathEnd::Infeasible {
        return infeasible(ar, f, g, st, cert, ci, p, px);
    }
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
    let fo = run_f(ar, f, g, st, cert, ci, px, &ctx_fails, p);
    if let Out::Bad(x) = fo {
        return x;
    }
    if st.next_bar != st.bars.len()
        || st.next_pair != px.pairs.len()
        || st.next_dec != px.decisions.len()
        || st.next_tdec != px.tgt_decisions.len()
    {
        return dg!(1, CC_SYNC);
    }
    match p.end {
        PathEnd::Exit => {
            let fl = p.f_blocks[p.f_blocks.len() - 1] as usize;
            exit_ok(ar, f, g, st, cert, ci, &f.blocks[fl].term, &g.blocks[gl as usize].term, &go, &fo)
        }
        _ => {
            // Rank (LV ③): a `SelfTail` end is the entry cut, checked here, not left to the
            // engine's invariant that its `f` walk is non-empty.
            if stutter_rank_bad(cert, ci, p, end_cut) {
                return dg!(1, CC_RANK);
            }
            if end_cut == NONE {
                return dg!(1, CC_END);
            }
            code = f_end(ar, f, g, st, cert, ci, p, fo);
            if code != VALID {
                return code;
            }
            inv_end(ar, f, g, st, cert, ci, end_cut as usize)
        }
    }
}

/// A path with an empty `f` walk (stutter) must end at a cut of lower rank than its start;
/// a `SelfTail` end is the entry cut.
fn stutter_rank_bad(cert: &Cert, ci: usize, p: &PathCert, end_cut: u32) -> bool {
    if !p.f_blocks.is_empty() {
        false
    } else {
        let rank_end = match p.end {
            PathEnd::SelfTail => find_cut(&cert.cut.cuts, 0),
            _ => end_cut,
        };
        if rank_end == NONE {
            true
        } else {
            cert.cut_rank[rank_end as usize] >= cert.cut_rank[ci]
        }
    }
}

fn f_end(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, p: &PathCert, o: Out) -> u8 {
    match p.end {
        PathEnd::Block(fb) => match o {
            Out::Edge(_, a) => bind(f, st, Role::F, fb as usize, &a),
            Out::Fail(_) => VALID,
            Out::Bad(x) => x,
            Out::Exit => dg!(1, CC_END),
        },
        PathEnd::SelfTail => match o {
            Out::Exit => {
                let last = p.f_blocks[p.f_blocks.len() - 1] as usize;
                match &f.blocks[last].term {
                    SsaTerm::TailCallDirect { args, .. } => {
                        let a = syms_of(ar, f, g, st, cert, ci, Role::F, args);
                        if any_none(&a) {
                            dg!(1, CC_UNLISTED)
                        } else {
                            bind(f, st, Role::F, 0, &a)
                        }
                    }
                    _ => dg!(1, CC_END),
                }
            }
            Out::Bad(x) => x,
            _ => dg!(1, CC_END),
        },
        PathEnd::Exit | PathEnd::Infeasible => dg!(1, CC_END),
    }
}

fn single_arg(args: &[ValId]) -> u32 {
    if args.len() == 1 {
        args[0].0
    } else {
        NONE
    }
}

fn infeasible(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, p: &PathCert, px: &PathExt) -> u8 {
    let n = p.g_blocks.len();
    let b = p.g_blocks[n - 1] as usize;
    let row = failure_row(&g.blocks[b], p.g_arms[n - 1]);
    if row == NONE {
        return dg!(1, CC_END);
    }
    let (src, float) = match &g.blocks[b].instrs[row as usize] {
        SsaInstr::UnboxI64 { src, .. } => (src.0, false),
        SsaInstr::Prim {
            op: PrimOp::FloatUnbox,
            args,
            ..
        } => (single_arg(args), true),
        _ => (NONE, false),
    };
    if src == NONE {
        return dg!(1, CC_END);
    }
    let sym = g_sym(ar, f, g, st, cert, ci, src);
    let facts = &cert.cut.inv[ci].facts;
    let fi = px.infeasible_fact as usize;
    if fi >= facts.len() {
        return dg!(1, CC_END);
    }
    let (u, fact) = facts[fi];
    let ok = match ar.get(sym) {
        Node::Val(x) => {
            x == u
                && if float {
                    fact == ValFact::Float
                } else {
                    fixnum(fact)
                }
        }
        _ => false,
    };
    if ok {
        VALID
    } else {
        dg!(1, CC_END)
    }
}

/// A fact that makes `UnboxI64` succeed: an integer in the fixnum range.
fn fixnum(fact: ValFact) -> bool {
    use crate::opt::facts::{FIX_MAX, FIX_MIN};
    match fact {
        ValFact::SmallInt { lo, hi } => FIX_MIN <= lo && lo <= hi && hi <= FIX_MAX,
        _ => false,
    }
}

fn exit_ok(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, tf: &SsaTerm, tg: &SsaTerm, go: &Out, fo: &Out) -> u8 {
    let both = match (go, fo) {
        (Out::Exit, Out::Exit) => true,
        _ => false,
    };
    if !both || !is_exit(tf) || !is_exit(tg) || !same_term_shape(tf, tg) {
        return dg!(1, CC_END);
    }
    let mut uf: Vec<ValId> = Vec::new();
    let mut ug: Vec<ValId> = Vec::new();
    term_uses(tf, &mut uf);
    term_uses(tg, &mut ug);
    let sf = syms_of(ar, f, g, st, cert, ci, Role::F, &uf);
    let sg = syms_of(ar, f, g, st, cert, ci, Role::G, &ug);
    if any_none(&sf) || sf != sg {
        dg!(1, CC_END)
    } else {
        VALID
    }
}

/// End of a path into cut `ei`: every listed live `g` value has its contract symbol over `f`'s
/// end state, every `avail` value of `ei` is available on the walk, every claim of `ei` holds.
fn inv_end(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, ei: usize) -> u8 {
    let mut code = end_avail(ar, f, st, &cert.contracts[ei].avail);
    if code == VALID {
        code = end_live(ar, f, g, st, cert, ci, ei, &cert.contracts[ei].live);
    }
    if code == VALID {
        code = end_claims(ar, f, st, &cert.contracts[ei].claims);
    }
    code
}

fn end_avail(ar: &mut Arena, f: &SsaFunction, st: &St, avail: &[u32]) -> u8 {
    let mut code = VALID;
    let mut k = 0;
    while k < avail.len() && code == VALID {
        let s = f_sym(ar, f, st, avail[k]);
        code = if s == NONE { dg!(1, CC_UNLISTED) } else { VALID };
        k += 1;
    }
    code
}

fn end_live(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, cert: &Cert, ci: usize, ei: usize, live: &[u32]) -> u8 {
    let mut code = VALID;
    let mut k = 0;
    while k < live.len() && code == VALID {
        let v = live[k];
        let gs = g_sym(ar, f, g, st, cert, ci, v);
        let want = inv_sym(ar, f, st, &cert.cut, ei, v);
        code = if gs == NONE || want == NONE || gs != want { dg!(1, CC_END) } else { VALID };
        k += 1;
    }
    code
}

fn end_claims(ar: &mut Arena, f: &SsaFunction, st: &St, claims: &[Claim]) -> u8 {
    let mut code = VALID;
    let mut e = 0;
    while e < claims.len() && code == VALID {
        let Claim::IsCtx(u) = claims[e];
        let fs = f_sym(ar, f, st, u);
        code = if is_start_sym(ar, fs) { VALID } else { dg!(1, CC_END) };
        e += 1;
    }
    code
}
