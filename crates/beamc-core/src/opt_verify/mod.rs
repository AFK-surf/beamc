//! Route B v0: SSA→SSA translation validation of one optimizer pass invocation that keeps the
//! control-flow graph (`schedule_coalesce_adjacent_arith`, `remat_consts`).
//!
//! `validate_same_cfg(f, g)` accepts `g` as a replacement of `f` when, block by block:
//! * the blocks, their parameters, the function header and the terminators' shapes agree;
//! * every instruction other than a *floating* one (a constant definition, or pure `I64`
//!   `Add` / `Sub` / `Mul`) is a *barrier*: barriers appear in the same order on both sides,
//!   with the same shape modulo value ids, the same defined values and operands of equal
//!   symbolic value;
//! * between two barriers, the floating instructions of `f` and `g` define every old value
//!   with the same symbolic value (`g` may define new values only by constants: rematerialized
//!   copies), and the arithmetic side exits (failure predicate, exit block) form the same
//!   ordered runs of same-exit checks (`same_exit_runs`: order kept across runs, any order
//!   within a run);
//! * the terminators' operands have equal symbolic values;
//! * `g` passes the CoreSSA verifier and the size bounds (`VERIFY_*` / `TOO_LARGE`).
//!
//! Symbols come from the shared layer (`crate::ssa_sym`): a value defined by a constant
//! instruction anywhere in the function denotes that constant everywhere it is available
//! (single assignment), every other value carried into a block denotes itself, floating
//! instructions denote their `ssa_sym` operation, and the results of a matched barrier pair
//! denote one fresh symbol shared by both sides (equal inputs, equal shape, same order ⇒ equal
//! results).
//! The checks against this file's spec, never a re-run of the pass.

// Aeneas-subset style (explicit `match`, plain argument lists) over clippy's idioms, as in `opt`.
#![allow(clippy::match_like_matches_macro, clippy::single_match, clippy::too_many_arguments)]

pub mod derive;
pub mod hints;
pub mod shape;

use crate::ssa::verify::{instr_defs, instr_uses, term_uses, verify_code, VERIFY_OK};
use crate::ssa::{CallConv, SsaFunction, SsaInstr, ValId, ValType};
use crate::ssa_sym::ssa::{instr_sym, Kind};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;

pub const VALID: u8 = 0;
/// Passes reported in `OptStats::opt_verify_reject_pass`.
pub const PASS_SCHEDULE: u8 = 1;
pub const PASS_REMAT: u8 = 2;
/// Function headers differ.
pub const REJECT_HEADER: u8 = 1;
/// Block structure (count, ids, parameters) differs.
pub const REJECT_BLOCKS: u8 = 2;
/// A barrier differs (order, shape, defined values or operand symbols).
pub const REJECT_BARRIER: u8 = 3;
/// Floating instructions between two barriers disagree.
pub const REJECT_FLOATING: u8 = 4;
/// Terminators differ.
pub const REJECT_TERM: u8 = 5;
/// A value of `g` is out of range, redefined, or a new value is not a constant.
pub const REJECT_VALUES: u8 = 6;
/// `g` fails the CoreSSA verifier.
pub const REJECT_VERIFY: u8 = 7;
/// `g` exceeds the `u32` index bounds.
pub const REJECT_SIZE: u8 = 8;

const INDEX_LIMIT: u64 = 4294967295;

fn is_const(ins: &SsaInstr) -> bool {
    matches!(
        ins,
        SsaInstr::ConstSmall { .. }
            | SsaInstr::ConstAtom { .. }
            | SsaInstr::ConstNil { .. }
            | SsaInstr::ConstFloatBits { .. }
            | SsaInstr::ConstLiteral { .. }
    )
}

/// Pure `I64` arithmetic (the only instructions `schedule` reorders).
fn is_i64_arith(f: &SsaFunction, ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::Add { dst, lhs, rhs, .. }
        | SsaInstr::Sub { dst, lhs, rhs, .. }
        | SsaInstr::Mul { dst, lhs, rhs, .. } => {
            let n = f.val_types.len();
            let d = dst.0 as usize;
            let l = lhs.0 as usize;
            let r = rhs.0 as usize;
            d < n && l < n && r < n
                && f.val_types[d] == ValType::I64
                && f.val_types[l] == ValType::I64
                && f.val_types[r] == ValType::I64
        }
        _ => false,
    }
}

fn is_floating(f: &SsaFunction, ins: &SsaInstr) -> bool {
    is_const(ins) || is_i64_arith(f, ins)
}

/// Per-side symbolic state. `konst` is computed once per function; `env` is reused across
/// blocks (only the entries a block wrote, `touched`, are reset), so validation is linear in
/// the function's size.
struct Side {
    /// `ValId → Sym` for values usable at the current point (`NONE` = not yet defined).
    env: Vec<u32>,
    /// Values whose entry of `env` the current block set.
    touched: Vec<u32>,
    /// Location `(block, index)` of the constant instruction defining a value (`NONE`, `NONE`
    /// otherwise); its symbol is interned on demand in the current block's arena.
    konst: Vec<(u32, u32)>,
}

fn env_set(s: &mut Side, v: usize, sym: u32) {
    if v < s.env.len() {
        if s.env[v] == NONE {
            s.touched.push(v as u32);
        }
        s.env[v] = sym;
    }
}

fn env_reset(s: &mut Side) {
    let mut i = 0;
    while i < s.touched.len() {
        s.env[s.touched[i] as usize] = NONE;
        i += 1;
    }
    s.touched = Vec::new();
}

fn const_sym(ar: &mut Arena, f: &SsaFunction, ins: &SsaInstr) -> u32 {
    let no_args: Vec<u32> = Vec::new();
    let s = instr_sym(ar, f, ins, &no_args);
    if s.defs.len() == 1 {
        s.defs[0].1
    } else {
        NONE
    }
}

fn side_new(f: &SsaFunction) -> Side {
    let n = f.val_types.len();
    let mut konst: Vec<(u32, u32)> = Vec::new();
    konst.resize(n, (NONE, NONE));
    let mut b = 0;
    while b < f.blocks.len() {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            let ins = &f.blocks[b].instrs[k];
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
    Side { env, touched: Vec::new(), konst }
}

/// Symbol of `v` at the current point: its value in the block-local environment, else its
/// global constant, else itself (carried into the block).
fn sym_of(ar: &mut Arena, f: &SsaFunction, s: &Side, v: ValId) -> u32 {
    let i = v.0 as usize;
    if i >= s.env.len() {
        NONE
    } else if s.env[i] != NONE {
        s.env[i]
    } else if s.konst[i].0 != NONE {
        let (b, k) = s.konst[i];
        const_sym(ar, f, &f.blocks[b as usize].instrs[k as usize])
    } else {
        ar.intern(Node::Val(v.0))
    }
}

fn syms_of(ar: &mut Arena, f: &SsaFunction, s: &Side, vs: &[ValId]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(vs.len());
    let mut i = 0;
    while i < vs.len() {
        out.push(sym_of(ar, f, s, vs[i]));
        i += 1;
    }
    out
}

/// A floating instruction's effect on one side: defines `dst ↦ sym`; arithmetic with a
/// side exit also records `(fails, exit)`.
struct Floated {
    dst: ValId,
    sym: u32,
    fails: u32,
    exit: u32,
}

fn float_one(ar: &mut Arena, f: &SsaFunction, s: &mut Side, ins: &SsaInstr) -> Option<Floated> {
    let mut uses: Vec<ValId> = Vec::new();
    instr_uses(ins, &mut uses);
    let args = syms_of(ar, f, s, &uses);
    let mut i = 0;
    let mut ok = true;
    while i < args.len() {
        if args[i] == NONE {
            ok = false;
        }
        i += 1;
    }
    let r = if !ok {
        None
    } else if is_const(ins) {
        let sym = const_sym(ar, f, ins);
        let mut d: Vec<ValId> = Vec::new();
        instr_defs(ins, &mut d);
        if sym == NONE || d.len() != 1 {
            None
        } else {
            Some(Floated { dst: d[0], sym, fails: NONE, exit: NONE })
        }
    } else {
        // `I64` `Add`/`Sub`/`Mul`: `Pure` (wrapping, no exit) or `Fallible` (with its overflow
        // exit and failure predicate). Anything else (`Raising`, `Unsupported`, …) is rejected.
        let st = instr_sym(ar, f, ins, &args);
        let ok_kind = match st.kind {
            Kind::Pure => st.exit.is_none() && st.fails == NONE,
            Kind::Fallible => st.exit.is_some() && st.fails != NONE,
            _ => false,
        };
        if !ok_kind || st.defs.len() != 1 || st.defs[0].1 == NONE {
            None
        } else {
            let exit = match st.exit {
                Some(t) => t.0,
                None => NONE,
            };
            Some(Floated { dst: st.defs[0].0, sym: st.defs[0].1, fails: st.fails, exit })
        }
    };
    match &r {
        Some(fl) => {
            let d = fl.dst.0 as usize;
            env_set(s, d, fl.sym);
        }
        None => {}
    }
    r
}

fn size_ok(g: &SsaFunction) -> bool {
    if g.blocks.len() as u64 >= INDEX_LIMIT || g.val_types.len() as u64 >= INDEX_LIMIT {
        return false;
    }
    let mut rows: u64 = 0;
    let mut b = 0;
    while b < g.blocks.len() {
        rows += g.blocks[b].instrs.len() as u64 + 1;
        b += 1;
    }
    2 * rows < INDEX_LIMIT
}

fn same_conv(a: &CallConv, b: &CallConv) -> bool {
    match (a, b) {
        (CallConv::Boxed, CallConv::Boxed) => true,
        (CallConv::UnboxedWorker, CallConv::UnboxedWorker) => true,
        _ => false,
    }
}

/// `a` is a prefix of `b` (`exact`: of equal length).
fn types_prefix(a: &[ValType], b: &[ValType], exact: bool) -> bool {
    let mut same = a.len() <= b.len() && (!exact || a.len() == b.len());
    let mut i = 0;
    while same && i < a.len() {
        if a[i] != b[i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// Same value ids, in order.
fn same_vals(a: &[ValId], b: &[ValId]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        if a[i].0 != b[i].0 {
            same = false;
        }
        i += 1;
    }
    same
}

fn header_ok(f: &SsaFunction, g: &SsaFunction) -> bool {
    f.id.0 == g.id.0
        && f.mod_atom == g.mod_atom
        && f.fun_atom == g.fun_atom
        && f.arity == g.arity
        && same_conv(&f.conv, &g.conv)
        && types_prefix(&f.param_types, &g.param_types, true)
        && types_prefix(&f.ret_types, &g.ret_types, true)
        && types_prefix(&f.val_types, &g.val_types, false)
}

/// Compare one segment of floating instructions. `fa..fz` / `ga..gz` index the block's
/// instructions; returns `VALID` or a reject code.
fn segment(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    sf: &mut Side,
    sg: &mut Side,
    b: usize,
    fa: usize,
    fz: usize,
    ga: usize,
    gz: usize,
) -> u8 {
    let old = f.val_types.len();
    let mut code = VALID;
    let mut ffl: Vec<Floated> = Vec::new();
    let mut k = fa;
    while k < fz && code == VALID {
        match float_one(ar, f, sf, &f.blocks[b].instrs[k]) {
            Some(x) => ffl.push(x),
            None => code = REJECT_FLOATING,
        }
        k += 1;
    }
    let mut gfl: Vec<Floated> = Vec::new();
    k = ga;
    while k < gz && code == VALID {
        match float_one(ar, g, sg, &g.blocks[b].instrs[k]) {
            Some(x) => gfl.push(x),
            None => code = REJECT_FLOATING,
        }
        k += 1;
    }
    // Every old value `f` defines here, `g` defines with the same symbol; every value `g`
    // defines is either one of those or a new value defined by a constant.
    let mut i = 0;
    while i < ffl.len() && code == VALID {
        let d = ffl[i].dst.0 as usize;
        if d >= old || sg.env[d] != ffl[i].sym {
            code = REJECT_FLOATING;
        }
        i += 1;
    }
    i = 0;
    while i < gfl.len() && code == VALID {
        let d = gfl[i].dst.0 as usize;
        if d < old {
            let mut found = false;
            let mut j = 0;
            while j < ffl.len() {
                if ffl[j].dst.0 as usize == d {
                    found = true;
                }
                j += 1;
            }
            if !found {
                code = REJECT_VALUES;
            }
        } else if !is_const(&g.blocks[b].instrs[ga + i]) {
            code = REJECT_VALUES;
        }
        i += 1;
    }
    // Side exits. The first failing row of a segment decides where control goes, so the
    // fallible rows' exits must agree *in order*: both sides' fallible rows, in row order, split
    // into maximal runs of the same exit block, must give the same sequence of runs, each with the
    // same exit and the same multiset of failure predicates (reordering only within a run of one
    // exit; any row of the run failing takes the same exit on both sides).
    if code == VALID {
        let mut fx: Vec<(u32, u32)> = Vec::new();
        i = 0;
        while i < ffl.len() {
            if ffl[i].fails != NONE {
                fx.push((ffl[i].fails, ffl[i].exit));
            }
            i += 1;
        }
        let mut gx: Vec<(u32, u32)> = Vec::new();
        i = 0;
        while i < gfl.len() {
            if gfl[i].fails != NONE {
                gx.push((gfl[i].fails, gfl[i].exit));
            }
            i += 1;
        }
        code = same_exit_runs(&fx, &gx);
    }
    code
}

/// End (exclusive) of the maximal run of entries with exit `xs[a].1` starting at `a`.
fn run_end(xs: &[(u32, u32)], a: usize) -> usize {
    let mut e = a;
    while e < xs.len() && xs[e].1 == xs[a].1 {
        e += 1;
    }
    e
}

/// `VALID` iff `fx` and `gx` split into the same sequence of same-exit runs, each run with the
/// same multiset of failure predicates.
fn same_exit_runs(fx: &[(u32, u32)], gx: &[(u32, u32)]) -> u8 {
    let mut code = VALID;
    let mut i = 0;
    let mut j = 0;
    while code == VALID && (i < fx.len() || j < gx.len()) {
        if i >= fx.len() || j >= gx.len() {
            code = REJECT_FLOATING;
        } else {
            let ie = run_end(fx, i);
            let je = run_end(gx, j);
            if fx[i].1 != gx[j].1 || ie - i != je - j {
                code = REJECT_FLOATING;
            } else {
                let mut used: Vec<bool> = Vec::new();
                used.resize(je - j, false);
                let mut a = i;
                while a < ie && code == VALID {
                    let mut hit = false;
                    let mut b = j;
                    while b < je {
                        if !hit && !used[b - j] && gx[b].0 == fx[a].0 {
                            used[b - j] = true;
                            hit = true;
                        }
                        b += 1;
                    }
                    if !hit {
                        code = REJECT_FLOATING;
                    }
                    a += 1;
                }
            }
            i = ie;
            j = je;
        }
    }
    code
}

fn block(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    sf: &mut Side,
    sg: &mut Side,
    b: usize,
) -> u8 {
    let fi = &f.blocks[b].instrs;
    let gi = &g.blocks[b].instrs;
    let mut code = VALID;
    let mut fp = 0;
    let mut gp = 0;
    // Results of matched barriers: one fresh symbol per defined value, shared by both sides.
    let mut nf: u32 = 0;
    let mut done = false;
    while !done && code == VALID {
        // Next barrier (or the end) on each side.
        let mut fe = fp;
        while fe < fi.len() && is_floating(f, &fi[fe]) {
            fe += 1;
        }
        let mut ge = gp;
        while ge < gi.len() && is_floating(g, &gi[ge]) {
            ge += 1;
        }
        code = segment(ar, f, g, sf, sg, b, fp, fe, gp, ge);
        if code == VALID {
            if fe == fi.len() || ge == gi.len() {
                if fe != fi.len() || ge != gi.len() {
                    code = REJECT_BARRIER;
                }
                done = true;
            } else {
                let x = &fi[fe];
                let y = &gi[ge];
                let mut ux: Vec<ValId> = Vec::new();
                let mut uy: Vec<ValId> = Vec::new();
                instr_uses(x, &mut ux);
                instr_uses(y, &mut uy);
                let sx = syms_of(ar, f, sf, &ux);
                let sy = syms_of(ar, g, sg, &uy);
                let mut dx: Vec<ValId> = Vec::new();
                let mut dy: Vec<ValId> = Vec::new();
                instr_defs(x, &mut dx);
                instr_defs(y, &mut dy);
                if !shape::same_instr_shape(x, y) || sx != sy || !same_vals(&dx, &dy) {
                    code = REJECT_BARRIER;
                } else {
                    let mut i = 0;
                    while i < sx.len() {
                        if sx[i] == NONE {
                            code = REJECT_BARRIER;
                        }
                        i += 1;
                    }
                    let mut d = 0;
                    while d < dx.len() {
                        let o = ar.intern(Node::Fresh(nf));
                        nf += 1;
                        let v = dx[d].0 as usize;
                        env_set(sf, v, o);
                        env_set(sg, v, o);
                        d += 1;
                    }
                }
                fp = fe + 1;
                gp = ge + 1;
            }
        }
    }
    if code == VALID {
        let tf = &f.blocks[b].term;
        let tg = &g.blocks[b].term;
        let mut ux: Vec<ValId> = Vec::new();
        let mut uy: Vec<ValId> = Vec::new();
        term_uses(tf, &mut ux);
        term_uses(tg, &mut uy);
        let sx = syms_of(ar, f, sf, &ux);
        let sy = syms_of(ar, g, sg, &uy);
        if !shape::same_term_shape(tf, tg) || sx != sy || has_none(&sx) {
            code = REJECT_TERM;
        }
    }
    code
}

fn has_none(xs: &[u32]) -> bool {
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

/// Validate `g` as the output of a CFG-preserving pass run on `f` (module docs).
pub fn validate_same_cfg(f: &SsaFunction, g: &SsaFunction) -> u8 {
    if !header_ok(f, g) {
        return REJECT_HEADER;
    }
    if f.blocks.len() != g.blocks.len() {
        return REJECT_BLOCKS;
    }
    let mut b = 0;
    let mut code = VALID;
    while b < f.blocks.len() && code == VALID {
        if f.blocks[b].id.0 != g.blocks[b].id.0 || !same_vals(&f.blocks[b].params, &g.blocks[b].params) {
            code = REJECT_BLOCKS;
        }
        b += 1;
    }
    if code != VALID {
        return code;
    }
    if !size_ok(g) || !size_ok(f) {
        return REJECT_SIZE;
    }
    // Both sides verified: `g` for the downstream passes and the block-entry contract, `f` for
    // the failure-edge argument (a value `g` defined before an exit is read there only if `f`
    // has it too: dominance in `f`).
    if verify_code(g) != VERIFY_OK || verify_code(f) != VERIFY_OK {
        return REJECT_VERIFY;
    }
    let mut ar = Arena::new();
    let mut sf = side_new(f);
    let mut sg = side_new(g);
    b = 0;
    while b < f.blocks.len() && code == VALID {
        code = block(&mut ar, f, g, &mut sf, &mut sg, b);
        // An arena past its node bound answers 0 for every new node, which could make
        // different values look equal: never accept on an overflowed arena.
        if ar.overflow {
            code = REJECT_SIZE;
        }
        env_reset(&mut sf);
        env_reset(&mut sg);
        ar.clear();
        b += 1;
    }
    code
}

// The cut-point engine and certificate emitter (untrusted generators, not called by the
// optimizer). Declared after every extracted item so that the extracted call graph and its
// line-numbered comments stay as they are.
pub mod cert;
pub mod cut;
pub mod emit;
pub mod seg;
pub mod sim;

pub const PASS_DCE: u8 = 3;
pub const PASS_REMOVE_UNREACHABLE: u8 = 4;
pub const PASS_MERGE_BLOCKS: u8 = 5;
pub const PASS_TCO: u8 = 6;
pub const PASS_LICM: u8 = 7;
pub const PASS_SINK: u8 = 8;
pub const PASS_BSM_HOIST: u8 = 9;

/// This module's row helpers, for the certificate checker (`certcheck`).
pub(crate) mod share {
    use crate::ssa::{SsaFunction, SsaInstr};
    use crate::ssa_sym::sym::Arena;

    pub(crate) fn is_const(ins: &SsaInstr) -> bool {
        super::is_const(ins)
    }

    pub(crate) fn const_sym(ar: &mut Arena, f: &SsaFunction, ins: &SsaInstr) -> u32 {
        super::const_sym(ar, f, ins)
    }
}
