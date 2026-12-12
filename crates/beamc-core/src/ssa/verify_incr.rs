//! Incremental `verify_code` for same-CFG rewrites (Route B validation, B1).
//!
//! `verify_code_base(f)` returns exactly `verify_code(f)` and, when that is `VERIFY_OK`, the
//! artifacts it computed (the validator verifies `f` with it instead of `verify_code`).
//! `verify_code_after(base, f, g, changed)` then checks `g`, re-checking only what the changed
//! blocks can affect. When the shape premise below does not hold it is detected, never
//! assumed, and the function falls back to `verify_code(g)`.
//!
//! # What is claimed, and what is proved
//!
//! * **Soundness (the obligation for the end-to-end theorem):** if
//!   `verify_code_after(base, f, g, changed) = OK` then `verify_code(g) = OK`, hence every
//!   well-formedness fact `verify_code` certifies for `g` (unique definitions, dominated uses,
//!   typed edges, `Bool` branch conditions, a `RedsCheck` on every cycle). A rejection only
//!   makes the validator keep the input, so *which* code a rejection reports does not matter
//!   for correctness.
//! * **Same code (an engineering property, not a proof obligation):** it also returns exactly
//!   `verify_code(g)` on rejection (the first violation in `verify_code`'s order). This is
//!   guarded by the corpus differential test (`beamc-oracle/tests/opt_hints_corpus.rs`, every
//!   optimizer step of every corpus module and 8 mutants of each output), not proved.
//!
//! # Why acceptance implies the facts
//!
//! Premises:
//! * (caller) `base` is `verify_code_base(f)`'s artifact, so `verify_code(f) = OK`; and every
//!   block with `changed[b] == false` is identical in `f` and `g` (`changed_blocks`, an exact
//!   block comparison: in Lean `same_block_sound`).
//! * (checked here, `same_shape`; otherwise the answer is `verify_code(g)` itself) `g` has the
//!   same block count, block ids `0..n`, arity and entry `param_types`; every `f` value keeps
//!   its type (`g.val_types` extends `f.val_types`); every changed block keeps its params, the
//!   targets of its edge-carrying instructions in order, and its terminator successors.
//!
//! Then `OK` means:
//! 1. **Header** facts hold for `g`: they only read block ids, arity, entry params and their
//!    types, all unchanged.
//! 2. **Dominance**: the segment graph (nodes, edges, each block's first node) is built from the
//!    per-block edge skeleton only, so `g`'s is `f`'s; `f`'s dominator intervals, certified for
//!    `f`, are certified for `g`.
//! 3. **Definitions**: the patched table (`f`'s, minus every instruction definition of a
//!    changed block of `f`, plus every one of a changed block of `g`, each addition checked
//!    in range and fresh) is exactly `g`'s definition table, and it has no conflict: unique
//!    definitions hold for `g`.
//! 4. **Uses**: every site of a changed block was checked against that table. An
//!    unchanged-block site is identical to `f`'s and passed there; its check only reads the
//!    definition sites of its values and the (unchanged) intervals, and across blocks only the
//!    definition *node*. Every site using a value whose node changed or vanished was
//!    re-checked; every other one reads the same data as in `f`, so it passes. Edge
//!    arity/type facts of unchanged blocks read unchanged params and value types.
//! 5. **Reductions**: if every changed block keeps its uncharged successor list, the
//!    uncharged-edge graph is `f`'s and acyclic; otherwise `check_reductions(g)` was run.
//!
//! `base` is updated in place and restored before returning, so a call allocates
//! O(changed blocks), not O(|f|).
//!
//! Lean cost (soundness only): (2) `build_segments` depends only on the edge skeleton, 5–8 h;
//! (3) patched table = `collect_defs g` on success, 5–8 h; (4) per-site locality of the use
//! check plus "every site passes" from the two site classes, 5–7 h; (1), (5), unchanged-block
//! edge facts and `same_block_sound`, 4–6 h. About 20–29 h over the existing `verify_code`
//! definitions and its soundness theorem. (The same-code property would add the "minimum
//! failing candidate = first violation" argument, ~8–12 h, which the end-to-end theorem does
//! not need.)

use super::verify::{
    instr_defs, instr_edge, instr_uses, reductions_code, term_edges_code, term_succs, term_uses, uncharged_edges,
    verify_code, verify_code_parts, VerifyParts, VERIFY_DEF_TWICE, VERIFY_EXC_EDGE_PARAMS, VERIFY_OK,
};
use super::{BlockId, SsaBlock, SsaFunction, ValId, ValType};
use alloc::vec::Vec;

const NONE: u32 = u32::MAX;

/// What `verify_code_after` reuses from `f`: `verify_code`'s artifacts.
pub struct VerifyBase {
    parts: VerifyParts,
    values: usize,
}

/// `verify_code(f)`, plus what `verify_code_after` reuses when it is `VERIFY_OK`.
pub fn verify_code_base(f: &SsaFunction) -> (u8, Option<VerifyBase>) {
    let (e, parts) = verify_code_parts(f);
    match parts {
        Some(p) => (e, Some(VerifyBase { parts: p, values: f.val_types.len() })),
        None => (e, None),
    }
}

/// Blocks that differ between `f` and `g` (`true` for every block index past the shorter one).
/// Uses the derived `==` on `SsaBlock` for now; with M1b it becomes `!opt_verify::shape::same_block`
/// (field by field, no derived instances), so that it can be extracted with the validator.
pub fn changed_blocks(f: &SsaFunction, g: &SsaFunction) -> Vec<bool> {
    let n = if f.blocks.len() > g.blocks.len() { f.blocks.len() } else { g.blocks.len() };
    let mut c: Vec<bool> = Vec::with_capacity(n);
    let mut b = 0;
    while b < n {
        c.push(b >= f.blocks.len() || b >= g.blocks.len() || f.blocks[b] != g.blocks[b]);
        b += 1;
    }
    c
}

/// The values used at site `i` of a block (instruction `i`, or the terminator for
/// `i == instrs.len()`), into `out`.
fn site_uses(blk: &SsaBlock, i: usize, out: &mut Vec<ValId>) {
    out.clear();
    if i < blk.instrs.len() {
        instr_uses(&blk.instrs[i], out);
    } else {
        term_uses(&blk.term, out);
    }
}

fn same_type(a: ValType, b: ValType) -> bool {
    matches!(
        (a, b),
        (ValType::Term, ValType::Term)
            | (ValType::I64, ValType::I64)
            | (ValType::F64, ValType::F64)
            | (ValType::Bool, ValType::Bool)
            | (ValType::RawHeapPtr, ValType::RawHeapPtr)
    )
}

/// Edge targets of a block's edge-carrying instructions, a separator, its terminator's
/// successors.
fn edge_skeleton(blk: &SsaBlock, out: &mut Vec<u32>) {
    out.clear();
    let mut i = 0;
    while i < blk.instrs.len() {
        if let Some(t) = instr_edge(&blk.instrs[i]) {
            out.push(t.0);
        }
        i += 1;
    }
    let mut ts: Vec<(BlockId, usize)> = Vec::new();
    term_succs(&blk.term, &mut ts);
    out.push(NONE);
    let mut k = 0;
    while k < ts.len() {
        out.push(ts[k].0 .0);
        k += 1;
    }
}

fn same_u32s(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut ok = true;
    let mut k = 0;
    while k < a.len() {
        ok &= a[k] == b[k];
        k += 1;
    }
    ok
}

fn same_vals(a: &[ValId], b: &[ValId]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut ok = true;
    let mut k = 0;
    while k < a.len() {
        ok &= a[k].0 == b[k].0;
        k += 1;
    }
    ok
}

/// One changed block keeps its id, params and edge skeleton.
fn same_block_shape(fb: &SsaBlock, gb: &SsaBlock, b: usize, sf: &mut Vec<u32>, sg: &mut Vec<u32>) -> bool {
    if gb.id.0 as usize != b || !same_vals(&fb.params, &gb.params) {
        return false;
    }
    edge_skeleton(fb, sf);
    edge_skeleton(gb, sg);
    same_u32s(sf, sg)
}

/// The checked premise (module docs).
fn same_shape(f: &SsaFunction, g: &SsaFunction, changed: &[bool]) -> bool {
    let n = f.blocks.len();
    if g.blocks.len() != n || changed.len() != n || g.arity != f.arity || g.param_types.len() != f.param_types.len() {
        return false;
    }
    if g.val_types.len() < f.val_types.len() {
        return false;
    }
    let mut ok = true;
    let mut k = 0;
    while k < f.param_types.len() {
        ok &= same_type(f.param_types[k], g.param_types[k]);
        k += 1;
    }
    // `ValType` slices compare as plain bytes (the derived `==` on `ValType` already exists in
    // the Opt slice).
    ok &= f.val_types[..] == g.val_types[..f.val_types.len()];
    let mut sf: Vec<u32> = Vec::new();
    let mut sg: Vec<u32> = Vec::new();
    let mut b = 0;
    while b < n {
        if ok && changed[b] {
            ok = same_block_shape(&f.blocks[b], &g.blocks[b], b, &mut sf, &mut sg);
        }
        b += 1;
    }
    ok
}

/// Site check of `check_block_uses` for site `i` of `g` block `b` (instruction uses and its
/// failure edge; or the terminator's uses and edges), at segment node `node`.
fn site_code(g: &SsaFunction, p: &VerifyParts, b: usize, i: usize, node: u32, us: &mut Vec<ValId>) -> u8 {
    let blk = &g.blocks[b];
    site_uses(blk, i, us);
    let e = p.check_uses(us, node, i as i64);
    if e != VERIFY_OK {
        return e;
    }
    if i < blk.instrs.len() {
        match instr_edge(&blk.instrs[i]) {
            Some(t) => {
                if t.0 as usize >= g.blocks.len() || !g.blocks[t.0 as usize].params.is_empty() {
                    VERIFY_EXC_EDGE_PARAMS
                } else {
                    VERIFY_OK
                }
            }
            None => VERIFY_OK,
        }
    } else {
        term_edges_code(g, &blk.term)
    }
}

/// Earlier of two failing sites `(block, site, code)` (`NONE` block = none).
fn first(a: (u32, u32, u8), b: (u32, u32, u8)) -> (u32, u32, u8) {
    if a.0 == NONE {
        return b;
    }
    if b.0 == NONE {
        return a;
    }
    if b.0 < a.0 || (b.0 == a.0 && b.1 < a.1) {
        b
    } else {
        a
    }
}

/// Undo record of one definition-table entry.
struct Saved {
    v: u32,
    node: u32,
    pos: i64,
}

fn save_set(p: &mut VerifyParts, log: &mut Vec<Saved>, v: usize, node: u32, pos: i64) {
    let (on, op) = p.def(v);
    log.push(Saved { v: v as u32, node: on, pos: op });
    p.set_def(v, node, pos);
}

/// Remove `f` block `b`'s instruction definitions from the table.
fn remove_defs(p: &mut VerifyParts, log: &mut Vec<Saved>, blk: &SsaBlock, ds: &mut Vec<ValId>) {
    let mut i = 0;
    while i < blk.instrs.len() {
        ds.clear();
        instr_defs(&blk.instrs[i], ds);
        let mut k = 0;
        while k < ds.len() {
            save_set(p, log, ds[k].0 as usize, NONE, 0);
            k += 1;
        }
        i += 1;
    }
}

/// Add `g` block `b`'s instruction definitions; `false` if one is out of range or taken.
fn add_defs(p: &mut VerifyParts, log: &mut Vec<Saved>, blk: &SsaBlock, b: usize, nv: usize, ds: &mut Vec<ValId>) -> bool {
    let mut ok = true;
    let mut seg: u32 = 0;
    let mut i = 0;
    while i < blk.instrs.len() {
        ds.clear();
        instr_defs(&blk.instrs[i], ds);
        let edge = instr_edge(&blk.instrs[i]).is_some();
        let node = if edge { p.base(b) + seg + 1 } else { p.base(b) + seg };
        let pos = if edge { -1 } else { i as i64 };
        let mut k = 0;
        while k < ds.len() {
            let v = ds[k].0 as usize;
            if v >= nv || p.def(v).0 != NONE {
                ok = false;
            } else {
                save_set(p, log, v, node, pos);
            }
            k += 1;
        }
        if edge {
            seg += 1;
        }
        i += 1;
    }
    ok
}

/// Every site of changed block `b` of `g`: the earliest failure.
fn check_changed_block(g: &SsaFunction, p: &VerifyParts, b: usize, us: &mut Vec<ValId>) -> (u32, u32, u8) {
    let blk = &g.blocks[b];
    let mut worst: (u32, u32, u8) = (NONE, 0, VERIFY_OK);
    let mut seg: u32 = 0;
    let mut i = 0;
    while i <= blk.instrs.len() {
        if worst.0 == NONE {
            let e = site_code(g, p, b, i, p.base(b) + seg, us);
            if e != VERIFY_OK {
                worst = (b as u32, i as u32, e);
            }
        }
        if i < blk.instrs.len() && instr_edge(&blk.instrs[i]).is_some() {
            seg += 1;
        }
        i += 1;
    }
    worst
}

/// Unchanged block `b` of `g`: the earliest site using a value in `moved`.
fn check_moved_uses(g: &SsaFunction, p: &VerifyParts, b: usize, moved: &[bool], us: &mut Vec<ValId>) -> (u32, u32, u8) {
    let blk = &g.blocks[b];
    let mut worst: (u32, u32, u8) = (NONE, 0, VERIFY_OK);
    let mut seg: u32 = 0;
    let mut i = 0;
    while i <= blk.instrs.len() {
        if worst.0 == NONE && uses_marked(blk, i, moved, us) {
            let e = site_code(g, p, b, i, p.base(b) + seg, us);
            if e != VERIFY_OK {
                worst = (b as u32, i as u32, e);
            }
        }
        if i < blk.instrs.len() && instr_edge(&blk.instrs[i]).is_some() {
            seg += 1;
        }
        i += 1;
    }
    worst
}

fn uses_marked(blk: &SsaBlock, i: usize, moved: &[bool], us: &mut Vec<ValId>) -> bool {
    site_uses(blk, i, us);
    let mut hit = false;
    let mut k = 0;
    while k < us.len() {
        let v = us[k].0 as usize;
        hit |= v < moved.len() && moved[v];
        k += 1;
    }
    hit
}

/// Values of `f` whose definition node differs between `f`'s table (`log`'s saved entries)
/// and the patched one: marks them in `moved`; `true` if there is one.
fn mark_moved(p: &VerifyParts, log: &[Saved], nfv: usize, moved: &mut Vec<bool>) -> bool {
    let mut any = false;
    let mut k = 0;
    while k < log.len() {
        let v = log[k].v as usize;
        if v < nfv && p.def(v).0 != log[k].node {
            if moved.is_empty() {
                moved.resize(nfv, false);
            }
            moved[v] = true;
            any = true;
        }
        k += 1;
    }
    any
}

fn uncharged_same(fb: &SsaBlock, gb: &SsaBlock, sf: &mut Vec<u32>, sg: &mut Vec<u32>) -> bool {
    sf.clear();
    sg.clear();
    uncharged_edges(fb, sf);
    uncharged_edges(gb, sg);
    same_u32s(sf, sg)
}

/// The patched-table part of `verify_code_after`: definitions, then uses, then reductions.
fn check_patched(p: &mut VerifyParts, log: &mut Vec<Saved>, f: &SsaFunction, g: &SsaFunction, changed: &[bool]) -> u8 {
    let n = f.blocks.len();
    let nfv = f.val_types.len();
    let ngv = g.val_types.len();
    let mut ds: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < n {
        if changed[b] {
            remove_defs(p, log, &f.blocks[b], &mut ds);
        }
        b += 1;
    }
    let mut ok = true;
    b = 0;
    while b < n {
        if changed[b] && !add_defs(p, log, &g.blocks[b], b, ngv, &mut ds) {
            ok = false;
        }
        b += 1;
    }
    if !ok {
        return VERIFY_DEF_TWICE;
    }
    let mut moved: Vec<bool> = Vec::new();
    let any_moved = mark_moved(p, log, nfv, &mut moved);
    let mut worst: (u32, u32, u8) = (NONE, 0, VERIFY_OK);
    let mut us: Vec<ValId> = Vec::new();
    b = 0;
    while b < n {
        if changed[b] {
            worst = first(worst, check_changed_block(g, p, b, &mut us));
        } else if any_moved {
            worst = first(worst, check_moved_uses(g, p, b, &moved, &mut us));
        }
        b += 1;
    }
    if worst.0 != NONE {
        return worst.2;
    }
    let mut sf: Vec<u32> = Vec::new();
    let mut sg: Vec<u32> = Vec::new();
    let mut same = true;
    b = 0;
    while b < n {
        if changed[b] && same {
            same = uncharged_same(&f.blocks[b], &g.blocks[b], &mut sf, &mut sg);
        }
        b += 1;
    }
    if same {
        VERIFY_OK
    } else {
        reductions_code(g)
    }
}

/// `verify_code(g)` for a rewrite `g` of `f` (`base` from `verify_code_base(f)`; the blocks
/// with `changed[b] == false` identical in both, e.g. `changed = changed_blocks(f, g)`). See
/// the module docs. `base` is restored before returning.
pub fn verify_code_after(base: &mut VerifyBase, f: &SsaFunction, g: &SsaFunction, changed: &[bool]) -> u8 {
    let (e, kept) = check_after(base, f, g, changed, false);
    let _ = kept;
    e
}

/// `verify_code_after`, but on `VERIFY_OK` `base` becomes `g`'s (what `verify_code_base(g)`
/// would return), so the next step of the same function needs no full `verify_code` of its
/// input: on the same-CFG path the patched table is kept (the segment graph and intervals are
/// shared); on the fallback path `g` is verified with `verify_code_base`. On a rejection `base`
/// stays `f`'s (the validator keeps `f`).
pub fn verify_code_advance(base: &mut VerifyBase, f: &SsaFunction, g: &SsaFunction, changed: &[bool]) -> u8 {
    let (e, kept) = check_after(base, f, g, changed, true);
    if e == VERIFY_OK && !kept {
        if let (_, Some(b)) = verify_code_base(g) {
            *base = b;
        }
    }
    e
}

impl VerifyBase {
    /// Same artifacts as `other` (for tests: an advanced base equals a fresh one).
    pub fn same_as(&self, other: &VerifyBase) -> bool {
        self.values == other.values && self.parts.same_as(&other.parts)
    }
}

/// Shared body: `(code, base now describes g)`. `keep`: on the same-CFG path and `OK`, keep the
/// patched table instead of restoring `f`'s.
fn check_after(base: &mut VerifyBase, f: &SsaFunction, g: &SsaFunction, changed: &[bool], keep: bool) -> (u8, bool) {
    if base.values != f.val_types.len() || !same_shape(f, g, changed) {
        return (verify_code(g), false);
    }
    let nfv = f.val_types.len();
    base.parts.resize_defs(g.val_types.len());
    let mut log: Vec<Saved> = Vec::new();
    let e = check_patched(&mut base.parts, &mut log, f, g, changed);
    if keep && e == VERIFY_OK {
        base.values = g.val_types.len();
        return (e, true);
    }
    // Restore `f`'s table (in reverse, so a value set twice gets its first saved entry back).
    let mut k = log.len();
    while k > 0 {
        k -= 1;
        let s = &log[k];
        base.parts.set_def(s.v as usize, s.node, s.pos);
    }
    base.parts.resize_defs(nfv);
    (e, false)
}
