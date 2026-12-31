//! Independent checker of the GC safepoints of a lowered function (`verify_lower_rt`).
//!
//! The producer (`compute_liveness` + `compute_safepoints_w`) is not trusted. The block-level
//! live-in sets it computed are taken as an untrusted *certificate*; the checker
//! 1. checks the certificate's shape (CSR, strictly ascending, in range) and that nothing is
//!    live into the entry block;
//! 2. replays the backward use/def transfer of every block once from its successors'
//!    certificate entries and checks that the certificate is closed under it
//!    (`transfer(b) \ params(b) ⊆ live_in(b)`, a post-fixpoint). Every post-fixpoint contains
//!    the least one, i.e. every value read later on some path; with an empty entry set it only
//!    contains values defined on every path that reaches the point;
//! 3. walks `safepoints` in (block, instr) order and checks coverage (exactly
//!    `instr_safepoint_count_w` entries per instruction and `term_safepoint_count` per
//!    terminator, with the source line of the nearest preceding `Line` marker);
//! 4. at every instruction safepoint checks that the roots are exactly the `Term` /
//!    `RawHeapPtr` values of the replayed across-set `(after(k) \ defs(k)) ∪ side(k)`, sorted by
//!    `ValId`, each with the kind of its `val_types` entry; terminator entries have no roots.
//!
//! Membership uses per-value stamps (`mark[v] == tag`, one tag per block), so the check is
//! O(blocks + instructions + operands + Σ_edges |live_in(target)| + Σ |roots|) with no
//! per-block reset and no sorted-set merging.

use super::{
    const_table, err, instr_defs, instr_safepoint_count_w, instr_side_exit, instr_uses,
    term_safepoint_count, term_succs, term_uses, BsWebs, Liveness, Safepoint,
};
use crate::abi::GcRootKind;
use crate::ssa::{BlockId, SsaFunction, SsaInstr, ValId, ValType};
use crate::CompileError;
use alloc::vec::Vec;

/// Membership of the value set of the current backward walk: `v` is in the set iff
/// `mark[v] == tag`. `n_live` / `n_gc` count the members and the GC-traced members.
struct LiveCheck {
    mark: Vec<u32>,
    tag: u32,
    n_live: usize,
    n_gc: usize,
}

/// Operand / successor buffers reused across instructions and blocks.
struct Scratch {
    vals: Vec<ValId>,
    succs: Vec<BlockId>,
}

fn is_gc_type(t: ValType) -> bool {
    match t {
        ValType::Term => true,
        ValType::RawHeapPtr => true,
        ValType::I64 => false,
        ValType::F64 => false,
        ValType::Bool => false,
    }
}

/// Does a root kind match the value type (`gc_root_kind`)?
fn root_kind_ok(t: ValType, k: GcRootKind) -> bool {
    match t {
        ValType::Term => match k {
            GcRootKind::TaggedTerm => true,
            _ => false,
        },
        ValType::RawHeapPtr => match k {
            GcRootKind::RawHeapPtr => true,
            _ => false,
        },
        _ => false,
    }
}

fn lc_insert(st: &mut LiveCheck, f: &SsaFunction, v: ValId) {
    let i = v.0 as usize;
    if st.mark[i] != st.tag {
        st.mark[i] = st.tag;
        st.n_live += 1;
        if is_gc_type(f.val_types[i]) {
            st.n_gc += 1;
        }
    }
}

fn lc_remove(st: &mut LiveCheck, f: &SsaFunction, v: ValId) {
    let i = v.0 as usize;
    if st.mark[i] == st.tag {
        st.mark[i] = 0;
        st.n_live -= 1;
        if is_gc_type(f.val_types[i]) {
            st.n_gc -= 1;
        }
    }
}

fn insert_all(st: &mut LiveCheck, f: &SsaFunction, vs: &[ValId]) {
    let mut i = 0;
    while i < vs.len() {
        lc_insert(st, f, vs[i]);
        i += 1;
    }
}

fn remove_all(st: &mut LiveCheck, f: &SsaFunction, vs: &[ValId]) {
    let mut i = 0;
    while i < vs.len() {
        lc_remove(st, f, vs[i]);
        i += 1;
    }
}

fn vals_in_range(vs: &[ValId], nv: usize) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < vs.len() {
        if vs[i].0 as usize >= nv {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn blocks_in_range(bs: &[BlockId], nb: usize) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < bs.len() {
        if bs[i].0 as usize >= nb {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Is `vals[lo..hi]` strictly ascending with every value below `nv`?
fn ascending_in_range(vals: &[ValId], lo: usize, hi: usize, nv: usize) -> bool {
    let mut ok = true;
    let mut i = lo;
    while i < hi {
        if vals[i].0 as usize >= nv {
            ok = false;
        }
        if i > lo && vals[i - 1].0 >= vals[i].0 {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Every block has fewer than `u32::MAX` instructions, so safepoint labels `(block, instr)`
/// (`u32` fields) name instructions exactly.
fn instrs_small(f: &SsaFunction) -> bool {
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        if f.blocks[b].instrs.len() >= u32::MAX as usize {
            ok = false;
        }
        b += 1;
    }
    ok
}

/// CSR shape of the certificate: `nb + 1` monotone offsets covering `vals`, every block's
/// list strictly ascending and in range.
fn cert_shape_ok(lv: &Liveness, nb: usize, nv: usize) -> bool {
    if lv.start.len() != nb + 1 || lv.start[0] != 0 || lv.start[nb] as usize != lv.vals.len() {
        return false;
    }
    let mut ok = true;
    let mut b = 0;
    while b < nb {
        let lo = lv.start[b] as usize;
        let hi = lv.start[b + 1] as usize;
        if lo > hi || hi > lv.vals.len() || !ascending_in_range(&lv.vals, lo, hi, nv) {
            ok = false;
        }
        b += 1;
    }
    ok
}

/// Does entry `i` name `(block, instr)` with source line `line` (and, for a terminator
/// entry, no roots)?
fn entry_ok(sps: &[Safepoint], i: usize, block: u32, instr: u32, line: u32, term: bool) -> bool {
    if sps[i].block != block || sps[i].instr != instr || sps[i].line != line {
        return false;
    }
    if term {
        sps[i].roots.is_empty()
    } else {
        true
    }
}

/// Do `count` entries starting at `at` name `(block, instr)` with source line `line`?
/// Terminator entries (`term`) must also have no roots.
fn entries_ok(
    sps: &[Safepoint],
    at: usize,
    count: u32,
    block: u32,
    instr: u32,
    line: u32,
    term: bool,
) -> bool {
    if sps.len() < at || ((sps.len() - at) as u64) < count as u64 {
        return false;
    }
    let mut ok = true;
    let mut c = 0usize;
    while c < count as usize {
        ok &= entry_ok(sps, at + c, block, instr, line, term);
        c += 1;
    }
    ok
}

/// Coverage of instruction `k` of block `b` (its entries start at `first[k]`, pushed here);
/// returns the source line in effect after `k`, or `None` when the entries do not match.
fn cover_instr(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    sps: &[Safepoint],
    b: usize,
    k: usize,
    line: u32,
    cursor: usize,
    first: &mut Vec<usize>,
) -> Option<(u32, usize)> {
    let ins = &f.blocks[b].instrs[k];
    let line = match ins {
        SsaInstr::Line { line: l } => *l,
        _ => line,
    };
    let c = instr_safepoint_count_w(f, consts, webs, ins);
    first.push(cursor);
    if entries_ok(sps, cursor, c, b as u32, k as u32, line, false) {
        Some((line, cursor + c as usize))
    } else {
        None
    }
}

/// Coverage of block `b`: records in `first[k]` the index of instruction `k`'s first entry
/// (`first[n]` = the terminator's) and returns the index after the block's entries.
fn cover_block(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    sps: &[Safepoint],
    b: usize,
    start: usize,
    first: &mut Vec<usize>,
) -> Option<usize> {
    let n = f.blocks[b].instrs.len();
    first.resize(0, usize::MAX);
    let mut cursor = start;
    // Lines restart at 0 in every block, as in `compute_safepoints_w`.
    let mut line = 0u32;
    let mut ok = true;
    let mut k = 0;
    while ok && k < n {
        match cover_instr(f, consts, webs, sps, b, k, line, cursor, first) {
            Some((l, c)) => {
                line = l;
                cursor = c;
            }
            None => ok = false,
        }
        k += 1;
    }
    if !ok {
        return None;
    }
    let tc = term_safepoint_count(&f.blocks[b].term);
    first.push(cursor);
    if entries_ok(sps, cursor, tc, b as u32, n as u32, line, true) {
        Some(cursor + tc as usize)
    } else {
        None
    }
}

/// Are `roots` exactly the GC-traced members of the current set, sorted, with matching kinds?
fn roots_exact(f: &SsaFunction, st: &LiveCheck, roots: &[(ValId, GcRootKind)]) -> bool {
    if roots.len() != st.n_gc {
        return false;
    }
    let nv = f.val_types.len();
    let mut ok = true;
    let mut i = 0;
    while i < roots.len() {
        let (v, kind) = roots[i];
        let vi = v.0 as usize;
        if vi >= nv || st.mark[vi] != st.tag || !root_kind_ok(f.val_types[vi], kind) {
            ok = false;
        }
        if i > 0 && roots[i - 1].0 .0 >= v.0 {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Check the entries `sps[lo..hi]` of one instruction against the current (across) set.
fn instr_roots_ok(
    f: &SsaFunction,
    st: &LiveCheck,
    sps: &[Safepoint],
    lo: usize,
    hi: usize,
) -> bool {
    let mut ok = true;
    let mut i = lo;
    while i < hi {
        ok &= entry_roots_ok(f, st, sps, i);
        i += 1;
    }
    ok
}

fn entry_roots_ok(f: &SsaFunction, st: &LiveCheck, sps: &[Safepoint], i: usize) -> bool {
    roots_exact(f, st, &sps[i].roots)
}

/// How many members of the (strictly ascending) list `vs` are in the current set?
fn count_members(st: &LiveCheck, vs: &[ValId]) -> usize {
    let mut c = 0;
    let mut i = 0;
    while i < vs.len() {
        if st.mark[vs[i].0 as usize] == st.tag {
            c += 1;
        }
        i += 1;
    }
    c
}

/// Add the certificate live-ins of `succs` to the current set.
fn insert_succ_live(st: &mut LiveCheck, f: &SsaFunction, lv: &Liveness, succs: &[BlockId]) {
    let mut s = 0;
    while s < succs.len() {
        insert_all(st, f, lv.live_in(succs[s].0 as usize));
        s += 1;
    }
}

/// Backward step over instruction `k` of block `b`: kill its results, add its side exit's
/// live-in, check its safepoint entries against the resulting across-set, add its operands.
/// Fails on out-of-range ids or mismatching roots.
fn check_instr(
    f: &SsaFunction,
    lv: &Liveness,
    sps: &[Safepoint],
    b: usize,
    k: usize,
    first: &[usize],
    st: &mut LiveCheck,
    sc: &mut Scratch,
) -> bool {
    let nv = f.val_types.len();
    let ins = &f.blocks[b].instrs[k];
    sc.vals.resize(0, ValId(0));
    instr_defs(ins, &mut sc.vals);
    if !vals_in_range(&sc.vals, nv) {
        return false;
    }
    remove_all(st, f, &sc.vals);
    if let Some(t) = instr_side_exit(ins) {
        if t.0 as usize >= f.blocks.len() {
            return false;
        }
        insert_all(st, f, lv.live_in(t.0 as usize));
    }
    if !instr_roots_ok(f, st, sps, first[k], first[k + 1]) {
        return false;
    }
    sc.vals.resize(0, ValId(0));
    instr_uses(ins, &mut sc.vals);
    if !vals_in_range(&sc.vals, nv) {
        return false;
    }
    insert_all(st, f, &sc.vals);
    true
}

/// Backward replay of block `b` against the certificate, checking every instruction
/// safepoint's roots and the closure `transfer(b) \ params(b) ⊆ live_in(b)`.
fn check_block_live(
    f: &SsaFunction,
    lv: &Liveness,
    sps: &[Safepoint],
    b: usize,
    first: &[usize],
    st: &mut LiveCheck,
    sc: &mut Scratch,
) -> bool {
    let nv = f.val_types.len();
    let blk = &f.blocks[b];
    st.tag = (b as u32) + 1;
    st.n_live = 0;
    st.n_gc = 0;
    sc.succs.resize(0, BlockId(0));
    term_succs(&blk.term, &mut sc.succs);
    if !blocks_in_range(&sc.succs, f.blocks.len()) {
        return false;
    }
    insert_succ_live(st, f, lv, &sc.succs);
    sc.vals.resize(0, ValId(0));
    term_uses(&blk.term, &mut sc.vals);
    if !vals_in_range(&sc.vals, nv) {
        return false;
    }
    insert_all(st, f, &sc.vals);
    let mut ok = true;
    let mut k = blk.instrs.len();
    while ok && k > 0 {
        k -= 1;
        ok = check_instr(f, lv, sps, b, k, first, st, sc);
    }
    if !ok || !vals_in_range(&blk.params, nv) {
        return false;
    }
    remove_all(st, f, &blk.params);
    count_members(st, lv.live_in(b)) == st.n_live
}

/// Fail-closed check of `safepoints` (the `LowFunction.safepoints` of `f`) against `f`, the
/// match-context webs used to count safepoints, and the untrusted block live-in
/// certificate `lv`. See the module documentation for the criteria.
pub fn verify_lower_rt(
    f: &SsaFunction,
    lv: &Liveness,
    webs: &BsWebs,
    safepoints: &[Safepoint],
) -> Result<(), CompileError> {
    let nb = f.blocks.len();
    let nv = f.val_types.len();
    if nb >= u32::MAX as usize {
        return Err(err("too many blocks"));
    }
    if !instrs_small(f) {
        return Err(err("too many instructions in a block"));
    }
    if !cert_shape_ok(lv, nb, nv) {
        return Err(err("liveness certificate is malformed"));
    }
    if nb > 0 && lv.start[1] != 0 {
        return Err(err("value used before definition on some path"));
    }
    let consts = const_table(f);
    let mut mark: Vec<u32> = Vec::new();
    mark.resize(nv, 0);
    let mut st = LiveCheck {
        mark,
        tag: 0,
        n_live: 0,
        n_gc: 0,
    };
    let mut sc = Scratch {
        vals: Vec::new(),
        succs: Vec::new(),
    };
    let mut first: Vec<usize> = Vec::new();
    let mut cursor = 0usize;
    let mut ok = true;
    let mut b = 0;
    while ok && b < nb {
        match cover_block(f, &consts, webs, safepoints, b, cursor, &mut first) {
            Some(c) => {
                cursor = c;
                ok = check_block_live(f, lv, safepoints, b, &first, &mut st, &mut sc);
            }
            None => ok = false,
        }
        b += 1;
    }
    if !ok {
        return Err(err(
            "stack map does not match the safepoints and their live roots",
        ));
    }
    if cursor != safepoints.len() {
        return Err(err("stack map has entries beyond the safepoints"));
    }
    Ok(())
}
