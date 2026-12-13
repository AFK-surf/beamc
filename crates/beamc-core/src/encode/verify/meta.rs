//! Metadata of `verify`, checked against its specification with the checker's own code:
//! nothing here calls the encoder functions that produced the tables.
//!
//! - StackMap: one row per retained safepoint, at the return address the walk found, with
//!   that safepoint's frame size and roots (compared as multisets); no other rows.
//! - Pcln: the function-entry row of every function plus one row per retained safepoint,
//!   ordered by pc (rows equal to their predecessor may be omitted), and the module list.
//! - Export / on-load tables, function records and symbols: the walked entry addresses.
//! - Atom table: the program's atoms.
//!
//! A safepoint is retained unless every op that references it is a `CallRt` of a runtime
//! entry that never needs a stack map (`BifCmp`).

use alloc::vec::Vec;

use super::super::{CompiledProgram, SymSection};
use super::{rd32, verr, Entries};
use crate::abi::{self, StackMapRoot};
use crate::abi_names::tables::{
    COMPACT_PCLN, COMPACT_STACK_MAPS, PAGED_PCLN, PCLN_LINE_BITS, PCLN_PAGE_SHIFT,
    STACK_MAP_DESCRIPTOR_BITS, STACK_MAP_DESCRIPTOR_MASK, STACK_MAP_PAGE_SHIFT,
};
use crate::mach::{MachOp, PhysMachProgram, RtSym};
use crate::CompileError;

/// A decoded or expected StackMap row.
struct SmRow {
    pc: u32,
    frame: u16,
    /// Root keys (`loc | kind << 8 | slot << 16`), sorted.
    roots: Vec<u32>,
}

/// A decoded or expected line row.
#[derive(PartialEq, Eq, Clone, Copy)]
struct LnRow {
    pc: u32,
    line: u32,
    module: u32,
    fun: u32,
    arity: u16,
}

fn root_key(r: &StackMapRoot) -> u32 {
    (r.loc_kind as u32) | ((r.root_kind as u32) << 8) | ((r.reg_or_slot as u16 as u32) << 16)
}

/// `v` sorted (via `sort_idx`).
fn sorted_u32(v: &[u32]) -> Vec<u32> {
    if is_sorted_u32(v) {
        return v.to_vec();
    }
    let mut keys = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        keys.push(u64::from(v[i]));
        i += 1;
    }
    let order = sort_idx(&keys);
    let mut out = Vec::with_capacity(v.len());
    i = 0;
    while i < order.len() {
        out.push(v[order[i] as usize]);
        i += 1;
    }
    out
}

fn is_sorted_u32(v: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 1;
    while i < v.len() && ok {
        ok = v[i - 1] <= v[i];
        i += 1;
    }
    ok
}

fn is_sorted_u64(v: &[u64]) -> bool {
    let mut ok = true;
    let mut i = 1;
    while i < v.len() && ok {
        ok = v[i - 1] <= v[i];
        i += 1;
    }
    ok
}

/// Stable order of `keys` (bottom-up merge sort over indices; identity when already sorted).
pub(super) fn sort_idx(keys: &[u64]) -> Vec<u32> {
    let n = keys.len();
    let mut a: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        a.push(i as u32);
        i += 1;
    }
    if is_sorted_u64(keys) {
        return a;
    }
    let mut b: Vec<u32> = Vec::new();
    b.resize(n, 0);
    let mut width = 1;
    while width < n {
        merge_pass(keys, &a, &mut b, width, n);
        let t = a;
        a = b;
        b = t;
        width *= 2;
    }
    a
}

fn merge_pass(keys: &[u64], a: &[u32], b: &mut [u32], width: usize, n: usize) {
    let mut lo = 0;
    while lo < n {
        merge_run(keys, a, b, lo, width, n);
        lo += 2 * width;
    }
}

fn merge_run(keys: &[u64], a: &[u32], b: &mut [u32], lo: usize, width: usize, n: usize) {
    let mid = if lo + width < n { lo + width } else { n };
    let hi = if lo + 2 * width < n { lo + 2 * width } else { n };
    let mut x = lo;
    let mut y = mid;
    let mut o = lo;
    while o < hi {
        // Literal `true` / `false` arms: Aeneas would otherwise bind a `Prop` here.
        let take_x = if x < mid && y < hi {
            if keys[a[x] as usize] <= keys[a[y] as usize] { true } else { false }
        } else if x < mid {
            true
        } else {
            false
        };
        if take_x {
            b[o] = a[x];
            x += 1;
        } else {
            b[o] = a[y];
            y += 1;
        }
        o += 1;
    }
}

fn table(out: &CompiledProgram, name: &str) -> Result<(usize, usize), CompileError> {
    let i = super::next_symbol(out, 0, name);
    if i == out.symbols.len() {
        return Err(verr("missing table symbol"));
    }
    let s = &out.symbols[i];
    let a = s.offset as usize;
    let b = a + s.size as usize;
    if s.section != super::super::SymSection::Rodata || b > out.rodata.len() {
        return Err(verr("table symbol outside .rodata"));
    }
    Ok((a, b))
}

fn need16(b: &[u8], p: usize) -> Result<u16, CompileError> {
    if p + 2 <= b.len() {
        Ok(u16::from_le_bytes([b[p], b[p + 1]]))
    } else {
        Err(verr("table truncated"))
    }
}

fn need32(b: &[u8], p: usize) -> Result<u32, CompileError> {
    match rd32(b, p) {
        Some(v) => Ok(v),
        None => Err(verr("table truncated")),
    }
}

fn safepoint_refs(ops: &[MachOp], n: usize) -> (Vec<bool>, Vec<bool>) {
    // One spare slot absorbs references to out-of-range safepoints.
    let mut any = Vec::new();
    any.resize(n + 1, false);
    let mut needed = Vec::new();
    needed.resize(n + 1, false);
    let mut i = 0;
    while i < ops.len() {
        let (sp, need) = op_safepoint_need(&ops[i]);
        let idx = sel_usize((sp as usize) < n, sp as usize, n);
        any[idx] = true;
        let cur = needed[idx];
        needed[idx] = cur | need;
        i += 1;
    }
    (any, needed)
}

fn sel_usize(c: bool, a: usize, b: usize) -> usize {
    if c {
        a
    } else {
        b
    }
}

/// The safepoint an op references and whether it needs a stack map there: a call with a real
/// safepoint (not `NO_SAFEPOINT = u32::MAX`, an inlined BIF's thunk call, which pushes no frame),
/// other than `CallRt BifCmp`.
fn op_safepoint_need(op: &MachOp) -> (u32, bool) {
    match op {
        MachOp::CallRt { sym, safepoint } => (*safepoint, (*sym != RtSym::BifCmp) & (*safepoint != u32::MAX)),
        MachOp::CallFunc { safepoint, .. } => (*safepoint, *safepoint != u32::MAX),
        MachOp::CallInd { safepoint, .. } => (*safepoint, *safepoint != u32::MAX),
        _ => (u32::MAX, false),
    }
}

/// Layout of a `beamc_stackmap_table`.
struct SmLayout {
    count: usize,
    compact: bool,
    pages: usize,
    dir: usize,
    map: usize,
    descs: usize,
    desc: usize,
    roots: usize,
    root_count: usize,
}

fn sm_layout(t: &[u8]) -> Result<SmLayout, CompileError> {
    let count = need32(t, 0)? as usize;
    let extra = need32(t, 4)?;
    let root_count = (extra & !COMPACT_STACK_MAPS) as usize;
    let l = if (extra & COMPACT_STACK_MAPS) != 0 {
        let pages = need32(t, 8)? as usize;
        let descs = need32(t, 12)? as usize;
        let dir = 16;
        let map = dir + 4 * (pages + 1);
        let desc = map + 4 * count;
        SmLayout { count, compact: true, pages, dir, map, descs, desc, roots: desc + 8 * descs, root_count }
    } else {
        SmLayout { count, compact: false, pages: 0, dir: 0, map: 0, descs: 0, desc: 0, roots: 8 + 16 * count, root_count }
    };
    if l.roots + 4 * root_count != t.len() {
        return Err(verr("StackMap table size differs"));
    }
    Ok(l)
}

/// Decode `beamc_stackmap_table` (plain or paged-compact layout).
fn decode_stack_maps(t: &[u8]) -> Result<Vec<SmRow>, CompileError> {
    let l = sm_layout(t)?;
    let mut rows = Vec::with_capacity(l.count);
    let mut page = 0usize;
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut i = 0;
    while i < l.count && run_ok {
        match decode_sm_row(t, &l, i, &mut page, &mut rows) {
            Ok(_) => {}
            Err(e) => {
                run_ok = false;
                run_err = e;
            }
        }
        i += 1;
    }
    if !run_ok {
        return Err(run_err);
    }
    if l.compact && need32(t, l.dir + 4 * l.pages)? as usize != l.count {
        return Err(verr("StackMap page directory differs"));
    }
    Ok(rows)
}

/// Advance `page` to the page of row `i` (`dir`: `pages + 1` row indices).
fn page_of(t: &[u8], dir: usize, pages: usize, i: usize, page: &mut usize) -> Result<(), CompileError> {
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut more = true;
    while more && run_ok {
        if *page < pages {
            match need32(t, dir + 4 * (*page + 1)) {
                Ok(v) => {
                    if v as usize <= i {
                        *page += 1;
                    } else {
                        more = false;
                    }
                }
                Err(e) => {
                    run_ok = false;
                    run_err = e;
                }
            }
        } else {
            more = false;
        }
    }
    if !run_ok {
        return Err(run_err);
    }
    if need32(t, dir + 4 * *page)? as usize > i {
        return Err(verr("page directory differs"));
    }
    Ok(())
}

fn decode_sm_row(t: &[u8], l: &SmLayout, i: usize, page: &mut usize, rows: &mut Vec<SmRow>) -> Result<(), CompileError> {
    let (pc, first, frame, nroots) = if l.compact {
        page_of(t, l.dir, l.pages, i, page)?;
        let row = need32(t, l.map + 4 * i)?;
        let id = (row & STACK_MAP_DESCRIPTOR_MASK) as usize;
        if id >= l.descs {
            return Err(verr("StackMap descriptor out of range"));
        }
        let pc = ((*page as u32) << STACK_MAP_PAGE_SHIFT) | (row >> STACK_MAP_DESCRIPTOR_BITS);
        let d = l.desc + 8 * id;
        (pc, need32(t, d)? as usize, need16(t, d + 4)?, need16(t, d + 6)? as usize)
    } else {
        let e = 8 + 16 * i;
        (need32(t, e)?, need32(t, e + 8)? as usize, need16(t, e + 4)?, need16(t, e + 6)? as usize)
    };
    if first + nroots > l.root_count {
        return Err(verr("StackMap roots out of range"));
    }
    let mut roots = Vec::with_capacity(nroots);
    let mut k = 0;
    while k < nroots {
        let r = l.roots + 4 * (first + k);
        let slot = u16::from_le_bytes([t[r + 2], t[r + 3]]);
        roots.push(u32::from(t[r]) | (u32::from(t[r + 1]) << 8) | (u32::from(slot) << 16));
        k += 1;
    }
    rows.push(SmRow { pc, frame, roots: sorted_u32(&roots) });
    Ok(())
}

/// Layout of a `beamc_pcln_table`.
struct LnLayout {
    count: usize,
    paged: bool,
    pages: usize,
    dir: usize,
    rows: usize,
    nfun: usize,
    funs: usize,
    nmods: usize,
    mods: usize,
}

fn ln_layout(t: &[u8]) -> Result<LnLayout, CompileError> {
    let count = need32(t, 0)? as usize;
    let extra = need32(t, 4)?;
    if (extra & COMPACT_PCLN) == 0 {
        return Err(verr("Pcln table format differs"));
    }
    let paged = (extra & PAGED_PCLN) != 0;
    let nmods = (extra & !(COMPACT_PCLN | PAGED_PCLN)) as usize;
    let nfun = need32(t, 8)? as usize;
    let npar = need32(t, 12)? as usize;
    let mut p = 16;
    let mut pages = 0usize;
    let mut dir = 0usize;
    if paged {
        pages = need32(t, p)? as usize;
        dir = p + 4;
        p = dir + 4 * (pages + 1);
    }
    let rows = p;
    let funs = rows + count * if paged { 4 } else { 8 };
    let mods = funs + 16 * nfun + 8 * npar;
    if mods + 4 * nmods != t.len() || npar != 0 {
        return Err(verr("Pcln table size differs"));
    }
    Ok(LnLayout { count, paged, pages, dir, rows, nfun, funs, nmods, mods })
}

/// Decode `beamc_pcln_table` rows (with their function) and its module list.
fn decode_pcln(t: &[u8]) -> Result<(Vec<LnRow>, Vec<u32>), CompileError> {
    let l = ln_layout(t)?;
    let mut rows = Vec::with_capacity(l.count);
    let mut page = 0usize;
    let mut fun = 0usize;
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut i = 0;
    while i < l.count && run_ok {
        match decode_ln_row(t, &l, i, &mut page, &mut fun, &mut rows) {
            Ok(_) => {}
            Err(e) => {
                run_ok = false;
                run_err = e;
            }
        }
        i += 1;
    }
    if !run_ok {
        return Err(run_err);
    }
    let mut mods = Vec::with_capacity(l.nmods);
    i = 0;
    while i < l.nmods {
        mods.push(need32(t, l.mods + 4 * i)?);
        i += 1;
    }
    Ok((rows, mods))
}

/// Advance `fun` to the last function whose first row is at most `i`.
fn fun_of(t: &[u8], l: &LnLayout, i: usize, fun: &mut usize) -> Result<(), CompileError> {
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut more = true;
    while more && run_ok {
        if *fun + 1 < l.nfun {
            match need32(t, l.funs + 16 * (*fun + 1)) {
                Ok(v) => {
                    if v as usize <= i {
                        *fun += 1;
                    } else {
                        more = false;
                    }
                }
                Err(e) => {
                    run_ok = false;
                    run_err = e;
                }
            }
        } else {
            more = false;
        }
    }
    if run_ok {
        Ok(())
    } else {
        Err(run_err)
    }
}

fn decode_ln_row(
    t: &[u8],
    l: &LnLayout,
    i: usize,
    page: &mut usize,
    fun: &mut usize,
    rows: &mut Vec<LnRow>,
) -> Result<(), CompileError> {
    fun_of(t, l, i, fun)?;
    let f = l.funs + 16 * *fun;
    if l.nfun == 0 || need32(t, f)? as usize > i {
        return Err(verr("Pcln row without function"));
    }
    let (pc, line) = if l.paged {
        page_of(t, l.dir, l.pages, i, page)?;
        let w = need32(t, l.rows + 4 * i)?;
        (((*page as u32) << PCLN_PAGE_SHIFT) | (w >> PCLN_LINE_BITS), w & ((1 << PCLN_LINE_BITS) - 1))
    } else {
        (need32(t, l.rows + 8 * i)?, need32(t, l.rows + 8 * i + 4)?)
    };
    rows.push(LnRow { pc, line, module: need32(t, f + 4)?, fun: need32(t, f + 8)?, arity: need16(t, f + 12)? });
    Ok(())
}

/// The expected StackMap and line rows of function `fi`.
fn expect_rows(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    fi: usize,
    sp_pcs: &[u32],
    sp_base: usize,
    sm: &mut Vec<SmRow>,
    ln: &mut Vec<LnRow>,
) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    let c = &out.funcs[fi];
    if c.mod_atom != f.mod_atom || c.fun_atom != f.fun_atom || c.arity != f.arity {
        return Err(verr("function record differs"));
    }
    if f.frame_size > u32::from(u16::MAX) {
        return Err(verr("frame too large for a StackMap"));
    }
    ln.push(LnRow { pc: c.text_offset, line: 0, module: f.mod_atom, fun: f.fun_atom, arity: f.arity });
    let (any, needed) = safepoint_refs(&f.ops, f.safepoints.len());
    let rows_ok = kept_rows_ok(&out.stack_maps, f, sp_pcs, sp_base, &any, &needed);
    let mut ok = true;
    let mut si = 0;
    while si < f.safepoints.len() {
        let pc = sp_pcs[sp_base + si];
        ok = ok & (pc != u32::MAX);
        // Retained unless every reference is a call that needs no stack map.
        let keep = !any[si] | needed[si];
        push_sp_rows(f, si, pc, keep, sm, ln);
        // A kept safepoint's own row is at its pc: its frame size and roots, in order.
        si += 1;
    }
    if !ok {
        Err(verr("safepoint without a call"))
    } else if !rows_ok {
        Err(verr("StackMap row at a safepoint's pc differs"))
    } else {
        Ok(())
    }
}

/// Every safepoint's return address and whether its StackMap row is kept, per function:
/// `(pc, keep)` exactly as `expect_rows` builds the rows (`safepoint_rets`). Fails closed when a
/// safepoint whose row is not kept returns to a pc that has a row anyway (another safepoint's,
/// e.g. through a shared stub): the runtime would find that row for it. Run after `check`, so
/// `out.stack_maps` is the kept rows in strictly increasing pc order.
pub(super) fn safepoint_rows(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    sp_pcs: &[u32],
    sp_bases: &[usize],
) -> Result<Vec<Vec<(u32, bool)>>, CompileError> {
    let mut rows: Vec<Vec<(u32, bool)>> = Vec::with_capacity(prog.functions.len());
    let mut clash = false;
    let mut fi = 0;
    while fi < prog.functions.len() {
        let f = &prog.functions[fi];
        let (any, needed) = safepoint_refs(&f.ops, f.safepoints.len());
        // A call that needs a row names one of `f`'s safepoints: `needed`'s spare slot is clear.
        clash = clash | needed[f.safepoints.len()];
        let mut row: Vec<(u32, bool)> = Vec::with_capacity(f.safepoints.len());
        let mut si = 0;
        while si < f.safepoints.len() {
            let pc = sp_pcs[sp_bases[fi] + si];
            let keep = !any[si] | needed[si];
            let hit = has_row_at(out, pc);
            clash = clash | (!keep & hit);
            row.push((pc, keep));
            si += 1;
        }
        rows.push(row);
        fi += 1;
    }
    if clash {
        Err(verr("a safepoint without a StackMap row returns where another has one, or a call needing a row names no safepoint"))
    } else if !entry_points_ok(out, sp_pcs) {
        Err(verr("a safepoint returns to an x-entry, or beamc_xret is missing, at 0 or an x-entry"))
    } else {
        Ok(rows)
    }
}

/// Whether symbol `i` is `beamc_xret` in `.text`.
fn is_xret_sym(out: &CompiledProgram, i: usize) -> bool {
    let s = &out.symbols[i];
    s.name == abi::SYM_XRET && s.section == SymSection::Text
}

/// The offset of the first `.text` symbol named `beamc_xret`, if any (the image's `xret`).
fn xret_text_offset(out: &CompiledProgram) -> Option<u32> {
    let mut found = None;
    let mut i = 0;
    while i < out.symbols.len() {
        if found.is_none() && is_xret_sym(out, i) {
            found = Some(out.symbols[i].offset);
        }
        i += 1;
    }
    found
}

/// Entry points are never return addresses (fail closed): no safepoint returns to a function's
/// x-entry (0 for a function without one), or past the end of `.text`; `beamc_xret` is a `.text`
/// symbol, not at 0 and no function's x-entry. The runtime tells an x-entry call's return
/// (`beamc_xret`) and a compiled return address apart from the entries by these.
fn entry_points_ok(out: &CompiledProgram, sp_pcs: &[u32]) -> bool {
    let n = out.text.len();
    let mut entry = Vec::new();
    entry.resize(n + 1, false);
    let (has, x) = match xret_text_offset(out) {
        Some(x) => (true, x),
        None => (false, 0),
    };
    let mut ok = has & (x != 0);
    let mut fi = 0;
    while fi < out.funcs.len() {
        let xe = out.funcs[fi].xentry;
        ok &= xe != x;
        let idx = sel_usize((xe as usize) <= n, xe as usize, n);
        let cur = entry[idx];
        entry[idx] = cur | ((xe as usize) <= n);
        fi += 1;
    }
    let mut k = 0;
    while k < sp_pcs.len() {
        let pc = sp_pcs[k] as usize;
        let inb = pc <= n;
        let idx = sel_usize(inb, pc, n);
        ok &= inb & !entry[idx];
        k += 1;
    }
    ok
}

/// The first row of `out.stack_maps` whose `pc_offset` is not below `pc` (`out.stack_maps.len()`
/// if none): with strictly increasing `pc_offset`, the row at `pc` if there is one.
fn row_lower_bound(rows: &[crate::abi::StackMapEntry], pc: u32) -> usize {
    let mut lo = 0;
    let mut hi = rows.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if rows[mid].pc_offset < pc {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Whether `out.stack_maps` (strictly increasing `pc_offset`) has a row at `pc`.
fn has_row_at(out: &CompiledProgram, pc: u32) -> bool {
    let lo = row_lower_bound(&out.stack_maps, pc);
    (lo < out.stack_maps.len()) && (out.stack_maps[lo].pc_offset == pc)
}

/// Whether the row of `out.stack_maps` at `pc` (`row_lower_bound`; with strictly increasing
/// `pc_offset`, the row the runtime's lookup finds there) has frame size `frame` and exactly the
/// roots `roots`, in order.
fn row_at_is(rows: &[crate::abi::StackMapEntry], pc: u32, frame: u16, roots: &[crate::abi::StackMapRoot]) -> bool {
    let k = row_lower_bound(rows, pc);
    if k < rows.len() {
        let s = &rows[k];
        (s.pc_offset == pc) & (s.frame_size == frame) & same_roots(&s.roots, roots)
    } else {
        false
    }
}

/// Every kept safepoint of `f` (`!any | needed`, as `expect_rows` decides) has its row at its pc
/// (`sp_pcs[sp_base + si]`) with `f`'s frame size and its roots in order (`row_at_is`).
fn kept_rows_ok(
    rows: &[crate::abi::StackMapEntry],
    f: &crate::mach::PhysMachFunction,
    sp_pcs: &[u32],
    sp_base: usize,
    any: &[bool],
    needed: &[bool],
) -> bool {
    let mut ok = true;
    let mut si = 0;
    while si < f.safepoints.len() {
        let pc = sp_pcs[sp_base + si];
        let keep = !any[si] | needed[si];
        let row_ok = row_at_is(rows, pc, f.frame_size as u16, &f.safepoints[si].roots);
        ok = ok & (!keep | row_ok);
        si += 1;
    }
    ok
}

/// Whether `a` and `b` are the same roots in the same order.
fn same_roots(a: &[crate::abi::StackMapRoot], b: &[crate::abi::StackMapRoot]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < a.len() {
        same = same
            & (a[i].loc_kind as u8 == b[i].loc_kind as u8)
            & (a[i].root_kind as u8 == b[i].root_kind as u8)
            & (a[i].reg_or_slot == b[i].reg_or_slot);
        i += 1;
    }
    same
}

/// The code ranges of the layout: every function's `[text_offset, text_offset + text_len)`, then
/// every x-entry stub `[offset, offset + len)`, then the `beamc_xret` stub.
fn layout_ranges(prog: &PhysMachProgram, out: &CompiledProgram, entries: &Entries) -> Option<Vec<(u32, u32)>> {
    let mut r = Vec::with_capacity(2 * out.funcs.len() + 1);
    let mut i = 0;
    while i < out.funcs.len() {
        r.push((out.funcs[i].text_offset, out.funcs[i].text_len));
        i += 1;
    }
    // Each x-entry stub's range is `[xentry, xentry + |expected_entry(fi, f, 1)|)`, from the
    // program itself rather than from the walk's records, so the range is the stub's for every
    // function with an x-entry.
    let is_a64 = out.target != crate::Target::LinuxX86_64;
    let mut ok = out.funcs.len() == prog.functions.len();
    let mut fi = 0;
    while fi < out.funcs.len() && ok {
        let xe = out.funcs[fi].xentry;
        if xe != 0 {
            let len = if is_a64 {
                super::super::aarch64::expected_entry(fi, &prog.functions[fi], 1).0.len()
            } else {
                super::super::x86_64::expected_entry(fi, &prog.functions[fi], 1).0.len()
            };
            if len > u32::MAX as usize {
                ok = false;
            } else {
                r.push((xe, len as u32));
            }
        }
        fi += 1;
    }
    r.push(entries.xret);
    if ok {
        Some(r)
    } else {
        None
    }
}

/// The ranges lie inside `.text` (`n` bytes) and are pairwise disjoint (in any order): each
/// range's bytes are marked once, and a byte marked twice fails.
fn ranges_disjoint(n: usize, ranges: &[(u32, u32)]) -> bool {
    let mut used: Vec<bool> = Vec::new();
    used.resize(n, false);
    let mut ok = true;
    let mut i = 0;
    while i < ranges.len() && ok {
        let start = ranges[i].0 as usize;
        let len = ranges[i].1 as usize;
        if start > n || len > n - start {
            ok = false;
        } else {
            let mut b = start;
            while b < start + len {
                if used[b] {
                    ok = false;
                }
                used[b] = true;
                b += 1;
            }
        }
        i += 1;
    }
    ok
}

/// Whether the rows' `pc_offset`s strictly increase.
fn rows_increasing(rows: &[crate::abi::StackMapEntry]) -> bool {
    let mut ok = true;
    let mut r = 1;
    while r < rows.len() {
        ok = ok & (rows[r - 1].pc_offset < rows[r].pc_offset);
        r += 1;
    }
    ok
}

/// The StackMap and line rows of safepoint `si` at `pc` (if `keep`).
fn push_sp_rows(f: &crate::mach::PhysMachFunction, si: usize, pc: u32, keep: bool, sm: &mut Vec<SmRow>, ln: &mut Vec<LnRow>) {
    if !keep {
        return;
    }
    let mut roots = Vec::with_capacity(f.safepoints[si].roots.len());
    let mut k = 0;
    while k < f.safepoints[si].roots.len() {
        roots.push(root_key(&f.safepoints[si].roots[k]));
        k += 1;
    }
    sm.push(SmRow { pc, frame: f.frame_size as u16, roots: sorted_u32(&roots) });
    ln.push(LnRow { pc, line: f.safepoints[si].line, module: f.mod_atom, fun: f.fun_atom, arity: f.arity });
}

/// Check every table outside `.text` against the walk (`sp_pcs` per function, the verified
/// entry stubs) and the Mach program.
pub(super) fn check(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    sp_pcs: &[u32],
    sp_bases: &[usize],
    entries: &Entries,
) -> Result<(), CompileError> {
    let n = prog.functions.len();
    let mut sm: Vec<SmRow> = Vec::new();
    let mut ln: Vec<LnRow> = Vec::new();
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut fi = 0;
    while fi < n && run_ok {
        match expect_rows(prog, out, fi, sp_pcs, sp_bases[fi], &mut sm, &mut ln) {
            Ok(_) => {}
            Err(e) => {
                run_ok = false;
                run_err = e;
            }
        }
        fi += 1;
    }
    if !run_ok {
        return Err(run_err);
    }
    check_stack_maps(out, &sm)?;
    if !rows_increasing(&out.stack_maps) {
        return Err(verr("StackMap rows are not in increasing pc order"));
    }
    check_pcln(prog, out, &ln)?;
    // Function bodies, x-entry stubs and `beamc_xret` are disjoint code ranges inside `.text`, and
    // `beamc_xret` is not at offset 0 (InstX86Layout: no return address is an entry, xret ≠ 0).
    let disjoint = match layout_ranges(prog, out, entries) {
        Some(r) => ranges_disjoint(out.text.len(), &r),
        None => false,
    };
    if !disjoint || entries.xret.0 == 0 {
        return Err(verr("code ranges overlap or leave the text"));
    }
    check_exports(prog, out, entries)?;
    check_on_load(prog, out)?;
    check_atoms(prog, out)?;
    check_symbols(out, entries)
}

fn root_keys(s: &crate::abi::StackMapEntry) -> Vec<u32> {
    let mut roots = Vec::with_capacity(s.roots.len());
    let mut r = 0;
    while r < s.roots.len() {
        roots.push(root_key(&s.roots[r]));
        r += 1;
    }
    sorted_u32(&roots)
}

/// The decoded `beamc_stackmap_table`.
fn stack_map_rows(out: &CompiledProgram) -> Result<Vec<SmRow>, CompileError> {
    let (a, b) = table(out, abi::SYM_STACKMAP_TABLE)?;
    let t = &out.rodata[a..b];
    let rows = decode_stack_maps(t)?;
    let l = sm_layout(t)?;
    if l.compact {
        dir_exact(t, l.dir, l.pages, &sm_pcs(&rows), STACK_MAP_PAGE_SHIFT)?;
        sm_used(t, &l)?;
    }
    Ok(rows)
}

/// A page directory has exactly `last page + 1` pages and entry `p` is the number of rows on
/// earlier pages.
fn dir_exact(t: &[u8], dir: usize, pages: usize, pcs: &[u32], shift: u32) -> Result<(), CompileError> {
    let want_pages = if pcs.is_empty() { 0 } else { (pcs[pcs.len() - 1] >> shift) as usize + 1 };
    if pages != want_pages {
        return Err(verr("page count differs"));
    }
    let mut ok = true;
    let mut row = 0usize;
    let mut p = 0usize;
    while p <= pages && ok {
        while row < pcs.len() && ((pcs[row] >> shift) as usize) < p {
            row += 1;
        }
        ok = rd32(t, dir + 4 * p) == Some(row as u32);
        p += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("page directory differs"))
    }
}

/// Every descriptor of a compact StackMap table is used, and every root belongs to a row.
fn sm_used(t: &[u8], l: &SmLayout) -> Result<(), CompileError> {
    let mut used = Vec::new();
    used.resize(l.descs, false);
    let mut covered = Vec::new();
    covered.resize(l.root_count, false);
    let mut ok = true;
    let mut i = 0;
    while i < l.count && ok {
        match rd32(t, l.map + 4 * i) {
            Some(row) => {
                let id = (row & STACK_MAP_DESCRIPTOR_MASK) as usize;
                ok = id < l.descs;
                if ok {
                    used[id] = true;
                }
            }
            None => ok = false,
        }
        i += 1;
    }
    let mut d = 0;
    while d < l.descs && ok {
        ok = used[d];
        if ok {
            match (rd32(t, l.desc + 8 * d), rd16(t, l.desc + 8 * d + 6)) {
                (Some(first), Some(n)) => {
                    let mut r = first as usize;
                    while r < first as usize + n as usize && r < covered.len() {
                        covered[r] = true;
                        r += 1;
                    }
                }
                _ => ok = false,
            }
        }
        d += 1;
    }
    let mut r = 0;
    while r < covered.len() && ok {
        ok = covered[r];
        r += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("StackMap descriptor or root unused"))
    }
}

fn sm_pcs(rows: &[SmRow]) -> Vec<u32> {
    let mut pcs = Vec::with_capacity(rows.len());
    let mut k = 0;
    while k < rows.len() {
        pcs.push(rows[k].pc);
        k += 1;
    }
    pcs
}

fn ln_pcs(rows: &[LnRow]) -> Vec<u32> {
    let mut pcs = Vec::with_capacity(rows.len());
    let mut k = 0;
    while k < rows.len() {
        pcs.push(rows[k].pc);
        k += 1;
    }
    pcs
}

fn lt_opt(a: Option<u32>, v: u32) -> bool {
    match a {
        Some(x) => x < v,
        None => false,
    }
}

fn rd16(b: &[u8], p: usize) -> Option<u16> {
    if p + 2 <= b.len() {
        Some(u16::from_le_bytes([b[p], b[p + 1]]))
    } else {
        None
    }
}

/// The function index of a Pcln table: first rows strictly increasing from 0, consecutive
/// functions different, reserved fields zero; paged rows have an exact page directory.
fn ln_exact(t: &[u8], rows: &[LnRow]) -> Result<(), CompileError> {
    let l = ln_layout(t)?;
    let mut ok = l.count == rows.len() && (l.nfun > 0 || l.count == 0);
    let mut f = 0;
    while f < l.nfun && ok {
        let e = l.funs + 16 * f;
        let first = rd32(t, e);
        ok = rd16(t, e + 14) == Some(0)
            && match first {
                Some(v) => {
                    (v as usize) < l.count && if f == 0 { v == 0 } else { lt_opt(rd32(t, e - 16), v) }
                }
                None => false,
            };
        if ok && f > 0 {
            let same = rd32(t, e + 4) == rd32(t, e - 12) && rd32(t, e + 8) == rd32(t, e - 8) && rd16(t, e + 12) == rd16(t, e - 4);
            ok = !same;
        }
        f += 1;
    }
    if !ok {
        return Err(verr("Pcln function index differs"));
    }
    if l.paged {
        dir_exact(t, l.dir, l.pages, &ln_pcs(rows), PCLN_PAGE_SHIFT)?;
    }
    Ok(())
}

/// StackMap: by pc, strictly increasing, both the structured list and `.rodata`.
fn check_stack_maps(out: &CompiledProgram, sm: &[SmRow]) -> Result<(), CompileError> {
    let mut keys = Vec::with_capacity(sm.len());
    let mut k = 0;
    while k < sm.len() {
        keys.push(u64::from(sm[k].pc));
        k += 1;
    }
    let order = sort_idx(&keys);
    let got = stack_map_rows(out)?;
    if got.len() != sm.len() || out.stack_maps.len() != sm.len() {
        return Err(verr("StackMap row count differs"));
    }
    let mut ok = true;
    k = 0;
    // Every row (`order` is a permutation of `0..sm.len()`).
    while k < sm.len() {
        if !sm_row_ok(out, sm, &got, order[k] as usize, k) {
            ok = false;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("StackMap row differs"))
    }
}

/// Expected row `wi` against decoded row `k` and the structured row `k`.
fn sm_row_ok(out: &CompiledProgram, sm: &[SmRow], got: &[SmRow], wi: usize, k: usize) -> bool {
    let prev = got[sel_usize(k > 0, k, 1) - 1].pc;
    let gpc = got[k].pc;
    let gframe = got[k].frame;
    let wpc = sm[wi].pc;
    let wframe = sm[wi].frame;
    let spc = out.stack_maps[k].pc_offset;
    let sframe = out.stack_maps[k].frame_size;
    let roots_dec = same_u32s(&got[k].roots, &sm[wi].roots);
    let keys = root_keys(&out.stack_maps[k]);
    let roots_out = same_u32s(&keys, &sm[wi].roots);
    let ordered = (k == 0) | (prev < gpc);
    ordered & (gpc == wpc) & (gframe == wframe) & (spc == wpc) & (sframe == wframe) & roots_dec & roots_out
}

fn same_u32s(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            same = false;
        }
        i += 1;
    }
    same
}

fn ln_row_ok(out: &CompiledProgram, want: LnRow, k: usize) -> bool {
    let s = &out.pcln[k];
    let bad = s.pc_offset != want.pc
        || s.line != want.line
        || s.mod_atom != want.module
        || s.fun_atom != want.fun
        || s.arity != want.arity
        || s.inline_parent != -1;
    if bad {
        false
    } else {
        true
    }
}

/// Pcln: rows by pc (structured, and `.rodata` with redundant rows omitted) and modules.
fn check_pcln(prog: &PhysMachProgram, out: &CompiledProgram, ln: &[LnRow]) -> Result<(), CompileError> {
    let mut keys = Vec::with_capacity(ln.len());
    let mut k = 0;
    while k < ln.len() {
        keys.push(u64::from(ln[k].pc));
        k += 1;
    }
    let order = sort_idx(&keys);
    if out.pcln.len() != ln.len() {
        return Err(verr("Pcln row count differs"));
    }
    let mut ok = true;
    let mut dedup: Vec<LnRow> = Vec::with_capacity(ln.len());
    k = 0;
    while k < order.len() {
        let want = ln[order[k] as usize];
        if !ln_row_ok(out, want, k) {
            ok = false;
        }
        let redundant = if dedup.is_empty() {
            false
        } else {
            let p = dedup[dedup.len() - 1];
            p.line == want.line && p.module == want.module && p.fun == want.fun && p.arity == want.arity
        };
        if !redundant {
            dedup.push(want);
        }
        k += 1;
    }
    if !ok {
        return Err(verr("Pcln row differs"));
    }
    let (a, b) = table(out, abi::SYM_PCLN_TABLE)?;
    let (rows, mods) = decode_pcln(&out.rodata[a..b])?;
    ln_exact(&out.rodata[a..b], &rows)?;
    if rows != dedup {
        return Err(verr("Pcln table rows differ"));
    }
    if mods != want_modules(prog, out) {
        return Err(verr("Pcln module list differs"));
    }
    Ok(())
}

/// Every function's module and every export module with an x-entry, sorted, unique.
fn want_modules(prog: &PhysMachProgram, out: &CompiledProgram) -> Vec<u32> {
    let n = prog.functions.len();
    let mut mkeys: Vec<u64> = Vec::new();
    let mut fi = 0;
    while fi < n {
        mkeys.push(u64::from(prog.functions[fi].mod_atom));
        fi += 1;
    }
    let mut e = 0;
    while e < prog.exports.len() {
        let (module, _, _, fid) = prog.exports[e];
        let g = fid.0 as usize;
        if g < n && out.funcs[g].xentry != 0 {
            mkeys.push(u64::from(module));
        }
        e += 1;
    }
    let mo = sort_idx(&mkeys);
    let mut mods: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < mo.len() {
        let m = mkeys[mo[k] as usize] as u32;
        if mods.is_empty() || mods[mods.len() - 1] != m {
            mods.push(m);
        }
        k += 1;
    }
    mods
}

/// `beamc_export_table`: one row per export sorted by MFA, with the walked entries.
fn check_exports(prog: &PhysMachProgram, out: &CompiledProgram, entries: &Entries) -> Result<(), CompileError> {
    let (a, b) = table(out, abi::SYM_EXPORT_TABLE)?;
    let cabi = cabi_offsets(prog.functions.len(), entries);
    export_rows(prog, out, &out.rodata[a..b], &cabi)
}

/// C-ABI wrapper offset per function (`0` without a wrapper).
fn cabi_offsets(nf: usize, entries: &Entries) -> Vec<u32> {
    let mut cabi = Vec::new();
    cabi.resize(nf, 0u32);
    let mut w = 0;
    while w < entries.wrappers.len() {
        cabi[entries.wrappers[w].0] = entries.wrappers[w].1;
        w += 1;
    }
    cabi
}

fn export_rows(prog: &PhysMachProgram, out: &CompiledProgram, t: &[u8], cabi: &[u32]) -> Result<(), CompileError> {
    let n = prog.exports.len();
    if n > u32::MAX as usize || t.len() != 8 + 24 * n || rd32(t, 0) != Some(n as u32) || rd32(t, 4) != Some(crate::abi_names::tables::CODE_OFFSET_TABLE) {
        return Err(verr("export table size differs"));
    }
    // Sort by (module, function) then arity: a stable sort by arity, then by (module, function).
    let mut k1 = Vec::with_capacity(n);
    let mut e = 0;
    while e < n {
        let (_, _, ar, _) = prog.exports[e];
        k1.push(u64::from(ar));
        e += 1;
    }
    let by_arity = sort_idx(&k1);
    let mut k2 = Vec::with_capacity(n);
    e = 0;
    while e < n {
        let (m, f, _, _) = prog.exports[by_arity[e] as usize];
        k2.push((u64::from(m) << 32) | u64::from(f));
        e += 1;
    }
    let by_mf = sort_idx(&k2);
    let mut ok = true;
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut k = 0;
    while k < n {
        let idx = by_arity[by_mf[k] as usize] as usize;
        let (m, f, ar, _) = prog.exports[idx];
        if k > 0 {
            let (pm, pf, par, _) = prog.exports[by_arity[by_mf[k - 1] as usize] as usize];
            if pm == m && pf == f && par == ar {
                ok = false;
            }
        }
        seen[idx] = true;
        ok &= export_row_ok(prog, out, t, cabi, k, idx);
        k += 1;
    }
    // Every export has a row (fail closed): the image's entries cover `prog.exports`.
    let mut e = 0;
    while e < n {
        ok &= seen[e];
        e += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("export entry differs"))
    }
}

/// Row `k` of the export table `t` is export `idx` of `prog`: its module, function and arity, the
/// function's code offset, C-ABI wrapper and x-entry, and the x-entry is not `0` (the runtime can
/// start a process there).
fn export_row_ok(prog: &PhysMachProgram, out: &CompiledProgram, t: &[u8], cabi: &[u32], k: usize, idx: usize) -> bool {
    let (m, f, ar, fid) = prog.exports[idx];
    let g = fid.0 as usize;
    let row = 8 + 24 * k;
    g < prog.functions.len()
        && g < out.funcs.len()
        && g < cabi.len()
        && rd32(t, row) == Some(m)
        && rd32(t, row + 4) == Some(f)
        && rd32(t, row + 8) == Some(ar)
        && rd32(t, row + 12) == Some(out.funcs[g].text_offset)
        && rd32(t, row + 16) == Some(cabi[g])
        && rd32(t, row + 20) == Some(out.funcs[g].xentry)
        && out.funcs[g].xentry != 0
}

/// `beamc_on_load_table`: the `on_load` functions in order, with their x-entries.
fn check_on_load(prog: &PhysMachProgram, out: &CompiledProgram) -> Result<(), CompileError> {
    let (a, b) = table(out, abi::SYM_ON_LOAD_TABLE)?;
    on_load_rows(prog, out, &out.rodata[a..b])
}

fn on_load_rows(prog: &PhysMachProgram, out: &CompiledProgram, t: &[u8]) -> Result<(), CompileError> {
    let n = prog.on_load.len();
    if t.len() != 8 + 8 * n
        || rd32(t, 0) != Some(n as u32)
        || rd32(t, 4) != Some(crate::abi_names::tables::ON_LOAD_MODULE_TABLE)
    {
        return Err(verr("on-load table size differs"));
    }
    let mut ok = true;
    let mut k = 0;
    while k < n {
        let g = prog.on_load[k].0 as usize;
        if g >= prog.functions.len()
            || out.funcs[g].xentry == 0
            || rd32(t, 8 + 8 * k) != Some(prog.functions[g].mod_atom)
            || rd32(t, 12 + 8 * k) != Some(out.funcs[g].xentry)
        {
            ok = false;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("on-load entry differs"))
    }
}

/// `beamc_atom_table`: the program's atoms in order.
fn check_atoms(prog: &PhysMachProgram, out: &CompiledProgram) -> Result<(), CompileError> {
    let (a, b) = table(out, abi::SYM_ATOM_TABLE)?;
    atom_rows(prog, out, &out.rodata[a..b])
}

fn atom_rows(prog: &PhysMachProgram, out: &CompiledProgram, t: &[u8]) -> Result<(), CompileError> {
    let n = prog.atom_table.len();
    if rd32(t, 0) != Some(n as u32) || out.atom_table.len() != n || t.len() < 8 + 8 * n {
        return Err(verr("atom table size differs"));
    }
    let blob = 8 + 8 * n;
    let mut ok = true;
    let mut k = 0;
    while k < n {
        if out.atom_table[k] != prog.atom_table[k] || !atom_at(t, blob, k, prog.atom_table[k].as_bytes()) {
            ok = false;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("atom differs"))
    }
}

fn atom_at(t: &[u8], blob: usize, k: usize, name: &[u8]) -> bool {
    let (off, len) = match (rd32(t, 8 + 8 * k), rd32(t, 12 + 8 * k)) {
        (Some(o), Some(l)) => (o as usize, l as usize),
        _ => return false,
    };
    if len != name.len() || blob + off + len > t.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < len {
        if t[blob + off + i] != name[i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// Every `.text` symbol names walked code: a function (its whole range), a verified entry
/// stub, `beamc_xret` or `beamc_code_start`.
fn check_symbols(out: &CompiledProgram, entries: &Entries) -> Result<(), CompileError> {
    let n = out.funcs.len();
    let sizes = entry_sizes(out, entries);
    let mut ok = true;
    let mut fi = 0;
    let mut i = 0;
    while i < out.symbols.len() {
        let (good, next) = symbol_ok(out, entries, &sizes, i, fi);
        if !good {
            ok = false;
        }
        fi = next;
        i += 1;
    }
    if !ok {
        return Err(verr("text symbol differs from the walked layout"));
    }
    if fi != n {
        return Err(verr("function symbol missing"));
    }
    Ok(())
}

/// Symbol `i` against the walk; `fi` is the next function whose symbol is expected.
/// Returns whether it is consistent and the next expected function.
fn symbol_ok(out: &CompiledProgram, entries: &Entries, sizes: &[u32], i: usize, fi: usize) -> (bool, usize) {
    let s = &out.symbols[i];
    if s.section != super::super::SymSection::Text {
        return (true, fi);
    }
    if s.name == abi::SYM_CODE_START {
        return (s.offset == 0, fi);
    }
    if s.name == crate::mach::SYM_XRET {
        return (s.offset == entries.xret.0 && s.size == entries.xret.1, fi);
    }
    if fi < out.funcs.len() && s.name == out.funcs[fi].symbol {
        let f = &out.funcs[fi];
        return (s.offset == f.text_offset && s.size == f.text_len && s.is_func, fi + 1);
    }
    let o = s.offset as usize;
    (o < sizes.len() && sizes[o] != u32::MAX && sizes[o] == s.size, fi)
}

/// `sizes[offset]`: the length of the verified entry stub (C-ABI wrapper or x-entry) starting
/// at `offset`, `u32::MAX` where none starts.
fn entry_sizes(out: &CompiledProgram, entries: &Entries) -> Vec<u32> {
    let mut sizes = Vec::new();
    sizes.resize(out.text.len() + 1, u32::MAX);
    let mut k = 0;
    while k < entries.wrappers.len() {
        let o = entries.wrappers[k].1 as usize;
        if o < sizes.len() {
            sizes[o] = entries.wrappers[k].2;
        }
        k += 1;
    }
    k = 0;
    while k < entries.xentries.len() {
        let o = entries.xentries[k].1 as usize;
        if o < sizes.len() {
            sizes[o] = entries.xentries[k].2;
        }
        k += 1;
    }
    sizes
}
