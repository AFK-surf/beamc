//! V1b: post-encoding translation validation of the final `.text` (fail-closed).
//!
//! The encoders and the passes after them (branch relaxation, cross-function outlining,
//! shared cold stubs, switch helpers, function placement, primitive-ID patching) are not part
//! of any theorem. `verify_*` re-derives, for every group of Mach ops the encoder reports
//! (the untrusted `Step` witness), the canonical bytes of that group from the extracted
//! per-op emitters in a scratch emitter, and checks them against the final `.text`:
//!
//! - straight-line bytes are compared exactly;
//! - only fields that the scratch emitter itself reports as fixups (local branches, calls to
//!   functions and runtime thunks, PC-relative symbol references, primitive IDs, shared stubs)
//!   are masked, and each is checked against the final layout or relocation list;
//! - R1: a local `jmp`/`jcc` may be `rel8` instead of `rel32`, with the same target;
//! - R2/R3: a run of steps may live in an outlined stub reached by `call`/`jmp rel32`
//!   (`[rsp + k]` displacements shifted by 8 inside `call` stubs);
//! - every relocation overlapping verified bytes must be one of the checked fields;
//! - StackMap and Pcln rows are exactly the safepoint return addresses found by the walk.
//!
//! Positions are never taken from the witness: the walk computes every address itself.

// Every walk function takes the same context (`prog`, `out`, `prims`) as separate
// references instead of a struct of borrows (Aeneas does not translate nested borrows).
#![allow(unused_variables)]
// Written in the Aeneas-extractable style (no `Option` combinators, no `mem::swap`, no
// compound or short-circuit operators where a join would hold borrows).
#![allow(
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::assign_op_pattern,
    clippy::manual_swap,
    clippy::nonminimal_bool,
    clippy::needless_bool,
    clippy::bool_comparison,
    clippy::short_circuit_statement,
    // Every rule helper takes the same arguments (uniform borrows for Aeneas).
    clippy::ptr_arg
)]

use alloc::string::String;
use alloc::vec::Vec;

mod a64;
pub mod inflate;
pub mod objfile;
pub mod objtab;
mod lits;
pub mod objlits;
mod meta;

/// The literal areas the checker decodes (`LIT-AREA-LOADED` probe: `beamc-driver`'s
/// `BEAMC_DUMP_LITERAL_AREAS` dump).
pub use lits::{decode as literal_areas, Areas as LiteralAreas, Place as LiteralPlace, Word as LiteralWord};

use super::x86_64::{self as x86, X86Emitter};
use super::{CompiledProgram, RelocKind};
use crate::mach::{MachOp, PhysMachFunction, PhysMachProgram, SymRef};
use crate::CompileError;

/// Number of walk statistics (`verify_encoded`): `0` steps, `1` R1 short / relaxed branches,
/// `2` shared-stub checks, `3` primitive IDs, `4` outlined sites, `5` island veneers, then
/// per-rule step counts from `STAT_RULE` (see `rule_of`).
pub const STATS: usize = 32;
/// First per-rule step counter.
pub const STAT_RULE: usize = 8;
/// Rule names of the per-rule counters `STAT_RULE + k`.
pub const RULE_NAMES: [&str; 16] = [
    "emit_op",
    "emit_op fused mov (a64 fuse_mov)",
    "x86 mem-operand / peephole (emit_mem_pair)",
    "x86 frame-copy stub (cold_copies)",
    "x86 shared Yield/GcAlloc tail (cold_copies)",
    "shared setup stub (x64/a64_setup)",
    "a64 frame-move pool body (cold_moves+cold_pool)",
    "a64 inline frame pair (cold_moves)",
    "a64 pair/branch fusion (a64_pairs)",
    "a64 prim call site (a64_setup::prim_site)",
    "PrimDesc global ID",
    "jump table (dense)",
    "switch table + shared helper (bsearch/value)",
    "CallRt -> runtime thunk",
    "GrowStack -> growth thunk/stub",
    "outlined step (inside a pool stub)",
];

/// Plain per-op emission (`emit_op`).
pub const STEP_OP: u8 = 0;
/// A group handled by the shared cold-copy / setup / memory-operand matcher.
pub const STEP_SITES: u8 = 1;
/// `PrimDesc` with a patched global primitive ID.
pub const STEP_PRIM: u8 = 2;
/// Jump-table dispatch: label, indirect jump, table (and an optional trailing `Trap`).
pub const STEP_TABLE: u8 = 3;
/// `CallRt` lowered to a call of the runtime thunk.
pub const STEP_RT: u8 = 4;
/// `GrowStack` lowered to `MovRI` + call of the growth thunk (AArch64: the shared growth stub).
pub const STEP_GROW: u8 = 5;
/// AArch64 primitive call site (`a64_setup::prim_site`).
pub const STEP_A64_PRIM_SITE: u8 = 6;
/// AArch64 shared cold setup (`a64_setup::emit` / `emit_propagate`).
pub const STEP_A64_SETUP: u8 = 7;
/// AArch64 fused pair (`a64_pairs::emit_pair`).
pub const STEP_A64_PAIR: u8 = 8;
/// `GrowStack` as the per-op emission of its lowering (the plain encoding of the certified
/// build): x86-64 `thunk_calls::x86_grow_stack` (`MovRI` + the growth thunk's call), AArch64
/// `emit_op` of the op itself (its `bl beamrt_grow_stack` a claimed relocation).
pub const STEP_GROW_CALL: u8 = 9;

pub const OUT_NONE: u8 = 0;
pub const OUT_CALL_FIRST: u8 = 1;
pub const OUT_CALL_NEXT: u8 = 2;
pub const OUT_TAIL_FIRST: u8 = 3;
pub const OUT_TAIL_NEXT: u8 = 4;

/// One encoder step: `count` Mach ops starting at `first`, emitted by rule `kind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Step {
    pub first: u32,
    pub count: u32,
    pub kind: u8,
    /// Outlining placement (`OUT_*`).
    pub out: u8,
    /// Offset of the step modulo 4 when it was emitted (jump-table padding).
    pub phase: u8,
    /// AArch64: bit 0 frame-move outlining enabled, bit 1 wide primitive IDs.
    pub aux: u8,
    /// Producer bookkeeping only (function-relative offset); never read by the checker.
    pub off: u32,
}

impl Step {
    pub fn new(first: usize, count: usize, kind: u8, off: u32) -> Step {
        Step {
            first: first as u32,
            count: count as u32,
            kind,
            out: OUT_NONE,
            phase: (off & 3) as u8,
            aux: 0,
            off,
        }
    }
}

/// Mark the steps covered by outlined sites `(start, end, is_tail)` (sorted, disjoint, in the
/// producer's offsets).
pub(in crate::encode) fn mark_outlined(steps: &mut [Step], sites: &[(u32, u32, bool)]) {
    let mut si = 0;
    let mut k = 0;
    while k < steps.len() && si < sites.len() {
        let (start, end, tail) = sites[si];
        let off = steps[k].off;
        let empty = k + 1 < steps.len() && steps[k + 1].off == off;
        if off >= end {
            si += 1;
        } else {
            if off >= start && !empty {
                let first = off == start;
                steps[k].out = if tail {
                    if first { OUT_TAIL_FIRST } else { OUT_TAIL_NEXT }
                } else if first {
                    OUT_CALL_FIRST
                } else {
                    OUT_CALL_NEXT
                };
            }
            k += 1;
        }
    }
}

fn verr(msg: &str) -> CompileError {
    CompileError::new("verify", String::from(msg))
}


/// A field of the expected bytes that the final layout fills in.
enum Field {
    /// `rel32` to the entry of a compiled function or a runtime thunk.
    Func { pos: u32, func: u32 },
    /// A relocation that must be present in the final relocation list.
    Reloc { pos: u32, symbol: String, kind: RelocKind, addend: i64 },
    /// `rel32` to an x-entry / `beamc_xret`.
    Sym { pos: u32, sym: SymRef },
    /// 32-bit immediate global primitive ID for a function-local descriptor.
    Prim { pos: u32, local: u32 },
    /// `rel32` to a shared stub resolved at assembly (`symbol`, `addend`).
    Stub { pos: u32, symbol: String, addend: i64 },
    /// Signed 32-bit table entry `label - base` (bases and positions inside the step).
    Table { pos: u32, base: u32, label: u32 },
}

struct Expect {
    bytes: Vec<u8>,
    fields: Vec<Field>,
    /// `(safepoint, return address offset in bytes)`.
    sps: Vec<(u32, u32)>,
}

/// A relocation index sorted by offset.
struct RelocIndex {
    order: Vec<u32>,
    claimed: Vec<bool>,
    /// `starts[p]`: some relocation starts at `.text` offset `p`.
    starts: Vec<bool>,
}

fn relocs_sorted(prog: &CompiledProgram) -> bool {
    let mut ok = true;
    let mut i = 1;
    while i < prog.relocs.len() && ok {
        ok = prog.relocs[i - 1].offset <= prog.relocs[i].offset;
        i += 1;
    }
    ok
}

fn sort_relocs(prog: &CompiledProgram) -> RelocIndex {
    let n = prog.relocs.len();
    let mut a: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        a.push(i as u32);
        i += 1;
    }
    let mut b: Vec<u32> = Vec::new();
    b.resize(n, 0);
    let mut width = if relocs_sorted(prog) { n } else { 1 };
    while width < n {
        let mut lo = 0;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n { lo + 2 * width } else { n };
            let mut x = lo;
            let mut y = mid;
            let mut o = lo;
            while o < hi {
                // Literal `true` / `false` arms: Aeneas would otherwise bind a `Prop` here.
                let take_x = if x < mid && y < hi {
                    if prog.relocs[a[x] as usize].offset <= prog.relocs[a[y] as usize].offset { true } else { false }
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
            lo = hi;
        }
        core::mem::swap(&mut a, &mut b);
        width *= 2;
    }
    let mut claimed = Vec::new();
    claimed.resize(n, false);
    let mut starts = Vec::new();
    starts.resize(prog.text.len(), false);
    let mut r = 0;
    while r < n {
        let o = prog.relocs[r].offset as usize;
        if o < starts.len() {
            starts[o] = true;
        }
        r += 1;
    }
    RelocIndex { order: a, claimed, starts }
}

/// Index (into `prog.relocs`) of the unique relocation at `offset`.
fn find_reloc(prog: &CompiledProgram, ix: &RelocIndex, offset: u32) -> Option<usize> {
    let o = offset as usize;
    if o < ix.starts.len() && !ix.starts[o] {
        return None;
    }
    let mut lo = 0;
    let mut hi = ix.order.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if prog.relocs[ix.order[mid] as usize].offset < offset {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < ix.order.len() && prog.relocs[ix.order[lo] as usize].offset == offset {
        if lo + 1 < ix.order.len() && prog.relocs[ix.order[lo + 1] as usize].offset == offset {
            return None;
        }
        Some(ix.order[lo] as usize)
    } else {
        None
    }
}

fn rd32(text: &[u8], pos: usize) -> Option<u32> {
    if pos + 4 <= text.len() {
        Some(u32::from_le_bytes([text[pos], text[pos + 1], text[pos + 2], text[pos + 3]]))
    } else {
        None
    }
}

/// `pos + 4 + rel32` (x86 PC-relative target of the field at `pos`).
fn x86_target(text: &[u8], pos: u32) -> Option<u32> {
    match rd32(text, pos as usize) {
        Some(d) => {
            let t = i64::from(pos) + 4 + i64::from(d as i32);
            if t >= 0 && t <= text.len() as i64 {
                Some(t as u32)
            } else {
                None
            }
        }
        None => None,
    }
}

// Coverage kinds, ordered: a byte's kind only ever grows (`cover`, `merge_walk`), so a byte
// some step checked as an opcode byte stays `COV_CODE` even when a field or stub overlaps it,
// and `check_reloc_cover` then refuses any relocation over it.
const COV_FIELD: u8 = 1;
const COV_CODE: u8 = 2;

/// Pending checks that need the whole program walked first.
struct Pending {
    /// `(field end pc, label, function)` local branches: `target == label address`.
    branches: Vec<(u32, u32, u32, u8)>,
    /// `(position, base, label, function)` table entries.
    tables: Vec<(u32, u32, u32, u32)>,
}

/// What the walk records about where it placed things. Only the step functions (`x86_step`,
/// `a64::a64_step`) and the two writers they call (`bind_label`, `record_sps`) take it; every
/// byte, field and stub check takes only the `Walk` state, so none of them can change it.
struct WalkOut {
    /// Per function: label addresses (`u32::MAX` unbound).
    labels: Vec<u32>,
    /// Per function: safepoint return addresses (`u32::MAX` not emitted).
    sp_pcs: Vec<u32>,
    /// Reduction-check sites found by the walk: `(address of the `reds_left -= cost` op, cost)`.
    reds: Vec<(u32, u32)>,
    /// Where the walk placed each step: `(function, first op, address)`. The address is where the
    /// step's own bytes are: the function body, or the stub an outlined step's bytes live in.
    step_at: Vec<(u32, u32, u32)>,
}

/// The walk's checking state (see `WalkOut` for what it records).
struct Walk {
    rel: RelocIndex,
    cov: Vec<u8>,
    pend: Pending,
    xret: u32,
    prim_rows: u32,
    prim_base: usize,
    /// AArch64: `(end of the last step, end of the function)` regions holding pool bodies.
    tails: Vec<(u32, u32)>,
    /// Shared stubs already checked: an open-addressing table of `(t + 1, key index)` slots
    /// (a power-of-two length, at most half full) over `stub_keys`.
    stub_at: Vec<(u32, u32)>,
    stub_keys: Vec<(String, i64)>,
    stats: [u64; STATS],
}

/// Whether the shared stub `(symbol, addend)` at `t` was already checked (`Some(true)`), was
/// checked as a different stub (`Some(false)`), or is new (`None`).
fn stub_seen(w: &Walk, t: u32, symbol: &str, addend: i64) -> Option<bool> {
    let i = stub_slot(&w.stub_at, t);
    let (key, idx) = w.stub_at[i];
    if key == 0 {
        None
    } else {
        let k = &w.stub_keys[idx as usize];
        Some(k.0.as_str() == symbol && k.1 == addend)
    }
}

/// The slot of `t` in the table (its own or the first empty one on its probe sequence).
fn stub_slot(table: &[(u32, u32)], t: u32) -> usize {
    let mask = table.len() - 1;
    let mut i = (t.wrapping_mul(0x9E37_79B1) as usize) & mask;
    let mut probes = 0;
    while table[i].0 != 0 && table[i].0 != t.wrapping_add(1) && probes < table.len() {
        i = (i + 1) & mask;
        probes += 1;
    }
    i
}

fn stub_mark(w: &mut Walk, t: u32, symbol: &str, addend: i64) {
    if 2 * (w.stub_keys.len() + 1) > w.stub_at.len() {
        let mut bigger: Vec<(u32, u32)> = Vec::new();
        bigger.resize(2 * w.stub_at.len(), (0, 0));
        let mut k = 0;
        while k < w.stub_at.len() {
            let e = w.stub_at[k];
            if e.0 != 0 {
                let j = stub_slot(&bigger, e.0 - 1);
                bigger[j] = e;
            }
            k += 1;
        }
        w.stub_at = bigger;
    }
    let i = stub_slot(&w.stub_at, t);
    w.stub_at[i] = (t.wrapping_add(1), w.stub_keys.len() as u32);
    w.stub_keys.push((String::from(symbol), addend));
}

fn cover(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, start: u32, len: u32, v: u8) -> bool {
    let mut i = start as usize;
    let end = start as usize + len as usize;
    if end > w.cov.len() {
        return false;
    }
    while i < end {
        if w.cov[i] < v {
            w.cov[i] = v;
        }
        i += 1;
    }
    true
}

/// Cover the `n` bytes of a shared stub at `t` as code, except the 4-byte fields of `relocs`.
fn cover_stub_code(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, t: u32, n: u32, relocs: &[super::Relocation]) {
    let mut k = 0;
    while k < n {
        if !in_reloc_field(relocs, k as usize) {
            cover(prog, out, prims, w, t + k, 1, COV_CODE);
        }
        k += 1;
    }
}

/// A step consisting of one `Label` op.
pub(super) fn label_only(step: &Step, ops: &[MachOp]) -> bool {
    let first = step.first as usize;
    if step.kind == STEP_OP && step.count == 1 && first < ops.len() {
        match &ops[first] {
            MachOp::Label(_) => true,
            _ => false,
        }
    } else {
        false
    }
}

/// Label vector length for a jump-table step that opens with `Label(l)`.
pub(super) fn table_label_len(ops: &[MachOp], first: usize) -> usize {
    match &ops[first] {
        MachOp::Label(l) => *l as usize + 1,
        _ => 0,
    }
}

/// `(safepoint, return offset)` of a step: the single safepoint op's return address is the
/// end of the step (`len`), which must end in a call (`ends_in_call`).
pub(super) fn step_sps(ops: &[MachOp], first: usize, count: usize, len: u32, ends_in_call: bool) -> Result<Vec<(u32, u32)>, CompileError> {
    let mut sps = Vec::new();
    let mut k = 0;
    while k < count {
        let sp = op_safepoint(&ops[first + k]);
        if sp != u32::MAX {
            sps.push((sp, len));
        }
        k += 1;
    }
    if sps.len() > 1 || (sps.len() == 1 && !ends_in_call) {
        return Err(verr("safepoint call is not the last instruction of its step"));
    }
    Ok(sps)
}

/// Whether the x86 bytes from `base` end in `call rel32` or `call r64`.
fn x86_ends_in_call(b: &[u8], base: usize) -> bool {
    let n = b.len();
    let rel = n >= base + 5 && b[n - 5] == 0xE8;
    let ind = n >= base + 2 && b[n - 2] == 0xFF && (b[n - 1] & 0xF8) == 0xD0;
    rel | ind
}

/// The expectations of every step of x86-64 function `fi` (`None` for local branches, which
/// the walk decodes itself), with the expected bytes of each shared stub they call.
fn prepare_x86(prog: &PhysMachProgram, prims: &super::PrimTable, fi: usize, steps: &[Step]) -> Result<Vec<Option<Expect>>, CompileError> {
    let f = &prog.functions[fi];
    let mut relocs: Vec<super::Relocation> = Vec::new();
    let mut sites = super::native::cold_copies::Sites::with_tables(f.frame_size, f.saved_csr_mask, f.num_labels, &f.jump_tables);
    let mut out: Vec<Option<Expect>> = Vec::with_capacity(steps.len());
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut k = 0;
    while k < steps.len() && run_ok {
        match prepare_x86_step(prog, prims, f, &steps[k], &mut sites, &mut relocs) {
            Ok(e) => out.push(e),
            Err(e) => {
                run_ok = false;
                run_err = e;
            }
        }
        k += 1;
    }
    if run_ok {
        Ok(out)
    } else {
        Err(run_err)
    }
}

fn prepare_x86_step(
    prog: &PhysMachProgram,
    prims: &super::PrimTable,
    f: &PhysMachFunction,
    s: &Step,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
) -> Result<Option<Expect>, CompileError> {
    let first = s.first as usize;
    if first >= f.ops.len() {
        return Err(verr("x86-64: step out of range"));
    }
    sites.sync(&f.ops, first);
    if (s.kind == STEP_OP) & op_is_branch(&f.ops[first]) {
        // The walk decodes a branch step alone: it must be exactly that one op.
        if s.count != 1 {
            return Err(verr("x86-64: branch step with more than one op"));
        }
        return Ok(None);
    }
    let ex = expect_x86(prog, f, s, sites, relocs, s.out == OUT_CALL_FIRST || s.out == OUT_CALL_NEXT)?;
    Ok(Some(ex))
}

/// Expected bytes of one step (`rsp_shift`: inside a `call`-outlined stub).
fn expect_x86(
    prog: &PhysMachProgram,
    f: &PhysMachFunction,
    step: &Step,
    sites: &mut super::native::cold_copies::Sites,
    scratch_relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<Expect, CompileError> {
    let first = step.first as usize;
    let count = step.count as usize;
    if count == 0 || first + count > f.ops.len() {
        return Err(verr("x86-64: step out of range"));
    }
    let mut e = X86Emitter::new();
    let mut k = 0;
    while k < step.phase as usize {
        e.buf.push(0);
        k += 1;
    }
    let base = e.buf.len() as u32;
    let mut st = x86::OpsState {
        labels: Vec::new(),
        fix_pos: Vec::new(),
        fix_label: Vec::new(),
        sp_pcs: Vec::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        saved_csr_mask: f.saved_csr_mask,
        bad: false,
    };
    // A bare label emits nothing (its address is bound by the walk). Only a jump-table step
    // binds a label inside the emitter; safepoint return addresses are the end of the step.
    if label_only(step, &f.ops) {
        return Ok(Expect { bytes: Vec::new(), fields: Vec::new(), sps: Vec::new() });
    }
    if step.kind == STEP_TABLE {
        st.labels.resize(table_label_len(&f.ops, first), u32::MAX);
    }
    scratch_relocs.clear();
    let mut em = X86Em { e, st, prim_fixups: Vec::new(), table_fields: Vec::new() };
    let used = x86_rule(f, step, &mut em, sites, scratch_relocs, rsp_shift)?;
    let X86Em { e, st, prim_fixups, table_fields } = em;
    let ops = &f.ops;
    let op = ops[first].clone();
    if used != count || st.bad {
        return Err(verr("x86-64: step does not match its rule"));
    }
    // Labels may only open a step.
    if label_inside(ops, first, count) {
        return Err(verr("x86-64: label inside a step"));
    }
    let mut fields: Vec<Field> = Vec::new();
    k = 0;
    while k < st.func_fixups.len() {
        fields.push(Field::Func { pos: st.func_fixups[k].pos - base, func: st.func_fixups[k].func });
        k += 1;
    }
    let mut ok = true;
    k = 0;
    while k < st.relocs.len() {
        match &st.relocs[k] {
            x86::RelocReq::SymLit { pos, sym } => fields.push(Field::Reloc {
                pos: *pos - base,
                symbol: super::sym_ref_name(prog, *sym),
                kind: RelocKind::X86Pc32,
                addend: -4,
            }),
            _ => ok = false,
        }
        k += 1;
    }
    if !ok {
        return Err(verr("x86-64: unexpected inline runtime relocation"));
    }
    k = 0;
    while k < st.sym_fixups.len() {
        fields.push(Field::Sym { pos: st.sym_fixups[k].0 - base, sym: st.sym_fixups[k].1 });
        k += 1;
    }
    k = 0;
    while k < prim_fixups.len() {
        fields.push(Field::Prim { pos: prim_fixups[k].pos - base, local: prim_fixups[k].local });
        k += 1;
    }
    k = 0;
    while k < scratch_relocs.len() {
        if scratch_relocs[k].offset < base {
            ok = false;
        }
        k += 1;
    }
    if !ok {
        return Err(verr("x86-64: relocation before step"));
    }
    k = 0;
    while k < scratch_relocs.len() {
        fields.push(reloc_field(&scratch_relocs[k], base));
        k += 1;
    }
    k = 0;
    while k < table_fields.len() {
        let (pos, b, label) = table_field(&table_fields[k]);
        fields.push(Field::Table { pos: pos - base, base: b - base, label });
        k += 1;
    }
    // Safepoints of this step: at most one, its call is the step's last instruction.
    let sps = step_sps(ops, first, count, (e.buf.len() as u32) - base, x86_ends_in_call(&e.buf, base as usize))?;
    let mut bytes = Vec::with_capacity(e.buf.len() - base as usize);
    k = base as usize;
    while k < e.buf.len() {
        bytes.push(e.buf[k]);
        k += 1;
    }
    // Local branches must be single `Jmp`/`Jcc` steps (checked by the caller).
    if !st.fix_pos.is_empty() {
        let is_branch = match op {
            MachOp::Jmp { .. } | MachOp::Jcc { .. } => step.kind == STEP_OP && count == 1,
            _ => false,
        };
        if !is_branch || st.fix_pos.len() != 1 {
            return Err(verr("x86-64: local branch inside a group"));
        }
    }
    Ok(Expect { bytes, fields, sps })
}

/// Scratch emission state of one x86 step.
struct X86Em {
    e: X86Emitter,
    st: x86::OpsState,
    prim_fixups: Vec<super::PrimFixup>,
    table_fields: Vec<Field>,
}

/// Emit step `step` by its rule; returns the number of ops the rule consumed. Every rule
/// takes the same arguments (one function per rule keeps the borrows uniform for Aeneas).
fn x86_rule(
    f: &PhysMachFunction,
    step: &Step,
    em: &mut X86Em,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<usize, CompileError> {
    if step.kind == STEP_OP {
        return x86_rule_op(f, step, em, sites, relocs, rsp_shift);
    }
    if step.kind == STEP_GROW_CALL {
        return x86_rule_grow_call(f, step, em);
    }
    if step.kind == STEP_SITES {
        return x86_rule_sites(f, step, em, sites, relocs, rsp_shift);
    }
    if step.kind == STEP_PRIM {
        return x86_rule_prim(f, step, em, sites, relocs, rsp_shift);
    }
    if step.kind == STEP_RT {
        return x86_rule_rt(f, step, em, sites, relocs, rsp_shift);
    }
    // x86-64 never records `STEP_GROW`: every `GrowStack` is a cold setup site
    // (`Sites::sync`), checked by `x86_rule_sites`. A grow step is rejected (no rule).
    if step.kind == STEP_TABLE {
        return x86_rule_table(f, step, em, sites, relocs, rsp_shift);
    }
    Ok(0)
}

fn x86_rule_op(
    f: &PhysMachFunction,
    step: &Step,
    em: &mut X86Em,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<usize, CompileError> {
    let first = step.first as usize;
    if rsp_shift {
        let shifted = [shift_rsp(f.ops[first].clone())];
        Ok(x86::emit_op(&mut em.e, &mut em.st, &shifted, 0, 0))
    } else {
        Ok(x86::emit_op(&mut em.e, &mut em.st, &f.ops, first, 0))
    }
}

fn x86_rule_sites(
    f: &PhysMachFunction,
    step: &Step,
    em: &mut X86Em,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<usize, CompileError> {
    let first = step.first as usize;
    // Inside a `call` stub only `rsp`-free groups are allowed (unshifted).
    if rsp_shift && group_uses_rsp(&f.ops, first, step.count as usize) {
        return Err(verr("x86-64: outlined stack-relative group"));
    }
    Ok(sites.emit_checked(&mut em.e, relocs, &mut em.prim_fixups, &mut em.st.sp_pcs, &f.ops, first, &f.prims))
}

fn x86_rule_prim(
    f: &PhysMachFunction,
    step: &Step,
    em: &mut X86Em,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::PrimDesc { dst, local } => {
            x86::emit_primitive_id(&mut em.e, &mut em.prim_fixups, *dst, *local);
            Ok(1)
        }
        _ => Ok(0),
    }
}

fn x86_rule_rt(
    f: &PhysMachFunction,
    step: &Step,
    em: &mut X86Em,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::CallRt { sym, safepoint } => {
            let lowered = [super::thunk_calls::runtime_call(*sym, *safepoint)];
            Ok(x86::emit_op(&mut em.e, &mut em.st, &lowered, 0, 0))
        }
        _ => Ok(0),
    }
}

fn x86_rule_grow_call(f: &PhysMachFunction, step: &Step, em: &mut X86Em) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::GrowStack { frame } => {
            let expanded = super::thunk_calls::x86_grow_stack(*frame);
            let a = x86::emit_op(&mut em.e, &mut em.st, &expanded, 0, 0);
            let b = x86::emit_op(&mut em.e, &mut em.st, &expanded, 1, 0);
            Ok(sel_usize1((a == 1) & (b == 1)))
        }
        _ => Ok(0),
    }
}

/// `1` when `ok`, else `0` (no rule).
fn sel_usize1(ok: bool) -> usize {
    if ok {
        1
    } else {
        0
    }
}

fn x86_rule_table(
    f: &PhysMachFunction,
    step: &Step,
    em: &mut X86Em,
    sites: &mut super::native::cold_copies::Sites,
    relocs: &mut Vec<super::Relocation>,
    rsp_shift: bool,
) -> Result<usize, CompileError> {
    if rsp_shift {
        return Err(verr("x86-64: outlined jump table"));
    }
    expect_x86_table(f, step, &mut em.e, &mut em.st, relocs, &mut em.table_fields)
}

/// `if c { a } else { b }` (a call keeps the join out of functions holding borrows).
fn sel_u32(c: bool, a: u32, b: u32) -> u32 {
    if c {
        a
    } else {
        b
    }
}

/// The label of a `Label` op (`u32::MAX` for other ops).
fn op_label(op: &MachOp) -> u32 {
    match op {
        MachOp::Label(l) => *l,
        _ => u32::MAX,
    }
}

/// A local `Jmp` / `Jcc`.
fn op_is_branch(op: &MachOp) -> bool {
    match op {
        MachOp::Jmp { .. } => true,
        MachOp::Jcc { .. } => true,
        _ => false,
    }
}

/// The safepoint of a call op (`u32::MAX` for other ops).
fn op_safepoint(op: &MachOp) -> u32 {
    match op {
        MachOp::CallFunc { safepoint, .. } => *safepoint,
        MachOp::CallInd { safepoint, .. } => *safepoint,
        MachOp::CallRt { safepoint, .. } => *safepoint,
        _ => u32::MAX,
    }
}

/// The x86 op reads or writes `rsp`.
fn op_uses_rsp(op: &MachOp) -> bool {
    let r = x86::RSP;
    match op {
        MachOp::Load { dst, base, .. } => *dst == r || *base == r,
        MachOp::Store { src, base, .. } => *src == r || *base == r,
        MachOp::Lea { dst, base, .. } => *dst == r || *base == r,
        MachOp::MovRR { dst, src } => *dst == r || *src == r,
        MachOp::AluRR { dst, src, .. } => *dst == r || *src == r,
        MachOp::AluRI { dst, .. } => *dst == r,
        MachOp::MovRI { dst, .. } => *dst == r,
        MachOp::CmpRR { a, b } => *a == r || *b == r,
        MachOp::CmpRI { a, .. } => *a == r,
        _ => false,
    }
}

/// Some op after the first of the step is a `Label`.
fn label_inside(ops: &[MachOp], first: usize, count: usize) -> bool {
    let mut found = false;
    let mut k = 1;
    while k < count {
        if op_label(&ops[first + k]) != u32::MAX {
            found = true;
        }
        k += 1;
    }
    found
}

fn group_uses_rsp(ops: &[MachOp], first: usize, count: usize) -> bool {
    let mut found = false;
    let mut k = first;
    while k < first + count && k < ops.len() {
        if op_uses_rsp(&ops[k]) {
            found = true;
        }
        k += 1;
    }
    found
}

/// Statistics only: the rule (`RULE_NAMES`) a checked x86 step used.
fn x86_rule_of(s: &Step, ex: &Expect) -> usize {
    let mut stub = 0;
    let mut k = 0;
    while k < ex.fields.len() {
        let c = x86_stub_class(&ex.fields[k]);
        if c != 0 {
            stub = c;
        }
        k += 1;
    }
    match s.kind {
        STEP_OP => 0,
        STEP_SITES => {
            if stub == 0 {
                2
            } else {
                stub
            }
        }
        STEP_PRIM => 10,
        STEP_TABLE => {
            if stub == 12 {
                12
            } else {
                11
            }
        }
        STEP_RT => 13,
        _ => 14,
    }
}

/// `(pos, base, label)` of a table field.
fn table_field(f: &Field) -> (u32, u32, u32) {
    match f {
        Field::Table { pos, base, label } => (*pos, *base, *label),
        _ => (0, 0, 0),
    }
}

/// Statistics only: the rule of a shared-stub field (`0` for other fields).
fn x86_stub_class(f: &Field) -> usize {
    match f {
        Field::Stub { symbol, .. } => x86_symbol_class(symbol.as_str()),
        _ => 0,
    }
}

fn x86_symbol_class(symbol: &str) -> usize {
    let k = super::native::stub_kind(symbol);
    if k == 1 {
        3
    } else if k == 5 {
        4
    } else if k == 2 {
        5
    } else {
        12
    }
}

fn shift_rsp(op: MachOp) -> MachOp {
    match op {
        MachOp::Load { dst, base, off } if base == x86::RSP => MachOp::Load { dst, base, off: off + 8 },
        MachOp::Store { src, base, off } if base == x86::RSP => MachOp::Store { src, base, off: off + 8 },
        _ => op,
    }
}

/// The field of a relocation the scratch emitter recorded at `offset - base`.
fn reloc_field(r: &super::Relocation, base: u32) -> Field {
    if is_stub_symbol(r.symbol.as_str()) {
        Field::Stub { pos: r.offset - base, symbol: r.symbol.clone(), addend: r.addend }
    } else {
        Field::Reloc { pos: r.offset - base, symbol: r.symbol.clone(), kind: r.kind, addend: r.addend }
    }
}

fn is_stub_symbol(s: &str) -> bool {
    let k = super::native::stub_kind(s);
    k == 1 || k == 2 || k == 3 || k == 5
}

fn expect_x86_table(
    f: &PhysMachFunction,
    step: &Step,
    e: &mut X86Emitter,
    st: &mut x86::OpsState,
    relocs: &mut Vec<super::Relocation>,
    fields: &mut Vec<Field>,
) -> Result<usize, CompileError> {
    let first = step.first as usize;
    let ops = &f.ops;
    let label = op_label(&ops[first]);
    if label == u32::MAX {
        return Err(verr("x86-64: table step without dispatch label"));
    }
    // Tables are consumed in order: find this one by its dispatch label.
    let mut ti = 0;
    while ti < f.jump_tables.len() && f.jump_tables[ti].dispatch != label {
        ti += 1;
    }
    if ti == f.jump_tables.len() {
        return Err(verr("x86-64: unknown jump table"));
    }
    let reg = match ops.get(first + 1) {
        Some(MachOp::TailJmpInd { reg }) => *reg,
        _ => return Err(verr("x86-64: table without indirect dispatch")),
    };
    x86::emit_op(e, st, ops, first, 0);
    let table = &f.jump_tables[ti];
    let base = x86::emit_switch_table(e, relocs, reg, table);
    match table.kind {
        crate::mach::SwitchTableKind::Dense => {
            let mut k = 0;
            while k < table.targets.len() {
                fields.push(Field::Table { pos: base + 4 * k as u32, base, label: table.targets[k] });
                k += 1;
            }
        }
        crate::mach::SwitchTableKind::BSearch { .. } => {
            let n = table.keys.len();
            fields.push(Field::Table { pos: base + 4, base: base + 4, label: table.targets[n] });
            let mut k = 0;
            while k < n {
                let entry = base + 8 + 8 * k as u32;
                fields.push(Field::Table { pos: entry + 4, base: entry, label: table.targets[k] });
                k += 1;
            }
        }
        crate::mach::SwitchTableKind::Value { .. } => {
            fields.push(Field::Table { pos: base + 2, base: base + 6, label: table.targets[1] });
            fields.push(Field::Table { pos: base + 7, base: base + 11, label: table.targets[0] });
        }
    }
    let mut used = 2;
    if let Some(MachOp::Trap) = ops.get(first + 2) {
        if step.count == 3 {
            used = 3;
        }
    }
    Ok(used)
}

/// Is position `p` (relative to the step) inside one of the masked fields? Returns its width.
fn field_at(fields: &[Field], p: u32) -> u32 {
    let mut width = 0;
    let mut k = 0;
    while k < fields.len() {
        let pos = match &fields[k] {
            Field::Func { pos, .. } => *pos,
            Field::Reloc { pos, .. } => *pos,
            Field::Sym { pos, .. } => *pos,
            Field::Prim { pos, .. } => *pos,
            Field::Stub { pos, .. } => *pos,
            Field::Table { pos, .. } => *pos,
        };
        if pos == p {
            width = 4;
        }
        k += 1;
    }
    width
}

/// Compare the expected bytes of a straight (non-branch) step at `at`; record fields.
fn check_bytes(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, ex: &Expect) -> Result<u32, CompileError> {
    let text = &out.text;
    if at as usize + ex.bytes.len() > text.len() {
        return Err(verr("x86-64: step runs past .text"));
    }
    // `.text` is at most `u32::MAX` bytes (`walk_bases`): the length fits.
    let n = ex.bytes.len() as u32;
    if ex.fields.is_empty() && ex.sps.is_empty() {
        if text[at as usize..(at + n) as usize] != ex.bytes[..] {
            return Err(verr("x86-64: code bytes differ from the emitter"));
        }
        cover(prog, out, prims, w, at, n, COV_CODE);
        return Ok(n);
    }
    let mut ok = true;
    let mut p = 0;
    while p < n && ok {
        let fw = field_at(&ex.fields, p);
        if fw != 0 {
            if !cover(prog, out, prims, w, at + p, fw, COV_FIELD) {
                ok = false;
            }
            p += fw;
        } else {
            if out.text[(at + p) as usize] != ex.bytes[p as usize] {
                ok = false;
            }
            w.cov[(at + p) as usize] = COV_CODE;
            p += 1;
        }
    }
    if !ok {
        return Err(verr("x86-64: code bytes differ from the emitter"));
    }
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut k = 0;
    while k < ex.fields.len() && run_ok {
        match check_field(prog, out, prims, w, fi, at, &ex.fields[k]) {
            Ok(_) => {}
            Err(e) => {
                run_ok = false;
                run_err = e;
            }
        }
        k += 1;
    }
    if !run_ok {
        return Err(run_err);
    }
    Ok(n)
}

/// Record the return addresses of the safepoints of a step at `at`.
fn record_sps(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, o: &mut WalkOut, at: u32, sps: &[(u32, u32)]) -> Result<(), CompileError> {
    let mut ok = true;
    let mut k = 0;
    while k < sps.len() {
        let (sp, off) = sps[k];
        let idx = sp as usize;
        if idx >= o.sp_pcs.len() || o.sp_pcs[idx] != u32::MAX {
            ok = false;
        } else {
            o.sp_pcs[idx] = at + off;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("safepoint emitted twice"))
    }
}

fn claim_reloc(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    pos: u32,
    symbol: &str,
    kind: RelocKind,
    addend: i64,
    zero_field: bool,
) -> Result<(), CompileError> {
    let ri = match find_reloc(out, &w.rel, pos) {
        Some(ri) => ri,
        None => return Err(verr("missing relocation")),
    };
    // The linker writes the whole field: the encoder leaves it zero.
    if w.rel.claimed[ri] || !reloc_is(out, ri, symbol, kind, addend, zero_field) {
        return Err(verr("relocation differs from the emitter"));
    }
    w.rel.claimed[ri] = true;
    Ok(())
}

/// Relocation `ri` of `out` is `symbol`/`kind`/`addend` (with a zero field if `zero_field`).
fn reloc_is(out: &CompiledProgram, ri: usize, symbol: &str, kind: RelocKind, addend: i64, zero_field: bool) -> bool {
    if out.relocs[ri].symbol.as_str() != symbol || out.relocs[ri].addend != addend {
        return false;
    }
    if !same_kind(out.relocs[ri].kind, kind) {
        return false;
    }
    if zero_field && rd32(&out.text, out.relocs[ri].offset as usize) != Some(0) {
        return false;
    }
    true
}

fn same_kind(a: RelocKind, b: RelocKind) -> bool {
    a == b
}

fn check_field(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    // One helper per field kind, all with the same arguments (uniform borrows for Aeneas).
    match field {
        Field::Func { .. } => field_func(prog, out, prims, w, fi, at, field),
        Field::Reloc { .. } => field_reloc(prog, out, prims, w, fi, at, field),
        Field::Sym { .. } => field_sym(prog, out, prims, w, fi, at, field),
        Field::Prim { .. } => field_prim(prog, out, prims, w, fi, at, field),
        Field::Stub { .. } => field_stub(prog, out, prims, w, fi, at, field),
        Field::Table { .. } => field_table(prog, out, prims, w, fi, at, field),
    }
}

fn field_func(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    let (pos, func) = match field {
        Field::Func { pos, func } => (*pos, *func),
        _ => (0, u32::MAX),
    };
    let p = at + pos;
    let (thunk, name) = match crate::abi_names::native_thunk::thunk_symbol(func) {
        Some(sym) => (true, sym),
        None => (false, String::new()),
    };
    if thunk {
        return claim_reloc(prog, out, prims, w, p, name.as_str(), RelocKind::X86PcRel32, -4, true);
    }
    let callee = func as usize;
    if callee >= out.funcs.len() {
        return Err(verr("x86-64: call to unknown function"));
    }
    if x86_target(&out.text, p) != Some(out.funcs[callee].text_offset) || find_reloc(out, &w.rel, p).is_some() {
        return Err(verr("x86-64: call target differs"));
    }
    // A direct call's resolved `rel32` is never relocated: its bytes count as code.
    cover(prog, out, prims, w, p, 4, COV_CODE);
    Ok(())
}

fn field_reloc(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    match field {
        Field::Reloc { pos, symbol, kind, addend } => {
            claim_reloc(prog, out, prims, w, at + *pos, symbol.as_str(), *kind, *addend, true)
        }
        _ => Err(verr("x86-64: not a relocation field")),
    }
}

fn field_sym(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    let (pos, sym) = match field {
        Field::Sym { pos, sym } => (*pos, *sym),
        _ => (0, SymRef::XRet),
    };
    let p = at + pos;
    // Only an x-entry is referenced this way (`MakeFun`); lowering never materializes
    // `beamc_xret`, and a literal is a relocation field.
    let t = match sym {
        SymRef::XEntry(g) => {
            let g = g as usize;
            if g < out.funcs.len() && out.funcs[g].xentry != 0 { out.funcs[g].xentry } else { u32::MAX }
        }
        SymRef::XRet => u32::MAX,
        SymRef::Literal(_) => u32::MAX,
    };
    if t == u32::MAX || x86_target(&out.text, p) != Some(t) || find_reloc(out, &w.rel, p).is_some() {
        return Err(verr("x86-64: symbol reference differs"));
    }
    // No relocation patches a resolved `rip` displacement: its bytes count as code.
    cover(prog, out, prims, w, p, 4, COV_CODE);
    Ok(())
}

fn field_prim(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    let (pos, local) = match field {
        Field::Prim { pos, local } => (*pos, *local),
        _ => (0, u32::MAX),
    };
    let id = match rd32(&out.text, (at + pos) as usize) {
        Some(v) => v,
        None => return Err(verr("x86-64: primitive ID past .text")),
    };
    check_prim(prog, out, prims, w, fi, local, id)?;
    // The primitive table patches the ID, no relocation: its bytes count as code.
    cover(prog, out, prims, w, at + pos, 4, COV_CODE);
    Ok(())
}

fn field_stub(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    match field {
        Field::Stub { pos, symbol, addend, .. } => {
            let p = at + *pos;
            let t = match x86_target(&out.text, p) {
                Some(t) => t,
                None => return Err(verr("x86-64: stub target out of range")),
            };
            if find_reloc(out, &w.rel, p).is_some() {
                return Err(verr("x86-64: stub call is relocated"));
            }
            match stub_seen(w, t, symbol.as_str(), *addend) {
                Some(true) => {
                    w.stats[2] += 1;
                    Ok(())
                }
                Some(false) => Err(verr("x86-64: two shared stubs at one address")),
                None => {
                    let mut e = X86Emitter::new();
                    let mut relocs: Vec<super::Relocation> = Vec::new();
                    if !super::native::expected_x64_stub(&mut e, &mut relocs, symbol.as_str(), *addend, prims) {
                        return Err(verr("x86-64: unknown shared stub"));
                    }
                    check_x86_stub(prog, out, prims, w, t, &e.buf, &relocs)?;
                    stub_mark(w, t, symbol.as_str(), *addend);
                    Ok(())
                }
            }
        }
        _ => Err(verr("x86-64: not a stub field")),
    }
}

fn field_table(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, field: &Field) -> Result<(), CompileError> {
    let (pos, base, label) = table_field(field);
    w.pend.tables.push((at + pos, at + base, label, fi as u32));
    Ok(())
}

/// The bytes of a shared stub (cold copy, cold setup, switch helper) at `t`.
fn check_x86_stub(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, t: u32, want: &[u8], relocs: &[super::Relocation]) -> Result<(), CompileError> {
    let text = &out.text;
    let n = want.len();
    if n == 0 {
        return Err(verr("x86-64: unknown shared stub"));
    }
    if t as usize + n > text.len() {
        return Err(verr("x86-64: stub past .text"));
    }
    if !same_masked(text, t as usize, want, relocs) {
        return Err(verr("x86-64: stub bytes differ"));
    }
    cover_stub_code(prog, out, prims, w, t, n as u32, relocs);
    claim_stub_relocs(prog, out, prims, w, t, relocs, true)?;
    w.stats[2] += 1;
    Ok(())
}

/// `text[at..]` equals `want` outside the 4-byte relocated fields of `relocs`.
fn same_masked(text: &[u8], at: usize, want: &[u8], relocs: &[super::Relocation]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < want.len() {
        if !in_reloc_field(relocs, k) && text[at + k] != want[k] {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn in_reloc_field(relocs: &[super::Relocation], k: usize) -> bool {
    let mut masked = false;
    let mut r = 0;
    while r < relocs.len() {
        let o = relocs[r].offset as usize;
        if k >= o && k < o + 4 {
            masked = true;
        }
        r += 1;
    }
    masked
}

/// Claim the relocations of a shared stub at `t` (reached from several sites: each relocation
/// is claimed on every visit, and must equal the emitter's).
fn claim_stub_relocs(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    t: u32,
    relocs: &[super::Relocation],
    zero_field: bool,
) -> Result<(), CompileError> {
    let mut ok = true;
    let mut r = 0;
    while r < relocs.len() {
        let p = t + relocs[r].offset;
        cover(prog, out, prims, w, p, 4, COV_FIELD);
        let ri = match find_reloc(out, &w.rel, p) {
            Some(ri) => ri,
            None => usize::MAX,
        };
        let good = ri != usize::MAX
            && reloc_is(out, ri, relocs[r].symbol.as_str(), relocs[r].kind, relocs[r].addend, zero_field);
        if good {
            w.rel.claimed[ri] = true;
        } else {
            ok = false;
        }
        r += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("stub relocation differs"))
    }
}

fn check_prim(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, local: u32, id: u32) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    if local as usize >= f.prims.len() {
        return Err(verr("primitive descriptor out of range"));
    }
    // The site's id must be the one `PrimTable::patch` writes for this local descriptor.
    match prims.local_id(fi, local) {
        Some(want) => {
            if id != want {
                return Err(verr("primitive ID differs from the table"));
            }
        }
        None => return Err(verr("primitive descriptor out of range")),
    }
    // The emitted table row `id` must serialize the same descriptor.
    let rodata = &out.rodata;
    let base = w.prim_base;
    if id >= w.prim_rows {
        return Err(verr("primitive ID out of range"));
    }
    let row = base + 8 + 16 * id as usize;
    let opcode = rd32(rodata, row);
    let poff = rd32(rodata, row + 4);
    let plen = rd32(rodata, row + 8);
    let mut want = Vec::new();
    let want_op = super::serialize_prim(&f.prims[local as usize], &mut want);
    match (opcode, poff, plen) {
        (Some(o), Some(po), Some(pl)) => {
            let blob = base + 8 + 16 * w.prim_rows as usize + po as usize;
            if o != want_op || pl as usize != want.len() || blob + want.len() > rodata.len() {
                return Err(verr("primitive descriptor differs"));
            }
            let mut same = true;
            let mut k = 0;
            while k < want.len() {
                if rodata[blob + k] != want[k] {
                    same = false;
                }
                k += 1;
            }
            if !same {
                return Err(verr("primitive payload differs"));
            }
            w.stats[3] += 1;
            Ok(())
        }
        _ => Err(verr("primitive table truncated")),
    }
}

/// R1: a local `Jmp`/`Jcc` at `at`, `rel32` or `rel8`. Returns its length.
fn check_x86_branch(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, op: MachOp) -> Result<u32, CompileError> {
    let text = &out.text;
    let a = at as usize;
    if a >= text.len() {
        return Err(verr("x86-64: branch past .text"));
    }
    let (label, is_jcc, cc) = match op {
        MachOp::Jmp { label } => (label, false, 0u8),
        MachOp::Jcc { cond, label } => (label, true, x86::cond_code(cond)),
        _ => (0, false, 0xFF),
    };
    let b0 = text[a];
    let b1 = if a + 1 < text.len() { text[a + 1] } else { 0 };
    let (len, field, width) = if cc == 0xFF {
        (0, 0, 0)
    } else if !is_jcc && b0 == 0xE9 {
        (5, at + 1, 4)
    } else if !is_jcc && b0 == 0xEB {
        (2, at + 1, 1)
    } else if is_jcc && b0 == 0x0F && b1 == 0x80 | cc {
        (6, at + 2, 4)
    } else if is_jcc && b0 == 0x70 | cc {
        (2, at + 1, 1)
    } else {
        (0, 0, 0)
    };
    if len == 0 {
        return Err(verr("x86-64: branch opcode differs"));
    }
    if a + len as usize > text.len() {
        return Err(verr("x86-64: branch past .text"));
    }
    // A local branch's displacement is resolved here, never relocated: all its bytes are code.
    cover(prog, out, prims, w, at, field - at, COV_CODE);
    cover(prog, out, prims, w, field, width, COV_CODE);
    if width == 1 {
        w.stats[1] += 1;
    }
    w.pend.branches.push((field, label, fi as u32, width as u8));
    Ok(len)
}

/// Position of the walk inside one function.
struct Cursor {
    /// Next byte of the function body.
    cur: u32,
    /// Next byte inside the current outlined stub.
    stub: u32,
    in_call_stub: bool,
    /// First op not yet covered by a step.
    next_op: usize,
    label_base: usize,
}

fn walk_function(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    o: &mut WalkOut,
    fi: usize,
    steps: &[Step],
    label_base: usize,
    pre: &[Option<Expect>],
) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    let start = out.funcs[fi].text_offset;
    let end = match start.checked_add(out.funcs[fi].text_len) {
        Some(e) => e,
        None => return Err(verr("x86-64: function code outside .text")),
    };
    if end as usize > out.text.len() {
        return Err(verr("x86-64: function code outside .text"));
    }
    if pre.len() != steps.len() {
        return Err(verr("x86-64: expectations do not match the steps"));
    }
    let mut c = Cursor { cur: start, stub: 0, in_call_stub: false, next_op: 0, label_base };
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut k = 0;
    while k < steps.len() && run_ok {
        let step = steps[k];
        match x86_step(prog, out, prims, w, o, fi, &step, &mut c, &pre[k]) {
            Ok(_) => {}
            Err(e) => {
                run_ok = false;
                run_err = e;
            }
        }
        k += 1;
    }
    if !run_ok {
        return Err(run_err);
    }
    if c.in_call_stub {
        check_ret(prog, out, prims, w, c.stub)?;
    }
    if c.next_op != f.ops.len() || c.cur != end {
        return Err(verr("x86-64: function bytes not fully explained"));
    }
    Ok(())
}

/// Place the outlined site of step `s` (R2/R3), if any. Returns whether the step is outlined.
fn x86_place(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, s: &Step, c: &mut Cursor) -> Result<bool, CompileError> {
    if s.out == OUT_CALL_FIRST || s.out == OUT_TAIL_FIRST {
        if c.in_call_stub {
            check_ret(prog, out, prims, w, c.stub)?;
        }
        let opc = if s.out == OUT_CALL_FIRST { 0xE8 } else { 0xE9 };
        if c.cur as usize + 5 > out.text.len() || out.text[c.cur as usize] != opc {
            return Err(verr("x86-64: outlined site opcode differs"));
        }
        c.stub = match x86_target(&out.text, c.cur + 1) {
            Some(t) => t,
            None => return Err(verr("x86-64: outlined site out of range")),
        };
        if find_reloc(out, &w.rel, c.cur + 1).is_some() {
            return Err(verr("x86-64: outlined site is relocated"));
        }
        cover(prog, out, prims, w, c.cur, 1, COV_CODE);
        cover(prog, out, prims, w, c.cur + 1, 4, COV_FIELD);
        c.cur += 5;
        c.in_call_stub = s.out == OUT_CALL_FIRST;
        w.stats[4] += 1;
    } else if s.out == OUT_NONE && c.in_call_stub {
        check_ret(prog, out, prims, w, c.stub)?;
        c.in_call_stub = false;
    } else if (s.out == OUT_CALL_NEXT && !c.in_call_stub) || s.out > OUT_TAIL_NEXT {
        return Err(verr("x86-64: outlined continuation without a site"));
    }
    Ok(s.out != OUT_NONE)
}

/// Bind the label opening step `s` at `at`.
fn bind_label(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, o: &mut WalkOut, f: &PhysMachFunction, s: &Step, c: &Cursor, at: u32, outlined: bool) -> Result<(), CompileError> {
    let l = op_label(&f.ops[s.first as usize]);
    if l == u32::MAX {
        return Ok(());
    }
    if (l as usize) >= f.num_labels as usize || o.labels[c.label_base + l as usize] != u32::MAX || outlined {
        return Err(verr("label bound twice or outlined"));
    }
    o.labels[c.label_base + l as usize] = at;
    Ok(())
}

fn x86_step(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    o: &mut WalkOut,
    fi: usize,
    s: &Step,
    c: &mut Cursor,
    ex: &Option<Expect>,
) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    if s.first as usize != c.next_op || s.first as usize >= f.ops.len() {
        return Err(verr("x86-64: steps do not cover the ops in order"));
    }
    c.next_op += s.count as usize;
    let outlined = x86_place(prog, out, prims, w, s, c)?;
    let stub_at = c.stub;
    let cur_at = c.cur;
    let at = sel_u32(outlined, stub_at, cur_at);
    bind_label(prog, out, prims, o, f, s, c, at, outlined)?;
    o.step_at.push((fi as u32, s.first, at));
    let cost = reds_cost(f, s, crate::mach::X86_REGS.reds);
    if cost != 0 {
        o.reds.push((at, cost));
    }
    let is_branch = (s.kind == STEP_OP) & op_is_branch(&f.ops[s.first as usize]);
    let len = match ex {
        None => {
            if !is_branch {
                return Err(verr("x86-64: step without expectation"));
            }
            x86_branch_len(prog, out, prims, w, fi, s, at, outlined)?
        }
        Some(e) => {
            if is_branch {
                return Err(verr("x86-64: branch step with expectation"));
            }
            let n = x86_straight_len(prog, out, prims, w, fi, s, at, outlined, e)?;
            record_sps(prog, out, prims, o, at, &e.sps)?;
            n
        }
    };
    let new_stub = sel_u32(outlined, stub_at + len, stub_at);
    let new_cur = sel_u32(outlined, cur_at, cur_at + len);
    c.stub = new_stub;
    c.cur = new_cur;
    w.stats[0] += 1;
    Ok(())
}

fn x86_branch_len(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    fi: usize,
    s: &Step,
    at: u32,
    outlined: bool,
) -> Result<u32, CompileError> {
    if outlined {
        return Err(verr("x86-64: outlined branch"));
    }
    if s.count != 1 {
        return Err(verr("x86-64: branch step with more than one op"));
    }
    w.stats[STAT_RULE] += 1;
    let op = prog.functions[fi].ops[s.first as usize].clone();
    check_x86_branch(prog, out, prims, w, fi, at, op)
}

fn x86_straight_len(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    fi: usize,
    s: &Step,
    at: u32,
    outlined: bool,
    ex: &Expect,
) -> Result<u32, CompileError> {
    let r = x86_rule_of(s, ex);
    w.stats[STAT_RULE + r] += 1;
    if outlined {
        w.stats[STAT_RULE + 15] += 1;
    }
    check_bytes(prog, out, prims, w, fi, at, ex)
}

fn check_ret(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, at: u32) -> Result<(), CompileError> {
    if (at as usize) < out.text.len() && out.text[at as usize] == 0xC3 {
        cover(prog, out, prims, w, at, 1, COV_CODE);
        Ok(())
    } else {
        Err(verr("x86-64: outlined call stub without ret"))
    }
}

fn find_symbol(out: &CompiledProgram, name: &str) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < out.symbols.len() && found.is_none() {
        if out.symbols[i].name == name {
            found = Some(i);
        }
        i += 1;
    }
    found
}

/// Check the encoder output `out` against `prog` (fail-closed). Returns walk statistics:
/// `[steps, rel8 branches, shared stubs, primitive IDs, outlined sites, 0, 0, 0]`.
pub fn verify_encoded(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<[u64; STATS], CompileError> {
    match verify_encoded_coverage(prog, out, w) {
        Ok((stats, _)) => Ok(stats),
        Err(e) => Err(e),
    }
}

/// `verify_encoded` plus the per-byte coverage of `.text` (0: not checked, 1: compared
/// exactly, 2: a field checked against the layout or relocations).
pub fn verify_encoded_coverage(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<([u64; STATS], Vec<u8>), CompileError> {
    let mut pre: Vec<PreparedFunc> = Vec::with_capacity(prog.functions.len());
    let mut fi = 0;
    while fi < prog.functions.len() {
        pre.push(prepare_function(prog, w, out.target, fi)?);
        fi += 1;
    }
    verify_prepared(prog, out, w, &pre)
}

/// `verify_encoded`, returning the reduction-check sites of the validated layout
/// (`REDS-SITE`): `(address, cost)` sorted by address. The sites part of
/// `verify_encoded_layout`.
pub fn verify_encoded_sites(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<Vec<(u32, u32)>, CompileError> {
    match verify_encoded_layout(prog, out, w) {
        Ok((reds, _, _)) => Ok(reds),
        Err(e) => Err(e),
    }
}

/// `verify_encoded`, returning what the validated layout hands out: the reduction-check sites
/// (`reds_sites`), the address of every witness step (`step_addrs`, per function, per step:
/// where the step's own bytes are, in the function body or in the stub of an outlined step; an
/// outlined step lives in a stub shared by its callers, so every caller's step gets the same
/// address inside that stub) and the return address of every safepoint (`safepoint_rets`).
#[allow(clippy::vec_init_then_push)]
#[allow(clippy::type_complexity)]
pub fn verify_encoded_layout(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<(Vec<(u32, u32)>, Vec<Vec<u32>>, Vec<Vec<(u32, bool)>>), CompileError> {
    let mut pre: Vec<PreparedFunc> = Vec::with_capacity(prog.functions.len());
    let mut fi = 0;
    while fi < prog.functions.len() {
        pre.push(prepare_function(prog, w, out.target, fi)?);
        fi += 1;
    }
    let chunk = walk_chunk(prog, out, w, &pre, 0, prog.functions.len())?;
    let mut chunks = Vec::with_capacity(1);
    chunks.push(chunk);
    match finish_walk_sites(prog, out, w, chunks) {
        Ok((_, _, reds, steps, rets)) => Ok((reds, steps, rets)),
        Err(e) => Err(e),
    }
}

/// `verify_encoded_layout` for the certified build (`compile_program_with` in
/// `build_mode::CERTIFIED_BUILD`, whose encoder is `encode_program_witness_plain`): fails closed
/// unless every step of the witness is one of the certified rules (per-op `STEP_OP`, `STEP_PRIM`,
/// `STEP_RT`, `STEP_GROW_CALL`; no jump table, `select_and_validate_mode` emits none) over
/// exactly one Mach op, none is outlined, none has AArch64 frame-move outlining on, a `Label`'s, `Jmp`'s or
/// `Jcc`'s step is a `STEP_OP`, a `PrimDesc`'s a `STEP_PRIM`, a `CallRt`'s a `STEP_RT` and a `GrowStack`'s a `STEP_GROW_CALL` (`op_kind_ok`). The theorems about the certified build need
/// only those rules.
#[allow(clippy::type_complexity)]
pub fn verify_encoded_layout_certified(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<(Vec<(u32, u32)>, Vec<Vec<u32>>, Vec<Vec<(u32, bool)>>), CompileError> {
    let mut ok = true;
    let mut fi = 0;
    while fi < w.steps.len() {
        let mut k = 0;
        while k < w.steps[fi].len() {
            let s = &w.steps[fi][k];
            ok &= certified_kind(s.kind)
                & (s.count == 1)
                & (s.out == OUT_NONE)
                & ((s.aux & 1) == 0)
                & op_kind_ok(prog, fi, s);
            k += 1;
        }
        fi += 1;
    }
    if !ok {
        return Err(verr("certified build: a step outside the certified rules"));
    }
    if !xentries_certified(out) {
        return Err(verr("certified build: a function without an x-entry, or two at one offset"));
    }
    if !func_ids_unreserved(prog.functions.len()) {
        return Err(verr("certified build: a function id in the reserved native-thunk range"));
    }
    if !exports_certified(prog) {
        return Err(verr("certified build: an export key twice, or an export of another arity or function"));
    }
    if !runtime_relocs_modeled(out) {
        return Err(verr("certified build: a runtime relocation outside the machine model's rows, or relocation windows out of order or overlapping"));
    }
    verify_encoded_layout(prog, out, w)
}

/// The relocations are in offset order and no two patch windows overlap: each one's window
/// `[offset, offset + width)` ends at or before the next one's offset. A general property of an
/// object file (a linker patches each byte at most once); the certified build's encoder emits its
/// relocations in text order. Lean: `RelocsDisjoint` (two relocations whose windows meet are the
/// same one), which the literal `lea`'s zone (`X86DataLeaZone`) reads.
pub fn relocs_disjoint(out: &CompiledProgram) -> bool {
    let mut ok = true;
    let mut i = 1;
    while i < out.relocs.len() {
        let end = out.relocs[i - 1].offset as u64 + reloc_width(out, i - 1) as u64;
        if end > out.relocs[i].offset as u64 {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// `name` is the symbol of a certified runtime callee: a thunk whose row in the runtime-entry
/// table (`mach_verify::linear::table::RT_ENTRIES`, mirrored by `MachEv.entryOf`) is admitted.
/// Today that is `Yield`, `GcAlloc`, `Raise`, `CallBifDirect`, `ApplyMfaPacked`, `GrowStack`, `MakeFun`, `Prim`, `ApplyMfa`,
/// `BifCmp`, `BifAdd`, `BifSub` and `Send`: the
/// rows the certified row templates call (`mach_verify::cert`: the reduction check, `raise_row`,
/// `tail_bif_direct_row`, `tail_mfa_row`, the prologue's stack check and its `cold_grow`),
/// and eight only the cut route accepts, `GcAlloc`, the slow path of the inline heap check,
/// `MakeFun`, a closure's cell, `Prim`, the primitive thunk (which primitive is `segprod`'s check, not
/// this one's), `ApplyMfa`, a dynamic tail call, `BifCmp`, the term comparison, `BifAdd` / `BifSub`, term `+` / `-`,
/// and `Send`, `!`
/// (`certcheck_mach::check_program_cut`;
/// the strict checker's certificate has no row for any of them, so a strict build never gets here with one). `GrowStack` is admitted
/// since `STACK-EXIT` closed: on stack exhaustion beamrt ends the process with `system_limit` while
/// the instance runs on, which THUNK-RETURN's grow clause states (`envEndAt .stackExhausted` only where
/// `MachEv.StackExit` holds, `LimitOk` at the call). The symbol of
/// each is the encoder's (`NativeThunk::func_symbol`), the one source of the names.
/// `ApplyFun` (R-RT-ApplyFun, a closure's call) stays unadmitted until its row is complete
/// (APPLY-VIA-CALLFUN-MACH): the FunT switch admits `call_fun` / `call_fun2` at the lift, and this
/// gate refuses every object that relocates against it (lead 12-17 04:46).
fn certified_rt_symbol(name: &str) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < crate::mach_verify::linear::table::RT_ENTRIES.len() {
        let e = crate::mach_verify::linear::table::RT_ENTRIES[i];
        if e.admitted {
            if let Some(symbol) = crate::abi_names::native_thunk::NativeThunk::func_symbol(e.key.func_id()) {
                found |= symbol == name;
            }
        }
        i += 1;
    }
    found
}

/// `name` is defined by the compiled program itself.
fn defined_symbol(out: &CompiledProgram, name: &str) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < out.symbols.len() {
        if out.symbols[j].name.as_str() == name {
            found = true;
        }
        j += 1;
    }
    found
}

/// Every relocation of `relocs` names a symbol of the program or a certified runtime callee.
fn relocs_modeled(out: &CompiledProgram, relocs: &[super::Relocation]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < relocs.len() {
        let name = relocs[k].symbol.as_str();
        if !defined_symbol(out, name) && !certified_rt_symbol(name) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// **The certified image relocates only against modelled runtime callees** (a general
/// invariant of the certified build): every `.text` and `.data.rel.ro` relocation names a symbol
/// the program defines or one of the admitted runtime-entry rows (`certified_rt_symbol`), and no symbol the program defines carries
/// a native thunk's name (`defines_thunk_name`). The machine model's trusted thunk-return
/// clause quantifies over the object's runtime relocations; a callee without a row would make it
/// unsatisfiable. And the `.text` relocations' patch windows are in offset order and disjoint
/// (`relocs_disjoint`): the machine model patches each byte at most once.
pub(crate) fn runtime_relocs_modeled(out: &CompiledProgram) -> bool {
    relocs_modeled(out, &out.relocs) & relocs_modeled(out, &out.relro_relocs) & !defines_thunk_name(out)
        & relocs_disjoint(out)
}

/// `name` is the symbol of some native runtime thunk (`NativeThunk::func_symbol` of a reserved id,
/// certified or not).
fn thunk_name(name: &str) -> bool {
    let mut found = false;
    let mut id = crate::abi_names::native_thunk::NativeThunk::FIRST_FUNC_ID;
    let mut more = true;
    while more {
        if let Some(symbol) = crate::abi_names::native_thunk::NativeThunk::func_symbol(id) {
            found |= symbol == name;
        }
        if id == u32::MAX {
            more = false;
        } else {
            id += 1;
        }
    }
    found
}

/// Some symbol the program defines carries a native thunk's name. The certified build refuses
/// it: a relocation against such a name would resolve to the program's own code, not the runtime,
/// so the runtime-callee reading of a relocation (`certified_rt_symbol`) needs the names apart.
fn defines_thunk_name(out: &CompiledProgram) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < out.symbols.len() {
        if thunk_name(out.symbols[i].name.as_str()) {
            found = true;
        }
        i += 1;
    }
    found
}

/// The export table and the functions agree: every function's id is its index, every export
/// names an existing function whose parameter count is the export's arity, and no
/// `(module, function, arity)` is exported twice.
fn exports_certified(prog: &PhysMachProgram) -> bool {
    let nf = prog.functions.len();
    let mut ok = true;
    let mut g = 0;
    while g < nf {
        if prog.functions[g].id.0 as usize != g {
            ok = false;
        }
        g += 1;
    }
    let n = prog.exports.len();
    let mut i = 0;
    while i < n {
        let (m, f, ar, fid) = prog.exports[i];
        let k = fid.0 as usize;
        if k < nf {
            if prog.functions[k].nparams != ar {
                ok = false;
            }
        } else {
            ok = false;
        }
        let mut j = i + 1;
        while j < n {
            let (m2, f2, a2, _) = prog.exports[j];
            if m2 == m && f2 == f && a2 == ar {
                ok = false;
            }
            j += 1;
        }
        i += 1;
    }
    ok
}

/// The `n` function ids `0..n` all lie below the reserved native-thunk ids.
fn func_ids_unreserved(n: usize) -> bool {
    if n == 0 {
        return true;
    }
    if n > u32::MAX as usize {
        return false;
    }
    if crate::abi_names::native_thunk::NativeThunk::is_reserved((n - 1) as u32) {
        false
    } else {
        true
    }
}

/// Every function has an x-entry (the certified encoder gives each one, `needed_xentries =
/// None`), inside `.text`, and no two functions' x-entries start at the same offset.
fn xentries_certified(out: &CompiledProgram) -> bool {
    let mut seen = Vec::new();
    seen.resize(out.text.len(), false);
    let mut ok = true;
    let mut g = 0;
    while g < out.funcs.len() {
        let o = out.funcs[g].xentry as usize;
        if o != 0 && o < seen.len() {
            if seen[o] {
                ok = false;
            }
            seen[o] = true;
        } else {
            ok = false;
        }
        g += 1;
    }
    ok
}

/// A certified step's kind matches its first op: a `Label`, `Jmp` or `Jcc` is a `STEP_OP` step, a
/// `PrimDesc` a `STEP_PRIM` step, a `CallRt` a `STEP_RT` step and a `GrowStack` a `STEP_GROW_CALL`
/// step (no other op has a fixed kind here). A step whose function or op is out of
/// range is left to `verify_encoded_layout`, which rejects it.
fn op_kind_ok(prog: &PhysMachProgram, fi: usize, s: &Step) -> bool {
    if fi < prog.functions.len() && (s.first as usize) < prog.functions[fi].ops.len() {
        match &prog.functions[fi].ops[s.first as usize] {
            MachOp::Label(_) => s.kind == STEP_OP,
            MachOp::PrimDesc { .. } => s.kind == STEP_PRIM,
            MachOp::CallRt { .. } => s.kind == STEP_RT,
            MachOp::Jmp { .. } | MachOp::Jcc { .. } => s.kind == STEP_OP,
            MachOp::GrowStack { .. } => s.kind == STEP_GROW_CALL,
            _ => true,
        }
    } else {
        true
    }
}

/// The step kinds the certified build's encoding uses.
fn certified_kind(k: u8) -> bool {
    (k == STEP_OP) | (k == STEP_PRIM) | (k == STEP_RT) | (k == STEP_GROW_CALL)
}

/// `verify_encoded`, returning only each function's safepoint return addresses (the addresses
/// of `safepoint_rets`). Not on the compile path; for proofs about one compiled program
/// (`proofs/BeamcProofs/F0`).
#[doc(hidden)]
pub fn verify_encoded_safepoints(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<Vec<Vec<u32>>, CompileError> {
    match verify_encoded_layout(prog, out, w) {
        Ok((_, _, rets)) => Ok(pcs_of(&rets)),
        Err(e) => Err(e),
    }
}

/// The return addresses of `safepoint_rets`, per function.
fn pcs_of(rets: &[Vec<(u32, bool)>]) -> Vec<Vec<u32>> {
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(rets.len());
    let mut fi = 0;
    while fi < rets.len() {
        let mut row: Vec<u32> = Vec::with_capacity(rets[fi].len());
        let mut k = 0;
        while k < rets[fi].len() {
            row.push(rets[fi][k].0);
            k += 1;
        }
        out.push(row);
        fi += 1;
    }
    out
}

/// The reduction-check sites as the walk visits them, in walk order and before `sort_sites`
/// merges them: one row per walked step that starts a reduction check (`reds_site_cost`), so an
/// outlined step walked from several callers appears once per caller. For tests that relate the
/// merged `reds_sites` to the Mach program's checks.
#[allow(clippy::vec_init_then_push)]
pub fn verify_encoded_site_visits(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
) -> Result<Vec<(u32, u32)>, CompileError> {
    let mut pre: Vec<PreparedFunc> = Vec::with_capacity(prog.functions.len());
    let mut fi = 0;
    while fi < prog.functions.len() {
        pre.push(prepare_function(prog, w, out.target, fi)?);
        fi += 1;
    }
    let chunk = walk_chunk(prog, out, w, &pre, 0, prog.functions.len())?;
    Ok(chunk.o.reds)
}

/// The walk's reduction-check sites by address, one row per address: an outlined step shared by
/// several call sites is walked once per caller at the same stub address, so the same
/// `(address, cost)` is recorded more than once. Two costs at one address are an error.
fn sort_sites(v: &[(u32, u32)]) -> Result<Vec<(u32, u32)>, CompileError> {
    let mut keys: Vec<u64> = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        keys.push(u64::from(v[i].0));
        i += 1;
    }
    let order = meta::sort_idx(&keys);
    let mut out: Vec<(u32, u32)> = Vec::with_capacity(v.len());
    i = 0;
    while i < order.len() {
        let site = v[order[i] as usize];
        let n = out.len();
        if n == 0 || out[n - 1].0 != site.0 {
            out.push(site);
        } else if out[n - 1].1 != site.1 {
            return Err(verr("reduction-check site with two costs"));
        }
        i += 1;
    }
    Ok(out)
}

/// The cost of a reduction check starting at step `s` of `f` (`reds_left -= cost` on the
/// pinned reductions register, then `jle` to the yield path), or 0.
fn reds_cost(f: &PhysMachFunction, s: &Step, reds: u8) -> u32 {
    reds_site_cost(&f.ops, s.first as usize, reds)
}
/// REDS-SITE: the cost of the reduction check `reds -= cost; jle yield` that starts at op `k`
/// (`AluRI Sub reds, cost > 0` followed by `Jcc Le`), `0` when op `k` starts none. The one
/// definition of a reduction-check site: `verify_encoded` records a site exactly where this is
/// non-zero (`reds_sites`), and no encoder rewrite applies to an op where it is non-zero, so every
/// site keeps the plain `sub` / `jle` shape the Lean reduction models read (`X86Reduction`).
pub(in crate::encode) fn reds_site_cost(ops: &[MachOp], k: usize, reds: u8) -> u32 {
    if k + 1 >= ops.len() {
        return 0;
    }
    match (&ops[k], &ops[k + 1]) {
        (MachOp::AluRI { op: crate::mach::AluOp::Sub, dst, imm }, MachOp::Jcc { cond: crate::mach::Cond::Le, .. }) => {
            if *dst == reds && *imm > 0 {
                *imm as u32
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// Re-emitted expectations of one function (see `prepare_function`).
pub struct PreparedFunc {
    x86: Vec<Option<Expect>>,
    a64: Vec<Option<a64::Expect>>,
}

/// The per-function part of `verify_encoded`: re-emit every step of function `fi` (and the
/// shared stubs it calls) from the Mach program. Independent of the final layout, so a driver
/// can run it for all functions in parallel and pass the results to `verify_prepared`.
pub fn prepare_function(
    prog: &PhysMachProgram,
    w: &super::EncodeWitness,
    target: crate::Target,
    fi: usize,
) -> Result<PreparedFunc, CompileError> {
    if fi >= prog.functions.len() || fi >= w.steps.len() {
        return Err(verr("function index out of range"));
    }
    match target {
        crate::Target::LinuxX86_64 => match prepare_x86(prog, &w.prims, fi, &w.steps[fi]) {
            Ok(v) => Ok(PreparedFunc { x86: v, a64: Vec::new() }),
            Err(e) => Err(e),
        },
        _ => match a64::prepare(prog, &w.prims, fi, &w.steps[fi]) {
            Ok(v) => Ok(PreparedFunc { x86: Vec::new(), a64: v }),
            Err(e) => Err(e),
        },
    }
}

/// `verify_encoded` with the per-function expectations computed by `prepare_function`
/// (one per function, in order).
#[allow(clippy::vec_init_then_push)]
pub fn verify_prepared(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    w: &super::EncodeWitness,
    pre: &[PreparedFunc],
) -> Result<([u64; STATS], Vec<u8>), CompileError> {
    let n = prog.functions.len();
    let chunk = walk_chunk(prog, out, w, pre, 0, n)?;
    let mut chunks = Vec::with_capacity(1);
    chunks.push(chunk);
    finish_walk(prog, out, w, chunks)
}

/// Label and safepoint index bases of every function (`n + 1` entries each).
fn walk_bases_of(prog: &PhysMachProgram) -> (Vec<usize>, Vec<usize>) {
    let n = prog.functions.len();
    let mut label_bases = Vec::with_capacity(n + 1);
    let mut sp_bases = Vec::with_capacity(n + 1);
    let mut nl = 0usize;
    let mut ns = 0usize;
    let mut fi = 0;
    while fi < n {
        label_bases.push(nl);
        sp_bases.push(ns);
        nl += prog.functions[fi].num_labels as usize;
        ns += prog.functions[fi].safepoints.len();
        fi += 1;
    }
    label_bases.push(nl);
    sp_bases.push(ns);
    (label_bases, sp_bases)
}

/// The walk of functions `lo..hi` (see `walk_chunk`).
pub struct WalkChunk {
    w: Walk,
    o: WalkOut,
    lo: usize,
    hi: usize,
    /// Safepoint return addresses of functions `lo..hi`, from `sp_bases[lo]`.
    sp: Vec<u32>,
    /// The entry stubs of functions `lo..hi`.
    entries: Entries,
}

/// Walk functions `lo..hi` of the final `.text`. A walk only reads the program and the final
/// output, so a driver can walk disjoint ranges in parallel and pass them to `finish_walk`.
pub fn walk_chunk(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    wit: &super::EncodeWitness,
    pre: &[PreparedFunc],
    lo: usize,
    hi: usize,
) -> Result<WalkChunk, CompileError> {
    let n = prog.functions.len();
    let steps = &wit.steps;
    let prims = &wit.prims;
    let is_a64 = out.target != crate::Target::LinuxX86_64;
    if steps.len() != n || out.funcs.len() != n || pre.len() != n || lo > hi || hi > n {
        return Err(verr("one witness per function expected"));
    }
    let (label_bases, sp_bases) = walk_bases_of(prog);
    let mut fi = lo;
    let (xret, prim_base, prim_rows) = walk_bases(out)?;
    let mut cov = Vec::new();
    cov.resize(out.text.len(), 0u8);
    let mut labels = Vec::new();
    labels.resize(label_bases[n], u32::MAX);
    let mut sp_pcs = Vec::new();
    sp_pcs.resize(sp_bases[n], u32::MAX);
    let mut o = WalkOut { labels, sp_pcs: Vec::new(), reds: Vec::new(), step_at: Vec::new() };
    let mut w = Walk {
        rel: sort_relocs(out),
        cov,
        pend: Pending { branches: Vec::new(), tables: Vec::new() },
        xret,
        prim_rows,
        prim_base,
        tails: Vec::new(),
        stub_at: Vec::new(),
        stub_keys: Vec::new(),
        stats: [0; STATS],
    };
    w.stub_at.resize(64, (0, 0));
    let mut run_ok = true;
    let mut run_err = verr("");
    while fi < hi && run_ok {
        match walk_one(prog, out, prims, &mut w, &mut o, fi, steps, label_bases[fi], sp_bases[fi], &mut sp_pcs, is_a64, &pre[fi]) {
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
    let mut sp = Vec::with_capacity(sp_bases[hi] - sp_bases[lo]);
    let mut k = sp_bases[lo];
    while k < sp_bases[hi] {
        sp.push(sp_pcs[k]);
        k += 1;
    }
    let entries = if is_a64 {
        a64::check_entries(prog, out, prims, &mut w, lo, hi)?
    } else {
        check_x86_entries(prog, out, prims, &mut w, lo, hi)?
    };
    w.stub_at = Vec::new();
    w.stub_keys = Vec::new();
    Ok(WalkChunk { w, o, lo, hi, sp, entries })
}

/// Merge the walks of disjoint function ranges covering every function exactly once (in any
/// order), then run the cross-function checks: branches and tables, relocations, entry
/// stubs, metadata and literals.
pub fn finish_walk(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    wit: &super::EncodeWitness,
    chunks: Vec<WalkChunk>,
) -> Result<([u64; STATS], Vec<u8>), CompileError> {
    match finish_walk_sites(prog, out, wit, chunks) {
        Ok((stats, cov, _, _, _)) => Ok((stats, cov)),
        Err(e) => Err(e),
    }
}

/// A checked walk: statistics, per-byte coverage, the reduction-check sites, the address of
/// every step (`step_addrs`) and the return address of every safepoint (`safepoint_rets`).
pub type Checked = ([u64; STATS], Vec<u8>, Vec<(u32, u32)>, Vec<Vec<u32>>, Vec<Vec<(u32, bool)>>);

/// `finish_walk`, also returning the reduction-check sites of the validated layout
/// (`REDS-SITE`): `(address, cost)` of every `reds_left -= cost` op followed by its
/// `jle yield` branch, sorted by address.
pub fn finish_walk_sites(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    wit: &super::EncodeWitness,
    chunks: Vec<WalkChunk>,
) -> Result<Checked, CompileError> {
    let n = prog.functions.len();
    let prims = &wit.prims;
    let is_a64 = out.target != crate::Target::LinuxX86_64;
    let (label_bases, sp_bases) = walk_bases_of(prog);
    let mut sp_pcs = Vec::new();
    sp_pcs.resize(sp_bases[n], u32::MAX);
    let mut seen = Vec::new();
    seen.resize(n, false);
    let mut master: Option<Walk> = None;
    let mut mout = empty_out();
    let mut entries = Entries { wrappers: Vec::new(), xentries: Vec::new(), xret: (0, 0) };
    let mut ok = true;
    let mut chunks = chunks;
    let mut ci = 0;
    while ci < chunks.len() {
        let cw = core::mem::replace(&mut chunks[ci].w, empty_walk());
        let co = core::mem::replace(&mut chunks[ci].o, empty_out());
        let (m, o) = absorb_chunk(&chunks[ci], cw, master, ok, &mut seen, &mut sp_pcs, &sp_bases, &mut entries);
        mout = merge_out(mout, co);
        master = m;
        ok = o;
        ci += 1;
    }
    let mut fi = 0;
    while fi < n {
        ok = ok & seen[fi];
        fi += 1;
    }
    let mut w = match master {
        Some(m) => m,
        None => return Err(verr("no walk")),
    };
    if !ok {
        return Err(verr("walk chunks do not cover the program exactly once"));
    }
    check_branches(prog, out, prims, &w, &mout.labels, &label_bases)?;
    check_tables(prog, out, prims, &w, &mout.labels, &label_bases)?;
    // `beamc_xret` is covered before the relocation check, so no relocation patches its bytes.
    entries.xret = check_xret(prog, out, prims, &mut w, is_a64)?;
    check_reloc_cover(prog, out, prims, &w)?;
    check_tails(prog, out, prims, &w)?;
    meta::check(prog, out, &sp_pcs, &sp_bases, &entries)?;
    lits::check(prog, out)?;
    let reds = sort_sites(&mout.reds)?;
    let step_addrs = steps_by_function(&mout.step_at, &wit.steps)?;
    let rets = meta::safepoint_rows(prog, out, &sp_pcs, &sp_bases)?;
    Ok((w.stats, w.cov, reds, step_addrs, rets))
}

/// The walk's step placements as one address per witness step, per function (`step_addrs`):
/// every step of `steps` placed exactly once, nothing else placed.
///
/// Fails closed unless the function index of every key fits its 32 bits (`steps` and `at` hold
/// at most `u32::MAX` entries, so neither `fi as u32` nor `sort_idx`'s `u32` indices wrap) and
/// the expected keys are strictly increasing (within a function, every step's first op after the
/// one before), so a placement names exactly one step.
fn steps_by_function(at: &[(u32, u32, u32)], steps: &[Vec<Step>]) -> Result<Vec<Vec<u32>>, CompileError> {
    if steps.len() > u32::MAX as usize || at.len() > u32::MAX as usize {
        return Err(verr("too many functions or steps for step keys"));
    }
    let mut keys: Vec<u64> = Vec::with_capacity(at.len());
    let mut i = 0;
    while i < at.len() {
        keys.push((u64::from(at[i].0) << 32) | u64::from(at[i].1));
        i += 1;
    }
    let order = meta::sort_idx(&keys);
    let expected = step_keys(steps);
    if expected.len() != order.len() {
        return Err(verr("step placements do not match the steps"));
    }
    let mut increasing = true;
    let mut k = 1;
    while k < expected.len() {
        increasing = increasing & (expected[k - 1] < expected[k]);
        k += 1;
    }
    if !increasing {
        return Err(verr("step keys not strictly increasing"));
    }
    let mut ok = true;
    let mut flat: Vec<u32> = Vec::with_capacity(order.len());
    let mut j = 0;
    while j < order.len() {
        let e = at[order[j] as usize];
        if keys[order[j] as usize] != expected[j] {
            ok = false;
        }
        flat.push(e.2);
        j += 1;
    }
    if !ok {
        return Err(verr("step placements do not match the steps"));
    }
    Ok(split_rows(&flat, steps))
}

/// `(function << 32) | first op` of every step, in function then step order.
fn step_keys(steps: &[Vec<Step>]) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut fi = 0;
    while fi < steps.len() {
        let mut k = 0;
        while k < steps[fi].len() {
            out.push(((fi as u64) << 32) | u64::from(steps[fi][k].first));
            k += 1;
        }
        fi += 1;
    }
    out
}

/// `flat` (one value per step, in function then step order) cut into one row per function.
fn split_rows(flat: &[u32], steps: &[Vec<Step>]) -> Vec<Vec<u32>> {
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(steps.len());
    let mut j = 0;
    let mut fi = 0;
    while fi < steps.len() {
        let mut row: Vec<u32> = Vec::with_capacity(steps[fi].len());
        let mut k = 0;
        while k < steps[fi].len() {
            row.push(flat[j]);
            j += 1;
            k += 1;
        }
        out.push(row);
        fi += 1;
    }
    out
}

fn mark_range(seen: &mut [bool], lo: usize, hi: usize) -> bool {
    let mut ok = lo <= hi && hi <= seen.len();
    let mut i = lo;
    while i < hi && ok {
        ok = !seen[i];
        seen[i] = true;
        i += 1;
    }
    ok
}

/// Fold one walk chunk (its walk `cw` taken out) into the merged walk: its entries, its range
/// of functions (each covered once) and its safepoint addresses.
#[allow(clippy::too_many_arguments)]
fn absorb_chunk(
    c: &WalkChunk,
    cw: Walk,
    master: Option<Walk>,
    ok: bool,
    seen: &mut [bool],
    sp_pcs: &mut [u32],
    sp_bases: &[usize],
    entries: &mut Entries,
) -> (Option<Walk>, bool) {
    entries.wrappers.extend_from_slice(&c.entries.wrappers);
    entries.xentries.extend_from_slice(&c.entries.xentries);
    if !ok {
        return (master, false);
    }
    if !(mark_range(seen, c.lo, c.hi) & (c.sp.len() == sp_bases[c.hi] - sp_bases[c.lo])) {
        return (master, false);
    }
    let mut k = 0;
    while k < c.sp.len() {
        sp_pcs[sp_bases[c.lo] + k] = c.sp[k];
        k += 1;
    }
    match master {
        None => (Some(cw), true),
        Some(m) => (Some(merge_walk(m, cw)), true),
    }
}

/// A walk with nothing recorded (a placeholder left behind when a chunk's walk is taken).
fn empty_walk() -> Walk {
    Walk {
        rel: RelocIndex { order: Vec::new(), claimed: Vec::new(), starts: Vec::new() },
        cov: Vec::new(),
        pend: Pending { branches: Vec::new(), tables: Vec::new() },
        xret: 0,
        prim_rows: 0,
        prim_base: 0,
        tails: Vec::new(),
        stub_at: Vec::new(),
        stub_keys: Vec::new(),
        stats: [0; STATS],
    }
}

/// A record with nothing in it (a placeholder left behind when a chunk's record is taken, and
/// the start of the merge).
fn empty_out() -> WalkOut {
    WalkOut { labels: Vec::new(), sp_pcs: Vec::new(), reds: Vec::new(), step_at: Vec::new() }
}

/// `a` with the records of `b` added: the sites and step placements of `b` appended after those
/// of `a` (no sorting, no deduplication), and the labels `b` bound (each function's labels are
/// bound by the one chunk that walks it). Safepoint addresses travel in `WalkChunk::sp`.
fn merge_out(mut a: WalkOut, b: WalkOut) -> WalkOut {
    if a.labels.len() < b.labels.len() {
        a.labels.resize(b.labels.len(), u32::MAX);
    }
    let mut i = 0;
    while i < b.labels.len() {
        if b.labels[i] != u32::MAX {
            a.labels[i] = b.labels[i];
        }
        i += 1;
    }
    a.reds.extend_from_slice(&b.reds);
    a.step_at.extend_from_slice(&b.step_at);
    a
}

/// `a` with the coverage, relocation claims, pending checks, tails and statistics of `b` added
/// (a code mark wins over a field mark).
fn merge_walk(mut a: Walk, b: Walk) -> Walk {
    let mut i = 0;
    while i < a.cov.len() && i < b.cov.len() {
        if b.cov[i] > a.cov[i] {
            a.cov[i] = b.cov[i];
        }
        i += 1;
    }
    i = 0;
    while i < a.rel.claimed.len() && i < b.rel.claimed.len() {
        a.rel.claimed[i] = a.rel.claimed[i] | b.rel.claimed[i];
        i += 1;
    }
    a.pend.branches.extend_from_slice(&b.pend.branches);
    a.pend.tables.extend_from_slice(&b.pend.tables);
    a.tails.extend_from_slice(&b.tails);
    i = 0;
    while i < STATS {
        a.stats[i] += b.stats[i];
        i += 1;
    }
    a
}

/// `beamc_xret` and the primitive table's offset and row count.
fn walk_bases(out: &CompiledProgram) -> Result<(u32, usize, u32), CompileError> {
    // Every code address the walk handles (cursors, labels, branch targets) is a `u32`.
    if out.text.len() > u32::MAX as usize {
        return Err(verr(".text larger than 4 GiB"));
    }
    // The first `beamc_xret` symbol must be the `.text` one: the loaded image reads
    // `beamc_xret` as the first `.text` symbol of that name (`Image.xret`).
    let xret = match find_symbol(out, crate::mach::SYM_XRET) {
        Some(i) => match out.symbols[i].section {
            super::SymSection::Text => out.symbols[i].offset,
            _ => return Err(verr("beamc_xret is not in .text")),
        },
        None => return Err(verr("missing beamc_xret")),
    };
    let (prim_base, prim_rows) = match find_symbol(out, crate::abi::SYM_PRIM_TABLE) {
        Some(i) => {
            let b = out.symbols[i].offset as usize;
            match rd32(&out.rodata, b) {
                Some(c) => (b, c),
                None => return Err(verr("primitive table truncated")),
            }
        }
        None => (0, 0),
    };
    Ok((xret, prim_base, prim_rows))
}

/// Walk function `fi` and record its safepoint return addresses at `sp_base`.
fn walk_one(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    prims: &crate::encode::PrimTable,
    w: &mut Walk,
    o: &mut WalkOut,
    fi: usize,
    steps: &[Vec<Step>],
    label_base: usize,
    sp_base: usize,
    sp_pcs: &mut [u32],
    is_a64: bool,
    pre: &PreparedFunc,
) -> Result<(), CompileError> {
    let nsp = prog.functions[fi].safepoints.len();
    o.sp_pcs.clear();
    o.sp_pcs.resize(nsp, u32::MAX);
    if is_a64 {
        a64::walk_function(prog, out, prims, w, o, fi, &steps[fi], label_base, &pre.a64)?;
    } else {
        walk_function(prog, out, prims, w, o, fi, &steps[fi], label_base, &pre.x86)?;
    }
    let mut k = 0;
    while k < nsp {
        sp_pcs[sp_base + k] = o.sp_pcs[k];
        k += 1;
    }
    Ok(())
}

/// Every local branch reaches its label.
fn check_branches(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &Walk, labels: &[u32], label_bases: &[usize]) -> Result<(), CompileError> {
    let mut ok = true;
    let mut k = 0;
    while k < w.pend.branches.len() {
        let (field, label, f, width) = w.pend.branches[k];
        let fl = prog.functions[f as usize].num_labels as usize;
        let t = if (label as usize) < fl { labels[label_bases[f as usize] + label as usize] } else { u32::MAX };
        let got = if width > 4 {
            a64::local_target(out, field, width)
        } else if width == 1 {
            i64::from(field) + 1 + i64::from(out.text[field as usize] as i8)
        } else {
            match x86_target(&out.text, field) {
                Some(v) => i64::from(v),
                None => -1,
            }
        };
        if t == u32::MAX || got != i64::from(t) || find_reloc(out, &w.rel, field).is_some() {
            ok = false;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("branch target differs"))
    }
}

/// Every table entry is `label - base`.
fn check_tables(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &Walk, labels: &[u32], label_bases: &[usize]) -> Result<(), CompileError> {
    let mut ok = true;
    let mut k = 0;
    while k < w.pend.tables.len() {
        let (pos, base, label, f) = w.pend.tables[k];
        let fl = prog.functions[f as usize].num_labels as usize;
        let t = if (label as usize) < fl { labels[label_bases[f as usize] + label as usize] } else { u32::MAX };
        match rd32(&out.text, pos as usize) {
            Some(v) => {
                if t == u32::MAX || i64::from(base) + i64::from(v as i32) != i64::from(t) {
                    ok = false;
                }
            }
            None => ok = false,
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("jump table entry differs"))
    }
}

/// No relocation may rewrite verified code outside the checked fields.
fn check_reloc_cover(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &Walk) -> Result<(), CompileError> {
    let mut ok = true;
    let mut k = 0;
    while k < out.relocs.len() {
        let (at, width) = (out.relocs[k].offset as usize, reloc_width(out, k));
        if code_any(&w.cov, at, width) || (!w.rel.claimed[k] && covered_any(&w.cov, at, width)) {
            ok = false;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("relocation inside verified code"))
    }
}

fn reloc_width(out: &CompiledProgram, k: usize) -> usize {
    match out.relocs[k].kind {
        RelocKind::Abs64 => 8,
        _ => 4,
    }
}

/// Some byte of `cov[start..start + width]` was checked as code.
fn code_any(cov: &[u8], start: usize, width: usize) -> bool {
    let mut any = false;
    let mut b = 0;
    while b < width {
        let p = start + b;
        if p < cov.len() && cov[p] >= COV_CODE {
            any = true;
        }
        b += 1;
    }
    any
}

fn covered_any(cov: &[u8], start: usize, width: usize) -> bool {
    let mut any = false;
    let mut b = 0;
    while b < width {
        let p = start + b;
        if p < cov.len() && cov[p] != 0 {
            any = true;
        }
        b += 1;
    }
    any
}

/// AArch64 pool bodies after the last step of a function must all have been reached.
fn check_tails(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &Walk) -> Result<(), CompileError> {
    let mut ok = true;
    let mut k = 0;
    while k < w.tails.len() {
        let (a, b) = w.tails[k];
        if !covered_all(&w.cov, a as usize, b as usize) {
            ok = false;
        }
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("aarch64: unexplained bytes after a function body"))
    }
}

fn covered_all(cov: &[u8], a: usize, b: usize) -> bool {
    let mut all = true;
    let mut p = a;
    while p < b {
        if cov[p] == 0 {
            all = false;
        }
        p += 1;
    }
    all
}

/// Entry stubs found by `check_*_entries`: C-ABI wrappers and x-entries as
/// `(function, offset, length)`, and `beamc_xret`.
struct Entries {
    wrappers: Vec<(usize, u32, u32)>,
    xentries: Vec<(usize, u32, u32)>,
    xret: (u32, u32),
}

/// Compare an entry stub emitted on its own at `at`; its calls must reach `func_fixups`.
fn check_entry_bytes(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, at: u32, bytes: &[u8], fixups: &[super::FuncFixup]) -> Result<(), CompileError> {
    if at as usize + bytes.len() > out.text.len() {
        return Err(verr("entry stub past .text"));
    }
    if !same_with_fixups(&out.text, at as usize, bytes, fixups) {
        return Err(verr("entry stub bytes differ"));
    }
    let mut ok = true;
    cover(prog, out, prims, w, at, bytes.len() as u32, COV_CODE);
    let mut fx = 0;
    while fx < fixups.len() {
        let p = at + fixups[fx].pos;
        let g = fixups[fx].func as usize;
        cover(prog, out, prims, w, p, 4, COV_FIELD);
        if g >= out.funcs.len()
            || x86_target(&out.text, p) != Some(out.funcs[g].text_offset)
            || find_reloc(out, &w.rel, p).is_some()
        {
            ok = false;
        }
        fx += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("entry stub target differs"))
    }
}

/// `text[at..]` equals `want` outside the 4-byte call fields of `fixups`.
fn same_with_fixups(text: &[u8], at: usize, want: &[u8], fixups: &[super::FuncFixup]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < want.len() {
        if !in_fixup(fixups, k) && text[at + k] != want[k] {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn in_fixup(fixups: &[super::FuncFixup], k: usize) -> bool {
    let mut masked = false;
    let mut fx = 0;
    while fx < fixups.len() {
        let p = fixups[fx].pos as usize;
        if k >= p && k < p + 4 {
            masked = true;
        }
        fx += 1;
    }
    masked
}

/// The C-ABI wrappers and x-entries of functions `lo..hi`.
fn check_x86_entries(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, lo: usize, hi: usize) -> Result<Entries, CompileError> {
    let n = prog.functions.len();
    let exp = super::export_index(n, &prog.exports);
    let mut en = Entries { wrappers: Vec::new(), xentries: Vec::new(), xret: (0, 0) };
    let mut si = 0;
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut fi = lo;
    while fi < hi && run_ok {
        match x86_entry(prog, out, prims, w, fi, &exp, &mut si, &mut en) {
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
    Ok(en)
}

/// `beamc_xret` (`(offset, length)`).
fn check_xret(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, is_a64: bool) -> Result<(u32, u32), CompileError> {
    if prog.functions.is_empty() {
        return Err(verr("empty program"));
    }
    let xret = w.xret;
    if is_a64 {
        a64::check_xret(prog, out, prims, w)
    } else {
        let (bytes, fixups) = x86::expected_entry(0, &prog.functions[0], 2);
        check_entry_bytes(prog, out, prims, w, xret, &bytes, &fixups)?;
        Ok((xret, bytes.len() as u32))
    }
}

/// Index of the next symbol named `name` at or after `from` (`symbols.len()` if none).
/// The offset of the export table (the first `beamc_export_table` symbol), `None` without one:
/// where `compile_program_with` links the reflection table (`link_reflection`).
pub fn export_table_offset(out: &CompiledProgram) -> Option<usize> {
    let i = next_symbol(out, 0, crate::abi::SYM_EXPORT_TABLE);
    if i < out.symbols.len() {
        Some(out.symbols[i].offset as usize)
    } else {
        None
    }
}

fn next_symbol(out: &CompiledProgram, from: usize, name: &str) -> usize {
    let mut si = from;
    while si < out.symbols.len() && out.symbols[si].name != name {
        si += 1;
    }
    si
}

fn x86_entry(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, exp: &[u32], si: &mut usize, en: &mut Entries) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    let want_wrapper = exp[fi] != u32::MAX && f.nparams <= 5 && f.nrets <= 6;
    // Wrappers are optional (`emit_cabi_wrappers = false` in standalone builds).
    if let Some(name) = &out.funcs[fi].cabi_symbol {
        if !want_wrapper {
            return Err(verr("unexpected C-ABI wrapper"));
        }
        *si = next_symbol(out, *si, name);
        if *si == out.symbols.len() {
            return Err(verr("C-ABI wrapper symbol missing"));
        }
        let at = out.symbols[*si].offset;
        let (bytes, fixups) = x86::expected_entry(fi, f, 0);
        check_entry_bytes(prog, out, prims, w, at, &bytes, &fixups)?;
        en.wrappers.push((fi, at, bytes.len() as u32));
    }
    let xe = out.funcs[fi].xentry;
    if xe != 0 {
        let (bytes, fixups) = x86::expected_entry(fi, f, 1);
        check_entry_bytes(prog, out, prims, w, xe, &bytes, &fixups)?;
        en.xentries.push((fi, xe, bytes.len() as u32));
    }
    Ok(())
}

#[cfg(test)]
mod xentry_tests {
    use super::{exports_certified, func_ids_unreserved, xentries_certified};
    use crate::{compile_program_certified, witness::ProgramWitness, Target};

    /// The certified F0 image passes; a function without an x-entry, or two functions' x-entries
    /// at one offset, are rejected.
    fn check(target: Target) {
        let raw: &[u8] = include_bytes!("../../../../tests/fixtures/f0/f0.beam");
        let out = compile_program_certified(&[raw], target, &ProgramWitness::default()).expect("certified build").program;
        assert!(out.funcs.len() >= 2 && xentries_certified(&out));
        let mut none = out.clone();
        none.funcs[1].xentry = 0;
        assert!(!xentries_certified(&none));
        let mut dup = out.clone();
        dup.funcs[1].xentry = out.funcs[0].xentry;
        assert!(!xentries_certified(&dup));
    }

    /// The certified F0 image's exports pass; a duplicate key, a wrong arity or a function id
    /// that is not its index is rejected.
    #[test]
    fn certified_exports_fail_closed() {
        use crate::mach::PhysMachProgram;
        let raw: &[u8] = include_bytes!("../../../../tests/fixtures/f0/f0.beam");
        let w = ProgramWitness::default();
        let mut module = crate::beam::decode_module(raw).expect("decode");
        let (attributes, compile) = crate::beam::take_reflection_chunks(&mut module);
        let reflection = alloc::vec![crate::module_reflection::ModuleReflection::from_parts(
            &module, attributes, compile, raw
        )];
        let program = crate::beam::BeamProgram { modules: alloc::vec![module] };
        let core = crate::ssa::lift_program(&program).expect("lift");
        let low = crate::lower_rt::lower_program(&core, Target::LinuxX86_64).expect("lower");
        let extra = crate::module_reflection::reflected_fun_ids_for_low(&low, &reflection);
        let prog: PhysMachProgram =
            crate::mach::select_and_validate_mode(&low, Target::LinuxX86_64, &w.regalloc, &extra, true)
                .expect("select");
        assert!(!prog.exports.is_empty() && exports_certified(&prog));
        let mut dup = prog.clone();
        let e = dup.exports[0];
        dup.exports.push(e);
        assert!(!exports_certified(&dup));
        let mut arity = prog.clone();
        arity.exports[0].2 += 1;
        assert!(!exports_certified(&arity));
        let mut ids = prog.clone();
        ids.functions[0].id = crate::ssa::FuncId(7);
        assert!(!exports_certified(&ids));
    }

    /// Function ids reach up to just below the reserved native-thunk ids, no further.
    #[test]
    fn certified_func_ids_below_reserved() {
        let first = crate::abi_names::native_thunk::NativeThunk::GrowStack.func_id() as usize;
        assert!(func_ids_unreserved(0) && func_ids_unreserved(3) && func_ids_unreserved(first));
        assert!(!func_ids_unreserved(first + 1));
    }

    #[test]
    fn certified_xentries_fail_closed_x86() {
        check(Target::LinuxX86_64);
    }

    /// The certified build accepts only linux-x86_64 (AArch64 opens once its proofs land): an
    /// AArch64 certified build is refused before any x-entry is laid out.
    #[test]
    fn certified_a64_is_refused() {
        let raw: &[u8] = include_bytes!("../../../../tests/fixtures/f0/f0.beam");
        match compile_program_certified(&[raw], Target::LinuxAArch64, &ProgramWitness::default()) {
            Err(e) => assert_eq!(e.message, "the certified build accepts only linux-x86_64", "{e:?}"),
            Ok(_) => panic!("an AArch64 certified build must be refused"),
        }
    }
}
