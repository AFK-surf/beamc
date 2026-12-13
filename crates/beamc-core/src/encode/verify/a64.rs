//! AArch64 walk of `verify` (word-aligned; see the module documentation).

use alloc::string::String;
use alloc::vec::Vec;

use super::super::aarch64::{self as a64, A64Emitter};
use super::super::native::flow::{self, Flow};
use super::super::{CompiledProgram, RelocKind, Relocation};
use super::{
    bind_label, claim_reloc, op_label, claim_stub_relocs, cover, cover_stub_code, find_reloc, label_inside,
    next_symbol, rd32, record_sps, same_masked, verr, Cursor, Entries, Step, Walk, WalkOut, COV_CODE, COV_FIELD,
    OUT_CALL_FIRST, OUT_CALL_NEXT, OUT_NONE, OUT_TAIL_FIRST, OUT_TAIL_NEXT, STEP_A64_PAIR,
    STEP_A64_PRIM_SITE, STEP_A64_SETUP, STEP_GROW, STEP_GROW_CALL, STEP_OP, STEP_PRIM, STEP_RT, STEP_SITES,
    STEP_TABLE,
};
use crate::mach::{MachOp, PhysMachFunction, PhysMachProgram};
use crate::CompileError;

/// Branch immediate widths (bits) of local branch fields.
const W26: u8 = 26;
const W19: u8 = 19;
const W14: u8 = 14;

enum Field {
    /// Local branch to `label` (`width` 26, 19 or 14 bits).
    Local { pos: u32, label: u32, width: u8 },
    /// `b`/`bl` to a compiled function entry or a runtime thunk.
    Func { pos: u32, func: u32 },
    /// Relocated word (compared exactly; the immediate is zero).
    Reloc { pos: u32, symbol: String, kind: RelocKind, addend: i64 },
    /// `movz` (+ `movk`) of a global primitive ID.
    Prim { pos: u32, local: u32, wide: bool },
    /// `b`/`bl` to a shared stub resolved at assembly.
    Stub { pos: u32, symbol: String, addend: i64 },
    /// Signed 32-bit table entry `label - base`.
    Table { pos: u32, base: u32, label: u32 },
}

fn field_pos(f: &Field) -> u32 {
    match f {
        Field::Local { pos, .. } => *pos,
        Field::Func { pos, .. } => *pos,
        Field::Reloc { pos, .. } => *pos,
        Field::Prim { pos, .. } => *pos,
        Field::Stub { pos, .. } => *pos,
        Field::Table { pos, .. } => *pos,
    }
}

pub(super) struct Expect {
    bytes: Vec<u8>,
    fields: Vec<Field>,
    sps: Vec<(u32, u32)>,
}

fn sext(v: u32, bits: u32) -> i64 {
    let s = 64 - bits;
    ((u64::from(v) << s) as i64) >> s
}

/// Target of the PC-relative branch word `w` at `pc` (`width` bits).
fn branch_target(w: u32, pc: u32, width: u8) -> i64 {
    let imm = match width {
        W26 => sext(w & 0x03FF_FFFF, 26),
        W19 => sext((w >> 5) & 0x7FFFF, 19),
        _ => sext((w >> 5) & 0x3FFF, 14),
    };
    i64::from(pc) + 4 * imm
}

fn imm_mask(width: u8) -> u32 {
    match width {
        W26 => 0xFC00_0000,
        W19 => 0xFF00_001F,
        _ => 0xFFF8_001F,
    }
}

/// The short conditional branch `w` inverted, skipping one instruction (`a64_relax`).
fn invert_skip(w: u32, width: u8) -> u32 {
    if width == W14 {
        ((w ^ (1 << 24)) & 0xFFF8_001F) | (2 << 5)
    } else if w & 0xFF00_0010 == 0x5400_0000 {
        ((w ^ 1) & 0xFF00_001F) | (2 << 5)
    } else {
        ((w ^ (1 << 24)) & 0xFF00_001F) | (2 << 5)
    }
}

/// Follow one branch-island veneer at `t` (`adr x16, 0; ldrsw x17, [x16, #16];
/// add x16, x16, x17; br x16; .word delta`). Returns the final target.
fn follow(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, t: u32) -> u32 {
    let text = &out.text;
    let words = [
        a64::adr(a64::IP0, 0),
        0xB980_0000 | (4 << 10) | ((a64::IP0 as u32) << 5) | (a64::S0 as u32),
        a64::addsub_reg(false, false, a64::IP0, a64::IP0, a64::S0, 0, 0),
        a64::br(a64::IP0),
    ];
    let mut veneer = true;
    let mut k = 0;
    while k < 4 {
        if rd32(text, t as usize + 4 * k) != Some(words[k]) {
            veneer = false;
        }
        k += 1;
    }
    if !veneer {
        return t;
    }
    match rd32(text, t as usize + 16) {
        Some(d) => {
            let target = i64::from(t) + i64::from(d as i32);
            if target < 0 || target > text.len() as i64 {
                return t;
            }
            cover(prog, out, prims, w, t, 20, COV_CODE);
            w.stats[5] += 1;
            target as u32
        }
        None => t,
    }
}

/// The field of a relocation the scratch emitter recorded.
fn reloc_field(r: &Relocation) -> Field {
    if is_stub_symbol(r.symbol.as_str()) {
        Field::Stub { pos: r.offset, symbol: r.symbol.clone(), addend: r.addend }
    } else {
        Field::Reloc { pos: r.offset, symbol: r.symbol.clone(), kind: r.kind, addend: r.addend }
    }
}

fn is_stub_symbol(s: &str) -> bool {
    let k = super::super::native::stub_kind(s);
    k == 2 || k == 3 || k == 4
}

struct State {
    copies: a64::cold_moves::Sites,
    cold_start: usize,
    flow: Flow,
}

fn expect_step(
    prog: &PhysMachProgram,
    f: &PhysMachFunction,
    step: &Step,
    state: &mut State,
) -> Result<Expect, CompileError> {
    let first = step.first as usize;
    let count = step.count as usize;
    let ops = &f.ops;
    if count == 0 || first + count > ops.len() {
        return Err(verr("aarch64: step out of range"));
    }
    let wide = (step.aux & 2) != 0;
    let e = A64Emitter::new();
    let mut st = a64::OpsState {
        labels: Vec::new(),
        fix_pos: Vec::new(),
        fix_label: Vec::new(),
        fix_kind: Vec::new(),
        sp_pcs: Vec::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        saved_csr_mask: f.saved_csr_mask,
        bad: false,
    };
    if super::label_only(step, ops) {
        return Ok(Expect { bytes: Vec::new(), fields: Vec::new(), sps: Vec::new() });
    }
    if step.kind == STEP_TABLE {
        st.labels.resize(super::table_label_len(ops, first), u32::MAX);
    }
    let mut em = A64Em {
        e,
        st,
        relocs: Vec::new(),
        prim_fixups: Vec::new(),
        tbz: Vec::new(),
        fields: Vec::new(),
    };
    let used = a64_rule(f, step, &mut em, state, wide)?;
    let A64Em { e, st, relocs, prim_fixups, tbz, mut fields } = em;
    if used != count || st.bad || e.buf.len() % 4 != 0 {
        return Err(verr("aarch64: step does not match its rule"));
    }
    if label_inside(ops, first, count) {
        return Err(verr("aarch64: label inside a step"));
    }
    let mut k = 0;
    while k < st.fix_pos.len() {
        let width = if st.fix_kind[k] == a64::FIX_B26 { W26 } else { W19 };
        fields.push(Field::Local { pos: st.fix_pos[k], label: st.fix_label[k], width });
        k += 1;
    }
    k = 0;
    while k < tbz.len() {
        fields.push(Field::Local { pos: tbz[k].0, label: tbz[k].1, width: W14 });
        k += 1;
    }
    k = 0;
    while k < st.func_fixups.len() {
        fields.push(Field::Func { pos: st.func_fixups[k].pos, func: st.func_fixups[k].func });
        k += 1;
    }
    let mut ok = true;
    k = 0;
    while k < st.relocs.len() {
        match &st.relocs[k] {
            a64::RelocReq::SymPage { pos, sym } => fields.push(Field::Reloc {
                pos: *pos,
                symbol: super::super::sym_ref_name(prog, *sym),
                kind: RelocKind::AArch64AdrpPage21,
                addend: 0,
            }),
            a64::RelocReq::SymLo12 { pos, sym } => fields.push(Field::Reloc {
                pos: *pos,
                symbol: super::super::sym_ref_name(prog, *sym),
                kind: RelocKind::AArch64AddLo12,
                addend: 0,
            }),
            // A plain stack growth's call (`STEP_GROW_CALL`): the only runtime relocation a
            // per-op step may claim.
            a64::RelocReq::GrowStack { pos } => ok &= grow_call_reloc(&mut fields, *pos, step.kind),
            _ => ok = false,
        }
        k += 1;
    }
    if !ok {
        return Err(verr("aarch64: unexpected inline runtime relocation"));
    }
    k = 0;
    while k < prim_fixups.len() {
        fields.push(Field::Prim { pos: prim_fixups[k].pos, local: prim_fixups[k].local, wide });
        k += 1;
    }
    k = 0;
    while k < relocs.len() {
        fields.push(reloc_field(&relocs[k]));
        k += 1;
    }
    let len = e.buf.len() as u32;
    let last = if len >= 4 { rd32(&e.buf, (len - 4) as usize) } else { None };
    let is_call = match last {
        Some(w) => (w & 0xFC00_0000) == 0x9400_0000 || (w & 0xFFFF_FC1F) == 0xD63F_0000,
        None => false,
    };
    let sps = super::step_sps(ops, first, count, len, is_call)?;
    Ok(Expect { bytes: e.buf, fields, sps })
}

/// Scratch emission state of one AArch64 step.
struct A64Em {
    e: A64Emitter,
    st: a64::OpsState,
    relocs: Vec<Relocation>,
    prim_fixups: Vec<super::super::PrimFixup>,
    tbz: Vec<(u32, u32)>,
    fields: Vec<Field>,
}

/// Emit step `step` by its rule; returns the number of ops consumed. One function per rule,
/// all with the same arguments (uniform borrows for Aeneas).
fn a64_rule(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    let k = step.kind;
    if k == STEP_GROW {
        return rule_grow(f, step, em, state, wide);
    }
    if k == STEP_GROW_CALL {
        return rule_grow_call(f, step, em);
    }
    if k == STEP_A64_PRIM_SITE {
        return rule_prim_site(f, step, em, state, wide);
    }
    if k == STEP_PRIM {
        return rule_prim(f, step, em, state, wide);
    }
    if k == STEP_A64_SETUP {
        return rule_setup(f, step, em, state, wide);
    }
    if k == STEP_SITES {
        return rule_sites(f, step, em, state, wide);
    }
    if k == STEP_A64_PAIR {
        return rule_pair(f, step, em, state, wide);
    }
    if k == STEP_RT {
        return rule_rt(f, step, em, state, wide);
    }
    if k == STEP_TABLE {
        return rule_table(f, step, em, state, wide);
    }
    if k == STEP_OP {
        return rule_op(f, step, em, state, wide);
    }
    Ok(0)
}

fn rule_grow(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::GrowStack { frame } => {
            super::super::native::a64_setup::emit_grow_stack(&mut em.e, &mut em.relocs, *frame);
            Ok(1)
        }
        _ => Ok(0),
    }
}

fn rule_grow_call(f: &PhysMachFunction, step: &Step, em: &mut A64Em) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::GrowStack { .. } => Ok(a64::emit_op(&mut em.e, &mut em.st, &f.ops, step.first as usize, 0)),
        _ => Ok(0),
    }
}

/// The `bl beamrt_grow_stack` of a `STEP_GROW_CALL` step as a claimed field; `false` (fail
/// closed) in any other step.
fn grow_call_reloc(fields: &mut Vec<Field>, pos: u32, kind: u8) -> bool {
    if kind == STEP_GROW_CALL {
        fields.push(Field::Reloc {
            pos,
            symbol: String::from(crate::abi::SYM_GROW_STACK),
            kind: RelocKind::AArch64Call26,
            addend: 0,
        });
        true
    } else {
        false
    }
}

fn rule_prim_site(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    let first = step.first as usize;
    let (local, nargs, safepoint, c) = match super::super::native::a64_setup::prim_site(&f.ops[first..]) {
        Some(site) => site,
        None => return Ok(0),
    };
    let opcode = if (local as usize) < f.prims.len() && nargs <= u64::from(u16::MAX) {
        super::super::payload_free_prim_opcode(&f.prims[local as usize])
    } else {
        None
    };
    let (direct, code) = match opcode {
        Some(o) => (true, o),
        None => (false, 0),
    };
    if direct {
        super::super::native::a64_setup::emit_prim_opcode(
            &mut em.e, &mut em.relocs, &mut em.st.sp_pcs, code as u16, nargs as u16, safepoint,
        );
    } else {
        a64::emit_primitive_id(&mut em.e, &mut em.prim_fixups, crate::mach::A64_ARGS[1], local, wide);
        super::super::native::a64_setup::emit_prim(&mut em.e, &mut em.relocs, &mut em.st.sp_pcs, nargs, safepoint);
    }
    Ok(c)
}

fn rule_prim(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::PrimDesc { dst, local } => {
            a64::emit_primitive_id(&mut em.e, &mut em.prim_fixups, *dst, *local, wide);
            Ok(1)
        }
        _ => Ok(0),
    }
}

fn rule_setup(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    let first = step.first as usize;
    Ok(super::super::native::a64_setup::emit(
        &mut em.e, &mut em.relocs, &mut em.st.sp_pcs, &f.ops[first..], f.saved_csr_mask,
    ))
}

fn rule_sites(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    Ok(state.copies.emit_cold(&mut em.e, &mut em.relocs, &f.ops, step.first as usize))
}

fn rule_pair(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    let first = step.first as usize;
    let c = super::super::native::a64_pairs::emit_pair(
        &mut em.e, &mut em.st, &mut em.tbz, &f.ops, first, &state.flow, first >= state.cold_start,
    );
    if c > 0 && !pair_dead_ok(&f.ops, &state.flow, first, c) {
        return Err(verr("aarch64: fused pair with live flags or scratch register"));
    }
    Ok(c)
}

/// The liveness an AArch64 fused pair of `count` ops at `first` is taken under, checked by the
/// validator itself (extracted `flow`), not trusted from `emit_pair`. A pair that drops a
/// `cmp #0` (`cbz` / `tbz` / `ands` / `subs`) needs the flags dead after the op that reads
/// them: the step's last op if it is the branch, else the next op (the `b.cond` / `cset` the
/// fusion keeps). A pair that ends in the branch after an AND (`tbz` / `tbnz`) also drops the
/// write of the tested register, which must be a scratch register dead after the branch.
/// Frame and load / store pairs drop nothing. Same queries as `emit_pair` makes, so no
/// encoding it produces is rejected.
pub(super) fn pair_dead_ok(ops: &[MachOp], flow: &Flow, first: usize, count: usize) -> bool {
    if count == 0 || first + count > ops.len() {
        return false;
    }
    let last = first + count - 1;
    let mut cmp = false;
    let mut j = first;
    while j <= last {
        if let MachOp::CmpRI { .. } = &ops[j] {
            cmp = true;
        }
        j += 1;
    }
    let ends_jcc = match &ops[last] {
        MachOp::Jcc { .. } => true,
        _ => false,
    };
    let k = if ends_jcc { last } else { last + 1 };
    let flags_ok = if cmp { flow::flags_dead_after(ops, flow, false, k) } else { true };
    let reg_ok = if cmp && ends_jcc && count >= 3 {
        match &ops[last - 1] {
            MachOp::CmpRI { a, .. } => flow::reg_dead_after(ops, flow, false, *a, last),
            _ => false,
        }
    } else {
        true
    };
    flags_ok & reg_ok
}

fn rule_rt(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    match &f.ops[step.first as usize] {
        MachOp::CallRt { sym, safepoint } => {
            let lowered = [super::super::thunk_calls::runtime_call(*sym, *safepoint)];
            Ok(a64::emit_op(&mut em.e, &mut em.st, &lowered, 0, 0))
        }
        _ => Ok(0),
    }
}

fn rule_table(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    expect_table(f, step, &mut em.e, &mut em.st, &mut em.relocs, &mut em.fields)
}

/// A per-op step: `emit_op` over the step's own ops only (`ops[first..first + count]`), so the
/// bytes depend on nothing past the step (`emit_op` fuses a `MovRR` into the next op only when
/// that op is in the step).
fn rule_op(f: &PhysMachFunction, step: &Step, em: &mut A64Em, state: &mut State, wide: bool) -> Result<usize, CompileError> {
    let first = step.first as usize;
    let end = first + step.count as usize;
    Ok(a64::emit_op(&mut em.e, &mut em.st, &f.ops[first..end], 0, 0))
}

/// Statistics only: the rule (`RULE_NAMES`) a checked AArch64 step used.
fn rule_of(s: &Step, ex: &Expect) -> usize {
    let mut pool = false;
    let mut helper = false;
    let mut k = 0;
    while k < ex.fields.len() {
        let c = stub_class(&ex.fields[k]);
        if c == 1 {
            pool = true;
        }
        if c == 2 {
            helper = true;
        }
        k += 1;
    }
    match s.kind {
        STEP_OP => {
            if s.count == 2 {
                1
            } else {
                0
            }
        }
        STEP_SITES => {
            if pool {
                6
            } else {
                7
            }
        }
        STEP_A64_SETUP => 5,
        STEP_A64_PAIR => 8,
        STEP_A64_PRIM_SITE => 9,
        STEP_PRIM => 10,
        STEP_TABLE => {
            if helper {
                12
            } else {
                11
            }
        }
        STEP_RT => 13,
        _ => 14,
    }
}

/// Statistics only: `1` frame-move pool body, `2` switch helper, `0` otherwise.
fn stub_class(f: &Field) -> u8 {
    match f {
        Field::Stub { symbol, .. } => symbol_class(symbol.as_str()),
        _ => 0,
    }
}

fn symbol_class(symbol: &str) -> u8 {
    let k = super::super::native::stub_kind(symbol);
    if k == 4 {
        1
    } else if k == 3 {
        2
    } else {
        0
    }
}

/// Index of the field at word offset `p` (`fields.len()` if none).
fn field_index(fields: &[Field], p: u32) -> usize {
    let mut found = fields.len();
    let mut k = 0;
    while k < fields.len() {
        if field_pos(&fields[k]) == p {
            found = k;
        }
        k += 1;
    }
    found
}

fn expect_table(
    f: &PhysMachFunction,
    step: &Step,
    e: &mut A64Emitter,
    st: &mut a64::OpsState,
    relocs: &mut Vec<Relocation>,
    fields: &mut Vec<Field>,
) -> Result<usize, CompileError> {
    let first = step.first as usize;
    let ops = &f.ops;
    let label = op_label(&ops[first]);
    if label == u32::MAX {
        return Err(verr("aarch64: table step without dispatch label"));
    }
    let mut ti = 0;
    while ti < f.jump_tables.len() && f.jump_tables[ti].dispatch != label {
        ti += 1;
    }
    if ti == f.jump_tables.len() {
        return Err(verr("aarch64: unknown jump table"));
    }
    let reg = match ops.get(first + 1) {
        Some(MachOp::TailJmpInd { reg }) => *reg,
        _ => return Err(verr("aarch64: table without indirect dispatch")),
    };
    a64::emit_op(e, st, ops, first, 0);
    let table = &f.jump_tables[ti];
    let start = a64::emit_switch_table(e, relocs, reg, table);
    match table.kind {
        crate::mach::SwitchTableKind::Dense => {
            let mut k = 0;
            while k < table.targets.len() {
                fields.push(Field::Table { pos: start + 4 * k as u32, base: start, label: table.targets[k] });
                k += 1;
            }
        }
        crate::mach::SwitchTableKind::BSearch { .. } => {
            let n = table.keys.len();
            fields.push(Field::Table { pos: start + 4, base: start + 4, label: table.targets[n] });
            let mut k = 0;
            while k < n {
                let entry = start + 8 + 8 * k as u32;
                fields.push(Field::Table { pos: entry + 4, base: entry, label: table.targets[k] });
                k += 1;
            }
        }
        crate::mach::SwitchTableKind::Value { .. } => {
            fields.push(Field::Table { pos: start + 4, base: start + 4, label: table.targets[1] });
            fields.push(Field::Table { pos: start + 8, base: start + 8, label: table.targets[0] });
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

/// Compare a step at `at`; returns its final length (relaxed conditional branches add a word).
fn check_step(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, ex: &Expect) -> Result<u32, CompileError> {
    let n = ex.bytes.len() as u32;
    if ex.fields.is_empty() && ex.sps.is_empty() {
        let a = at as usize;
        if a + n as usize > out.text.len() || out.text[a..a + n as usize] != ex.bytes[..] {
            return Err(verr("aarch64: code word differs from the emitter"));
        }
        cover(prog, out, prims, w, at, n, COV_CODE);
        return Ok(n);
    }
    let mut extra = 0u32;
    let mut hits = 0usize;
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut p = 0u32;
    while p < n && run_ok {
        match check_word(prog, out, prims, w, fi, at, ex, p, extra) {
            Ok((adv, add, hit)) => {
                p += adv;
                extra += add;
                if hit {
                    hits += 1;
                }
            }
            Err(e) => {
                    run_ok = false;
                    run_err = e;
                }
        }
    }
    if !run_ok {
        return Err(run_err);
    }
    if hits != ex.fields.len() {
        return Err(verr("aarch64: unaligned field"));
    }
    if extra != 0 && !ex.sps.is_empty() {
        return Err(verr("aarch64: relaxed branch in a call step"));
    }
    Ok(n + extra)
}

/// Check the expected word at offset `p` of a step: `(bytes of the step consumed, bytes
/// inserted in the final text, whether it was a field)`.
fn check_word(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, at: u32, ex: &Expect, p: u32, extra: u32) -> Result<(u32, u32, bool), CompileError> {
    let want = match rd32(&ex.bytes, p as usize) {
        Some(v) => v,
        None => return Err(verr("aarch64: partial word")),
    };
    let here = at + p + extra;
    let got = match rd32(&out.text, here as usize) {
        Some(v) => v,
        None => return Err(verr("aarch64: step runs past .text")),
    };
    let fk = field_index(&ex.fields, p);
    if fk == ex.fields.len() {
        if got != want {
            return Err(verr("aarch64: code word differs from the emitter"));
        }
        mark(prog, out, prims, w, here, COV_CODE);
        return Ok((4, 0, false));
    }
    let consumed = check_field(prog, out, prims, w, fi, here, want, got, &ex.fields[fk])?;
    // A wide primitive ID occupies two words.
    let adv = match ex.fields[fk] {
        Field::Prim { wide: true, .. } => 8,
        _ => 4,
    };
    Ok((adv, consumed - 4, true))
}

fn mark(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, at: u32, v: u8) {
    cover(prog, out, prims, w, at, 4, v);
}

/// Check one field word; returns how many bytes it occupies in the final text. One helper
/// per field kind, all with the same arguments (uniform borrows for Aeneas).
fn check_field(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    match field {
        Field::Local { .. } => field_local(prog, out, prims, w, fi, here, want, got, field),
        Field::Func { .. } => field_func(prog, out, prims, w, fi, here, want, got, field),
        Field::Reloc { .. } => field_reloc(prog, out, prims, w, fi, here, want, got, field),
        Field::Prim { .. } => field_prim(prog, out, prims, w, fi, here, want, got, field),
        Field::Stub { .. } => field_stub(prog, out, prims, w, fi, here, want, got, field),
        Field::Table { .. } => field_table(prog, out, prims, w, fi, here, want, got, field),
    }
}

fn field_local(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    let (label, width) = match field {
        Field::Local { label, width, .. } => (*label, *width),
        _ => (0, W26),
    };
    let m = imm_mask(width);
    if got & m == want & m {
        mark(prog, out, prims, w, here, COV_CODE);
        cover(prog, out, prims, w, here, 4, COV_FIELD);
        w.pend.branches.push((here, label, fi as u32, width));
        return Ok(4);
    }
    if width == W26 || got != invert_skip(want, width) {
        return Err(verr("aarch64: branch opcode differs"));
    }
    // `a64_relax`: inverted short branch over `b label`.
    let next = match rd32(&out.text, here as usize + 4) {
        Some(v) => v,
        None => return Err(verr("aarch64: relaxed branch past .text")),
    };
    if next & 0xFC00_0000 != 0x1400_0000 {
        return Err(verr("aarch64: relaxed branch without b"));
    }
    mark(prog, out, prims, w, here, COV_CODE);
    cover(prog, out, prims, w, here + 4, 4, COV_FIELD);
    w.pend.branches.push((here + 4, label, fi as u32, W26));
    w.stats[1] += 1;
    Ok(8)
}

fn field_func(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    let func = match field {
        Field::Func { func, .. } => *func,
        _ => u32::MAX,
    };
    let (thunk, name) = match crate::abi_names::native_thunk::thunk_symbol(func) {
        Some(sym) => (true, sym),
        None => (false, alloc::string::String::new()),
    };
    if thunk {
        if got != want {
            return Err(verr("aarch64: thunk call differs"));
        }
        mark(prog, out, prims, w, here, COV_FIELD);
        claim_reloc(prog, out, prims, w, here, name.as_str(), RelocKind::AArch64Call26, 0, false)?;
        return Ok(4);
    }
    let g = func as usize;
    if g >= out.funcs.len() || got & 0xFC00_0000 != want & 0xFC00_0000 {
        return Err(verr("aarch64: call differs"));
    }
    mark(prog, out, prims, w, here, COV_FIELD);
    let t = branch_target(got, here, W26);
    if t < 0 || t > out.text.len() as i64 || find_reloc(out, &w.rel, here).is_some() {
        return Err(verr("aarch64: call target out of range"));
    }
    let t = follow(prog, out, prims, w, t as u32);
    if t != out.funcs[g].text_offset {
        return Err(verr("aarch64: call target differs"));
    }
    Ok(4)
}

fn field_reloc(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    if got != want {
        return Err(verr("aarch64: relocated word differs"));
    }
    mark(prog, out, prims, w, here, COV_FIELD);
    match field {
        Field::Reloc { symbol, kind, addend, .. } => {
            claim_reloc(prog, out, prims, w, here, symbol.as_str(), *kind, *addend, false)?;
            Ok(4)
        }
        _ => Err(verr("aarch64: not a relocation field")),
    }
}

fn field_prim(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    let (local, wide) = match field {
        Field::Prim { local, wide, .. } => (*local, *wide),
        _ => (u32::MAX, false),
    };
    let mask = 0xFFE0_001F;
    if got & mask != want & mask {
        return Err(verr("aarch64: primitive ID opcode differs"));
    }
    let mut id = (got >> 5) & 0xFFFF;
    mark(prog, out, prims, w, here, COV_FIELD);
    if wide {
        let got2 = match rd32(&out.text, here as usize + 4) {
            Some(v) => v,
            None => return Err(verr("aarch64: primitive ID past .text")),
        };
        let movk = a64::movk((want & 31) as u8, 0, 1);
        if got2 & mask != movk & mask {
            return Err(verr("aarch64: primitive ID movk differs"));
        }
        id |= ((got2 >> 5) & 0xFFFF) << 16;
        mark(prog, out, prims, w, here + 4, COV_FIELD);
    }
    super::check_prim(prog, out, prims, w, fi, local, id)?;
    Ok(4)
}

fn field_stub(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    if got & 0xFC00_0000 != want & 0xFC00_0000 || find_reloc(out, &w.rel, here).is_some() {
        return Err(verr("aarch64: stub branch differs"));
    }
    mark(prog, out, prims, w, here, COV_FIELD);
    let t = branch_target(got, here, W26);
    if t < 0 || t > out.text.len() as i64 {
        return Err(verr("aarch64: stub target out of range"));
    }
    let t = follow(prog, out, prims, w, t as u32);
    match field {
        Field::Stub { symbol, addend, .. } => {
            match super::stub_seen(w, t, symbol.as_str(), *addend) {
                Some(true) => {
                    w.stats[2] += 1;
                    Ok(4)
                }
                Some(false) => Err(verr("aarch64: two shared stubs at one address")),
                None => {
                    let mut e = A64Emitter::new();
                    let mut relocs: Vec<Relocation> = Vec::new();
                    if !super::super::native::expected_a64_stub(&mut e, &mut relocs, symbol.as_str(), *addend, prims) {
                        return Err(verr("aarch64: unknown shared stub"));
                    }
                    check_stub(prog, out, prims, w, t, &e.buf, &relocs)?;
                    super::stub_mark(w, t, symbol.as_str(), *addend);
                    Ok(4)
                }
            }
        }
        _ => Err(verr("aarch64: not a stub field")),
    }
}

fn field_table(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, here: u32, want: u32, got: u32, field: &Field) -> Result<u32, CompileError> {
    let (pos, base, label) = match field {
        Field::Table { pos, base, label } => (*pos, *base, *label),
        _ => (0, 0, 0),
    };
    // Data word: `here` is the field, the base is relative to the same step.
    let b = here - pos + base;
    mark(prog, out, prims, w, here, COV_FIELD);
    w.pend.tables.push((here, b, label, fi as u32));
    Ok(4)
}

fn check_stub(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, t: u32, want: &[u8], relocs: &[Relocation]) -> Result<(), CompileError> {
    let n = want.len();
    if n == 0 {
        return Err(verr("aarch64: unknown shared stub"));
    }
    if t as usize + n > out.text.len() {
        return Err(verr("aarch64: stub past .text"));
    }
    let none: Vec<Relocation> = Vec::new();
    if !same_masked(&out.text, t as usize, want, &none) {
        return Err(verr("aarch64: stub bytes differ"));
    }
    cover_stub_code(prog, out, prims, w, t, n as u32, relocs);
    claim_stub_relocs(prog, out, prims, w, t, relocs, false)?;
    w.stats[2] += 1;
    Ok(())
}

/// The expectations of every step of AArch64 function `fi`, with the expected bytes of each
/// shared stub they call.
pub(super) fn prepare(prog: &PhysMachProgram, prims: &crate::encode::PrimTable, fi: usize, steps: &[Step]) -> Result<Vec<Option<Expect>>, CompileError> {
    let f = &prog.functions[fi];
    let outline = !steps.is_empty() && (steps[0].aux & 1) != 0;
    let mut state = State {
        copies: a64::cold_moves::Sites::new(f.frame_size, outline),
        cold_start: super::super::native::a64_cold_start(&f.ops),
        flow: Flow::new(&f.ops, f.num_labels, &f.jump_tables),
    };
    let mut out: Vec<Option<Expect>> = Vec::with_capacity(steps.len());
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut k = 0;
    while k < steps.len() && run_ok {
        match prepare_step(prog, prims, f, &steps[k], &mut state) {
            Ok(e) => out.push(Some(e)),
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

fn prepare_step(prog: &PhysMachProgram, prims: &crate::encode::PrimTable, f: &PhysMachFunction, s: &Step, state: &mut State) -> Result<Expect, CompileError> {
    expect_step(prog, f, s, state)
}

pub(super) fn walk_function(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, o: &mut WalkOut, fi: usize, steps: &[Step], label_base: usize, pre: &[Option<Expect>]) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    let start = out.funcs[fi].text_offset;
    let end = match start.checked_add(out.funcs[fi].text_len) {
        Some(e) => e,
        None => return Err(verr("aarch64: function code outside .text")),
    };
    if end as usize > out.text.len() {
        return Err(verr("aarch64: function code outside .text"));
    }
    if pre.len() != steps.len() {
        return Err(verr("aarch64: expectations do not match the steps"));
    }
    let mut c = Cursor { cur: start, stub: 0, in_call_stub: false, next_op: 0, label_base };
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut k = 0;
    while k < steps.len() && run_ok {
        let step = steps[k];
        match a64_step(prog, out, prims, w, o, fi, &step, &mut c, &pre[k]) {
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
    if c.next_op != f.ops.len() || c.cur > end {
        return Err(verr("aarch64: function bytes not fully explained"));
    }
    // Bytes after the last step are frame-move pool bodies (checked from their call sites).
    w.tails.push((c.cur, end));
    Ok(())
}

/// Place the outlined site of step `s` (R2/R3), if any. Returns whether the step is outlined.
fn a64_place(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, s: &Step, c: &mut Cursor) -> Result<bool, CompileError> {
    if s.out == OUT_CALL_FIRST || s.out == OUT_TAIL_FIRST {
        if c.in_call_stub {
            check_ret(prog, out, prims, w, c.stub)?;
        }
        let word = match rd32(&out.text, c.cur as usize) {
            Some(v) => v,
            None => return Err(verr("aarch64: outlined site past .text")),
        };
        let opc = if s.out == OUT_CALL_FIRST { 0x9400_0000 } else { 0x1400_0000 };
        if word & 0xFC00_0000 != opc || find_reloc(out, &w.rel, c.cur).is_some() {
            return Err(verr("aarch64: outlined site differs"));
        }
        mark(prog, out, prims, w, c.cur, COV_FIELD);
        let t = branch_target(word, c.cur, W26);
        if t < 0 || t > out.text.len() as i64 {
            return Err(verr("aarch64: outlined site out of range"));
        }
        c.stub = follow(prog, out, prims, w, t as u32);
        c.cur += 4;
        c.in_call_stub = s.out == OUT_CALL_FIRST;
        w.stats[4] += 1;
    } else if s.out == OUT_NONE && c.in_call_stub {
        check_ret(prog, out, prims, w, c.stub)?;
        c.in_call_stub = false;
    } else if (s.out == OUT_CALL_NEXT && !c.in_call_stub) || s.out > OUT_TAIL_NEXT {
        return Err(verr("aarch64: outlined continuation without a site"));
    }
    Ok(s.out != OUT_NONE)
}

fn a64_step(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, o: &mut WalkOut, fi: usize, s: &Step, c: &mut Cursor, pre: &Option<Expect>) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    if s.first as usize != c.next_op {
        return Err(verr("aarch64: steps do not cover the ops in order"));
    }
    c.next_op += s.count as usize;
    let outlined = a64_place(prog, out, prims, w, s, c)?;
    let stub_at = c.stub;
    let cur_at = c.cur;
    let at = super::sel_u32(outlined, stub_at, cur_at);
    bind_label(prog, out, prims, o, f, s, c, at, outlined)?;
    o.step_at.push((fi as u32, s.first, at));
    let cost = super::reds_cost(f, s, crate::mach::A64_REGS.reds);
    if cost != 0 {
        o.reds.push((at, cost));
    }
    let ex = match pre {
        Some(e) => e,
        None => return Err(verr("aarch64: step without expectation")),
    };
    let has_fields = !ex.fields.is_empty() | !ex.sps.is_empty();
    if outlined & has_fields {
        return Err(verr("aarch64: outlined step with fields"));
    }
    let r = rule_of(s, ex);
    w.stats[super::STAT_RULE + r] += 1;
    w.stats[super::STAT_RULE + 15] += u64::from(outlined);
    let len = check_step(prog, out, prims, w, fi, at, ex)?;
    record_sps(prog, out, prims, o, at, &ex.sps)?;
    let new_stub = super::sel_u32(outlined, stub_at + len, stub_at);
    let new_cur = super::sel_u32(outlined, cur_at, cur_at + len);
    c.stub = new_stub;
    c.cur = new_cur;
    w.stats[0] += 1;
    Ok(())
}

fn check_ret(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, at: u32) -> Result<(), CompileError> {
    if rd32(&out.text, at as usize) == Some(a64::RET) {
        mark(prog, out, prims, w, at, COV_CODE);
        Ok(())
    } else {
        Err(verr("aarch64: outlined call stub without ret"))
    }
}

/// C-ABI wrappers, x-entries and `beamc_xret`.
pub(super) fn check_entries(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, lo: usize, hi: usize) -> Result<Entries, CompileError> {
    let n = prog.functions.len();
    let exp = super::super::export_index(n, &prog.exports);
    let mut en = Entries { wrappers: Vec::new(), xentries: Vec::new(), xret: (0, 0) };
    let mut si = 0;
    let mut run_ok = true;
    let mut run_err = verr("");
    let mut fi = lo;
    while fi < hi && run_ok {
        match a64_entry(prog, out, prims, w, fi, &exp, &mut si, &mut en) {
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
pub(super) fn check_xret(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk) -> Result<(u32, u32), CompileError> {
    let xret = w.xret;
    let (bytes, fixups) = a64::expected_entry(0, &prog.functions[0], 2);
    check_entry(prog, out, prims, w, xret, &bytes, &fixups)?;
    Ok((xret, bytes.len() as u32))
}

fn a64_entry(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, fi: usize, exp: &[u32], si: &mut usize, en: &mut Entries) -> Result<(), CompileError> {
    let f = &prog.functions[fi];
    let want_wrapper = exp[fi] != u32::MAX && f.nparams <= 7 && f.nrets <= 8;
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
        let (bytes, fixups) = a64::expected_entry(fi, f, 0);
        check_entry(prog, out, prims, w, at, &bytes, &fixups)?;
        en.wrappers.push((fi, at, bytes.len() as u32));
    }
    let xe = out.funcs[fi].xentry;
    if xe != 0 {
        let (bytes, fixups) = a64::expected_entry(fi, f, 1);
        check_entry(prog, out, prims, w, xe, &bytes, &fixups)?;
        en.xentries.push((fi, xe, bytes.len() as u32));
    }
    Ok(())
}

fn check_entry(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, at: u32, bytes: &[u8], fixups: &[super::super::FuncFixup]) -> Result<(), CompileError> {
    let n = bytes.len();
    if at as usize + n > out.text.len() || n % 4 != 0 {
        return Err(verr("entry stub past .text"));
    }
    let mut ok = true;
    let mut p = 0;
    while p < n {
        if !entry_word_ok(prog, out, prims, w, at, bytes, fixups, p) {
            ok = false;
        }
        p += 4;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("entry stub differs"))
    }
}

fn fixup_func(fixups: &[super::super::FuncFixup], p: usize) -> u32 {
    let mut func = u32::MAX;
    let mut fx = 0;
    while fx < fixups.len() {
        if fixups[fx].pos as usize == p {
            func = fixups[fx].func;
        }
        fx += 1;
    }
    func
}

/// Word `p` of an entry stub at `at`: equal to the emitter's, or a call reaching its function.
fn entry_word_ok(prog: &PhysMachProgram, out: &CompiledProgram, prims: &crate::encode::PrimTable, w: &mut Walk, at: u32, bytes: &[u8], fixups: &[super::super::FuncFixup], p: usize) -> bool {
    let want = match rd32(bytes, p) {
        Some(v) => v,
        None => 0,
    };
    let got = match rd32(&out.text, at as usize + p) {
        Some(v) => v,
        None => 0,
    };
    let func = fixup_func(fixups, p);
    let here = at + p as u32;
    if func == u32::MAX {
        mark(prog, out, prims, w, here, COV_CODE);
        return got == want;
    }
    if got & 0xFC00_0000 != want & 0xFC00_0000 || (func as usize) >= out.funcs.len()
        || find_reloc(out, &w.rel, here).is_some()
    {
        return false;
    }
    mark(prog, out, prims, w, here, COV_FIELD);
    let t = branch_target(got, here, W26);
    if t < 0 || t > out.text.len() as i64 {
        return false;
    }
    let t = follow(prog, out, prims, w, t as u32);
    t == out.funcs[func as usize].text_offset
}

/// Resolve the target of a pending local branch field at `pos` (`width` bits).
pub(super) fn local_target(out: &CompiledProgram, pos: u32, width: u8) -> i64 {
    match rd32(&out.text, pos as usize) {
        Some(word) => branch_target(word, pos, width),
        None => -1,
    }
}

#[cfg(test)]
mod tests {
    use super::pair_dead_ok;
    use crate::encode::aarch64::{A64Emitter, OpsState};
    use crate::encode::native::a64_pairs::emit_pair;
    use crate::encode::native::flow::Flow;
    use crate::mach::{AluOp, Cond, MachOp, A64_REGS};
    use alloc::vec::Vec;

    /// What `emit_pair` takes at the start of `ops` (no jump tables), and whether the
    /// validator's own check accepts a pair of `count` ops there.
    fn both(ops: &[MachOp], count: usize) -> (usize, bool) {
        let flow = Flow::of_ops(ops, &[]);
        let mut st = OpsState {
            labels: Vec::new(),
            fix_pos: Vec::new(),
            fix_label: Vec::new(),
            fix_kind: Vec::new(),
            sp_pcs: Vec::new(),
            relocs: Vec::new(),
            func_fixups: Vec::new(),
            saved_csr_mask: 0,
            bad: false,
        };
        let taken = emit_pair(&mut A64Emitter::new(), &mut st, &mut Vec::new(), ops, 0, &flow, false);
        (taken, pair_dead_ok(ops, &flow, 0, count))
    }

    /// The validator re-checks the liveness every fusion is taken under: it accepts each pair
    /// `emit_pair` takes and rejects the same group where the flags or the dropped scratch
    /// write are live on some path.
    #[test]
    fn pair_dead_ok_rechecks_every_fusion() {
        let (s0, reds) = (A64_REGS.s0, A64_REGS.reds);
        let cmp = MachOp::CmpRI { a: 5, imm: 0 };
        let jeq = MachOp::Jcc { cond: Cond::Eq, label: 1 };
        // `cbz`: flags written again at the target / read at the target.
        let dead = [cmp.clone(), jeq.clone(), MachOp::Ret, MachOp::Label(1), MachOp::CmpRI { a: 2, imm: 3 }, MachOp::SetCC { cond: Cond::Lt, dst: 2 }, MachOp::Ret];
        assert_eq!(both(&dead, 2), (2, true));
        let live = [cmp.clone(), jeq.clone(), MachOp::Ret, MachOp::Label(1), MachOp::SetCC { cond: Cond::Lt, dst: 2 }, MachOp::Ret];
        assert_eq!(both(&live, 2), (0, false));
        // `tbz`: the tested register must be a scratch register dead after the branch.
        let and = |r: u8| MachOp::AluRI { op: AluOp::And, dst: r, imm: 1 };
        let tbz = |r: u8, tail: MachOp| {
            [and(r), MachOp::CmpRI { a: r, imm: 0 }, jeq.clone(), MachOp::Ret, MachOp::Label(1), tail, MachOp::Ret]
        };
        assert_eq!(both(&tbz(s0, MachOp::Ret), 3), (3, true));
        assert_eq!(both(&tbz(2, MachOp::Ret), 3), (0, false));
        assert_eq!(both(&tbz(s0, MachOp::MovRR { dst: 3, src: s0 }), 3), (0, false));
        // `subs`: the flags read by the kept `b.le` must be dead after it.
        let sub = MachOp::AluRI { op: AluOp::Sub, dst: reds, imm: 1 };
        let rcmp = MachOp::CmpRI { a: reds, imm: 0 };
        let jle = MachOp::Jcc { cond: Cond::Le, label: 1 };
        let subs = [sub.clone(), rcmp.clone(), jle.clone(), MachOp::Ret, MachOp::Label(1), MachOp::Ret];
        assert_eq!(both(&subs, 2), (2, true));
        let reread = [sub, rcmp, jle, MachOp::SetCC { cond: Cond::Lt, dst: 2 }, MachOp::Ret, MachOp::Label(1), MachOp::Ret];
        assert_eq!(both(&reread, 2), (0, false));
        // A load pair drops nothing; a count past the ops fails closed.
        let ldp = [MachOp::Load { dst: 3, base: 12, off: 504 }, MachOp::Load { dst: 4, base: 12, off: 512 }];
        assert_eq!(both(&ldp, 2), (2, true));
        assert!(!both(&ldp, 3).1);
    }
}
