//! Batch iterations of a byte switch whose loop edge only advances a counter.

use super::hot_path::{boxed_word_offset, heap_bs_context, heap_bs_direct_data};
use super::*;
use crate::abi::{SMALL_SHIFT, TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::term_layout::{MATCH_CTX_FLAG_BIT, SUB_BIN_OFFSET, SUB_BIN_SIZE};
use crate::ssa::BsKind;

const BATCH: i32 = 8;
const LANES: u64 = 0x0101_0101_0101_0101;
const HIGH_BITS: u64 = LANES * 128;

struct Scan {
    source: ValId,
    counter: ValId,
    reductions: i32,
    lower: u8,
    omitted: Vec<u8>,
}

pub(super) fn select(s: &mut Sel, block: usize) -> Result<(), CompileError> {
    if block == 0 {
        return Ok(());
    }
    let Some(scan) = find_scan(s, &s.f.blocks[block]) else {
        return Ok(());
    };
    if !matches!(vloc(s, scan.source), Ok(MLoc::Reg(_) | MLoc::Slot(_)))
        || !matches!(vloc(s, scan.counter), Ok(MLoc::Reg(_) | MLoc::Slot(_)))
    {
        return Ok(());
    }
    let mut scratch = s.ri.alloc.iter().copied().filter(|reg| {
        !s.det.after(0).iter().any(|v| s.locs[v.0 as usize] == Some(PhysLoc::Reg(*reg)))
            && s.locs[scan.source.0 as usize] != Some(PhysLoc::Reg(*reg))
            && s.locs[scan.counter.0 as usize] != Some(PhysLoc::Reg(*reg))
    });
    let (Some(data), Some(temp)) = (scratch.next(), scratch.next()) else {
        return Ok(());
    };
    let retained_base = scratch.next();
    emit_scan(s, block as u32, scan, data, temp, retained_base)
}

fn find_scan(s: &Sel, header: &SsaBlock) -> Option<Scan> {
    let [SsaInstr::RedsCheck { cost }, SsaInstr::Prim {
        dsts: context, op: PrimOp::BsStartMatch, args: source, fail: None,
    }, SsaInstr::Prim {
        dsts: snapshot, op: PrimOp::BsGetPosition, args: saved, fail: None,
    }, SsaInstr::Prim {
        dsts: enough, op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 },
        args: bounded, fail: None,
    }] = header.instrs.as_slice() else {
        return None;
    };
    let ([source], [context], [_], [enough]) =
        (source.as_slice(), context.as_slice(), snapshot.as_slice(), enough.as_slice())
    else {
        return None;
    };
    if *cost == 0 || *cost > 4095 || saved != &[*context] || bounded != &[*context]
        || !header.params.contains(source) || vtype(s, *source) != ValType::Term
        || s.webs.of(*source) != BS_WEB_NONE || s.webs.of(*context) != BS_WEB_NONE
    {
        return None;
    }
    let SsaTerm::Branch { cond, then_bb, then_args, .. } = &header.term else {
        return None;
    };
    let read = s.f.blocks.get(then_bb.0 as usize)?;
    if cond != enough || !then_args.is_empty() || !read.params.is_empty() {
        return None;
    }
    let [SsaInstr::Prim { dsts, op, args, fail: None }] = read.instrs.as_slice() else {
        return None;
    };
    let ([byte], [read_context, _]) = (dsts.as_slice(), args.as_slice()) else {
        return None;
    };
    if context != read_context
        || !matches!(op, PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 })
        || bs_const_bits(&s.plan.consts, op, args) != 8
    {
        return None;
    }
    let SsaTerm::Switch { val, kind: SwitchKind::Exact, cases, .. } = &read.term else {
        return None;
    };
    if val != byte {
        return None;
    }
    let (counter, lower, omitted) = scan_edge(s, header, *source, *context, cases)?;
    Some(Scan { source: *source, counter, reductions: *cost as i32 * BATCH, lower, omitted })
}

fn scan_edge(
    s: &Sel,
    header: &SsaBlock,
    source: ValId,
    context: ValId,
    cases: &[SwitchCase],
) -> Option<(ValId, u8, Vec<u8>)> {
    // A byte-sized switch with a single successor dominating its ASCII domain
    // is small enough to examine directly. Reject duplicate selector keys.
    if cases.len() < 64 || cases.len() > 256 {
        return None;
    }
    let mut ascii = [None; 128];
    for case in cases {
        if let SwitchKey::Small(n @ 0..=127) = case.key {
            let slot = &mut ascii[n as usize];
            if slot.is_some() {
                return None;
            }
            *slot = Some(case);
        }
    }
    let edge = ascii[127]?;
    let counter = loop_counter(s, header, source, context, edge)?;
    let mut lower = 0;
    while ascii[lower].is_none_or(|case| case.target != edge.target || case.args != edge.args) {
        lower += 1;
    }
    let mut omitted = Vec::new();
    for (i, case) in ascii.iter().enumerate().skip(lower) {
        if case.is_none_or(|case| case.target != edge.target || case.args != edge.args) {
            omitted.push(i as u8);
        }
    }
    if omitted.len() > 3 || 128 - lower - omitted.len() < 64 {
        return None;
    }
    Some((counter, lower as u8, omitted))
}

fn loop_counter(
    s: &Sel,
    header: &SsaBlock,
    source: ValId,
    context: ValId,
    edge: &SwitchCase,
) -> Option<ValId> {
    let step = s.f.blocks.get(edge.target.0 as usize)?;
    let SsaTerm::Jump { target, args } = &step.term else {
        return None;
    };
    if *target != header.id || step.params.len() != edge.args.len() || args.len() != header.params.len() {
        return None;
    }
    let mut instrs = step.instrs.iter().filter(|i| !matches!(i, SsaInstr::Line { .. }));
    let Some(SsaInstr::Add { dst, lhs, rhs, overflow: None }) = instrs.next() else {
        return None;
    };
    if instrs.next().is_some()
        || s.plan.consts.get(rhs.0 as usize).copied().flatten() != encode_small(1)
    {
        return None;
    }
    let mut counter = None;
    for (&parameter, &back) in header.params.iter().zip(args) {
        let expected = if parameter == source { context } else { parameter };
        if back == *dst && parameter != source && counter.is_none() {
            if forwarded(step, &edge.args, *lhs) != parameter || vtype(s, parameter) != ValType::Term {
                return None;
            }
            counter = Some(parameter);
        } else if forwarded(step, &edge.args, back) != expected {
            return None;
        }
    }
    counter
}

fn forwarded(block: &SsaBlock, args: &[ValId], v: ValId) -> ValId {
    match block.params.iter().position(|&parameter| parameter == v) {
        Some(i) => args[i],
        None => v,
    }
}

fn emit_scan(
    s: &mut Sel,
    block: u32,
    scan: Scan,
    data: u8,
    temp: u8,
    retained_base: Option<u8>,
) -> Result<(), CompileError> {
    let word = s.ri.s0;
    let reds = s.ri.reds;
    let scalar = new_label(s);
    let short = new_label(s);
    let partial = new_label(s);
    let bits = BATCH * 8;
    // With fewer reductions, let the scalar path yield at the exact iteration.
    emit(s, MachOp::CmpRI { a: reds, imm: scan.reductions / BATCH });
    emit(s, MachOp::Jcc { cond: Cond::Le, label: scalar });
    let ctx = heap_bs_context(s, scan.source, scalar)?;
    let position = boxed_word_offset(SUB_BIN_OFFSET);
    let remaining = boxed_word_offset(SUB_BIN_SIZE);
    if retained_base.is_none() {
        load_remaining(s, temp, ctx, remaining, scalar);
    }
    emit(s, MachOp::Load { dst: word, base: ctx, off: position });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: word, imm: 7 });
    emit(s, MachOp::CmpRI { a: word, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: scalar });
    let base = retained_base.unwrap_or(data);
    heap_bs_direct_data(s, ctx, base, word, scalar);
    let batch = if retained_base.is_some() {
        // Full batches stay byte-aligned and only update the cursor and length.
        // No safepoint can move the context or its backing storage in this loop.
        let label = new_label(s);
        emit(s, MachOp::Label(label));
        load_remaining(s, temp, ctx, remaining, scalar);
        Some(label)
    } else {
        None
    };
    emit(s, MachOp::Load { dst: word, base: ctx, off: position });
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: word, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: word, amt: clear + 3 });
    emit(s, MachOp::CmpRI { a: temp, imm: bits });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: short });
    emit(s, MachOp::CmpRI { a: reds, imm: scan.reductions });
    emit(s, MachOp::Jcc { cond: Cond::Le, label: short });
    emit(s, MachOp::LoadIdx { dst: word, base, index: word, size: BATCH as u8 });
    byte_checks(s, word, data, temp, &scan, partial);

    get_into(s, scan.counter, data)?;
    tag_check(s, data, word, TAG_SMALL_MASK as i32, TAG_SMALL as i32, scalar);
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: data, imm: BATCH << SMALL_SHIFT });
    emit(s, MachOp::Jcc { cond: Cond::Ovf, label: scalar });
    put(s, scan.counter, data)?;
    for (offset, op) in [(position, AluOp::Add), (remaining, AluOp::Sub)] {
        emit(s, MachOp::Load { dst: word, base: ctx, off: offset });
        emit(s, MachOp::AluRI { op, dst: word, imm: bits });
        emit(s, MachOp::Store { src: word, base: ctx, off: offset });
    }
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: reds, imm: scan.reductions });
    if let Some(label) = batch {
        emit(s, MachOp::CmpRI { a: reds, imm: scan.reductions / BATCH });
        emit(s, MachOp::Jcc { cond: Cond::Gt, label });
    } else {
        emit(s, MachOp::Jmp { label: block });
    }
    emit(s, MachOp::Label(scalar));
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(short));
    emit_short_word(s, &scan, base, temp, partial);
    emit(s, MachOp::Label(partial));
    let result = emit_partial_word(s, &scan, ctx, data, temp, scalar);
    s.in_cold = was_cold;
    result
}

fn load_remaining(s: &mut Sel, temp: u8, ctx: u8, remaining: i32, scalar: u32) {
    emit(s, MachOp::Load { dst: temp, base: ctx, off: remaining });
    emit(s, MachOp::CmpRI { a: temp, imm: 8 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: scalar });
}

fn emit_short_word(s: &mut Sel, scan: &Scan, base: u8, remaining: u8, partial: u32) {
    let word = s.ri.s0;
    let reds = s.ri.reds;
    let cost = scan.reductions / BATCH;
    for size in [4u8, 2, 1] {
        let bits = i32::from(size) * 8;
        let next = new_label(s);
        if size != 1 {
            emit(s, MachOp::CmpRI { a: remaining, imm: bits });
            emit(s, MachOp::Jcc { cond: Cond::Ult, label: next });
            emit(s, MachOp::CmpRI { a: reds, imm: cost * i32::from(size) });
            emit(s, MachOp::Jcc { cond: Cond::Le, label: next });
        }
        emit(s, MachOp::LoadIdx { dst: word, base, index: word, size });
        // Fill unread high bytes with a value outside the admitted byte class.
        // The prefix parser must stop at the end of this bounded load.
        emit(s, MachOp::MovRI { dst: remaining, imm: u64::MAX << bits });
        emit(s, MachOp::AluRR { op: AluOp::Or, dst: word, src: remaining });
        if size != 1 {
            emit(s, MachOp::Jmp { label: partial });
        }
        emit(s, MachOp::Label(next));
    }
}

fn emit_partial_word(
    s: &mut Sel,
    scan: &Scan,
    ctx: u8,
    count: u8,
    temp: u8,
    scalar: u32,
) -> Result<(), CompileError> {
    // The checked load is still in the scratch register. Count its accepted
    // prefix so an exception near the end of a word only probes it once.
    let word = s.ri.s0;
    let reds = s.ri.reds;
    let advance = new_label(s);
    for lane in 0..BATCH {
        if lane != 0 {
            emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: word, amt: 8 });
        }
        emit(s, MachOp::MovRI { dst: count, imm: lane as u64 });
        emit(s, MachOp::MovRR { dst: temp, src: word });
        emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 255 });
        emit(s, MachOp::CmpRI { a: temp, imm: 127 });
        emit(s, MachOp::Jcc { cond: Cond::Ugt, label: advance });
        if scan.lower != 0 {
            emit(s, MachOp::CmpRI { a: temp, imm: i32::from(scan.lower) });
            emit(s, MachOp::Jcc { cond: Cond::Ult, label: advance });
        }
        for &byte in &scan.omitted {
            emit(s, MachOp::CmpRI { a: temp, imm: i32::from(byte) });
            emit(s, MachOp::Jcc { cond: Cond::Eq, label: advance });
        }
    }
    // A wholly accepted word took the other edge of the word check.
    emit(s, MachOp::Jmp { label: scalar });
    emit(s, MachOp::Label(advance));
    emit(s, MachOp::CmpRI { a: count, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: scalar });
    get_into(s, scan.counter, temp)?;
    tag_check(s, temp, word, TAG_SMALL_MASK as i32, TAG_SMALL as i32, scalar);
    emit(s, MachOp::MovRR { dst: word, src: count });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: word, amt: SMALL_SHIFT as u8 });
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: temp, src: word });
    emit(s, MachOp::Jcc { cond: Cond::Ovf, label: scalar });
    put(s, scan.counter, temp)?;
    let cost = scan.reductions / BATCH;
    if cost == 1 {
        emit(s, MachOp::AluRR { op: AluOp::Sub, dst: reds, src: count });
    } else {
        emit(s, MachOp::MovRI { dst: temp, imm: cost as u64 });
        emit(s, MachOp::AluRR { op: AluOp::Mul, dst: temp, src: count });
        emit(s, MachOp::AluRR { op: AluOp::Sub, dst: reds, src: temp });
    }
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: count, amt: 3 });
    for (field, op) in [(SUB_BIN_OFFSET, AluOp::Add), (SUB_BIN_SIZE, AluOp::Sub)] {
        let offset = boxed_word_offset(field);
        emit(s, MachOp::Load { dst: word, base: ctx, off: offset });
        emit(s, MachOp::AluRR { op, dst: word, src: count });
        emit(s, MachOp::Store { src: word, base: ctx, off: offset });
    }
    emit(s, MachOp::Jmp { label: scalar });
    Ok(())
}

fn byte_checks(s: &mut Sel, word: u8, data: u8, temp: u8, scan: &Scan, scalar: u32) {
    emit(s, MachOp::MovRR { dst: temp, src: word });
    emit(s, MachOp::MovRI { dst: data, imm: HIGH_BITS });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: temp, src: data });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: scalar });
    if scan.lower != 0 {
        // Inputs are at most 127, so adding this bias cannot carry across lanes.
        emit(s, MachOp::MovRR { dst: temp, src: word });
        emit(s, MachOp::MovRI { dst: data, imm: LANES * u64::from(128 - scan.lower) });
        emit(s, MachOp::AluRR { op: AluOp::Add, dst: temp, src: data });
        require_high_bits(s, temp, data, scalar);
    }
    for &byte in &scan.omitted {
        emit(s, MachOp::MovRR { dst: temp, src: word });
        emit(s, MachOp::MovRI { dst: data, imm: LANES * u64::from(byte) });
        emit(s, MachOp::AluRR { op: AluOp::Xor, dst: temp, src: data });
        // Set each lane's high bit to prevent borrow. Only lanes equal to
        // the excluded byte lose their high bit when subtracting one.
        emit(s, MachOp::MovRI { dst: data, imm: HIGH_BITS });
        emit(s, MachOp::AluRR { op: AluOp::Or, dst: temp, src: data });
        emit(s, MachOp::MovRI { dst: data, imm: LANES });
        emit(s, MachOp::AluRR { op: AluOp::Sub, dst: temp, src: data });
        require_high_bits(s, temp, data, scalar);
    }
}

fn require_high_bits(s: &mut Sel, temp: u8, mask: u8, scalar: u32) {
    emit(s, MachOp::MovRI { dst: mask, imm: HIGH_BITS });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: temp, src: mask });
    emit(s, MachOp::CmpRR { a: temp, b: mask });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: scalar });
}
