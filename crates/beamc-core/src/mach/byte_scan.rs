//! Batch iterations of a byte switch whose loop edge only advances a counter.

use super::hot_path::{boxed_word_offset, heap_bs_aligned_position, heap_bs_direct_data};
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
    class: ByteClass,
}

struct ByteClass {
    lower: u8,
    upper: u8,
    omitted: Vec<u8>,
    // Empty for a single interval or compact ASCII class.
    ranges: Vec<(u8, u8)>,
}

impl ByteClass {
    fn coverage(&self) -> usize {
        if self.ranges.is_empty() {
            usize::from(self.upper) + 1 - usize::from(self.lower) - self.omitted.len()
        } else {
            let mut total = 0;
            let mut i = 0;
            while i < self.ranges.len() {
                let (lo, hi) = self.ranges[i];
                total += usize::from(hi) + 1 - usize::from(lo);
                i += 1;
            }
            total
        }
    }

    fn padding(&self) -> Option<u8> {
        if self.upper < u8::MAX {
            Some(u8::MAX)
        } else if self.lower > 0 {
            Some(0)
        } else if !self.ranges.is_empty() {
            Some(self.ranges[0].1 + 1)
        } else {
            None
        }
    }
}

struct ScanExit {
    advance: u32,
    scalar: u32,
    full_batch: Option<u32>,
}

struct ScanScratch {
    data: u8,
    temp: u8,
    retained_base: Option<u8>,
    aux: Option<u8>,
}

pub(super) fn select(s: &mut Sel, block: usize) -> Result<(), CompileError> {
    if block == 0 {
        return Ok(());
    }
    s.cur_k = 0;
    let Some(scan) = find_scan(s, &s.f.blocks[block]) else {
        return Ok(());
    };
    let Some(source) = s.locs[scan.source.0 as usize] else {
        return Ok(());
    };
    let Some(counter) = s.locs[scan.counter.0 as usize] else {
        return Ok(());
    };
    let Some(scratch) = scan_scratch(s.target, s.ri.alloc, &s.locs, s.det.after(0), source, counter) else {
        return Ok(());
    };
    emit_scan(s, block as u32, scan, scratch)
}

fn scan_scratch(
    target: Target,
    registers: &[u8],
    locs: &[Option<PhysLoc>],
    live: &[ValId],
    source: PhysLoc,
    counter: PhysLoc,
) -> Option<ScanScratch> {
    let mut scratch = [0; 4];
    let mut reg_index = 0;
    let mut used = 0;
    while reg_index < registers.len() && used < scratch.len() {
        let reg = registers[reg_index];
        if !is_csr(target, reg)
            && !uses_register(locs, live, reg)
            && source != PhysLoc::Reg(reg)
            && counter != PhysLoc::Reg(reg)
        {
            scratch[used] = reg;
            used += 1;
        }
        reg_index += 1;
    }
    if used < 2 {
        return None;
    }
    let retained_base = if used >= 3 { Some(scratch[2]) } else { None };
    let aux = if used == 4 { Some(scratch[3]) } else { None };
    Some(ScanScratch { data: scratch[0], temp: scratch[1], retained_base, aux })
}

fn find_scan(s: &Sel, header: &SsaBlock) -> Option<Scan> {
    // The fast entry proves that the source is already a match context.
    // If that check fails, the scalar path still handles any start-match edge.
    if header.instrs.len() != 4 {
        return None;
    }
    let SsaInstr::RedsCheck { cost } = &header.instrs[0] else { return None };
    let cost = *cost;
    let Some((source, context)) = scan_start_match(&header.instrs[1]) else {
        return None;
    };
    let Some(enough) = scan_byte_bound(&header.instrs[3], context) else { return None };
    if cost == 0 || cost > 4095 || !scan_saves_position(&header.instrs[2], context)
        || !header.params.contains(&source) || vtype(s, source) != ValType::Term
        || s.webs.of(source) != BS_WEB_NONE || s.webs.of(context) != BS_WEB_NONE
    {
        return None;
    }
    let SsaTerm::Branch { cond, then_bb, then_args, .. } = &header.term else {
        return None;
    };
    let Some(read) = s.f.blocks.get(then_bb.0 as usize) else { return None };
    if *cond != enough || !then_args.is_empty() || !read.params.is_empty() || read.instrs.len() != 1 {
        return None;
    }
    let Some(byte) = scan_byte_value(&s.plan.consts, &read.instrs[0], context) else { return None };
    let SsaTerm::Switch { val, kind: SwitchKind::Exact, cases, .. } = &read.term else {
        return None;
    };
    if *val != byte {
        return None;
    }
    let Some((counter, class)) = scan_edge(s.f, &s.plan.consts, header.id, &header.params, source, context, cases)
    else { return None };
    Some(Scan { source, counter, reductions: cost as i32 * BATCH, class })
}

fn scan_start_match(ins: &SsaInstr) -> Option<(ValId, ValId)> {
    let SsaInstr::Prim { dsts, op: PrimOp::BsStartMatch, args, .. } = ins else { return None };
    if args.len() != 1 || dsts.len() != 1 {
        return None;
    }
    Some((args[0], dsts[0]))
}

fn scan_saves_position(ins: &SsaInstr, context: ValId) -> bool {
    let SsaInstr::Prim { dsts, op: PrimOp::BsGetPosition, args, fail: None } = ins else {
        return false;
    };
    dsts.len() == 1 && args.len() == 1 && args[0] == context
}

fn scan_byte_bound(ins: &SsaInstr, context: ValId) -> Option<ValId> {
    let SsaInstr::Prim {
        dsts, op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 }, args, fail: None,
    } = ins else { return None };
    if dsts.len() != 1 || args.len() != 1 || args[0] != context {
        return None;
    }
    Some(dsts[0])
}

fn scan_byte_value(consts: &[Option<u64>], ins: &SsaInstr, context: ValId) -> Option<ValId> {
    let SsaInstr::Prim { dsts, op, args, fail: None } = ins else { return None };
    if dsts.len() != 1 || args.len() != 2 || args[0] != context
        || !matches!(op, PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 })
        || bs_const_bits(consts, op, args) != 8
    {
        return None;
    }
    Some(dsts[0])
}

fn scan_edge(
    f: &SsaFunction,
    consts: &[Option<u64>],
    header: BlockId,
    params: &[ValId],
    source: ValId,
    context: ValId,
    cases: &[SwitchCase],
) -> Option<(ValId, ByteClass)> {
    let mut bytes = [None; 256];
    let mut case_index = 0;
    while case_index < cases.len() {
        if let Some(byte) = scan_case_byte(cases[case_index].key) {
            if bytes[byte].is_some() {
                return None;
            }
            bytes[byte] = Some(case_index);
        }
        case_index += 1;
    }
    let mut seen = [false; 256];
    let mut best: Option<(ValId, ByteClass)> = None;
    let mut best_coverage = 0;
    let mut byte_index = 0;
    while byte_index < bytes.len() {
        let first = byte_index;
        let case = bytes[first];
        byte_index += 1;
        if seen[first] {
            continue;
        }
        let Some(edge) = case else {
            continue;
        };
        let class = edge_class(cases, &bytes, &mut seen, first, edge);
        let coverage = class.coverage();
        if coverage <= best_coverage {
            continue;
        }
        if let Some(counter) = loop_counter(f, consts, header, params, source, context, cases, edge) {
            best_coverage = coverage;
            best = Some((counter, class));
        }
    }
    best
}

fn scan_case_byte(key: SwitchKey) -> Option<usize> {
    match key {
        SwitchKey::Small(value @ 0..=255) => Some(value as usize),
        _ => None,
    }
}

fn edge_class(
    cases: &[SwitchCase],
    bytes: &[Option<usize>; 256],
    seen: &mut [bool; 256],
    first: usize,
    edge: usize,
) -> ByteClass {
    let mut last = first;
    let mut total = 0;
    let mut start = None;
    let mut ranges = Vec::new();
    let mut byte_index = first;
    while byte_index < bytes.len() {
        let byte = byte_index;
        byte_index += 1;
        if byte_has_edge(cases, bytes[byte], edge) {
            seen[byte] = true;
            last = byte;
            total += 1;
            if start.is_none() {
                start = Some(byte as u8);
            }
        } else if let Some(lo) = start.take() {
            ranges.push((lo, (byte - 1) as u8));
        }
    }
    if let Some(lo) = start {
        ranges.push((lo, last as u8));
    }
    let mut omitted = Vec::new();
    if ranges.len() == 1 {
        ranges.clear();
    } else if last < 128 && last + 1 - first - total <= 3 {
        let mut byte_index = first;
        while byte_index < last {
            let byte = byte_index;
            byte_index += 1;
            if !byte_has_edge(cases, bytes[byte], edge) {
                omitted.push(byte as u8);
            }
        }
        ranges.clear();
    }
    ByteClass { lower: first as u8, upper: last as u8, omitted, ranges }
}

fn byte_has_edge(cases: &[SwitchCase], byte_case: Option<usize>, edge: usize) -> bool {
    let Some(i) = byte_case else { return false };
    cases[i].target == cases[edge].target && cases[i].args == cases[edge].args
}

fn loop_counter(
    f: &SsaFunction,
    consts: &[Option<u64>],
    header: BlockId,
    params: &[ValId],
    source: ValId,
    context: ValId,
    cases: &[SwitchCase],
    case_index: usize,
) -> Option<ValId> {
    let edge = &cases[case_index];
    let Some(step) = f.blocks.get(edge.target.0 as usize) else { return None };
    let SsaTerm::Jump { target, args } = &step.term else {
        return None;
    };
    if *target != header || step.params.len() != edge.args.len() || args.len() != params.len() {
        return None;
    }
    let first = next_scan_instruction(&step.instrs, 0);
    let Some(SsaInstr::Add { dst, lhs, rhs, overflow: None }) = step.instrs.get(first) else {
        return None;
    };
    let next = next_scan_instruction(&step.instrs, first + 1);
    let rhs_index = rhs.0 as usize;
    if next < step.instrs.len() || rhs_index >= consts.len() || consts[rhs_index] != encode_small(1) {
        return None;
    }
    scan_counter_parameter(
        params, args, &step.params, &edge.args, &f.val_types, source, context, *dst, *lhs,
    )
}

fn scan_counter_parameter(
    params: &[ValId],
    back_args: &[ValId],
    step_params: &[ValId],
    edge_args: &[ValId],
    types: &[ValType],
    source: ValId,
    context: ValId,
    dst: ValId,
    lhs: ValId,
) -> Option<ValId> {
    let mut counter = None;
    let mut i = 0;
    while i < params.len() {
        let parameter = params[i];
        let back = back_args[i];
        let expected = if parameter == source { context } else { parameter };
        if back == dst && parameter != source && counter.is_none() {
            if forwarded(step_params, edge_args, lhs) != parameter || types[parameter.0 as usize] != ValType::Term {
                break;
            }
            counter = Some(parameter);
        } else if forwarded(step_params, edge_args, back) != expected {
            break;
        }
        i += 1;
    }
    if i == params.len() { counter } else { None }
}

fn next_scan_instruction(instrs: &[SsaInstr], mut index: usize) -> usize {
    while index < instrs.len() && matches!(&instrs[index], SsaInstr::Line { .. }) {
        index += 1;
    }
    index
}

fn forwarded(params: &[ValId], args: &[ValId], v: ValId) -> ValId {
    match value_index(params, v) {
        Some(i) => args[i],
        None => v,
    }
}

fn emit_scan(s: &mut Sel, block: u32, scan: Scan, scratch: ScanScratch) -> Result<(), CompileError> {
    let ScanScratch { data, temp, retained_base, aux } = scratch;
    let word = s.ri.s0;
    let reds = s.ri.reds;
    let scalar = new_label(s);
    let short = new_label(s);
    let partial = new_label(s);
    let bits = BATCH * 8;
    // With fewer reductions, let the scalar path yield at the exact iteration.
    emit(s, MachOp::CmpRI { a: reds, imm: scan.reductions / BATCH });
    emit(s, MachOp::Jcc { cond: Cond::Le, label: scalar });
    // Verify the counter is a small integer once before entering the batch loop;
    // every batch/partial increment preserves TAG_SMALL on non-overflow.
    let counter_reg = get(s, scan.counter, data)?;
    tag_check(s, counter_reg, word, TAG_SMALL_MASK as i32, TAG_SMALL as i32, scalar);
    match_read::remember_heap_context(s, scan.source, false);
    let ctx = heap_bs_aligned_position(s, scan.source, temp, word, scalar)?;
    let position = boxed_word_offset(SUB_BIN_OFFSET);
    let remaining = boxed_word_offset(SUB_BIN_SIZE);
    let base = retained_base.unwrap_or(data);
    heap_bs_direct_data(s, ctx, base, word, scalar);
    emit(s, MachOp::MovRR { dst: word, src: temp });
    let batch = emit_scan_batch_label(s, retained_base.is_some());
    emit(s, MachOp::Load { dst: temp, base: ctx, off: remaining });
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: word, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: word, amt: clear + 3 });
    emit(s, MachOp::CmpRI { a: temp, imm: bits });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: short });
    emit(s, MachOp::CmpRI { a: reds, imm: scan.reductions });
    emit(s, MachOp::Jcc { cond: Cond::Le, label: short });
    emit(s, MachOp::LoadIdx { dst: word, base, index: word, size: BATCH as u8 });
    let disjoint = !scan.class.ranges.is_empty();
    let fused_ascii = !disjoint
        && scan.class.padding().is_some()
        && scan.class.upper < 128
        && (scan.class.omitted.is_empty() || aux.is_some());
    let high_bits_reg = if ctx != s.ri.s1 { Some(s.ri.s1) } else { None };
    let partial_prefix = scan_prefix_label(s, fused_ascii);
    let advance = new_label(s);
    if disjoint {
        // Test every lane against the whole class from one bounded load.
        emit(s, MachOp::Jmp { label: partial });
    } else {
        if let Some(prefix_label) = partial_prefix {
            // Compute the per-lane ASCII rejection mask once: `data == 0` accepts
            // all 8 lanes in one branch, and `data != 0` jumps straight to the
            // hot branchless prefix counter without recomputing the mask.
            compute_ascii_bad_mask(s, word, data, temp, aux, high_bits_reg, &scan.class);
            emit(s, MachOp::CmpRI { a: data, imm: 0 });
            emit(s, MachOp::Jcc { cond: Cond::Ne, label: prefix_label });
        } else {
            byte_checks(s, word, data, temp, &scan, partial);
        }

        get_into(s, scan.counter, data)?;
        emit(s, MachOp::AluRI { op: AluOp::Add, dst: data, imm: BATCH << SMALL_SHIFT });
        emit(s, MachOp::Jcc { cond: Cond::Ovf, label: scalar });
        put(s, scan.counter, data)?;
        // Leave the updated position in `word` for the next full batch.
        let updates = [(remaining, AluOp::Sub), (position, AluOp::Add)];
        let mut i = 0;
        while i < updates.len() {
            let (offset, op) = updates[i];
            i += 1;
            emit(s, MachOp::Load { dst: word, base: ctx, off: offset });
            emit(s, MachOp::AluRI { op, dst: word, imm: bits });
            emit(s, MachOp::Store { src: word, base: ctx, off: offset });
        }
        emit(s, MachOp::AluRI { op: AluOp::Sub, dst: reds, imm: scan.reductions });
        emit_scan_reentry(s, batch, partial_prefix.is_some(), scalar, block, scan.reductions / BATCH);
        if let Some(prefix_label) = partial_prefix {
            // Every string exits through the partial-prefix path once; keep it
            // inline right before `scalar` so it falls through with no cold jump.
            emit(s, MachOp::Label(prefix_label));
            // `data` is non-zero with bit 7 set in each rejected lane; lane 0
            // rejected (`count == 0`) iff `(data & 0x80) != 0`. Bail before the
            // SWAR prefix multiply when zero bytes can advance.
            emit(s, MachOp::MovRR { dst: temp, src: data });
            emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 0x80 });
            emit(s, MachOp::CmpRI { a: temp, imm: 0 });
            emit(s, MachOp::Jcc { cond: Cond::Ne, label: scalar });
            let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
            write_mask_prefix(ops, data, temp);
            emit_advance(s, &scan, ctx, data, temp, advance, scalar, None, true, false)?;
        }
    }
    emit(s, MachOp::Label(scalar));
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(short));
    emit(s, MachOp::CmpRI { a: temp, imm: 8 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: scalar });
    emit_short_word(s, &scan, base, temp, data, partial, advance);
    emit(s, MachOp::Label(partial));
    let result = if let Some(prefix_label) = partial_prefix {
        compute_ascii_bad_mask(s, word, data, temp, aux, high_bits_reg, &scan.class);
        emit(s, MachOp::Jmp { label: prefix_label });
        Ok(())
    } else {
        let exit = ScanExit {
            advance,
            scalar,
            full_batch: if disjoint { Some(batch.unwrap_or(block)) } else { None },
        };
        emit_partial_word(s, &scan, ctx, data, temp, aux, high_bits_reg, exit)
    };
    s.in_cold = was_cold;
    result
}

fn emit_scan_reentry(
    s: &mut Sel,
    batch: Option<u32>,
    partial_prefix: bool,
    scalar: u32,
    block: u32,
    cost: i32,
) {
    let Some(label) = batch else {
        emit(s, MachOp::Jmp { label: block });
        return;
    };
    let reds = s.ri.reds;
    emit(s, MachOp::CmpRI { a: reds, imm: cost });
    emit(s, MachOp::Jcc { cond: Cond::Gt, label });
    if partial_prefix {
        emit(s, MachOp::Jmp { label: scalar });
    }
}

fn emit_scan_batch_label(s: &mut Sel, retained: bool) -> Option<u32> {
    if !retained {
        return None;
    }
    // Full batches stay byte-aligned. No safepoint can move their backing storage.
    let label = new_label(s);
    emit(s, MachOp::Label(label));
    Some(label)
}

fn scan_prefix_label(s: &mut Sel, fused: bool) -> Option<u32> {
    if fused {
        return Some(new_label(s));
    }
    None
}

fn emit_short_word(
    s: &mut Sel,
    scan: &Scan,
    base: u8,
    remaining: u8,
    count: u8,
    partial: u32,
    advance: u32,
) {
    let padding = scan.class.padding();
    let cost = scan.reductions / BATCH;
    let regs = (base, remaining, count);
    let labels = (partial, advance);
    emit_sized_short_word(s, regs, labels, cost, padding, 4);
    emit_sized_short_word(s, regs, labels, cost, padding, 2);
    emit_sized_short_word(s, regs, labels, cost, padding, 1);
}

fn emit_sized_short_word(
    s: &mut Sel,
    (base, remaining, count): (u8, u8, u8),
    (partial, advance): (u32, u32),
    cost: i32,
    padding: Option<u8>,
    size: u8,
) {
    let word = s.ri.s0;
    let next = new_label(s);
    check_short_word_size(s, remaining, cost, size, next);
    if let Some(padding) = padding {
        emit(s, MachOp::LoadIdx { dst: word, base, index: word, size });
        pad_short_word(s, word, remaining, padding, size);
        emit_scan_jump(s, size != 1, partial);
    } else {
        // The length and reductions checks suffice when every byte matches.
        emit(s, MachOp::MovRI { dst: count, imm: u64::from(size) });
        emit(s, MachOp::Jmp { label: advance });
    }
    emit(s, MachOp::Label(next));
}

fn check_short_word_size(s: &mut Sel, remaining: u8, cost: i32, size: u8, next: u32) {
    if size != 1 {
        let reds = s.ri.reds;
        emit(s, MachOp::CmpRI { a: remaining, imm: size as i32 * 8 });
        emit(s, MachOp::Jcc { cond: Cond::Ult, label: next });
        emit(s, MachOp::CmpRI { a: reds, imm: cost * size as i32 });
        emit(s, MachOp::Jcc { cond: Cond::Le, label: next });
    }
}

fn pad_short_word(s: &mut Sel, word: u8, remaining: u8, padding: u8, size: u8) {
    if padding != 0 {
        // A rejected byte makes the prefix end at the bounded load.
        let imm = (LANES * u64::from(padding)) << (size as u32 * 8);
        emit(s, MachOp::MovRI { dst: remaining, imm });
        emit(s, MachOp::AluRR { op: AluOp::Or, dst: word, src: remaining });
    }
}

fn emit_partial_word(
    s: &mut Sel,
    scan: &Scan,
    ctx: u8,
    count: u8,
    temp: u8,
    aux: Option<u8>,
    high_bits_reg: Option<u8>,
    exit: ScanExit,
) -> Result<(), CompileError> {
    let ScanExit { advance, scalar, full_batch } = exit;
    // The checked load is still in the scratch register. Count its accepted
    // prefix so an exception near the end of a word only probes it once.
    let word = s.ri.s0;
    let needs_prefix = scan.class.padding().is_some();
    let mut output = take_emission(s);
    if !scan.class.ranges.is_empty() {
        emit_disjoint_lanes(&mut output, &scan.class.ranges, word, count, temp, advance);
    } else if needs_prefix
        && scan.class.upper < 128
        && (scan.class.omitted.is_empty() || aux.is_some())
    {
        // Compute a single per-lane rejection mask and count the accepted
        // prefix without branches.
        write_ascii_prefix(&mut output, word, count, temp, aux, high_bits_reg, &scan.class);
    } else if needs_prefix {
        emit_partial_lanes(&mut output, &scan.class, word, count, temp, advance);
        // A wholly accepted word took the other edge of the word check.
        emit_mach_op(&mut output, MachOp::Jmp { label: scalar });
    }
    restore_emission(s, output);
    emit_advance(s, scan, ctx, count, temp, advance, scalar, full_batch, false, needs_prefix)
}

fn emit_partial_lanes(
    output: &mut MachEmission,
    class: &ByteClass,
    word: u8,
    count: u8,
    temp: u8,
    advance: u32,
) {
    let mut lane = 0;
    while lane < BATCH {
        extract_scan_lane(output, word, count, temp, lane);
        check_partial_lane_bounds(output, temp, class.lower, class.upper, advance);
        let mut omitted_index = 0;
        while omitted_index < class.omitted.len() {
            let byte = class.omitted[omitted_index];
            omitted_index += 1;
            emit_mach_op(output, MachOp::CmpRI { a: temp, imm: byte as i32 });
            emit_mach_op(output, MachOp::Jcc { cond: Cond::Eq, label: advance });
        }
        lane += 1;
    }
}

fn check_partial_lane_bounds(output: &mut MachEmission, lane: u8, lower: u8, upper: u8, advance: u32) {
    if upper != u8::MAX {
        emit_mach_op(output, MachOp::CmpRI { a: lane, imm: upper as i32 });
        emit_mach_op(output, MachOp::Jcc { cond: Cond::Ugt, label: advance });
    }
    if lower != 0 {
        emit_mach_op(output, MachOp::CmpRI { a: lane, imm: lower as i32 });
        emit_mach_op(output, MachOp::Jcc { cond: Cond::Ult, label: advance });
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_advance(
    s: &mut Sel,
    scan: &Scan,
    ctx: u8,
    count: u8,
    temp: u8,
    advance: u32,
    scalar: u32,
    full_batch: Option<u32>,
    fallthrough_scalar: bool,
    check_empty: bool,
) -> Result<(), CompileError> {
    let word = s.ri.s0;
    let reds = s.ri.reds;
    emit(s, MachOp::Label(advance));
    check_empty_prefix(s, check_empty, count, scalar);
    get_into(s, scan.counter, temp)?;
    emit(s, MachOp::MovRR { dst: word, src: count });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: word, amt: SMALL_SHIFT as u8 });
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: temp, src: word });
    emit(s, MachOp::Jcc { cond: Cond::Ovf, label: scalar });
    put(s, scan.counter, temp)?;
    let cost = scan.reductions / BATCH;
    debit_scan_reductions(s, reds, count, temp, cost);
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: count, amt: 3 });
    update_scan_context(s, ctx, word, count, boxed_word_offset(SUB_BIN_SIZE), AluOp::Sub);
    update_scan_context(s, ctx, word, count, boxed_word_offset(SUB_BIN_OFFSET), AluOp::Add);
    advance_full_batch(s, full_batch, count, reds, cost, scalar);
    emit_scan_jump(s, !fallthrough_scalar, scalar);
    Ok(())
}

fn update_scan_context(s: &mut Sel, ctx: u8, word: u8, count: u8, offset: i32, op: AluOp) {
    emit(s, MachOp::Load { dst: word, base: ctx, off: offset });
    emit(s, MachOp::AluRR { op, dst: word, src: count });
    emit(s, MachOp::Store { src: word, base: ctx, off: offset });
}

fn advance_full_batch(s: &mut Sel, full_batch: Option<u32>, count: u8, reds: u8, cost: i32, scalar: u32) {
    if let Some(label) = full_batch {
        emit(s, MachOp::CmpRI { a: count, imm: BATCH * 8 });
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: scalar });
        emit(s, MachOp::CmpRI { a: reds, imm: cost });
        emit(s, MachOp::Jcc { cond: Cond::Gt, label });
    }
}

fn emit_scan_jump(s: &mut Sel, needed: bool, label: u32) {
    if needed {
        emit(s, MachOp::Jmp { label });
    }
}

fn debit_scan_reductions(s: &mut Sel, reds: u8, count: u8, temp: u8, cost: i32) {
    if cost == 1 {
        emit(s, MachOp::AluRR { op: AluOp::Sub, dst: reds, src: count });
        return;
    }
    emit(s, MachOp::MovRI { dst: temp, imm: cost as u64 });
    emit(s, MachOp::AluRR { op: AluOp::Mul, dst: temp, src: count });
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: reds, src: temp });
}

fn check_empty_prefix(s: &mut Sel, needs_prefix: bool, count: u8, scalar: u32) {
    if needs_prefix {
        emit(s, MachOp::CmpRI { a: count, imm: 0 });
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: scalar });
    }
}

fn extract_scan_lane(output: &mut MachEmission, word: u8, count: u8, temp: u8, lane: i32) {
    if lane != 0 {
        emit_mach_op(output, MachOp::Shift { op: ShiftOp::Shr, dst: word, amt: 8 });
    }
    emit_mach_op(output, MachOp::MovRI { dst: count, imm: lane as u64 });
    emit_mach_op(output, MachOp::MovRR { dst: temp, src: word });
    emit_mach_op(output, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 255 });
}

fn emit_disjoint_lanes(
    output: &mut MachEmission,
    ranges: &[(u8, u8)],
    word: u8,
    count: u8,
    temp: u8,
    advance: u32,
) {
    let mut lane = 0;
    while lane < BATCH {
        extract_scan_lane(output, word, count, temp, lane);
        let accepted = take_label(&mut output.next_label);
        let mut previous = 0;
        let mut range_index = 0;
        while range_index < ranges.len() {
            let (lower, upper) = ranges[range_index];
            range_index += 1;
            // Normalize to the current interval. A byte below its lower bound
            // underflows and so fails the unsigned length check.
            test_scan_interval(output, temp, (lower, upper), previous, accepted);
            previous = lower;
        }
        emit_mach_op(output, MachOp::Jmp { label: advance });
        emit_mach_op(output, MachOp::Label(accepted));
        lane += 1;
    }
    emit_mach_op(output, MachOp::MovRI { dst: count, imm: BATCH as u64 });
}

fn test_scan_interval(output: &mut MachEmission, temp: u8, (lower, upper): (u8, u8), previous: u8, accepted: u32) {
    if lower != previous {
        emit_mach_op(output, MachOp::AluRI { op: AluOp::Sub, dst: temp, imm: (lower - previous) as i32 });
    }
    emit_mach_op(output, MachOp::CmpRI { a: temp, imm: (upper - lower) as i32 });
    emit_mach_op(output, MachOp::Jcc { cond: Cond::Ule, label: accepted });
}

/// Compute a per-lane rejection mask for an ASCII `ByteClass` (`upper < 128`).
/// Each byte lane in `bad` has bit 7 (`0x80`) set iff that lane is rejected, and
/// all other bits are zero. Clobbers `word`, `temp`, and (if `omitted` is non-empty) `aux`.
fn compute_ascii_bad_mask(
    s: &mut Sel,
    word: u8,
    bad: u8,
    temp: u8,
    aux: Option<u8>,
    high_bits_reg: Option<u8>,
    class: &ByteClass,
) {
    let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
    write_ascii_bad_mask(ops, word, bad, temp, aux, high_bits_reg, class);
}

fn write_ascii_prefix(
    output: &mut MachEmission,
    word: u8,
    count: u8,
    temp: u8,
    aux: Option<u8>,
    high_bits_reg: Option<u8>,
    class: &ByteClass,
) {
    let ops = if output.in_cold { &mut output.cold } else { &mut output.hot };
    write_ascii_bad_mask(ops, word, count, temp, aux, high_bits_reg, class);
    write_mask_prefix(ops, count, temp);
}

fn write_ascii_bad_mask(
    ops: &mut Vec<MachOp>,
    word: u8,
    bad: u8,
    temp: u8,
    aux: Option<u8>,
    high_bits_reg: Option<u8>,
    class: &ByteClass,
) {
    ops.push(MachOp::MovRR { dst: bad, src: word });
    if class.lower == 0 && class.upper == 127 && class.omitted.is_empty() {
        ops.push(MachOp::MovRI { dst: temp, imm: HIGH_BITS });
        ops.push(MachOp::AluRR { op: AluOp::And, dst: bad, src: temp });
        return;
    }
    ops.push(MachOp::MovRI { dst: temp, imm: LANES * 127 });
    ops.push(MachOp::AluRR { op: AluOp::And, dst: word, src: temp });
    if class.lower != 0 {
        ops.push(MachOp::MovRI { dst: temp, imm: LANES * u64::from(127 + class.lower) });
        ops.push(MachOp::AluRR { op: AluOp::Sub, dst: temp, src: word });
        ops.push(MachOp::AluRR { op: AluOp::Or, dst: bad, src: temp });
    }
    if class.upper != 127 {
        ops.push(MachOp::MovRI { dst: temp, imm: LANES * u64::from(127 - class.upper) });
        ops.push(MachOp::AluRR { op: AluOp::Add, dst: temp, src: word });
        ops.push(MachOp::AluRR { op: AluOp::Or, dst: bad, src: temp });
    }
    let reuse_hb = if aux.is_some() && !class.omitted.is_empty() { high_bits_reg } else { None };
    if let Some(hb) = reuse_hb {
        ops.push(MachOp::MovRI { dst: hb, imm: HIGH_BITS });
    }
    if let Some(aux) = aux {
        let mut omitted_index = 0;
        while omitted_index < class.omitted.len() {
            let byte = class.omitted[omitted_index];
            omitted_index += 1;
            ops.push(MachOp::MovRI { dst: temp, imm: LANES * u64::from(byte) });
            ops.push(MachOp::AluRR { op: AluOp::Xor, dst: temp, src: word });
            if let Some(hb) = reuse_hb {
                ops.push(MachOp::MovRR { dst: aux, src: hb });
            } else {
                ops.push(MachOp::MovRI { dst: aux, imm: HIGH_BITS });
            }
            ops.push(MachOp::AluRR { op: AluOp::Sub, dst: aux, src: temp });
            ops.push(MachOp::AluRR { op: AluOp::Or, dst: bad, src: aux });
        }
    }
    if let Some(hb) = reuse_hb {
        ops.push(MachOp::AluRR { op: AluOp::And, dst: bad, src: hb });
    } else {
        ops.push(MachOp::MovRI { dst: temp, imm: HIGH_BITS });
        ops.push(MachOp::AluRR { op: AluOp::And, dst: bad, src: temp });
    }
}

/// Find the index (0..=7) of the lowest non-zero lane in a non-zero `HIGH_BITS`-masked
/// rejection word without branches, writing the accepted prefix length into `count`.
fn write_mask_prefix(ops: &mut Vec<MachOp>, count: u8, temp: u8) {
    // `count` has bit 7 (`0x80`) set in each rejected lane and all other bits zero.
    // Isolating the lowest set bit gives `lsb = 0x80 << (8 * k)` for `k in 0..8`.
    // `(lsb - 0x80) & LANES` has `0x01` in lanes `1..=k` (exactly `k` ones),
    // and multiplying by `LANES` sums those `k` bytes into the top byte (bits 56..63).
    ops.push(MachOp::MovRI { dst: temp, imm: 0 });
    ops.push(MachOp::AluRR { op: AluOp::Sub, dst: temp, src: count });
    ops.push(MachOp::AluRR { op: AluOp::And, dst: count, src: temp });
    ops.push(MachOp::AluRI { op: AluOp::Sub, dst: count, imm: 0x80 });
    ops.push(MachOp::MovRI { dst: temp, imm: LANES });
    ops.push(MachOp::AluRR { op: AluOp::And, dst: count, src: temp });
    ops.push(MachOp::AluRR { op: AluOp::Mul, dst: count, src: temp });
    ops.push(MachOp::Shift { op: ShiftOp::Shr, dst: count, amt: 56 });
}

fn byte_checks(s: &mut Sel, word: u8, data: u8, temp: u8, scan: &Scan, scalar: u32) {
    let class = &scan.class;
    let ascii = class.upper < 128;
    let regs = (word, data, temp);
    let mut output = take_emission(s);
    check_scan_ascii(&mut output, regs, ascii, scalar);
    check_scan_lower(&mut output, regs, class.lower, ascii, scalar);
    check_scan_upper(&mut output, regs, class.upper, ascii, scalar);
    check_omitted_bytes(&mut output, regs, &class.omitted, scalar);
    restore_emission(s, output);
}

fn check_omitted_bytes(
    output: &mut MachEmission,
    (word, data, temp): (u8, u8, u8),
    omitted: &[u8],
    scalar: u32,
) {
    let mut omitted_index = 0;
    while omitted_index < omitted.len() {
        let byte = omitted[omitted_index];
        omitted_index += 1;
        emit_mach_op(output, MachOp::MovRR { dst: temp, src: word });
        emit_mach_op(output, MachOp::MovRI { dst: data, imm: LANES * u64::from(byte) });
        emit_mach_op(output, MachOp::AluRR { op: AluOp::Xor, dst: temp, src: data });
        // Both the loaded bytes and the omitted byte are ASCII. In the
        // absence of a zero lane, subtracting one per lane cannot borrow
        // or set a high bit. The first zero lane always sets its high bit,
        // even if its borrow also sets bits in subsequent lanes.
        emit_mach_op(output, MachOp::MovRI { dst: data, imm: LANES });
        emit_mach_op(output, MachOp::AluRR { op: AluOp::Sub, dst: temp, src: data });
        reject_high_bits(output, temp, data, scalar);
    }
}

fn check_scan_ascii(output: &mut MachEmission, (word, data, temp): (u8, u8, u8), ascii: bool, scalar: u32) {
    if ascii {
        emit_mach_op(output, MachOp::MovRR { dst: temp, src: word });
        reject_high_bits(output, temp, data, scalar);
    }
}

fn check_scan_lower(
    output: &mut MachEmission,
    (word, data, temp): (u8, u8, u8),
    lower: u8,
    ascii: bool,
    scalar: u32,
) {
    if lower == 0 {
        return;
    }
    if ascii {
        // ASCII lanes cannot carry into one another when adding a bias.
        add_byte_bias(output, word, temp, data, 128 - lower);
    } else {
        byte_threshold(output, word, temp, data, lower);
    }
    require_high_bits(output, temp, data, scalar);
}

fn check_scan_upper(
    output: &mut MachEmission,
    (word, data, temp): (u8, u8, u8),
    upper: u8,
    ascii: bool,
    scalar: u32,
) {
    if ascii {
        if upper != 127 {
            add_byte_bias(output, word, temp, data, 127 - upper);
            reject_high_bits(output, temp, data, scalar);
        }
        return;
    }
    if upper != u8::MAX {
        byte_threshold(output, word, temp, data, upper + 1);
        reject_high_bits(output, temp, data, scalar);
    }
}

fn add_byte_bias(output: &mut MachEmission, word: u8, temp: u8, mask: u8, bias: u8) {
    emit_mach_op(output, MachOp::MovRR { dst: temp, src: word });
    emit_mach_op(output, MachOp::MovRI { dst: mask, imm: LANES * u64::from(bias) });
    emit_mach_op(output, MachOp::AluRR { op: AluOp::Add, dst: temp, src: mask });
}

// At the high bit of each lane, produce byte >= threshold. Clear the lane
// high bits before adding to avoid carries between neighboring bytes.
fn byte_threshold(output: &mut MachEmission, word: u8, temp: u8, mask: u8, threshold: u8) {
    emit_mach_op(output, MachOp::MovRR { dst: temp, src: word });
    if threshold != 128 {
        emit_mach_op(output, MachOp::MovRI { dst: mask, imm: LANES * 127 });
        emit_mach_op(output, MachOp::AluRR { op: AluOp::And, dst: temp, src: mask });
        let bias = 128 - (threshold & 127);
        emit_mach_op(output, MachOp::MovRI { dst: mask, imm: LANES * u64::from(bias) });
        emit_mach_op(output, MachOp::AluRR { op: AluOp::Add, dst: temp, src: mask });
        // An original high bit makes a low threshold automatically true,
        // and is required to satisfy a high threshold.
        let op = if threshold < 128 { AluOp::Or } else { AluOp::And };
        emit_mach_op(output, MachOp::AluRR { op, dst: temp, src: word });
    }
}

fn reject_high_bits(output: &mut MachEmission, temp: u8, mask: u8, scalar: u32) {
    emit_mach_op(output, MachOp::MovRI { dst: mask, imm: HIGH_BITS });
    emit_mach_op(output, MachOp::AluRR { op: AluOp::And, dst: temp, src: mask });
    emit_mach_op(output, MachOp::CmpRI { a: temp, imm: 0 });
    emit_mach_op(output, MachOp::Jcc { cond: Cond::Ne, label: scalar });
}

fn require_high_bits(output: &mut MachEmission, temp: u8, mask: u8, scalar: u32) {
    emit_mach_op(output, MachOp::MovRI { dst: mask, imm: HIGH_BITS });
    emit_mach_op(output, MachOp::AluRR { op: AluOp::And, dst: temp, src: mask });
    emit_mach_op(output, MachOp::CmpRR { a: temp, b: mask });
    emit_mach_op(output, MachOp::Jcc { cond: Cond::Ne, label: scalar });
}

#[cfg(test)]
mod tests {
    use super::*;

    fn classify(members: &[u8], other: &[u8]) -> ByteClass {
        let edge = SwitchCase {
            key: SwitchKey::Small(i64::from(members[0])),
            target: BlockId(1),
            args: alloc::vec![ValId(0)],
        };
        let different_args = SwitchCase {
            args: alloc::vec![ValId(1)],
            ..edge.clone()
        };
        let mut bytes = [None; 256];
        for &byte in members {
            bytes[usize::from(byte)] = Some(0);
        }
        for &byte in other {
            bytes[usize::from(byte)] = Some(1);
        }
        edge_class(&[edge, different_args], &bytes, &mut [false; 256], usize::from(members[0]), 0)
    }

    #[test]
    fn finds_narrow_byte_interval_with_no_ascii_end() {
        let class = classify(b"0123456789", b"ABC");
        assert_eq!((class.lower, class.upper, class.coverage()), (b'0', b'9', 10));
        assert!(class.omitted.is_empty());
    }

    #[test]
    fn keeps_compact_holes_and_respects_edge_arguments() {
        let class = classify(b"abcdgh", b"ef");
        assert_eq!((class.lower, class.upper, class.coverage()), (b'a', b'h', 6));
        assert_eq!(class.omitted, b"ef");
        let disjoint = classify(b"0129abcdefgh", b"XYZ");
        assert_eq!(disjoint.ranges, [(b'0', b'2'), (b'9', b'9'), (b'a', b'h')]);
        assert_eq!(disjoint.coverage(), 12);
    }

    #[test]
    fn short_load_padding_respects_upper_end_and_full_domain() {
        let high = classify(&[127, 128, 129, 130], &[]);
        assert_eq!((high.lower, high.upper, high.padding()), (127, 130, Some(255)));
        let end = classify(&[253, 254, 255], &[]);
        assert_eq!(end.padding(), Some(0));
        assert_eq!(classify(&[0, 1, 255], &[]).padding(), Some(2));
        let bytes: Vec<u8> = (0..=255).collect();
        let full = classify(&bytes, &[]);
        assert_eq!((full.coverage(), full.padding()), (256, None));
    }

    #[test]
    fn ascii_bad_mask_and_binary_search_match_scalar_semantics() {
        // Mirror the exact SWAR arithmetic emitted by `compute_ascii_bad_mask`
        // and the 3-step binary search emitted by `emit_mask_prefix`.
        let eval_mask = |word: u64, lower: u8, upper: u8, omitted: &[u8]| -> u64 {
            let mut bad = word;
            if lower == 0 && upper == 127 && omitted.is_empty() {
                return bad & HIGH_BITS;
            }
            let a = word & (LANES * 127);
            if lower != 0 {
                bad |= (LANES * u64::from(127 + lower)).wrapping_sub(a);
            }
            if upper != 127 {
                bad |= (LANES * u64::from(127 - upper)).wrapping_add(a);
            }
            for &byte in omitted {
                let diff = a ^ (LANES * u64::from(byte));
                bad |= HIGH_BITS.wrapping_sub(diff);
            }
            bad & HIGH_BITS
        };
        let eval_prefix = |mut bad: u64| -> u64 {
            let mut count = 0u64;
            if (bad << 32) == 0 {
                bad >>= 32;
                count += 4;
            }
            if (bad & 0xFFFF) == 0 {
                bad >>= 16;
                count += 2;
            }
            if (bad & 0xFF) == 0 {
                count += 1;
            }
            count
        };

        let classes: &[(u8, u8, &[u8])] = &[
            (0x20, 0x7F, b"\"\\"),         // JSON string class
            (b'0', b'9', &[]),            // ASCII digits
            (0, 127, &[]),                // All ASCII
            (1, 126, b"az"),              // Interior bounds + holes
            (127, 127, &[]),              // Single byte at upper ASCII edge
            (0, 0, &[]),                  // Single byte at lower ASCII edge
        ];
        for &(lower, upper, omitted) in classes {
            let accepted = |b: u8| b >= lower && b <= upper && !omitted.contains(&b);
            let good_byte = (0u8..=127).find(|&b| accepted(b)).unwrap();
            // Exhaustively verify every byte 0..=255 in every lane 0..=7.
            for lane in 0..8usize {
                for b in 0u8..=255 {
                    let mut bytes = [good_byte; 8];
                    bytes[lane] = b;
                    let word = u64::from_le_bytes(bytes);
                    let mask = eval_mask(word, lower, upper, omitted);
                    if accepted(b) {
                        assert_eq!(mask, 0, "accepted byte {b} at lane {lane}");
                    } else {
                        assert_ne!(mask, 0, "rejected byte {b} at lane {lane}");
                        assert_eq!(eval_prefix(mask), lane as u64, "prefix mismatch for byte {b} at lane {lane}");
                    }
                }
            }
        }
    }

    #[test]
    fn unified_ascii_scan_reuses_high_bits_and_jumps_directly_to_prefix_search() {
        use crate::lower_rt::{LowProgram, lower_function};
        use crate::ssa::{CallConv, SsaBlock, verify_function};

        // Minimal JSON-string byte-scan loop: accept ASCII 0x20..=0x7F except `"` and `\`.
        let mut cases = Vec::new();
        for b in 0x20u8..=0x7F {
            if b == b'"' || b == b'\\' {
                continue;
            }
            cases.push(SwitchCase {
                key: SwitchKey::Small(i64::from(b)),
                target: BlockId(3),
                args: alloc::vec![],
            });
        }
        let val_types = alloc::vec![
            ValType::Term, // v0: source binary / match ctx
            ValType::Term, // v1: counter
            ValType::Term, // v2: b0 param source
            ValType::Term, // v3: b0 param counter
            ValType::Term, // v4: bs_start_match ctx
            ValType::Term, // v5: bs_get_position snapshot
            ValType::Bool, // v6: bs_ensure_at_least
            ValType::Term, // v7: const 8 (bits)
            ValType::Term, // v8: read byte
            ValType::Term, // v9: const 1
            ValType::Term, // v10: counter + 1
        ];
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![
                SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![
                        SsaInstr::ConstSmall { dst: ValId(7), val: 8 },
                        SsaInstr::ConstSmall { dst: ValId(9), val: 1 },
                    ],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: alloc::vec![ValId(0), ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: alloc::vec![ValId(2), ValId(3)],
                    instrs: alloc::vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(4)],
                            op: PrimOp::BsStartMatch,
                            args: alloc::vec![ValId(2)],
                            fail: None,
                        },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(5)],
                            op: PrimOp::BsGetPosition,
                            args: alloc::vec![ValId(4)],
                            fail: None,
                        },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(6)],
                            op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 },
                            args: alloc::vec![ValId(4)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(6),
                        then_bb: BlockId(2),
                        then_args: alloc::vec![],
                        else_bb: BlockId(4),
                        else_args: alloc::vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::Prim {
                        dsts: alloc::vec![ValId(8)],
                        op: PrimOp::BsGet {
                            kind: BsKind::Integer,
                            unit: 1,
                            flags: 0,
                        },
                        args: alloc::vec![ValId(4), ValId(7)],
                        fail: None,
                    }],
                    term: SsaTerm::Switch {
                        val: ValId(8),
                        kind: SwitchKind::Exact,
                        cases,
                        default: BlockId(4),
                        default_args: alloc::vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(3),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::Add {
                        dst: ValId(10),
                        lhs: ValId(3),
                        rhs: ValId(9),
                        overflow: None,
                    }],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: alloc::vec![ValId(4), ValId(10)],
                    },
                },
                SsaBlock {
                    id: BlockId(4),
                    params: alloc::vec![],
                    instrs: alloc::vec![],
                    // Return the match context so it stays a heap match context (`BS_WEB_NONE`).
                    term: SsaTerm::Return(alloc::vec![ValId(4)]),
                },
            ],
            val_types,
        };
        verify_function(&f).expect("valid byte-scan SSA");
        let prog = LowProgram {
            atom_table: alloc::vec![],
            functions: alloc::vec![lower_function(&f).expect("lower byte-scan")],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ri = reg_info(target);
            let ops = select_function(&prog, 0, target, &[], &[false], false)
                .expect("select byte-scan")
                .ops;
            // `HIGH_BITS` is hoisted into `s.ri.s1` once in the hot batch and once in
            // the cold short-load path (2 total), instead of per-check materialization.
            let hb_loads = ops
                .iter()
                .filter(|op| matches!(op, MachOp::MovRI { dst, imm } if *dst == ri.s1 && *imm == HIGH_BITS))
                .count();
            assert_eq!(hb_loads, 2, "expected 2 hoisted HIGH_BITS loads on {target:?}, got {hb_loads}");
            // The hot mask check branches directly to `partial_prefix`, which
            // fast-exits on lane-0 rejection (`& 0x80 != 0`) before the
            // branchless `Shr 56` prefix count, bypassing the cold mask recompute.
            let has_direct_prefix_branch = ops.windows(2).any(|w| {
                let target_lbl = match w {
                    [MachOp::AluRR { op: AluOp::And, src, .. }, MachOp::Jcc { cond: Cond::Ne, label }]
                        if *src == ri.s1 => Some(*label),
                    [MachOp::CmpRI { imm: 0, .. }, MachOp::Jcc { cond: Cond::Ne, label }] => Some(*label),
                    _ => None,
                };
                target_lbl.is_some_and(|lbl| {
                    ops.windows(16).any(|win| {
                        matches!(win[0], MachOp::Label(l) if l == lbl)
                            && win[1..6].iter().any(|op| matches!(op, MachOp::AluRI { op: AluOp::And, imm: 0x80, .. }))
                            && win[1..].iter().any(|op| matches!(op, MachOp::Shift { op: ShiftOp::Shr, amt: 56, .. }))
                    })
                })
            });
            assert!(
                has_direct_prefix_branch,
                "hot ASCII mask check must branch straight to lane-0 fast-exit + emit_mask_prefix on {target:?}"
            );
            // `scan.counter` TAG_SMALL check is hoisted once before the batch loop
            // (not repeated in the 8-byte loop or in `emit_advance`), so the whole
            // function has only 2 checks: 1 hoisted at scan entry + 1 in scalar Add.
            let small_tag_checks = ops
                .windows(2)
                .filter(|w| {
                    matches!(
                        w,
                        [
                            MachOp::AluRI { op: AluOp::And, imm: m, .. },
                            MachOp::CmpRI { imm: t, .. },
                        ] if *m == TAG_SMALL_MASK as i32 && *t == TAG_SMALL as i32
                    )
                })
                .count();
            assert_eq!(
                small_tag_checks, 2,
                "expected 2 TAG_SMALL checks (1 hoisted byte_scan entry + 1 scalar Add) on {target:?}, got {small_tag_checks}"
            );
        }
    }

    #[test]
    #[allow(clippy::manual_isolate_lowest_one)]
    fn branchless_mask_prefix_matches_lowest_rejected_lane_for_all_255_masks() {
        for bits in 1u8..=u8::MAX {
            let mut bad = 0u64;
            for lane in 0..8 {
                if (bits >> lane) & 1 != 0 {
                    bad |= 0x80u64 << (lane * 8);
                }
            }
            let lsb = bad & bad.wrapping_neg();
            let got = ((lsb.wrapping_sub(0x80) & LANES).wrapping_mul(LANES)) >> 56;
            assert_eq!(got, u64::from(bits.trailing_zeros()), "mask={bits:#04x}");
        }
    }

    #[test]
    fn byte_scan_elides_context_flag_check_when_bs_start_match_dominates() {
        use crate::lower_rt::{LowProgram, lower_function};
        use crate::ssa::{CallConv, SsaBlock, verify_function};

        let mut cases = Vec::new();
        for b in 0x20u8..=0x7F {
            if b == b'"' || b == b'\\' {
                continue;
            }
            cases.push(SwitchCase {
                key: SwitchKey::Small(i64::from(b)),
                target: BlockId(3),
                args: alloc::vec![],
            });
        }
        let val_types = alloc::vec![
            ValType::Term, // v0: input binary
            ValType::Term, // v1: counter
            ValType::Term, // v2: b0 bs_start_match ctx
            ValType::Term, // v3: b1 param source (proven MATCH_CTX)
            ValType::Term, // v4: b1 param counter
            ValType::Term, // v5: b1 bs_start_match ctx
            ValType::Term, // v6: b1 bs_get_position
            ValType::Bool, // v7: b1 bs_ensure_at_least
            ValType::Term, // v8: const 8
            ValType::Term, // v9: read byte
            ValType::Term, // v10: const 1
            ValType::Term, // v11: counter + 1
        ];
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: alloc::vec![ValType::Term, ValType::Term],
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![
                SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![
                        SsaInstr::ConstSmall { dst: ValId(8), val: 8 },
                        SsaInstr::ConstSmall { dst: ValId(10), val: 1 },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(2)],
                            op: PrimOp::BsStartMatch,
                            args: alloc::vec![ValId(0)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: alloc::vec![ValId(2), ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: alloc::vec![ValId(3), ValId(4)],
                    instrs: alloc::vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(5)],
                            op: PrimOp::BsStartMatch,
                            args: alloc::vec![ValId(3)],
                            fail: None,
                        },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(6)],
                            op: PrimOp::BsGetPosition,
                            args: alloc::vec![ValId(5)],
                            fail: None,
                        },
                        SsaInstr::Prim {
                            dsts: alloc::vec![ValId(7)],
                            op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 },
                            args: alloc::vec![ValId(5)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(7),
                        then_bb: BlockId(2),
                        then_args: alloc::vec![],
                        else_bb: BlockId(4),
                        else_args: alloc::vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::Prim {
                        dsts: alloc::vec![ValId(9)],
                        op: PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 },
                        args: alloc::vec![ValId(5), ValId(8)],
                        fail: None,
                    }],
                    term: SsaTerm::Switch {
                        val: ValId(9),
                        kind: SwitchKind::Exact,
                        cases,
                        default: BlockId(4),
                        default_args: alloc::vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(3),
                    params: alloc::vec![],
                    instrs: alloc::vec![SsaInstr::Add {
                        dst: ValId(11),
                        lhs: ValId(4),
                        rhs: ValId(10),
                        overflow: None,
                    }],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: alloc::vec![ValId(5), ValId(11)],
                    },
                },
                SsaBlock {
                    id: BlockId(4),
                    params: alloc::vec![],
                    instrs: alloc::vec![],
                    term: SsaTerm::Return(alloc::vec![ValId(5)]),
                },
            ],
            val_types,
        };
        verify_function(&f).expect("valid dominated byte-scan SSA");
        let prog = LowProgram {
            atom_table: alloc::vec![],
            functions: alloc::vec![lower_function(&f).expect("lower dominated byte-scan")],
            exports: alloc::vec![],
            literals: alloc::vec![],
            on_load: alloc::vec![],
            records: alloc::vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ops = select_function(&prog, 0, target, &[], &[false], false)
                .expect("select dominated byte-scan")
                .ops;
            // With `BsStartMatch` dominating block 1, `heap_bs_aligned_position`
            // knows `v3` is already a heap match context and skips the `RorRI` flag test.
            assert!(
                !ops.iter().any(|op| matches!(op, MachOp::RorRI { amt, .. } if *amt == MATCH_CTX_FLAG_BIT)),
                "dominated byte_scan must skip redundant MATCH_CTX_FLAG RorRI check on {target:?}"
            );
        }
    }
}
