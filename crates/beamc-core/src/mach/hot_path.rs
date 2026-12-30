//! Instruction selection for heap match contexts and primitive slow paths.

use super::*;
use super::match_read::{self, Read};
use crate::ssa::BsKind;
use crate::abi_names::term_layout::{
    HEAP_BIN_DATA,
    MATCH_CTX_FLAG, MATCH_CTX_FLAG_BIT, RC_BINARY_DATA_OFFSET, REFC_BIN_BLOB, SUB_BIN_OFFSET, SUB_BIN_ORIG,
    SUB_BIN_SIZE, SUB_BIN_WORDS,
};

#[path = "record_update.rs"]
mod record_update;

pub(super) fn check_heap(s: &mut Sel, scratch: u8, limit: u8, words: i32, slow: u32) {
    emit(s, MachOp::Lea { dst: scratch, base: s.ri.heap, off: words * 8 });
    emit(s, MachOp::Load { dst: limit, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: scratch, b: limit });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
}

pub(super) fn write_sub_binary(s: &mut Sel, scratch: u8, origin: u8, offset: u8, size: u8) {
    super::match_segment::write_header(s, scratch);
    super::match_segment::write_size(s, size);
    super::match_segment::write_offset(s, offset);
    super::match_segment::write_origin(s, origin);
}

pub(super) fn alloc_sub_binary(s: &mut Sel, scratch: u8) {
    let heap = s.ri.heap;
    emit(s, MachOp::Lea { dst: scratch, base: heap, off: TAG_PRIMARY_BOXED as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: heap, imm: (SUB_BIN_WORDS * 8) as i32 });
}

pub(super) fn finish_sub_binary(s: &mut Sel, scratch: u8, dst: ValId) -> Result<(), CompileError> {
    alloc_sub_binary(s, scratch);
    put(s, dst, scratch)
}

/// A `Prim` exception edge from label zero may also have a local target. Catch
/// trampolines read the exception directly, and try trampolines jump to a
/// `GetException` block. Keep the exception protocol on those paths.
pub fn prim_branch_only(f: &SsaFunction, fail: Option<BlockId>) -> bool {
    let Some(mut target) = fail else { return false };
    let mut remaining = f.blocks.len();
    while remaining > 0 {
        let block = &f.blocks[target.0 as usize];
        let mut i = 0;
        let mut transparent = true;
        let mut catches = false;
        while i < block.instrs.len() {
            match block.instrs[i] {
                SsaInstr::Prim { op: PrimOp::GetException | PrimOp::CatchValue, .. } => {
                    catches = true;
                    break;
                }
                SsaInstr::Line { .. } | SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. } => {}
                _ => transparent = false,
            }
            i += 1;
        }
        if catches {
            break;
        }
        let SsaTerm::Jump { target: next, .. } = &block.term else {
            return true;
        };
        if !transparent {
            return true;
        }
        target = *next;
        remaining -= 1;
    }
    remaining == 0
}

/// Primitives whose runtime handler accepts the `PRIM_BRANCH_ONLY` protocol flag to skip
/// exception materialization when their failure edge is a local branch-only path.
fn prim_supports_branch_only(op: &PrimOp) -> bool {
    matches!(
        op,
        PrimOp::MapGetElements
            | PrimOp::BsStartMatch
            | PrimOp::BsGet { .. }
            | PrimOp::BsSkip { .. }
    )
}

/// Encode `nargs` for a generic primitive call, setting `PRIM_BRANCH_ONLY` when `op`
/// supports the branch-only protocol and `fail` is branch-only.
pub fn prim_call_nargs(f: &SsaFunction, op: &PrimOp, nargs: usize, fail: Option<BlockId>) -> u64 {
    let n = nargs as u64;
    if prim_supports_branch_only(op) && prim_branch_only(f, fail) {
        n | crate::abi_names::PRIM_BRANCH_ONLY
    } else {
        n
    }
}

pub(super) fn prim_nargs(s: &Sel, op: &PrimOp, nargs: usize, fail: Option<BlockId>) -> u64 {
    prim_call_nargs(s.f, op, nargs, fail)
}

pub(super) const fn boxed_word_offset(word: usize) -> i32 {
    (word * 8) as i32 - TAG_PRIMARY_BOXED as i32
}

/// Select an otherwise dead allocatable GPR across a generic primitive or BIF.
/// The ordinary call allocation already spills live values across the operation.
pub(super) fn call_scratch(s: &Sel, args: &[ValId], avoid: &[u8]) -> Result<u8, CompileError> {
    find_call_scratch(s.target, s.ri.alloc, &s.locs, args, avoid)
}

fn find_call_scratch(
    target: Target,
    registers: &[u8],
    locs: &LocTable,
    args: &[ValId],
    avoid: &[u8],
) -> Result<u8, CompileError> {
    let mut index = 0;
    while index < registers.len() {
        let reg = registers[index];
        if !is_csr(target, reg) && !avoid.contains(&reg) && !uses_register(locs, args, reg) {
            return Ok(reg);
        }
        index += 1;
    }
    Err(err("missing fast-path scratch register"))
}

pub(super) fn emit_prim_slow(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
    slow: u32,
    done: u32,
) -> Result<(), CompileError> {
    emit(s, MachOp::Label(done));
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    sel_prim_generic(s, dsts, op, args, fail)?;
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
    Ok(())
}

pub(super) fn heap_bs_context(s: &mut Sel, value: ValId, slow: u32) -> Result<u8, CompileError> {
    let c = get(s, value, s.ri.s1)?;
    if s.heap_context == Some(value) {
        return Ok(c);
    }
    let t = s.ri.s0;
    boxed_subtag_check(s, c, t, HDR_SUB_BIN, slow);
    emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: MATCH_CTX_FLAG_BIT });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: 1 });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    Ok(c)
}

pub(super) fn heap_bs_direct_data(s: &mut Sel, c: u8, base: u8, t: u8, slow: u32) {
    // Direct bases have zero underlying bit offset. Sub-binary chains and any
    // other representation use the generic matching path.
    // Canonical `HDR_SUB_BIN` objects always store a boxed origin binary in `SUB_BIN_ORIG`.
    emit(s, MachOp::Load { dst: base, base: c, off: boxed_word_offset(SUB_BIN_ORIG) });
    emit(s, MachOp::Load { dst: t, base, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: HDR_SUBTAG_MASK as i32 });
    let refc = new_label(s);
    let data = new_label(s);
    emit(s, MachOp::CmpRI { a: t, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: refc });
    emit(s, MachOp::Lea { dst: base, base, off: boxed_word_offset(HEAP_BIN_DATA) });
    emit(s, MachOp::Jmp { label: data });
    emit(s, MachOp::Label(refc));
    emit(s, MachOp::CmpRI { a: t, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: base, base, off: boxed_word_offset(REFC_BIN_BLOB) });
    emit(s, MachOp::Load { dst: base, base, off: RC_BINARY_DATA_OFFSET });
    emit(s, MachOp::Label(data));
}

pub(super) struct HeapCursor {
    pub(super) context: u8,
    pub(super) position: u8,
    pub(super) remaining: u8,
    pub(super) base: u8,
    pub(super) index: u8,
}

pub(super) fn heap_bs_aligned_position(
    s: &mut Sel,
    source: ValId,
    position: u8,
    scratch: u8,
    slow: u32,
) -> Result<u8, CompileError> {
    let context = get(s, source, s.ri.s1)?;
    let known = s.heap_context == Some(source);
    check_heap_context_subtag(s, known, context, scratch, slow);
    emit(s, MachOp::Load { dst: position, base: context, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::MovRR { dst: scratch, src: position });
    let (mask, expect) = heap_context_alignment(s, known, scratch);
    emit(s, MachOp::AluRI { op: AluOp::And, dst: scratch, imm: mask });
    emit(s, MachOp::CmpRI { a: scratch, imm: expect });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    Ok(context)
}

fn check_heap_context_subtag(s: &mut Sel, known: bool, context: u8, scratch: u8, slow: u32) {
    if !known {
        boxed_subtag_check(s, context, scratch, HDR_SUB_BIN, slow);
    }
}

fn heap_context_alignment(s: &mut Sel, known: bool, scratch: u8) -> (i32, i32) {
    if known {
        return (7, 0);
    }
    // Rotate the context flag and three low position bits into one test.
    let shift = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::RorRI { dst: scratch, amt: MATCH_CTX_FLAG_BIT });
    ((7 << shift) | 1, 1)
}

fn heap_bs_cursor(
    s: &mut Sel,
    args: &[ValId],
    bits: i32,
    exhausted: Option<u32>,
    slow: u32,
) -> Result<HeapCursor, CompileError> {
    let index = s.ri.s0;
    let base = call_scratch(s, args, &[])?;
    let position = call_scratch(s, args, &[base])?;
    let remaining = call_scratch(s, args, &[base, position])?;
    let context = heap_bs_aligned_position(s, args[0], position, index, slow)?;
    emit(s, MachOp::Load { dst: remaining, base: context, off: boxed_word_offset(SUB_BIN_SIZE) });
    check_heap_remaining(s, remaining, bits, exhausted);
    heap_bs_direct_data(s, context, base, index, slow);

    emit(s, MachOp::MovRR { dst: index, src: position });
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: index, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: index, amt: clear + 3 });
    Ok(HeapCursor { context, position, remaining, base, index })
}

fn check_heap_remaining(s: &mut Sel, remaining: u8, bits: i32, exhausted: Option<u32>) {
    if let Some(exhausted) = exhausted {
        emit(s, MachOp::CmpRI { a: remaining, imm: bits });
        emit(s, MachOp::Jcc { cond: Cond::Ult, label: exhausted });
    }
}

fn heap_bs_advance(s: &mut Sel, cursor: &HeapCursor, bits: i32) {
    let HeapCursor { context, position, remaining, .. } = *cursor;
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: position, imm: bits });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: remaining, imm: bits });
    emit(s, MachOp::Store { src: position, base: context, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Store { src: remaining, base: context, off: boxed_word_offset(SUB_BIN_SIZE) });
}

struct HeapRead {
    read: Read,
    dst: ValId,
    raw: bool,
}

fn heap_bs_read(
    s: &mut Sel,
    args: &[ValId],
    output: HeapRead,
    exhausted: Option<u32>,
    slow: u32,
) -> Result<(), CompileError> {
    let HeapRead { read, dst, raw } = output;
    let utf8 = read.is_utf8();
    let bits = read.bits as i32;
    let cursor = heap_bs_cursor(s, args, bits, exhausted, slow)?;
    let HeapCursor { base, position, remaining, index, .. } = cursor;
    let multibyte = if utf8 { new_label(s) } else { slow };
    let value = if utf8 || !read.is_pow2_bytes() {
        call_scratch(s, args, &[base, position, remaining])?
    } else {
        base
    };
    read.load_with_remaining(s, value, base, index, Some(remaining));
    read.check_value(s, value, index, multibyte);

    heap_bs_advance(s, &cursor, bits);
    match_read::tag_read(s, value, raw);
    put(s, dst, value)?;
    if utf8 {
        let done = new_label(s);
        emit(s, MachOp::Label(done));
        let was_cold = s.in_cold;
        s.in_cold = true;
        emit(s, MachOp::Label(multibyte));
        super::heap_match::read_utf8_tail(s, &cursor, value, args, slow)?;
        match_read::tag_small(s, value);
        put(s, dst, value)?;
        emit(s, MachOp::Jmp { label: done });
        s.in_cold = was_cold;
    }
    Ok(())
}

fn compare_bytes(output: &mut MachEmission, loaded: u8, tmp: u8, s0: u8, expected: u64, different: u32) {
    if let Some(imm) = imm32(Some(expected)) {
        emit_mach_op(output, MachOp::CmpRI { a: loaded, imm });
    } else {
        let ops = if output.in_cold { &mut output.cold } else { &mut output.hot };
        emit_const_bits_into(ops, s0, tmp, expected);
        emit_mach_op(output, MachOp::CmpRR { a: loaded, b: tmp });
    }
    emit_mach_op(output, MachOp::Jcc { cond: Cond::Ne, label: different });
}

fn compare_heap_bytes(
    output: &mut MachEmission,
    (base, tmp, loaded, s0): (u8, u8, u8, u8),
    mut bytes: u8,
    mut expected: u64,
    different: u32,
    single_load: bool,
) {
    if single_load {
        emit_mach_op(output, MachOp::LoadIdx { dst: loaded, base, index: tmp, size: bytes });
        compare_bytes(output, loaded, tmp, s0, expected, different);
        return;
    }
    emit_mach_op(output, MachOp::AluRR { op: AluOp::Add, dst: base, src: tmp });
    let mut offset = 0;
    while bytes > 0 {
        let size = match_read::bounded_chunk_size(bytes);
        let width = size * 8;
        emit_mach_op(output, MachOp::MovRI { dst: tmp, imm: offset });
        emit_mach_op(output, MachOp::LoadIdx { dst: loaded, base, index: tmp, size });
        compare_bytes(output, loaded, tmp, s0, expected & ((1u64 << width) - 1), different);
        expected >>= width;
        offset += u64::from(size);
        bytes -= size;
    }
}

fn heap_bs_equal(
    s: &mut Sel,
    args: &[ValId],
    dst: Option<ValId>,
    bits: u32,
    value: u64,
    ensured: bool,
    slow: u32,
    branch: Option<(u32, u32, u32)>,
) -> Result<(), CompileError> {
    let different = heap_bs_mismatch_label(s, branch);
    let exhausted = if ensured { None } else { Some(different) };
    let cursor = heap_bs_cursor(s, args, bits as i32, exhausted, slow)?;
    let HeapCursor { base, position, remaining, index: tmp, .. } = cursor;
    let bytes = (bits / 8) as u8;
    // Load the byte string in target byte order. Both targets are little-endian.
    let expected = reverse_match_bytes(value) >> (64 - bits);
    let single_load = bytes.is_power_of_two();
    let loaded = if single_load {
        base
    } else {
        call_scratch(s, args, &[base, position, remaining])?
    };
    let s0 = s.ri.s0;
    let mut output = take_emission(s);
    compare_heap_bytes(&mut output, (base, tmp, loaded, s0), bytes, expected, different, single_load);
    restore_emission(s, output);
    // The matcher must retain the original position on every failure edge.
    heap_bs_advance(s, &cursor, bits as i32);
    match branch {
        Some((yes, _, next)) => {
            if next != yes {
                emit(s, MachOp::Jmp { label: yes });
            }
            Ok(())
        }
        None => {
            let done = new_label(s);
            emit(s, MachOp::MovRI { dst: tmp, imm: 1 });
            emit(s, MachOp::Jmp { label: done });
            emit(s, MachOp::Label(different));
            emit(s, MachOp::MovRI { dst: tmp, imm: 0 });
            emit(s, MachOp::Label(done));
            let Some(dst) = dst else { return Err(err("missing BsEqual destination")); };
            finish_bool(s, dst, tmp)
        }
    }
}

fn reverse_match_bytes(value: u64) -> u64 {
    const BYTES: u64 = 0x00ff_00ff_00ff_00ff;
    const WORDS: u64 = 0x0000_ffff_0000_ffff;
    let pairs = ((value & BYTES) << 8) | ((value >> 8) & BYTES);
    let words = ((pairs & WORDS) << 16) | ((pairs >> 16) & WORDS);
    let low = words as u32;
    let high = (words >> 32) as u32;
    (u64::from(low) << 32) | u64::from(high)
}

fn heap_bs_mismatch_label(s: &mut Sel, branch: Option<(u32, u32, u32)>) -> u32 {
    match branch {
        Some((_, no, _)) => no,
        None => new_label(s),
    }
}

fn heap_bs_value_reg(locs: &[Option<PhysLoc>], value: ValId) -> Result<Option<u8>, CompileError> {
    Ok(match value_loc(locs, value)? {
        MLoc::Reg(reg) => Some(reg),
        _ => None,
    })
}

fn heap_bs_set_position(s: &mut Sel, c: u8, val: ValId, slow: u32) -> Result<(), CompileError> {
    let end = s.ri.s0;
    let val_reg = heap_bs_value_reg(&s.locs, val)?;
    // Only the two operands can be live in caller-saved GPRs at the generic call;
    // callee-saved GPRs may hold live cross-call values or be unsaved by this frame.
    let mut i = 0;
    let mut pos = None;
    let mut rem = None;
    while i < s.ri.alloc.len() {
        let reg = s.ri.alloc[i];
        if !is_csr(s.target, reg) && reg != c && Some(reg) != val_reg {
            if pos.is_some() {
                rem = Some(reg);
                break;
            }
            pos = Some(reg);
        }
        i += 1;
    }
    let Some(pos) = pos else { return Err(err("missing position scratch register")) };
    let Some(rem) = rem else { return Err(err("missing remaining-bits scratch register")) };
    get_into(s, val, pos)?;
    tag_check(s, pos, end, crate::abi::TAG_SMALL_MASK as i32, crate::abi::TAG_SMALL as i32, slow);
    emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: pos, amt: crate::abi::SMALL_SHIFT as u8 });
    let pos_off = boxed_word_offset(SUB_BIN_OFFSET);
    let rem_off = boxed_word_offset(SUB_BIN_SIZE);
    emit(s, MachOp::Load { dst: end, base: c, off: pos_off });
    emit(s, MachOp::MovRI { dst: rem, imm: !MATCH_CTX_FLAG });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: end, src: rem });
    emit(s, MachOp::Load { dst: rem, base: c, off: rem_off });
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: end, src: rem });
    let clamped = new_label(s);
    emit(s, MachOp::CmpRR { a: pos, b: end });
    emit(s, MachOp::Jcc { cond: Cond::Ule, label: clamped });
    emit(s, MachOp::MovRR { dst: pos, src: end });
    emit(s, MachOp::Label(clamped));
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: end, src: pos });
    emit(s, MachOp::Store { src: end, base: c, off: rem_off });
    emit(s, MachOp::MovRI { dst: rem, imm: MATCH_CTX_FLAG });
    emit(s, MachOp::AluRR { op: AluOp::Or, dst: pos, src: rem });
    emit(s, MachOp::Store { src: pos, base: c, off: pos_off });
    Ok(())
}

fn proven_heap_ensure(op: &PrimOp, ensured: bool) -> bool {
    if !ensured {
        return false;
    }
    matches!(op, PrimOp::BsEnsureAtLeast { .. })
}

fn emit_heap_ensure_unit_check(s: &mut Sel, target: u8, bits: i32, unit: u32, no: u32) {
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: no });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: target, imm: bits });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: target, imm: (unit - 1) as i32 });
    emit(s, MachOp::CmpRI { a: target, imm: 0 });
}

fn emit_heap_ensure_result(s: &mut Sel, target: u8, bits: i32, unit: u32) {
    if unit == 1 {
        emit(s, MachOp::SetCC { cond: Cond::Uge, dst: target });
        return;
    }
    let no = new_label(s);
    let result = new_label(s);
    emit_heap_ensure_unit_check(s, target, bits, unit, no);
    emit(s, MachOp::SetCC { cond: Cond::Eq, dst: target });
    emit(s, MachOp::Jmp { label: result });
    emit(s, MachOp::Label(no));
    emit(s, MachOp::MovRI { dst: target, imm: 0 });
    emit(s, MachOp::Label(result));
}

fn heap_read_exhausted(ensured: bool, branch_only: bool, exception: u32, slow: u32) -> Option<u32> {
    if ensured {
        return None;
    }
    if branch_only {
        Some(exception)
    } else {
        Some(slow)
    }
}

fn sel_heap_bs(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    let read = match op {
        PrimOp::BsGet { kind, flags, .. } => {
            Read::for_heap_get(*kind, bs_const_bits(&s.plan.consts, op, args), *flags)
        }
        _ => None,
    };
    let minimum = match op {
        PrimOp::BsEnsureAtLeast { bits, unit: 0 | 1 } => Some(*bits),
        PrimOp::BsEqual { bits, .. } => Some(u64::from(*bits)),
        _ => read.map(|read| u64::from(read.bits)),
    };
    let ensured = minimum.is_some_and(|bits| match_read::heap_fact(s, args[0], Some(bits)));
    let known_context = match_read::remember_heap_context(s, args[0], ensured);
    if proven_heap_ensure(op, ensured) {
        let t = s.ri.s0;
        emit(s, MachOp::MovRI { dst: t, imm: 1 });
        skip_safepoint(s);
        return put(s, dsts[0], t);
    }
    let starts_match = *op == PrimOp::BsStartMatch;
    if known_context && starts_match {
        let c = get(s, args[0], s.ri.s1)?;
        skip_safepoint(s);
        return put(s, dsts[0], c);
    }
    let slow = new_label(s);
    let done = new_label(s);
    if starts_match {
        super::heap_match::start(s, dsts[0], args, slow, done)?;
        return emit_prim_slow(s, dsts, op, args, fail, slow, done);
    }
    let t = s.ri.s0;
    match op {
        PrimOp::BsEqual { bits, value } => {
            heap_bs_equal(s, args, Some(dsts[0]), *bits, *value, ensured, slow, None)?
        }
        PrimOp::BsGetPosition => {
            let c = heap_bs_context(s, args[0], slow)?;
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_OFFSET) });
            // Tagging shifts the flag out of the word.
            match_read::tag_small(s, t);
            put(s, dsts[0], t)?;
        }
        PrimOp::BsSetPosition => {
            let c = heap_bs_context(s, args[0], slow)?;
            heap_bs_set_position(s, c, args[1], slow)?;
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            let c = heap_bs_context(s, args[0], slow)?;
            let unit = (*unit).max(1);
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_SIZE) });
            emit(s, MachOp::CmpRI { a: t, imm: *bits as i32 });
            emit_heap_ensure_result(s, t, *bits as i32, unit);
            put(s, dsts[0], t)?;
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            let c = heap_bs_context(s, args[0], slow)?;
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_SIZE) });
            emit(s, MachOp::CmpRI { a: t, imm: *bits as i32 });
            emit(s, MachOp::SetCC { cond: Cond::Eq, dst: t });
            put(s, dsts[0], t)?;
        }
        PrimOp::BsGet { .. } => {
            let Some(read) = read else { return Err(err("unsupported fixed-width heap match")); };
            let raw = match_read::raw_switch(s, dsts[0]).is_some();
            let nargs = prim_nargs(s, op, args.len(), fail);
            let branch_only = nargs & crate::abi_names::PRIM_BRANCH_ONLY != 0;
            let exception = exc_target(s, fail);
            let exhausted = heap_read_exhausted(ensured, branch_only, exception, slow);
            let output = HeapRead { read, dst: dsts[0], raw };
            heap_bs_read(s, args, output, exhausted, slow)?;
            emit(s, MachOp::Label(done));
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(slow));
            store_xargs(s, args)?;
            sel_prim_staged(s, dsts, op, nargs, fail)?;
            if raw {
                let value = get(s, dsts[0], s.ri.s0)?;
                emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: value, amt: crate::abi::SMALL_SHIFT as u8 });
                put(s, dsts[0], value)?;
            }
            emit(s, MachOp::Jmp { label: done });
            s.in_cold = was_cold;
            return Ok(());
        }
        _ => return Err(err("internal: unsupported heap binary primitive")),
    }
    if known_context
        && matches!(
            op,
            PrimOp::BsGetPosition
                | PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. }
                | PrimOp::BsTestTail { .. }
        )
    {
        skip_safepoint(s);
        Ok(())
    } else {
        emit_prim_slow(s, dsts, op, args, fail, slow, done)
    }
}

fn can_inline_heap_bs(s: &Sel, op: &PrimOp, args: &[ValId], dsts: &[ValId]) -> bool {
    match op {
        PrimOp::BsStartMatch | PrimOp::BsGetPosition => args.len() == 1 && dsts.len() == 1,
        PrimOp::BsSetPosition => args.len() == 2 && dsts.is_empty(),
        PrimOp::BsEqual { bits, value } => {
            args.len() == 1 && dsts.len() == 1 && vtype(s, dsts[0]) == ValType::Bool
                && matches!(*bits, 8..=64) && *bits % 8 == 0
                && (*bits == 64 || *value >> *bits == 0)
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            args.len() == 1 && dsts.len() == 1 && *bits <= i32::MAX as u64 && (*unit).max(1).is_power_of_two()
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            args.len() == 1 && dsts.len() == 1 && *bits <= i32::MAX as u64
        }
        PrimOp::BsGet { kind: BsKind::Integer, flags, .. } => {
            args.len() == 2 && dsts.len() == 1
                && Read::for_heap_get(BsKind::Integer, bs_const_bits(&s.plan.consts, op, args), *flags).is_some()
        }
        PrimOp::BsGet { kind: BsKind::Utf8, .. } => args.len() == 1 && dsts.len() == 1,
        _ => false,
    }
}

fn can_inline_heap_bs_bool(op: &PrimOp, args: &[ValId]) -> bool {
    match op {
        PrimOp::BsEqual { bits, value } => {
            args.len() == 1
                && matches!(*bits, 8..=64)
                && *bits % 8 == 0
                && (*bits == 64 || *value >> *bits == 0)
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            args.len() == 1 && *bits <= i32::MAX as u64 && (*unit).max(1).is_power_of_two()
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            args.len() == 1 && *bits <= i32::MAX as u64
        }
        PrimOp::BsTestUnit { unit } => {
            args.len() == 1 && (*unit).max(1).is_power_of_two()
        }
        _ => false,
    }
}

fn emit_heap_unit_branch(s: &mut Sel, ctx: u8, target: u8, unit: u32, (yes, no, next): (u32, u32, u32)) {
    if unit == 1 {
        if next != yes {
            emit(s, MachOp::Jmp { label: yes });
        }
        return;
    }
    emit(s, MachOp::Load { dst: target, base: ctx, off: boxed_word_offset(SUB_BIN_SIZE) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: target, imm: (unit - 1) as i32 });
    emit(s, MachOp::CmpRI { a: target, imm: 0 });
    branch_cond(s, Cond::Eq, yes, no, next);
}

fn emit_heap_ensure_branch(s: &mut Sel, target: u8, bits: i32, unit: u32, (yes, no, next): (u32, u32, u32)) {
    if unit == 1 {
        branch_cond(s, Cond::Uge, yes, no, next);
        return;
    }
    emit_heap_ensure_unit_check(s, target, bits, unit, no);
    branch_cond(s, Cond::Eq, yes, no, next);
}

fn sel_heap_bs_branch(
    s: &mut Sel,
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    let minimum = match op {
        PrimOp::BsEnsureAtLeast { bits, unit: 0 | 1 } => Some(*bits),
        PrimOp::BsEqual { bits, .. } => Some(u64::from(*bits)),
        _ => None,
    };
    let ensured = minimum.is_some_and(|bits| match_read::heap_fact(s, args[0], Some(bits)));
    let known_context = match_read::remember_heap_context(s, args[0], ensured);
    if proven_heap_ensure(op, ensured) {
        skip_safepoint(s);
        if next != yes {
            emit(s, MachOp::Jmp { label: yes });
        }
        return Ok(());
    }
    let slow = new_label(s);
    let t = s.ri.s0;
    match op {
        PrimOp::BsEqual { bits, value } => {
            heap_bs_equal(s, args, None, *bits, *value, ensured, slow, Some((yes, no, next)))?;
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            let c = heap_bs_context(s, args[0], slow)?;
            let unit = (*unit).max(1);
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_SIZE) });
            emit(s, MachOp::CmpRI { a: t, imm: *bits as i32 });
            emit_heap_ensure_branch(s, t, *bits as i32, unit, (yes, no, next));
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            let c = heap_bs_context(s, args[0], slow)?;
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_SIZE) });
            emit(s, MachOp::CmpRI { a: t, imm: *bits as i32 });
            branch_cond(s, Cond::Eq, yes, no, next);
        }
        PrimOp::BsTestUnit { unit } => {
            let c = heap_bs_context(s, args[0], slow)?;
            emit_heap_unit_branch(s, c, t, (*unit).max(1), (yes, no, next));
        }
        _ => return Err(err("internal: unsupported fused heap binary branch")),
    }
    if known_context
        & matches!(
            op,
            PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. }
                | PrimOp::BsTestTail { .. }
                | PrimOp::BsTestUnit { .. }
        )
    {
        skip_safepoint(s);
        Ok(())
    } else {
        emit_prim_branch_slow(s, op, args, fail, slow, yes, no)
    }
}

pub(super) fn sel_prim_branch(
    s: &mut Sel,
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    if *op == PrimOp::IsFunctionArity {
        return super::type_guard::function_arity_branch(s, args, fail, yes, no, next);
    }
    if *op == PrimOp::HasMapFields && !s.no_tables {
        return super::flatmap::select_branch(s, args, fail, yes, no, next);
    }
    if can_inline_heap_bs_bool(op, args) {
        return sel_heap_bs_branch(s, op, args, fail, yes, no, next);
    }
    store_xargs(s, args)?;
    let nargs = prim_nargs(s, op, args.len(), fail);
    sel_prim_branch_staged(s, op, nargs, yes, no)
}

pub(super) fn sel_prim_fallback(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    if *op == PrimOp::IsFunctionArity {
        return super::type_guard::function_arity(s, dsts, args, fail);
    }
    if select_map_primitive(s, dsts, op, args, fail)? {
        return Ok(());
    }
    if record_update::select(s, dsts, op, args, fail)? {
        return Ok(());
    }
    select_heap_or_generic(s, dsts, op, args, fail)
}

fn select_map_primitive(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    if s.no_tables {
        return Ok(false);
    }
    match op {
        PrimOp::MapGetElements | PrimOp::HasMapFields => super::flatmap::select(s, op, dsts, args, fail),
        PrimOp::MapPutAssoc | PrimOp::MapPutExact => super::flatmap::select_put(s, op, dsts, args, fail),
        _ => Ok(false),
    }
}

fn select_heap_or_generic(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    if super::heap_match::select(s, dsts, op, args, fail)? {
        s.heap_context = Some(args[0]);
        return Ok(());
    }
    if !can_inline_heap_bs(s, op, args, dsts) {
        return sel_prim_generic(s, dsts, op, args, fail);
    }
    sel_heap_bs(s, dsts, op, args, fail)?;
    record_heap_context(s, dsts, op, args);
    Ok(())
}

fn record_heap_context(s: &mut Sel, dsts: &[ValId], op: &PrimOp, args: &[ValId]) {
    // Start always produces a heap match context. Position operations
    // can continue in this block only if the input is such a context.
    // SSA values keep their identity across calls and GC.
    match op {
        PrimOp::BsStartMatch if vtype(s, dsts[0]) == ValType::Term => {
            s.heap_context = Some(dsts[0]);
        }
        PrimOp::BsSetPosition => s.heap_context = Some(args[0]),
        PrimOp::BsGetPosition | PrimOp::BsGet { .. } if vtype(s, dsts[0]) == ValType::Term => {
            s.heap_context = Some(args[0]);
        }
        _ => {}
    }
}
