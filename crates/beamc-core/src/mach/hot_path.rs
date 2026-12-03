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

pub(super) fn finish_sub_binary(s: &mut Sel, scratch: u8, dst: ValId) -> Result<(), CompileError> {
    let heap = s.ri.heap;
    emit(s, MachOp::Lea { dst: scratch, base: heap, off: TAG_PRIMARY_BOXED as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: heap, imm: (SUB_BIN_WORDS * 8) as i32 });
    put(s, dst, scratch)
}

/// A `Prim` exception edge from label zero may also have a local target. Catch
/// trampolines read the exception directly, and try trampolines jump to a
/// `GetException` block. Keep the exception protocol on those paths.
fn prim_branch_only(f: &SsaFunction, fail: Option<BlockId>) -> bool {
    let Some(mut target) = fail else { return false };
    let mut remaining = f.blocks.len();
    while remaining > 0 {
        let block = &f.blocks[target.0 as usize];
        if block.instrs.iter().any(|ins| {
            matches!(ins, SsaInstr::Prim { op: PrimOp::GetException | PrimOp::CatchValue, .. })
        }) {
            return false;
        }
        let SsaTerm::Jump { target: next, .. } = &block.term else {
            return true;
        };
        if !block.instrs.iter().all(|ins| {
            matches!(
                ins,
                SsaInstr::Line { .. } | SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. },
            )
        }) {
            return true;
        }
        target = *next;
        remaining -= 1;
    }
    true
}

pub(super) fn prim_nargs(s: &Sel, op: &PrimOp, nargs: usize, fail: Option<BlockId>) -> u64 {
    let n = nargs as u64;
    if matches!(
        op,
        PrimOp::MapGetElements
            | PrimOp::BsStartMatch
            | PrimOp::BsGet { .. }
            | PrimOp::BsSkip { .. }
    ) && prim_branch_only(s.f, fail)
    {
        n | crate::abi_names::PRIM_BRANCH_ONLY
    } else {
        n
    }
}

pub(super) const fn boxed_word_offset(word: usize) -> i32 {
    (word * core::mem::size_of::<u64>()) as i32 - TAG_PRIMARY_BOXED as i32
}

/// Select an otherwise dead allocatable GPR across a generic primitive or BIF.
/// The ordinary call allocation already spills live values across the operation.
pub(super) fn call_scratch(s: &Sel, args: &[ValId], avoid: &[u8]) -> Result<u8, CompileError> {
    for &reg in s.ri.alloc {
        if !avoid.contains(&reg)
            && !args
                .iter()
                .any(|v| s.locs[v.0 as usize] == Some(PhysLoc::Reg(reg)))
        {
            return Ok(reg);
        }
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
    emit(s, MachOp::Load { dst: base, base: c, off: boxed_word_offset(SUB_BIN_ORIG) });
    tag_check(s, base, t, crate::abi::TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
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

fn heap_bs_aligned_index(
    s: &mut Sel,
    c: u8,
    base: u8,
    bits: i32,
    exhausted: Option<u32>,
    slow: u32,
) {
    let t = s.ri.s0;
    let pos_off = boxed_word_offset(SUB_BIN_OFFSET);
    let rem_off = boxed_word_offset(SUB_BIN_SIZE);
    if let Some(exhausted) = exhausted {
        emit(s, MachOp::Load { dst: t, base: c, off: rem_off });
        emit(s, MachOp::CmpRI { a: t, imm: bits });
        emit(s, MachOp::Jcc { cond: Cond::Ult, label: exhausted });
    }
    emit(s, MachOp::Load { dst: t, base: c, off: pos_off });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: 7 });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

    heap_bs_direct_data(s, c, base, t, slow);

    emit(s, MachOp::Load { dst: t, base: c, off: pos_off });
    // Valid binary offsets are below MATCH_CTX_FLAG. Clear the flag and turn
    // the already byte-aligned position into an index into the backing data.
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: t, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: clear + 3 });
}

fn heap_bs_advance(s: &mut Sel, c: u8, bits: i32) {
    let t = s.ri.s0;
    let pos_off = boxed_word_offset(SUB_BIN_OFFSET);
    let rem_off = boxed_word_offset(SUB_BIN_SIZE);
    emit(s, MachOp::Load { dst: t, base: c, off: pos_off });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: t, imm: bits });
    emit(s, MachOp::Store { src: t, base: c, off: pos_off });
    emit(s, MachOp::Load { dst: t, base: c, off: rem_off });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: t, imm: bits });
    emit(s, MachOp::Store { src: t, base: c, off: rem_off });
}

struct HeapRead {
    read: Read,
    dst: ValId,
    raw: bool,
}

fn heap_bs_read(
    s: &mut Sel,
    c: u8,
    args: &[ValId],
    output: HeapRead,
    exhausted: Option<u32>,
    slow: u32,
) -> Result<(), CompileError> {
    let HeapRead { read, dst, raw } = output;
    let t = s.ri.s0;
    let base = call_scratch(s, args, &[])?;
    let utf8 = read.is_utf8();
    let bits = read.bits as i32;
    heap_bs_aligned_index(s, c, base, bits, exhausted, slow);
    let multibyte = if utf8 { new_label(s) } else { slow };
    read.load(s, base, base, t);
    read.check_value(s, base, t, multibyte);

    heap_bs_advance(s, c, bits);
    if !raw {
        match_read::tag_small(s, base);
    }
    put(s, dst, base)?;
    if utf8 {
        let done = new_label(s);
        emit(s, MachOp::Label(done));
        let was_cold = s.in_cold;
        s.in_cold = true;
        emit(s, MachOp::Label(multibyte));
        super::heap_match::read_utf8_tail(s, c, t, base, args, slow)?;
        match_read::tag_small(s, base);
        put(s, dst, base)?;
        emit(s, MachOp::Jmp { label: done });
        s.in_cold = was_cold;
    }
    Ok(())
}

fn compare_bytes(s: &mut Sel, loaded: u8, tmp: u8, expected: u64, different: u32) {
    if let Some(imm) = imm32(Some(expected)) {
        emit(s, MachOp::CmpRI { a: loaded, imm });
    } else {
        emit_const_bits(s, tmp, expected);
        emit(s, MachOp::CmpRR { a: loaded, b: tmp });
    }
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: different });
}

fn heap_bs_equal(
    s: &mut Sel,
    c: u8,
    args: &[ValId],
    dst: ValId,
    bits: u32,
    value: u64,
    slow: u32,
) -> Result<(), CompileError> {
    let tmp = s.ri.s0;
    let base = call_scratch(s, args, &[])?;
    let different = new_label(s);
    let done = new_label(s);
    heap_bs_aligned_index(s, c, base, bits as i32, Some(different), slow);
    let mut bytes = (bits / 8) as u8;
    // Load the byte string in target byte order. Both targets are little-endian.
    let mut expected = value.swap_bytes() >> (64 - bits);
    if bytes.is_power_of_two() {
        emit(s, MachOp::LoadIdx { dst: base, base, index: tmp, size: bytes });
        compare_bytes(s, base, tmp, expected, different);
    } else {
        let loaded = call_scratch(s, args, &[base])?;
        emit(s, MachOp::AluRR { op: AluOp::Add, dst: base, src: tmp });
        let mut offset = 0;
        while bytes > 0 {
            let size = if bytes >= 4 { 4 } else if bytes >= 2 { 2 } else { 1 };
            let width = size * 8;
            emit(s, MachOp::MovRI { dst: tmp, imm: offset });
            emit(s, MachOp::LoadIdx { dst: loaded, base, index: tmp, size });
            compare_bytes(s, loaded, tmp, expected & ((1u64 << width) - 1), different);
            expected >>= width;
            offset += u64::from(size);
            bytes -= size;
        }
    }
    // The matcher must retain the original position on every failure edge.
    heap_bs_advance(s, c, bits as i32);
    emit(s, MachOp::MovRI { dst: tmp, imm: 1 });
    emit(s, MachOp::Jmp { label: done });
    emit(s, MachOp::Label(different));
    emit(s, MachOp::MovRI { dst: tmp, imm: 0 });
    emit(s, MachOp::Label(done));
    finish_bool(s, dst, tmp)
}

fn heap_bs_set_position(s: &mut Sel, c: u8, val: ValId, slow: u32) -> Result<(), CompileError> {
    let end = s.ri.s0;
    let val_reg = match vloc(s, val)? {
        MLoc::Reg(r) => Some(r),
        _ => None,
    };
    // Only the two operands can be live in GPRs at the generic call.
    let mut free = s.ri.alloc.iter().copied().filter(|r| *r != c && Some(*r) != val_reg);
    let pos = free.next().ok_or_else(|| err("missing position scratch register"))?;
    let rem = free.next().ok_or_else(|| err("missing remaining-bits scratch register"))?;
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

fn sel_heap_bs(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    let known_context = s.heap_context == Some(args[0]);
    if *op == PrimOp::BsStartMatch && known_context {
        let c = get(s, args[0], s.ri.s1)?;
        skip_safepoint(s);
        return put(s, dsts[0], c);
    }
    let slow = new_label(s);
    let done = new_label(s);
    if *op == PrimOp::BsStartMatch {
        super::heap_match::start(s, dsts[0], args, slow)?;
        return emit_prim_slow(s, dsts, op, args, fail, slow, done);
    }
    let read = match op {
        PrimOp::BsGet { kind, flags, .. } => Read::for_get(*kind, bs_const_bits(&s.plan.consts, op, args), *flags),
        _ => None,
    };
    let ensured = read.is_some_and(|read| match_read::heap_ensured(s, args[0], u64::from(read.bits)));
    if ensured {
        s.heap_context = Some(args[0]);
    }
    let c = heap_bs_context(s, args[0], slow)?;
    let t = s.ri.s0;
    match op {
        PrimOp::BsEqual { bits, value } => heap_bs_equal(s, c, args, dsts[0], *bits, *value, slow)?,
        PrimOp::BsGetPosition => {
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_OFFSET) });
            // Tagging shifts the flag out of the word.
            match_read::tag_small(s, t);
            put(s, dsts[0], t)?;
        }
        PrimOp::BsSetPosition => heap_bs_set_position(s, c, args[1], slow)?,
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            let unit = (*unit).max(1);
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_SIZE) });
            emit(s, MachOp::CmpRI { a: t, imm: *bits as i32 });
            if unit == 1 {
                emit(s, MachOp::SetCC { cond: Cond::Uge, dst: t });
            } else {
                let no = new_label(s);
                let result = new_label(s);
                emit(s, MachOp::Jcc { cond: Cond::Ult, label: no });
                emit(s, MachOp::AluRI { op: AluOp::Sub, dst: t, imm: *bits as i32 });
                emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: (unit - 1) as i32 });
                emit(s, MachOp::CmpRI { a: t, imm: 0 });
                emit(s, MachOp::SetCC { cond: Cond::Eq, dst: t });
                emit(s, MachOp::Jmp { label: result });
                emit(s, MachOp::Label(no));
                emit(s, MachOp::MovRI { dst: t, imm: 0 });
                emit(s, MachOp::Label(result));
            }
            put(s, dsts[0], t)?;
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_SIZE) });
            emit(s, MachOp::CmpRI { a: t, imm: *bits as i32 });
            emit(s, MachOp::SetCC { cond: Cond::Eq, dst: t });
            put(s, dsts[0], t)?;
        }
        PrimOp::BsGet { .. } => {
            let read = read.ok_or_else(|| err("unsupported fixed-width heap match"))?;
            let raw = match_read::raw_switch(s, dsts[0]).is_some();
            let nargs = prim_nargs(s, op, args.len(), fail);
            let exhausted = if nargs & crate::abi_names::PRIM_BRANCH_ONLY != 0 {
                exc_target(s, fail)
            } else {
                slow
            };
            let output = HeapRead { read, dst: dsts[0], raw };
            heap_bs_read(s, c, args, output, (!ensured).then_some(exhausted), slow)?;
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
                && (8..=64).contains(bits) && *bits % 8 == 0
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
                && Read::for_get(BsKind::Integer, bs_const_bits(&s.plan.consts, op, args), *flags).is_some()
        }
        PrimOp::BsGet { kind: BsKind::Utf8, .. } => args.len() == 1 && dsts.len() == 1,
        _ => false,
    }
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
    if matches!(op, PrimOp::MapGetElements | PrimOp::HasMapFields)
        && super::flatmap::select(s, op, dsts, args, fail)?
    {
        return Ok(());
    }
    if record_update::select(s, dsts, op, args, fail)? {
        return Ok(());
    }
    if super::heap_match::select(s, dsts, op, args, fail)? {
        return Ok(());
    }
    if can_inline_heap_bs(s, op, args, dsts) {
        sel_heap_bs(s, dsts, op, args, fail)?;
        // Start always produces a heap match context. Position operations
        // can continue in this block only if the input is such a context.
        // SSA values keep their identity across calls and GC.
        match op {
            PrimOp::BsStartMatch if vtype(s, dsts[0]) == ValType::Term => {
                s.heap_context = Some(dsts[0]);
            }
            PrimOp::BsSetPosition => s.heap_context = Some(args[0]),
            PrimOp::BsGetPosition | PrimOp::BsGet { .. }
                if vtype(s, dsts[0]) == ValType::Term =>
            {
                s.heap_context = Some(args[0]);
            }
            _ => {}
        }
        Ok(())
    } else {
        sel_prim_generic(s, dsts, op, args, fail)
    }
}
