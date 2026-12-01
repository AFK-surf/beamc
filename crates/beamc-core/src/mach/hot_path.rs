//! Instruction selection for heap match contexts and statically named BIFs.

use super::*;
use crate::abi_names::sync_bif::{SyncBif, CALL_SYNC_BIF, CALL_SYNC_BIF_FALLBACK, NIF_OVERRIDE_MASK_PTR};
use crate::abi_names::term_layout::{
    HEAP_BIN_DATA, MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_ROOT, MAP_KIND_SHIFT, MAP_META, MAP_ROOT_SIZE,
    MATCH_CTX_FLAG, MATCH_CTX_FLAG_BIT, RC_BINARY_DATA_OFFSET, REFC_BIN_BLOB, SUB_BIN_OFFSET, SUB_BIN_ORIG,
    SUB_BIN_SIZE, SUB_BIN_WORDS,
};

fn named_sync_bif(s: &Sel, module: u32, function: u32, arity: usize) -> Option<SyncBif> {
    let module = s.prog.atom_table.get(module as usize)?;
    let function = s.prog.atom_table.get(function as usize)?;
    SyncBif::of(module, function, arity)
}

pub(super) fn sel_call_bif(
    s: &mut Sel,
    dst: ValId,
    module: u32,
    function: u32,
    args: &[ValId],
    exc: Option<BlockId>,
) -> Result<(), CompileError> {
    let resolver_args = [
        RtArg::Ctx,
        RtArg::Imm(encode_atom(module)),
        RtArg::Imm(encode_atom(function)),
        RtArg::Imm(args.len() as u64),
    ];
    let Some(bif) = named_sync_bif(s, module, function, args.len()) else {
        return sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, exc, dst);
    };
    require(
        vtype(s, dst) == ValType::Term && all_type(s, args, ValType::Term),
        "BIF operands must be Term",
    )?;
    if bif == SyncBif::MapSize || bif == SyncBif::BinaryPart {
        let slow = new_label(s);
        let done = new_label(s);
        if bif == SyncBif::MapSize {
            sel_map_size(s, dst, args[0], slow)?;
        } else {
            super::binary_part::select(s, dst, args, slow)?;
        }
        emit(s, MachOp::Label(done));
        let was_cold = s.in_cold;
        s.in_cold = true;
        emit(s, MachOp::Label(slow));
        if bif == SyncBif::MapSize {
            sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, exc, dst)?;
        } else {
            sel_sync_bif(s, bif, dst, &resolver_args, args, exc)?;
        }
        emit(s, MachOp::Jmp { label: done });
        s.in_cold = was_cold;
        return Ok(());
    }
    sel_sync_bif(s, bif, dst, &resolver_args, args, exc)
}

fn sel_sync_bif(
    s: &mut Sel,
    bif: SyncBif,
    dst: ValId,
    resolver_args: &[RtArg; 4],
    args: &[ValId],
    exc: Option<BlockId>,
) -> Result<(), CompileError> {
    let slow = new_label(s);
    let finish = new_label(s);
    store_xargs(s, args)?;
    let mut direct_args = *resolver_args;
    direct_args[3] = RtArg::Imm(CALL_SYNC_BIF | bif as u64);
    let sp = next_safepoint(s);
    call_rt(s, RtSym::ApplyMfa, &direct_args, sp)?;
    let result = s.ri.cret;
    emit(s, MachOp::CmpRI { a: result, imm: 0 });
    let was_cold = s.in_cold;
    if was_cold {
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: finish });
    } else {
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    }

    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    direct_args[3] = RtArg::Imm(CALL_SYNC_BIF_FALLBACK | bif as u64);
    let sp = next_safepoint(s);
    call_rt(s, RtSym::ApplyMfa, &direct_args, sp)?;
    if !was_cold {
        emit(s, MachOp::Jmp { label: finish });
    }
    s.in_cold = was_cold;
    emit(s, MachOp::Label(finish));
    exc_check(s, Some(result), exc);
    put(s, dst, result)
}

pub(super) fn check_nif_override(s: &mut Sel, bif: SyncBif, t: u8, slow: u32) {
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: NIF_OVERRIDE_MASK_PTR });
    emit(s, MachOp::Load { dst: t, base: t, off: 0 });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: bif.mask() as i32 });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
}

pub(super) fn check_heap(s: &mut Sel, scratch: u8, limit: u8, words: i32, slow: u32) {
    emit(s, MachOp::Lea { dst: scratch, base: s.ri.heap, off: words * 8 });
    emit(s, MachOp::Load { dst: limit, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: scratch, b: limit });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
}

pub(super) fn write_sub_binary(s: &mut Sel, scratch: u8, origin: u8, offset: u8, size: u8) {
    let heap = s.ri.heap;
    emit(s, MachOp::MovRI { dst: scratch, imm: make_header(HDR_SUB_BIN, (SUB_BIN_WORDS - 1) as u64) });
    emit(s, MachOp::Store { src: scratch, base: heap, off: 0 });
    emit(s, MachOp::Store { src: size, base: heap, off: (SUB_BIN_SIZE * 8) as i32 });
    emit(s, MachOp::Store { src: offset, base: heap, off: (SUB_BIN_OFFSET * 8) as i32 });
    emit(s, MachOp::Store { src: origin, base: heap, off: (SUB_BIN_ORIG * 8) as i32 });
}

pub(super) fn finish_sub_binary(s: &mut Sel, scratch: u8, dst: ValId) -> Result<(), CompileError> {
    let heap = s.ri.heap;
    emit(s, MachOp::Lea { dst: scratch, base: heap, off: TAG_PRIMARY_BOXED as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: heap, imm: (SUB_BIN_WORDS * 8) as i32 });
    put(s, dst, scratch)
}

fn sel_map_size(s: &mut Sel, dst: ValId, arg: ValId, slow: u32) -> Result<(), CompileError> {
    let map = get(s, arg, s.ri.s1)?;
    let t = s.ri.s0;
    // The resolver is also a GC safepoint when runtime-only allocation fills
    // the heap. Keep it reachable even in loops with no inline allocations.
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: t, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, SyncBif::MapSize, t, slow);
    boxed_subtag_check(s, map, t, HDR_MAP, slow);

    let flat = new_label(s);
    let done = new_label(s);
    emit(s, MachOp::Load { dst: t, base: map, off: boxed_word_offset(MAP_META) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: (MAP_KIND_MASK << crate::abi::SMALL_SHIFT) as i32 });
    emit(s, MachOp::CmpRI { a: t, imm: (MAP_KIND_FLAT << crate::abi::SMALL_SHIFT) as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: flat });
    emit(s, MachOp::CmpRI { a: t, imm: (MAP_KIND_ROOT << crate::abi::SMALL_SHIFT) as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    // HAMT roots store size as an already tagged small integer.
    emit(s, MachOp::Load { dst: t, base: map, off: boxed_word_offset(MAP_ROOT_SIZE) });
    emit(s, MachOp::Jmp { label: done });
    emit(s, MachOp::Label(flat));
    emit(s, MachOp::Load { dst: t, base: map, off: boxed_word_offset(MAP_META) });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: MAP_KIND_SHIFT });
    emit(s, MachOp::AluRI { op: AluOp::Or, dst: t, imm: crate::abi::TAG_SMALL as i32 });
    emit(s, MachOp::Label(done));
    // Preserve the one reduction charged by the ordinary BIF invocation.
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    put(s, dst, t)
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

fn sel_flatmap_get(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
    key: i32,
) -> Result<(), CompileError> {
    let slow = new_label(s);
    let done = new_label(s);
    let search = new_label(s);
    let hit = new_label(s);
    let map = get(s, args[0], s.ri.s1)?;
    let index = s.ri.s0;
    let keys = s.ri.s1;
    let key_bytes = call_scratch(s, args, &[])?;
    let entry = call_scratch(s, args, &[key_bytes])?;
    boxed_subtag_check(s, map, index, HDR_MAP, slow);
    emit(s, MachOp::Load { dst: key_bytes, base: map, off: boxed_word_offset(MAP_META) });
    tag_check(
        s,
        key_bytes,
        index,
        (MAP_KIND_MASK << crate::abi::SMALL_SHIFT) as i32,
        (MAP_KIND_FLAT << crate::abi::SMALL_SHIFT) as i32,
        slow,
    );
    // The untagged count times eight is both the end of the key scan
    // and the distance from each key to its corresponding value.
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: key_bytes, amt: MAP_KIND_SHIFT + crate::abi::SMALL_SHIFT as u8 });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: key_bytes, amt: 3 });
    emit(s, MachOp::Lea { dst: keys, base: map, off: boxed_word_offset(MAP_META + 1) });
    emit(s, MachOp::CmpRI { a: key_bytes, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    emit(s, MachOp::MovRI { dst: index, imm: 0 });
    emit(s, MachOp::Label(search));
    emit(s, MachOp::LoadIdx { dst: entry, base: keys, index, size: 8 });
    emit(s, MachOp::CmpRI { a: entry, imm: key });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: hit });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: index, imm: 8 });
    emit(s, MachOp::CmpRR { a: index, b: key_bytes });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: search });
    emit(s, MachOp::Jmp { label: slow });
    emit(s, MachOp::Label(hit));
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: index, src: key_bytes });
    emit(s, MachOp::LoadIdx { dst: entry, base: keys, index, size: 8 });
    put(s, dsts[0], entry)?;
    emit_prim_slow(s, dsts, op, args, fail, slow, done)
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
    let t = s.ri.s0;
    boxed_subtag_check(s, c, t, HDR_SUB_BIN, slow);
    emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: MATCH_CTX_FLAG_BIT });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: 1 });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    Ok(c)
}

fn heap_bs_get_byte(
    s: &mut Sel,
    c: u8,
    dst: ValId,
    args: &[ValId],
    ascii_only: bool,
    slow: u32,
) -> Result<(), CompileError> {
    let t = s.ri.s0;
    let base = call_scratch(s, args, &[])?;
    let pos_off = boxed_word_offset(SUB_BIN_OFFSET);
    let rem_off = boxed_word_offset(SUB_BIN_SIZE);

    emit(s, MachOp::Load { dst: t, base: c, off: rem_off });
    emit(s, MachOp::CmpRI { a: t, imm: 8 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
    emit(s, MachOp::Load { dst: t, base: c, off: pos_off });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: 7 });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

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

    emit(s, MachOp::Load { dst: t, base: c, off: pos_off });
    // Valid binary offsets are below MATCH_CTX_FLAG. Clear the flag and turn
    // the already byte-aligned position into an index into the backing data.
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: t, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: clear + 3 });
    emit(s, MachOp::LoadIdx { dst: base, base, index: t, size: 1 });
    if ascii_only {
        emit(s, MachOp::CmpRI { a: base, imm: 0x80 });
        emit(s, MachOp::Jcc { cond: Cond::Uge, label: slow });
    }

    emit(s, MachOp::Load { dst: t, base: c, off: pos_off });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: t, imm: 8 });
    emit(s, MachOp::Store { src: t, base: c, off: pos_off });
    emit(s, MachOp::Load { dst: t, base: c, off: rem_off });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: t, imm: 8 });
    emit(s, MachOp::Store { src: t, base: c, off: rem_off });
    emit_small_tag(s, base);
    put(s, dst, base)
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

fn emit_small_tag(s: &mut Sel, reg: u8) {
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: reg, amt: crate::abi::SMALL_SHIFT as u8 });
    emit(s, MachOp::AluRI { op: AluOp::Or, dst: reg, imm: crate::abi::TAG_SMALL as i32 });
}

fn sel_heap_bs(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    let slow = new_label(s);
    let done = new_label(s);
    if *op == PrimOp::BsStartMatch {
        super::heap_match::start(s, dsts[0], args, slow)?;
        return emit_prim_slow(s, dsts, op, args, fail, slow, done);
    }
    let c = heap_bs_context(s, args[0], slow)?;
    let t = s.ri.s0;
    match op {
        PrimOp::BsGetPosition => {
            emit(s, MachOp::Load { dst: t, base: c, off: boxed_word_offset(SUB_BIN_OFFSET) });
            // Tagging shifts the flag out of the word.
            emit_small_tag(s, t);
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
        PrimOp::BsGet { kind, .. } => {
            heap_bs_get_byte(s, c, dsts[0], args, *kind == crate::ssa::BsKind::Utf8, slow)?;
        }
        _ => return Err(err("internal: unsupported heap binary primitive")),
    }
    emit_prim_slow(s, dsts, op, args, fail, slow, done)
}

fn can_inline_heap_bs(s: &Sel, op: &PrimOp, args: &[ValId], dsts: &[ValId]) -> bool {
    match op {
        PrimOp::BsStartMatch | PrimOp::BsGetPosition => args.len() == 1 && dsts.len() == 1,
        PrimOp::BsSetPosition => args.len() == 2 && dsts.is_empty(),
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            args.len() == 1 && dsts.len() == 1 && *bits <= i32::MAX as u64 && (*unit).max(1).is_power_of_two()
        }
        PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
            args.len() == 1 && dsts.len() == 1 && *bits <= i32::MAX as u64
        }
        PrimOp::BsGet {
            kind: crate::ssa::BsKind::Integer,
            unit,
            flags,
        } => {
            args.len() == 2
                && dsts.len() == 1
                && (1..=8).contains(unit)
                && *flags
                    & (crate::ssa::BS_FLAG_LITTLE | crate::ssa::BS_FLAG_SIGNED | crate::ssa::BS_FLAG_NATIVE)
                    == 0
                && bs_const_bits(&s.plan.consts, op, args) == 8
        }
        PrimOp::BsGet { kind: crate::ssa::BsKind::Utf8, .. } => args.len() == 1 && dsts.len() == 1,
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
    if matches!(op, PrimOp::MapGetElements) && args.len() == 2 && dsts.len() == 1 {
        if let Some(key) = term_immediate(&s.plan.consts, args[1]) {
            return sel_flatmap_get(s, dsts, op, args, fail, key);
        }
    }
    if super::heap_match::select(s, dsts, op, args, fail)? {
        return Ok(());
    }
    if can_inline_heap_bs(s, op, args, dsts) {
        sel_heap_bs(s, dsts, op, args, fail)
    } else {
        sel_prim_generic(s, dsts, op, args, fail)
    }
}
