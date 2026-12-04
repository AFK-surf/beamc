//! Local machine selection of BIFs whose operands admit an exact inline path.

use super::hot_path::{boxed_word_offset, call_scratch};
use super::*;
use crate::abi::{ATOM_FALSE, ATOM_TRUE, SMALL_SHIFT, TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::{
    direct_bif,
    native_thunk::{FLATMAP_GET_MISS, FLATMAP_SLOW, NativeThunk},
};
use crate::abi_names::nif::{module_bit, NIF_MODULES_PTR};
use crate::abi_names::term_layout::{
    MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_ROOT, MAP_KIND_SHIFT, MAP_META, MAP_ROOT_SIZE,
};

enum InlineCall {
    MapSize,
    BinaryPart,
    Element,
    TupleSize,
    IsMapKey,
}

fn inline_call(s: &Sel, module: u32, function: u32, arity: usize) -> Option<InlineCall> {
    let module = s.prog.atom_table.get(module as usize)?;
    let function = s.prog.atom_table.get(function as usize)?;
    match (module.as_str(), function.as_str(), arity) {
        ("erlang", "map_size", 1) => Some(InlineCall::MapSize),
        ("erlang", "binary_part", 3) => Some(InlineCall::BinaryPart),
        ("erlang", "element", 2) => Some(InlineCall::Element),
        ("erlang", "tuple_size", 1) => Some(InlineCall::TupleSize),
        ("erlang", "is_map_key", 2) => Some(InlineCall::IsMapKey),
        _ => None,
    }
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
    let Some(bif) = inline_call(s, module, function, args.len()) else {
        if let Some(key) = direct_key(s, module, function, args.len()) {
            require(vtype(s, dst) == ValType::Term, "BIF result must be Term")?;
            call_direct(s, key, args)?;
            // Low IR also reserves a map for the legacy indirect x-entry.
            skip_safepoint(s);
            exc_check(s, Some(s.ri.cret), exc);
            return put(s, dst, s.ri.cret);
        }
        return sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, exc, dst);
    };
    require(
        vtype(s, dst) == ValType::Term && all_type(s, args, ValType::Term),
        "BIF operands must be Term",
    )?;
    if matches!(bif, InlineCall::IsMapKey) {
        if let Some(key) = direct_key(s, module, function, args.len()) {
            return sel_is_map_key(s, dst, args, module, key, exc);
        }
        return sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, exc, dst);
    }
    let slow = new_label(s);
    let done = new_label(s);
    match bif {
        InlineCall::MapSize => sel_map_size(s, dst, args[0], module, slow)?,
        InlineCall::BinaryPart => super::binary_part::select(s, dst, args, module, slow)?,
        InlineCall::Element => sel_element(s, dst, args, module, slow)?,
        InlineCall::TupleSize => sel_tuple_size(s, dst, args[0], module, slow)?,
        InlineCall::IsMapKey => unreachable!(),
    }
    emit(s, MachOp::Label(done));
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    if let Some(key) = direct_key(s, module, function, args.len()) {
        call_direct(s, key, args)?;
        skip_safepoint(s);
        exc_check(s, Some(s.ri.cret), exc);
        put(s, dst, s.ri.cret)?;
    } else {
        sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, exc, dst)?;
    }
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
    Ok(())
}

fn direct_key(s: &Sel, module: u32, function: u32, arity: usize) -> Option<u32> {
    if module >= direct_bif::MODULE_LIMIT || arity > direct_bif::MAX_ARITY {
        return None;
    }
    let names = &s.prog.atom_table;
    let id = direct_bif::lookup(names.get(module as usize)?, names.get(function as usize)?, arity)?;
    Some(direct_bif::call_key(module, id))
}

fn call_direct(s: &mut Sel, key: u32, args: &[ValId]) -> Result<(), CompileError> {
    require(all_type(s, args, ValType::Term), "BIF operands must be Term")?;
    let mut regs = [RtArg::Imm(0); 2 + direct_bif::MAX_ARITY];
    regs[0] = RtArg::Ctx;
    regs[1] = RtArg::Imm(u64::from(key));
    for (reg, arg) in regs[2..].iter_mut().zip(args) {
        *reg = rt_val(s, *arg);
    }
    // Only the prefix for this arity is read by the runtime. The thunk
    // records this call site for exceptions, collection and suspension.
    // On x86-64 `beamrt_call_bif_direct` injects `ctx` from `r15`; on AArch64 keep
    // `MovRR x0, x28` so `encode/native/a64_setup.rs` outlines the call setup.
    prepare_rt_args_inner(s, &regs[..2 + args.len()], s.target == Target::LinuxX86_64)?;
    let safepoint = next_safepoint(s);
    emit(s, MachOp::CallFunc {
        func: NativeThunk::CallBifDirect.func_id(),
        safepoint,
    });
    Ok(())
}

pub(super) fn sel_tail_bif(
    s: &mut Sel,
    module: u32,
    function: u32,
    args: &[ValId],
) -> Result<(), CompileError> {
    if let Some(key) = direct_key(s, module, function, args.len()) {
        require(
            s.f.ret_types.len() == 1 && s.f.ret_types[0] == ValType::Term,
            "BIF tail call from non-Term function",
        )?;
        call_direct(s, key, args)?;
        // The runtime returns either the term or THE_NON_VALUE, both of
        // which the caller already handles in the normal return register.
        emit(s, MachOp::FrameExit { frame: s.frame });
        emit(s, MachOp::Ret);
        return Ok(());
    }
    sel_dyn_tail(
        s,
        RtSym::ApplyMfa,
        &[
            RtArg::Ctx,
            RtArg::Imm(encode_atom(module)),
            RtArg::Imm(encode_atom(function)),
            RtArg::Imm(args.len() as u64),
        ],
        args,
    )
}

pub(super) fn check_nif_override(s: &mut Sel, module: u32, t: u8, slow: u32) {
    let (word, bit) = module_bit(module);
    // Program registration seeds the compiler's atom ids and rejects a table
    // larger than the runtime's atom space before executing compiled code.
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: NIF_MODULES_PTR });
    emit(s, MachOp::Load { dst: t, base: t, off: (word * 8) as i32 });
    let mask = if bit <= 30 {
        1 << bit
    } else {
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: bit as u8 });
        1
    };
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: mask });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
}

fn sel_map_size(s: &mut Sel, dst: ValId, arg: ValId, module: u32, slow: u32) -> Result<(), CompileError> {
    let map = get(s, arg, s.ri.s1)?;
    let t = s.ri.s0;
    // The resolver is also a GC safepoint when runtime-only allocation fills
    // the heap. Keep it reachable even in loops with no inline allocations.
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: t, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, t, slow);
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

fn sel_element(
    s: &mut Sel,
    dst: ValId,
    args: &[ValId],
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    // Keep the resolver safepoint reachable in allocation-free loops.
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);

    // Compact constant-index fast path when `1 <= k <= 32` (single `ldur` on AArch64).
    if let Some(raw) = s.plan.consts[args[0].0 as usize] {
        if raw & TAG_SMALL_MASK == TAG_SMALL {
            let val = (raw as i64) >> SMALL_SHIFT;
            if (1..=32).contains(&val) {
                let k = val as usize;
                let t = get(s, args[1], s1)?;
                boxed_subtag_check(s, t, s0, HDR_TUPLE, slow);
                emit(
                    s,
                    MachOp::Load {
                        dst: s0,
                        base: t,
                        off: boxed_word_offset(0),
                    },
                );
                emit(
                    s,
                    MachOp::CmpRI {
                        a: s0,
                        imm: make_header(HDR_TUPLE, k as u64) as i32,
                    },
                );
                emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
                let d = dst_reg(s, dst, s0)?;
                emit(
                    s,
                    MachOp::Load {
                        dst: d,
                        base: t,
                        off: boxed_word_offset(k),
                    },
                );
                emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
                return put(s, dst, d);
            }
        }
    }

    // Dynamic small-integer index fast path.
    let t = get(s, args[1], s1)?;
    let i = match vloc(s, args[0])? {
        MLoc::Reg(r) => r,
        _ => {
            let spare = if t != s1 {
                Ok(s1)
            } else {
                call_scratch(s, args, &[])
            };
            let Ok(spare) = spare else {
                emit(s, MachOp::Jmp { label: slow });
                return Ok(());
            };
            get_into(s, args[0], spare)?;
            spare
        }
    };
    tag_check(s, i, s0, TAG_SMALL_MASK as i32, TAG_SMALL as i32, slow);
    boxed_subtag_check(s, t, s0, HDR_TUPLE, slow);
    // `1 <= i`: `16i + 15 >= 31` (signed).
    emit(s, MachOp::CmpRI { a: i, imm: 31 });
    emit(s, MachOp::Jcc { cond: Cond::Lt, label: slow });
    // `i <= arity`: `16i + 15 < 16 * arity + 31` (`header >> 2 == 16 * arity`).
    emit(
        s,
        MachOp::Load {
            dst: s0,
            base: t,
            off: boxed_word_offset(0),
        },
    );
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: s0, amt: 2 });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: s0, imm: 31 });
    emit(s, MachOp::CmpRR { a: i, b: s0 });
    emit(s, MachOp::Jcc { cond: Cond::Uge, label: slow });
    // Element `i` is at `(t - 2) + 8i` = `t + ((16i + 15) >> 1) - 9`.
    emit(s, MachOp::MovRR { dst: s0, src: i });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: s0, amt: 1 });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s0, imm: 9 });
    let d = dst_reg(s, dst, s0)?;
    emit(
        s,
        MachOp::LoadIdx {
            dst: d,
            base: t,
            index: s0,
            size: 8,
        },
    );
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    put(s, dst, d)
}

fn sel_tuple_size(
    s: &mut Sel,
    dst: ValId,
    arg: ValId,
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let s1 = s.ri.s1;
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);

    let t = get(s, arg, s1)?;
    boxed_subtag_check(s, t, s0, HDR_TUPLE, slow);
    let d = dst_reg(s, dst, s0)?;
    emit(
        s,
        MachOp::Load {
            dst: d,
            base: t,
            off: boxed_word_offset(0),
        },
    );
    // `HDR_TUPLE == 0`, so `(header >> 2) | TAG_SMALL == (arity << 4) | TAG_SMALL`.
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: d, amt: 2 });
    emit(s, MachOp::AluRI { op: AluOp::Or, dst: d, imm: TAG_SMALL as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    put(s, dst, d)
}

fn sel_is_map_key(
    s: &mut Sel,
    dst: ValId,
    args: &[ValId],
    module: u32,
    direct_key_id: u32,
    exc: Option<BlockId>,
) -> Result<(), CompileError> {
    let slow = new_label(s);
    let done = new_label(s);
    let ret_false = new_label(s);
    let finish = new_label(s);
    let s0 = s.ri.s0;

    // Stage `(map, key)` into `(args[1], args[2])` before any branch to `slow`;
    // `FlatMapGet1` preserves both registers so `slow` reuses them directly.
    super::flatmap::prepare_thunk_args(s, &[args[1], args[0]])?;
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::FlatMapGet1.func_id(),
            safepoint: NO_SAFEPOINT,
        },
    );
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_SLOW as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    let d = dst_reg(s, dst, s0)?;
    emit(
        s,
        MachOp::CmpRI {
            a: s.ri.cret,
            imm: FLATMAP_GET_MISS as i32,
        },
    );
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: ret_false });
    emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_TRUE) });
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(ret_false));
    emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_FALSE) });
    emit(s, MachOp::Label(finish));
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    put(s, dst, d)?;
    emit(s, MachOp::Label(done));

    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    // `args[1]` holds `map`, `args[2]` holds `key`. Stage `(ctx, key_id, key, map)`
    // directly for `CallBifDirect` (`args[2]` is already `key`).
    if s.target != Target::LinuxX86_64 {
        emit(s, MachOp::MovRR { dst: s.ri.args[0], src: s.ri.ctx });
    }
    emit(s, MachOp::MovRR { dst: s.ri.args[3], src: s.ri.args[1] });
    emit(s, MachOp::MovRI { dst: s.ri.args[1], imm: u64::from(direct_key_id) });
    let safepoint = next_safepoint(s);
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::CallBifDirect.func_id(),
            safepoint,
        },
    );
    skip_safepoint(s);
    exc_check(s, Some(s.ri.cret), exc);
    put(s, dst, s.ri.cret)?;
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
    Ok(())
}
