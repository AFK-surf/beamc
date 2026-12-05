//! Local machine selection of BIFs whose operands admit an exact inline path.

use super::hot_path::{boxed_word_offset, call_scratch};
use super::*;
use crate::abi::{ATOM_FALSE, ATOM_TRUE, CTX_OFF_X_REGS, SMALL_SHIFT, TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::{
    direct_bif,
    native_thunk::{FLATMAP_GET_MISS, FLATMAP_SLOW, NativeThunk},
};
use crate::abi_names::nif::{module_bit, NIF_MODULES_PTR};
use crate::abi_names::term_layout::{
    MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_ROOT, MAP_KIND_SHIFT, MAP_META, MAP_ROOT_SIZE,
};

#[derive(Clone, Copy)]
enum InlineCall {
    MapSize,
    BinaryPart,
    Element,
    TupleSize,
    IsMapKey,
    MapGet2,
    MapGet3,
    MapPut3,
    Min,
    Max,
    Abs,
    IsInteger3,
    SmallCmp(Cond),
}

#[derive(Clone, Copy)]
enum ResultDest {
    Val(ValId),
    Tail,
}

impl ResultDest {
    fn is_tail(self) -> bool {
        matches!(self, Self::Tail)
    }
}

fn dest_reg(s: &Sel, dest: ResultDest, fallback: u8) -> Result<u8, CompileError> {
    match dest {
        ResultDest::Val(dst) => dst_reg(s, dst, fallback),
        ResultDest::Tail => Ok(s.ri.rets[0]),
    }
}

fn finish_result(s: &mut Sel, dest: ResultDest, reg: u8) -> Result<(), CompileError> {
    match dest {
        ResultDest::Val(dst) => put(s, dst, reg),
        ResultDest::Tail => {
            if reg != s.ri.rets[0] {
                emit(s, MachOp::MovRR { dst: s.ri.rets[0], src: reg });
            }
            emit(s, MachOp::FrameExit { frame: s.frame });
            emit(s, MachOp::Ret);
            Ok(())
        }
    }
}

fn inline_call(s: &Sel, module: u32, function: u32, arity: usize) -> Option<InlineCall> {
    if s.compact_cold {
        return None;
    }
    let module = s.prog.atom_table.get(module as usize)?;
    let function = s.prog.atom_table.get(function as usize)?;
    match (module.as_str(), function.as_str(), arity) {
        ("erlang", "map_size", 1) | ("maps", "size", 1) => Some(InlineCall::MapSize),
        ("erlang", "binary_part", 3) | ("binary", "part", 3) => Some(InlineCall::BinaryPart),
        ("erlang", "element", 2) => Some(InlineCall::Element),
        ("erlang", "tuple_size", 1) => Some(InlineCall::TupleSize),
        ("erlang", "is_map_key", 2) | ("maps", "is_key", 2) => Some(InlineCall::IsMapKey),
        ("erlang", "map_get", 2) | ("maps", "get", 2) => Some(InlineCall::MapGet2),
        ("maps", "get", 3) => Some(InlineCall::MapGet3),
        ("maps", "put", 3) | ("maps", "update", 3) => Some(InlineCall::MapPut3),
        ("erlang", "min", 2) => Some(InlineCall::Min),
        ("erlang", "max", 2) => Some(InlineCall::Max),
        ("erlang", "abs", 1) => Some(InlineCall::Abs),
        ("erlang", "is_integer", 3) => Some(InlineCall::IsInteger3),
        ("erlang", "<", 2) => Some(InlineCall::SmallCmp(Cond::Lt)),
        ("erlang", "=<", 2) => Some(InlineCall::SmallCmp(Cond::Le)),
        ("erlang", ">", 2) => Some(InlineCall::SmallCmp(Cond::Gt)),
        ("erlang", ">=", 2) => Some(InlineCall::SmallCmp(Cond::Ge)),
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
    let dest = ResultDest::Val(dst);
    match bif {
        InlineCall::IsMapKey | InlineCall::MapGet2 | InlineCall::MapGet3 | InlineCall::MapPut3 => {
            if let Some(key) = direct_key(s, module, function, args.len()) {
                return sel_flatmap_bif(s, bif, dest, args, module, key, exc);
            }
            return sel_dyn_call(s, RtSym::ApplyMfa, &resolver_args, args, exc, dst);
        }
        _ => {}
    }
    let slow = new_label(s);
    let done = new_label(s);
    match bif {
        InlineCall::MapSize => sel_map_size(s, dest, args[0], module, slow)?,
        InlineCall::BinaryPart => super::binary_part::select(s, dst, args, module, slow)?,
        InlineCall::Element => sel_element(s, dest, args, module, slow)?,
        InlineCall::TupleSize => sel_tuple_size(s, dest, args[0], module, slow)?,
        InlineCall::Min => sel_min_max(s, dest, args, module, slow, false)?,
        InlineCall::Max => sel_min_max(s, dest, args, module, slow, true)?,
        InlineCall::Abs => sel_abs(s, dest, args[0], module, slow)?,
        InlineCall::IsInteger3 => sel_is_integer3(s, dest, args, module, slow)?,
        InlineCall::SmallCmp(cond) => sel_small_cmp(s, dest, args, module, slow, cond)?,
        InlineCall::IsMapKey | InlineCall::MapGet2 | InlineCall::MapGet3 | InlineCall::MapPut3 => {
            unreachable!()
        }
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
        if let Some(bif) = inline_call(s, module, function, args.len()) {
            if !matches!(bif, InlineCall::BinaryPart) {
                require(all_type(s, args, ValType::Term), "BIF operands must be Term")?;
                let dest = ResultDest::Tail;
                match bif {
                    InlineCall::IsMapKey
                    | InlineCall::MapGet2
                    | InlineCall::MapGet3
                    | InlineCall::MapPut3 => {
                        return sel_flatmap_bif(s, bif, dest, args, module, key, None);
                    }
                    _ => {}
                }
                let slow = new_label(s);
                match bif {
                    InlineCall::MapSize => sel_map_size(s, dest, args[0], module, slow)?,
                    InlineCall::Element => sel_element(s, dest, args, module, slow)?,
                    InlineCall::TupleSize => sel_tuple_size(s, dest, args[0], module, slow)?,
                    InlineCall::Min => sel_min_max(s, dest, args, module, slow, false)?,
                    InlineCall::Max => sel_min_max(s, dest, args, module, slow, true)?,
                    InlineCall::Abs => sel_abs(s, dest, args[0], module, slow)?,
                    InlineCall::IsInteger3 => sel_is_integer3(s, dest, args, module, slow)?,
                    InlineCall::SmallCmp(cond) => sel_small_cmp(s, dest, args, module, slow, cond)?,
                    InlineCall::BinaryPart
                    | InlineCall::IsMapKey
                    | InlineCall::MapGet2
                    | InlineCall::MapGet3
                    | InlineCall::MapPut3 => unreachable!(),
                }
                let was_cold = s.in_cold;
                s.in_cold = true;
                emit(s, MachOp::Label(slow));
                call_direct(s, key, args)?;
                emit(s, MachOp::FrameExit { frame: s.frame });
                emit(s, MachOp::Ret);
                s.in_cold = was_cold;
                return Ok(());
            }
        }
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

fn load_inline_arg(
    s: &mut Sel,
    arg: ValId,
    args: &[ValId],
    used: &mut [u8],
    used_len: &mut usize,
    slow: u32,
) -> Result<Option<u8>, CompileError> {
    if let MLoc::Reg(r) = vloc(s, arg)? {
        return Ok(Some(r));
    }
    let taken = &used[..*used_len];
    let mut picked = None;
    if !taken.contains(&s.ri.s1) {
        picked = Some(s.ri.s1);
    } else {
        for &reg in s.ri.args {
            if !taken.contains(&reg)
                && !args.iter().any(|v| s.locs[v.0 as usize] == Some(PhysLoc::Reg(reg)))
            {
                picked = Some(reg);
                break;
            }
        }
    }
    let Some(reg) = picked else {
        emit(s, MachOp::Jmp { label: slow });
        return Ok(None);
    };
    get_into(s, arg, reg)?;
    used[*used_len] = reg;
    *used_len += 1;
    Ok(Some(reg))
}

fn sel_map_size(
    s: &mut Sel,
    dest: ResultDest,
    arg: ValId,
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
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
    finish_result(s, dest, t)
}

fn sel_element(
    s: &mut Sel,
    dest: ResultDest,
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
                let d = dest_reg(s, dest, s0)?;
                emit(
                    s,
                    MachOp::Load {
                        dst: d,
                        base: t,
                        off: boxed_word_offset(k),
                    },
                );
                emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
                return finish_result(s, dest, d);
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
    let d = dest_reg(s, dest, s0)?;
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
    finish_result(s, dest, d)
}

fn sel_tuple_size(
    s: &mut Sel,
    dest: ResultDest,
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
    let d = dest_reg(s, dest, s0)?;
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
    finish_result(s, dest, d)
}

fn sel_min_max(
    s: &mut Sel,
    dest: ResultDest,
    args: &[ValId],
    module: u32,
    slow: u32,
    is_max: bool,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);

    let mut used = [0u8; 2];
    let mut used_len = 0;
    let Some(a) = load_inline_arg(s, args[0], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    let Some(b) = load_inline_arg(s, args[1], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    // Both operands are small integers iff `((a & b) & TAG_SMALL_MASK) == TAG_SMALL`.
    emit(s, MachOp::MovRR { dst: s0, src: a });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: s0, src: b });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: TAG_SMALL_MASK as i32 });
    emit(s, MachOp::CmpRI { a: s0, imm: TAG_SMALL as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

    let take_a = new_label(s);
    let finish = new_label(s);
    let d = dest_reg(s, dest, s0)?;
    emit(s, MachOp::CmpRR { a, b });
    let pick_a_cond = if is_max { Cond::Ge } else { Cond::Le };
    emit(s, MachOp::Jcc { cond: pick_a_cond, label: take_a });
    if d != b {
        emit(s, MachOp::MovRR { dst: d, src: b });
    }
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(take_a));
    if d != a {
        emit(s, MachOp::MovRR { dst: d, src: a });
    }
    emit(s, MachOp::Label(finish));
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, d)
}

fn sel_abs(
    s: &mut Sel,
    dest: ResultDest,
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

    let a = get(s, arg, s1)?;
    tag_check(s, a, s0, TAG_SMALL_MASK as i32, TAG_SMALL as i32, slow);
    let nonneg = new_label(s);
    let finish = new_label(s);
    let d = dest_reg(s, dest, s0)?;
    emit(s, MachOp::CmpRI { a, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ge, label: nonneg });
    // Tagged small int `a = 16*v + 15` (`v < 0`): `30 - a = 15 - 16*v = ((-v) << 4) | 15`.
    // Only `MIN_SMALL` (`v = -(1 << 59)`, `a = i64::MIN + 15`) wraps negative and falls back.
    emit(s, MachOp::MovRI { dst: s0, imm: 30 });
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: s0, src: a });
    emit(s, MachOp::CmpRI { a: s0, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Lt, label: slow });
    if d != s0 {
        emit(s, MachOp::MovRR { dst: d, src: s0 });
    }
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(nonneg));
    if d != a {
        emit(s, MachOp::MovRR { dst: d, src: a });
    }
    emit(s, MachOp::Label(finish));
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, d)
}

fn sel_is_integer3(
    s: &mut Sel,
    dest: ResultDest,
    args: &[ValId],
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);

    let mut used = [0u8; 3];
    let mut used_len = 0;
    let Some(x) = load_inline_arg(s, args[0], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    let Some(lo) = load_inline_arg(s, args[1], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    let Some(hi) = load_inline_arg(s, args[2], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    // Require all three operands to be small ints so non-integer bounds still raise `badarg`
    // and bignums follow exact arbitrary-precision ordering in the slow path.
    emit(s, MachOp::MovRR { dst: s0, src: x });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: s0, src: lo });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: s0, src: hi });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: TAG_SMALL_MASK as i32 });
    emit(s, MachOp::CmpRI { a: s0, imm: TAG_SMALL as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

    let ret_false = new_label(s);
    let finish = new_label(s);
    let d = dest_reg(s, dest, s0)?;
    emit(s, MachOp::CmpRR { a: x, b: lo });
    emit(s, MachOp::Jcc { cond: Cond::Lt, label: ret_false });
    emit(s, MachOp::CmpRR { a: x, b: hi });
    emit(s, MachOp::Jcc { cond: Cond::Gt, label: ret_false });
    emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_TRUE) });
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(ret_false));
    emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_FALSE) });
    emit(s, MachOp::Label(finish));
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, d)
}

fn sel_small_cmp(
    s: &mut Sel,
    dest: ResultDest,
    args: &[ValId],
    module: u32,
    slow: u32,
    cond: Cond,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);

    let mut used = [0u8; 2];
    let mut used_len = 0;
    let Some(a) = load_inline_arg(s, args[0], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    let Some(b) = load_inline_arg(s, args[1], args, &mut used, &mut used_len, slow)? else {
        return Ok(());
    };
    emit(s, MachOp::MovRR { dst: s0, src: a });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: s0, src: b });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: TAG_SMALL_MASK as i32 });
    emit(s, MachOp::CmpRI { a: s0, imm: TAG_SMALL as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

    let ret_true = new_label(s);
    let finish = new_label(s);
    let d = dest_reg(s, dest, s0)?;
    emit(s, MachOp::CmpRR { a, b });
    emit(s, MachOp::Jcc { cond, label: ret_true });
    emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_FALSE) });
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(ret_true));
    emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_TRUE) });
    emit(s, MachOp::Label(finish));
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, d)
}

fn finish_direct_slow(
    s: &mut Sel,
    dest: ResultDest,
    exc: Option<BlockId>,
    done: u32,
) -> Result<(), CompileError> {
    let safepoint = next_safepoint(s);
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::CallBifDirect.func_id(),
            safepoint,
        },
    );
    match dest {
        ResultDest::Val(dst) => {
            skip_safepoint(s);
            exc_check(s, Some(s.ri.cret), exc);
            put(s, dst, s.ri.cret)?;
            emit(s, MachOp::Jmp { label: done });
        }
        ResultDest::Tail => {
            emit(s, MachOp::FrameExit { frame: s.frame });
            emit(s, MachOp::Ret);
        }
    }
    Ok(())
}

fn sel_flatmap_bif(
    s: &mut Sel,
    bif: InlineCall,
    dest: ResultDest,
    args: &[ValId],
    module: u32,
    direct_key_id: u32,
    exc: Option<BlockId>,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let done = if dest.is_tail() { 0 } else { new_label(s) };

    match bif {
        InlineCall::IsMapKey | InlineCall::MapGet2 => {
            let slow = new_label(s);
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
            if matches!(bif, InlineCall::MapGet2) {
                emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_GET_MISS as i32 });
                emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
                emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
                finish_result(s, dest, s.ri.cret)?;
            } else {
                let ret_false = new_label(s);
                let finish = new_label(s);
                let d = dest_reg(s, dest, s0)?;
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
                finish_result(s, dest, d)?;
            }
            if !dest.is_tail() {
                emit(s, MachOp::Label(done));
            }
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
            finish_direct_slow(s, dest, exc, done)?;
            s.in_cold = was_cold;
            Ok(())
        }
        InlineCall::MapGet3 => {
            let slow = new_label(s);
            let hit = new_label(s);
            let const_default = s.plan.consts[args[2].0 as usize];
            if const_default.is_none() {
                let def_reg = get(s, args[2], s0)?;
                emit(
                    s,
                    MachOp::Store {
                        src: def_reg,
                        base: s.ri.ctx,
                        off: CTX_OFF_X_REGS + 16,
                    },
                );
            }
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
            emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_GET_MISS as i32 });
            emit(s, MachOp::Jcc { cond: Cond::Ne, label: hit });
            if let Some(imm) = const_default {
                emit(s, MachOp::MovRI { dst: s.ri.cret, imm });
            } else {
                emit(
                    s,
                    MachOp::Load {
                        dst: s.ri.cret,
                        base: s.ri.ctx,
                        off: CTX_OFF_X_REGS + 16,
                    },
                );
            }
            emit(s, MachOp::Label(hit));
            emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
            finish_result(s, dest, s.ri.cret)?;
            if !dest.is_tail() {
                emit(s, MachOp::Label(done));
            }
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(slow));
            // Stage `(ctx, key_id, key, map, default)` (`args[2]` is already `key`).
            if s.target != Target::LinuxX86_64 {
                emit(s, MachOp::MovRR { dst: s.ri.args[0], src: s.ri.ctx });
            }
            emit(s, MachOp::MovRR { dst: s.ri.args[3], src: s.ri.args[1] });
            if let Some(imm) = const_default {
                emit(s, MachOp::MovRI { dst: s.ri.args[4], imm });
            } else {
                emit(
                    s,
                    MachOp::Load {
                        dst: s.ri.args[4],
                        base: s.ri.ctx,
                        off: CTX_OFF_X_REGS + 16,
                    },
                );
            }
            emit(s, MachOp::MovRI { dst: s.ri.args[1], imm: u64::from(direct_key_id) });
            finish_direct_slow(s, dest, exc, done)?;
            s.in_cold = was_cold;
            Ok(())
        }
        InlineCall::MapPut3 => {
            let slow = new_label(s);
            // `FlatMapPut1` expects `(map, key, val)` in `(args[1], args[2], args[3])`
            // and preserves all three registers on `FLATMAP_SLOW`.
            super::flatmap::prepare_thunk_args(s, &[args[2], args[0], args[1]])?;
            emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
            emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
            emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
            check_nif_override(s, module, s0, slow);
            emit(
                s,
                MachOp::CallFunc {
                    func: NativeThunk::FlatMapPut1.func_id(),
                    safepoint: NO_SAFEPOINT,
                },
            );
            emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_SLOW as i32 });
            emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
            emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
            finish_result(s, dest, s.ri.cret)?;
            if !dest.is_tail() {
                emit(s, MachOp::Label(done));
            }
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(slow));
            // `args[1]=map, args[2]=key, args[3]=val` -> stage `(ctx, key_id, key, val, map)`.
            if s.target != Target::LinuxX86_64 {
                emit(s, MachOp::MovRR { dst: s.ri.args[0], src: s.ri.ctx });
            }
            emit(s, MachOp::MovRR { dst: s.ri.args[4], src: s.ri.args[1] });
            emit(s, MachOp::MovRI { dst: s.ri.args[1], imm: u64::from(direct_key_id) });
            finish_direct_slow(s, dest, exc, done)?;
            s.in_cold = was_cold;
            Ok(())
        }
        _ => unreachable!(),
    }
}
