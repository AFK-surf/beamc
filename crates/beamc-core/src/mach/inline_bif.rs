//! Local machine selection of BIFs whose operands admit an exact inline path.

use super::hot_path::{boxed_word_offset, call_scratch, check_heap, heap_bs_direct_data};
use super::*;
use crate::abi::{
    ATOM_ERROR, ATOM_FALSE, ATOM_OK, ATOM_TRUE, CTX_OFF_PID, CTX_OFF_X_REGS, SMALL_SHIFT,
    TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK,
};
use crate::abi_names::{
    direct_bif,
    native_thunk::{FLATMAP_GET_MISS, FLATMAP_SLOW, NativeThunk},
};
use crate::abi_names::nif::{module_bit, NIF_MODULES_PTR};
use crate::abi_names::term_layout::{
    HEAP_BIN_DATA, MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_ROOT, MAP_KIND_SHIFT, MAP_META,
    MAP_ROOT_SIZE, MATCH_CTX_FLAG_BIT, SUB_BIN_OFFSET, SUB_BIN_SIZE,
};

#[derive(Clone, Copy)]
enum InlineCall {
    SelfPid,
    Hd,
    Tl,
    Not,
    MapSize,
    BinaryPart,
    IntegerToBinary1,
    BinaryToInteger1,
    Element,
    TupleSize,
    IsMapKey,
    MapFind,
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
pub(super) enum ResultDest {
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

pub(super) fn finish_result(s: &mut Sel, dest: ResultDest, reg: u8) -> Result<(), CompileError> {
    match dest {
        ResultDest::Val(dst) => put(s, dst, reg),
        ResultDest::Tail => {
            emit_reg_copy_if_needed(s, reg, s.ri.rets[0]);
            emit(s, MachOp::FrameExit { frame: s.frame });
            emit(s, MachOp::Ret);
            Ok(())
        }
    }
}

/// The inline form of a builtin call, if it has one. The certified build (`no_tables`) calls `self/0` and `hd/1`: they are
/// admitted builtins, and the inline forms read `NIF_MODULES_PTR` (`check_nif_override`), which the certificate checkers
/// refuse. The others stay inline there too, since none of them is admitted.
fn inline_call(s: &Sel, module: u32, function: u32, arity: usize) -> Option<InlineCall> {
    if s.compact_cold {
        return None;
    }
    let Some(module) = s.prog.atom_table.get(module as usize) else { return None };
    let Some(function) = s.prog.atom_table.get(function as usize) else { return None };
    match (module.as_str(), function.as_str(), arity) {
        ("erlang", "self", 0) => {
            if s.no_tables {
                None
            } else {
                Some(InlineCall::SelfPid)
            }
        }
        ("erlang", "hd", 1) => {
            if s.no_tables {
                None
            } else {
                Some(InlineCall::Hd)
            }
        }
        ("erlang", "tl", 1) => Some(InlineCall::Tl),
        ("erlang", "not", 1) => Some(InlineCall::Not),
        ("erlang", "map_size", 1) | ("maps", "size", 1) => Some(InlineCall::MapSize),
        ("erlang", "binary_part", 3) | ("binary", "part", 3) => Some(InlineCall::BinaryPart),
        ("erlang", "integer_to_binary", 1) => Some(InlineCall::IntegerToBinary1),
        ("erlang", "binary_to_integer", 1) => Some(InlineCall::BinaryToInteger1),
        ("erlang", "element", 2) => Some(InlineCall::Element),
        ("erlang", "tuple_size", 1) => Some(InlineCall::TupleSize),
        ("erlang", "is_map_key", 2) | ("maps", "is_key", 2) => Some(InlineCall::IsMapKey),
        ("maps", "find", 2) => Some(InlineCall::MapFind),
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
    require(vtype(s, dst) == ValType::Term, "BIF operands must be Term")?;
    require(all_type(&s.f.val_types, args, ValType::Term), "BIF operands must be Term")?;
    let dest = ResultDest::Val(dst);
    match bif {
        InlineCall::IsMapKey
        | InlineCall::MapFind
        | InlineCall::MapGet2
        | InlineCall::MapGet3
        | InlineCall::MapPut3 => {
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
        InlineCall::SelfPid => sel_self_pid(s, dest, module, slow)?,
        InlineCall::Hd => sel_hd_tl(s, dest, args[0], module, slow, false)?,
        InlineCall::Tl => sel_hd_tl(s, dest, args[0], module, slow, true)?,
        InlineCall::Not => sel_not(s, dest, args[0], module, slow)?,
        InlineCall::MapSize => sel_map_size(s, dest, args[0], module, slow)?,
        InlineCall::BinaryPart => super::binary_part::select(s, dest, args, module, slow)?,
        InlineCall::IntegerToBinary1 => sel_integer_to_binary(s, dest, args[0], module, slow)?,
        InlineCall::BinaryToInteger1 => sel_binary_to_integer(s, dest, args[0], module, slow)?,
        InlineCall::Element => sel_element(s, dest, args, module, slow)?,
        InlineCall::TupleSize => sel_tuple_size(s, dest, args[0], module, slow)?,
        InlineCall::Min => sel_min_max(s, dest, args, module, slow, false)?,
        InlineCall::Max => sel_min_max(s, dest, args, module, slow, true)?,
        InlineCall::Abs => sel_abs(s, dest, args[0], module, slow)?,
        InlineCall::IsInteger3 => sel_is_integer3(s, dest, args, module, slow)?,
        InlineCall::SmallCmp(cond) => sel_small_cmp(s, dest, args, module, slow, cond)?,
        InlineCall::IsMapKey
        | InlineCall::MapFind
        | InlineCall::MapGet2
        | InlineCall::MapGet3
        | InlineCall::MapPut3 => {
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
    let Some(module_name) = names.get(module as usize) else { return None };
    let Some(function_name) = names.get(function as usize) else { return None };
    let Some(id) = direct_bif::lookup(module_name, function_name, arity) else { return None };
    Some(direct_bif::call_key(module, id))
}

fn call_direct(s: &mut Sel, key: u32, args: &[ValId]) -> Result<(), CompileError> {
    require(all_type(&s.f.val_types, args, ValType::Term), "BIF operands must be Term")?;
    let regs = direct_call_args(&s.plan.consts, &s.plan.skip_def, key, args);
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

fn direct_call_args(
    consts: &[Option<u64>],
    skip_def: &[bool],
    key: u32,
    args: &[ValId],
) -> [RtArg; 2 + direct_bif::MAX_ARITY] {
    let mut regs = [RtArg::Imm(0); 2 + direct_bif::MAX_ARITY];
    regs[0] = RtArg::Ctx;
    regs[1] = RtArg::Imm(u64::from(key));
    let mut i = 0;
    while i < args.len() && 2 + i < regs.len() {
        regs[2 + i] = planned_rt_arg(consts, skip_def, args[i]);
        i += 1;
    }
    regs
}

pub(super) fn sel_tail_bif(
    s: &mut Sel,
    module: u32,
    function: u32,
    args: &[ValId],
) -> Result<(), CompileError> {
    if let Some(key) = direct_key(s, module, function, args.len()) {
        require(s.f.ret_types.len() == 1, "BIF tail call from non-Term function")?;
        require(first_return_is_term(&s.f.ret_types), "BIF tail call from non-Term function")?;
        if let Some(bif) = inline_call(s, module, function, args.len()) {
            return sel_inline_tail_bif(s, bif, module, key, args);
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

fn sel_inline_tail_bif(
    s: &mut Sel,
    bif: InlineCall,
    module: u32,
    key: u32,
    args: &[ValId],
) -> Result<(), CompileError> {
    require(all_type(&s.f.val_types, args, ValType::Term), "BIF operands must be Term")?;
    let dest = ResultDest::Tail;
    match bif {
        InlineCall::IsMapKey
        | InlineCall::MapFind
        | InlineCall::MapGet2
        | InlineCall::MapGet3
        | InlineCall::MapPut3 => {
            return sel_flatmap_bif(s, bif, dest, args, module, key, None);
        }
        _ => {}
    }
    let slow = new_label(s);
    match bif {
        InlineCall::SelfPid => sel_self_pid(s, dest, module, slow)?,
        InlineCall::Hd => sel_hd_tl(s, dest, args[0], module, slow, false)?,
        InlineCall::Tl => sel_hd_tl(s, dest, args[0], module, slow, true)?,
        InlineCall::Not => sel_not(s, dest, args[0], module, slow)?,
        InlineCall::MapSize => sel_map_size(s, dest, args[0], module, slow)?,
        InlineCall::BinaryPart => super::binary_part::select(s, dest, args, module, slow)?,
        InlineCall::IntegerToBinary1 => sel_integer_to_binary(s, dest, args[0], module, slow)?,
        InlineCall::BinaryToInteger1 => sel_binary_to_integer(s, dest, args[0], module, slow)?,
        InlineCall::Element => sel_element(s, dest, args, module, slow)?,
        InlineCall::TupleSize => sel_tuple_size(s, dest, args[0], module, slow)?,
        InlineCall::Min => sel_min_max(s, dest, args, module, slow, false)?,
        InlineCall::Max => sel_min_max(s, dest, args, module, slow, true)?,
        InlineCall::Abs => sel_abs(s, dest, args[0], module, slow)?,
        InlineCall::IsInteger3 => sel_is_integer3(s, dest, args, module, slow)?,
        InlineCall::SmallCmp(cond) => sel_small_cmp(s, dest, args, module, slow, cond)?,
        InlineCall::IsMapKey
        | InlineCall::MapFind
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
    Ok(())
}

pub(super) fn check_nif_override(s: &mut Sel, module: u32, t: u8, slow: u32) {
    let (word, bit) = module_bit(module);
    // Program registration seeds the compiler's atom ids and rejects a table
    // larger than the runtime's atom space before executing compiled code.
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: NIF_MODULES_PTR });
    emit(s, MachOp::Load { dst: t, base: t, off: (word * 8) as i32 });
    let mask = nif_override_mask(s, t, bit);
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: mask });
    emit(s, MachOp::CmpRI { a: t, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
}

fn nif_override_mask(s: &mut Sel, scratch: u8, bit: u32) -> i32 {
    if bit <= 30 {
        1 << bit
    } else {
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: scratch, amt: bit as u8 });
        1
    }
}

fn inline_arg_scratch(
    locs: &LocTable,
    args: &[ValId],
    arg_regs: &[u8],
    taken: &[u8],
    scratch: u8,
) -> Option<u8> {
    if !taken.contains(&scratch) {
        return Some(scratch);
    }
    let mut index = 0;
    while index < arg_regs.len() {
        let reg = arg_regs[index];
        if !taken.contains(&reg) && !uses_register(locs, args, reg) {
            return Some(reg);
        }
        index += 1;
    }
    None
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
    let picked = inline_arg_scratch(&s.locs, args, s.ri.args, taken, s.ri.s1);
    let Some(reg) = picked else {
        emit(s, MachOp::Jmp { label: slow });
        return Ok(None);
    };
    get_into(s, arg, reg)?;
    used[*used_len] = reg;
    *used_len += 1;
    Ok(Some(reg))
}

fn sel_self_pid(
    s: &mut Sel,
    dest: ResultDest,
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let t = s.ri.s0;
    // Keep the resolver GC safepoint reachable in allocation-free loops.
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: t, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, t, slow);
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: CTX_OFF_PID });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, t)
}

fn sel_hd_tl(
    s: &mut Sel,
    dest: ResultDest,
    arg: ValId,
    module: u32,
    slow: u32,
    is_tl: bool,
) -> Result<(), CompileError> {
    let list = get(s, arg, s.ri.s1)?;
    let t = s.ri.s0;
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: t, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, t, slow);
    emit(s, MachOp::MovRR { dst: t, src: list });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: t, imm: TAG_PRIMARY_MASK as i32 });
    emit(s, MachOp::CmpRI { a: t, imm: TAG_PRIMARY_LIST as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    let off = if is_tl { 8 - (TAG_PRIMARY_LIST as i32) } else { -(TAG_PRIMARY_LIST as i32) };
    emit(s, MachOp::Load { dst: t, base: list, off });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, t)
}

fn sel_not(
    s: &mut Sel,
    dest: ResultDest,
    arg: ValId,
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let x = get(s, arg, s.ri.s1)?;
    let t = s.ri.s0;
    emit(s, MachOp::Load { dst: t, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: t, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, t, slow);
    let is_false = new_label(s);
    let done = new_label(s);
    emit(s, MachOp::MovRI { dst: t, imm: encode_atom(ATOM_TRUE) });
    emit(s, MachOp::CmpRR { a: x, b: t });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: is_false });
    emit(s, MachOp::MovRI { dst: t, imm: encode_atom(ATOM_FALSE) });
    emit(s, MachOp::CmpRR { a: x, b: t });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::MovRI { dst: t, imm: encode_atom(ATOM_TRUE) });
    emit(s, MachOp::Jmp { label: done });
    emit(s, MachOp::Label(is_false));
    emit(s, MachOp::MovRI { dst: t, imm: encode_atom(ATOM_FALSE) });
    emit(s, MachOp::Label(done));
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, t)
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

/// Fast path for `erlang:integer_to_binary/1` on single-digit small integers `0..=9`:
/// allocates a canonical 3-word 1-byte `HDR_HEAP_BIN` inline without a runtime call.
fn sel_integer_to_binary(
    s: &mut Sel,
    dest: ResultDest,
    arg: ValId,
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let t = call_scratch(s, &[arg], &[])?;
    check_nif_override(s, module, s0, slow);
    check_heap(s, s0, t, 3, slow);
    get_into(s, arg, t)?;
    tag_check(s, t, s0, TAG_SMALL_MASK as i32, TAG_SMALL as i32, slow);
    // Logical right shift maps negative smalls to >= 2^59, so a single unsigned
    // `<= 9` check rejects both negative and multi-digit integers.
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: t, amt: SMALL_SHIFT as u8 });
    emit(s, MachOp::CmpRI { a: t, imm: 9 });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: t, imm: i32::from(b'0') });
    emit_short_heap_bin_header(s, s0);
    emit(s, MachOp::MovRI { dst: s0, imm: 8 });
    emit(s, MachOp::Store { src: s0, base: s.ri.heap, off: 8 });
    emit_short_heap_bin_payload(s, s0, t);
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, s0)
}

pub(super) fn emit_short_heap_bin_header(s: &mut Sel, s0: u8) {
    emit(s, MachOp::MovRI { dst: s0, imm: make_header(HDR_HEAP_BIN, 2) });
    emit(s, MachOp::Store { src: s0, base: s.ri.heap, off: 0 });
}

pub(super) fn emit_short_heap_bin_payload(s: &mut Sel, s0: u8, t: u8) {
    let heap = s.ri.heap;
    emit(s, MachOp::Store { src: t, base: heap, off: 16 });
    emit(s, MachOp::Lea { dst: s0, base: heap, off: TAG_PRIMARY_BOXED as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: heap, imm: 24 });
}

/// Fast path for `erlang:binary_to_integer/1` on 1-byte ASCII digit (`'0'..='9'`)
/// heap binaries and byte-aligned sub-binaries.
fn sel_binary_to_integer(
    s: &mut Sel,
    dest: ResultDest,
    arg: ValId,
    module: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let s0 = s.ri.s0;
    let base = call_scratch(s, &[arg], &[])?;
    let idx = call_scratch(s, &[arg], &[base])?;
    let bin = get(s, arg, s.ri.s1)?;
    // Keep the runtime safepoint reachable in loops without inline allocations.
    emit(s, MachOp::Load { dst: s0, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
    emit(s, MachOp::CmpRR { a: s0, b: s.ri.heap });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    check_nif_override(s, module, s0, slow);
    tag_check(s, bin, s0, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
    emit(s, MachOp::Load { dst: s0, base: bin, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: HDR_SUBTAG_MASK as i32 });

    let sub_bin = new_label(s);
    let parse_byte = new_label(s);
    emit(s, MachOp::CmpRI { a: s0, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: sub_bin });
    emit(s, MachOp::Load { dst: s0, base: bin, off: boxed_word_offset(1) });
    emit(s, MachOp::CmpRI { a: s0, imm: 8 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Lea { dst: base, base: bin, off: boxed_word_offset(HEAP_BIN_DATA) });
    emit(s, MachOp::MovRI { dst: idx, imm: 0 });
    emit(s, MachOp::Jmp { label: parse_byte });

    emit(s, MachOp::Label(sub_bin));
    emit(s, MachOp::CmpRI { a: s0, imm: HDR_SUB_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: s0, base: bin, off: boxed_word_offset(SUB_BIN_SIZE) });
    emit(s, MachOp::CmpRI { a: s0, imm: 8 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: idx, base: bin, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::MovRR { dst: s0, src: idx });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: s0, imm: 7 });
    emit(s, MachOp::CmpRI { a: s0, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: idx, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: idx, amt: clear + 3 });
    heap_bs_direct_data(s, bin, base, s0, slow);

    emit(s, MachOp::Label(parse_byte));
    emit(s, MachOp::LoadIdx { dst: s0, base, index: idx, size: 1 });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s0, imm: i32::from(b'0') });
    emit(s, MachOp::CmpRI { a: s0, imm: 9 });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: SMALL_SHIFT as u8 });
    emit(s, MachOp::AluRI { op: AluOp::Or, dst: s0, imm: TAG_SMALL as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_result(s, dest, s0)
}

fn element_index_scratch(s: &Sel, args: &[ValId], tuple: u8, scratch: u8) -> Result<u8, CompileError> {
    if tuple != scratch {
        Ok(scratch)
    } else {
        call_scratch(s, args, &[])
    }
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
            if matches!(val, 1..=32) {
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
            let spare = element_index_scratch(s, args, t, s1);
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

fn min_max_cond(is_max: bool) -> Cond {
    if is_max { Cond::Ge } else { Cond::Le }
}

fn emit_inline_register_copy(s: &mut Sel, dst: u8, src: u8) {
    if dst != src {
        emit(s, MachOp::MovRR { dst, src });
    }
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
    let pick_a_cond = min_max_cond(is_max);
    emit(s, MachOp::Jcc { cond: pick_a_cond, label: take_a });
    emit_inline_register_copy(s, d, b);
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(take_a));
    emit_inline_register_copy(s, d, a);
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
    emit_inline_register_copy(s, d, s0);
    emit(s, MachOp::Jmp { label: finish });
    emit(s, MachOp::Label(nonneg));
    emit_inline_register_copy(s, d, a);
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

fn flatmap_return_label(s: &mut Sel, dest: ResultDest) -> u32 {
    if dest.is_tail() { 0 } else { new_label(s) }
}

fn emit_flatmap_return_label(s: &mut Sel, dest: ResultDest, label: u32) {
    if !dest.is_tail() {
        emit(s, MachOp::Label(label));
    }
}

fn stage_flatmap_slow_context(s: &mut Sel) {
    if s.target != Target::LinuxX86_64 {
        emit(s, MachOp::MovRR { dst: s.ri.args[0], src: s.ri.ctx });
    }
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
    let done = flatmap_return_label(s, dest);

    match bif {
        InlineCall::IsMapKey | InlineCall::MapFind | InlineCall::MapGet2 => {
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
            } else if matches!(bif, InlineCall::MapFind) {
                let ret_error = new_label(s);
                let finish = new_label(s);
                let d = dest_reg(s, dest, s0)?;
                let s1 = s.ri.s1;
                let heap = s.ri.heap;
                emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_GET_MISS as i32 });
                emit(s, MachOp::Jcc { cond: Cond::Eq, label: ret_error });
                // Room for 2-tuple `{ok, val}`: `heap_limit - heap_top >= 24`.
                // Only `s1` is clobbered before `slow`, preserving `args[1]` (`map`) and `args[2]` (`key`).
                emit(s, MachOp::Load { dst: s1, base: s.ri.ctx, off: CTX_OFF_HEAP_LIMIT });
                emit(s, MachOp::AluRR { op: AluOp::Sub, dst: s1, src: heap });
                emit(s, MachOp::CmpRI { a: s1, imm: 24 });
                emit(s, MachOp::Jcc { cond: Cond::Lt, label: slow });
                emit(s, MachOp::MovRI { dst: s1, imm: make_header(HDR_TUPLE, 2) });
                emit(s, MachOp::Store { src: s1, base: heap, off: 0 });
                emit(s, MachOp::MovRI { dst: s1, imm: encode_atom(ATOM_OK) });
                emit(s, MachOp::Store { src: s1, base: heap, off: 8 });
                emit(s, MachOp::Store { src: s.ri.cret, base: heap, off: 16 });
                emit(s, MachOp::Lea { dst: d, base: heap, off: TAG_PRIMARY_BOXED as i32 });
                emit(s, MachOp::AluRI { op: AluOp::Add, dst: heap, imm: 24 });
                emit(s, MachOp::Jmp { label: finish });
                emit(s, MachOp::Label(ret_error));
                emit(s, MachOp::MovRI { dst: d, imm: encode_atom(ATOM_ERROR) });
                emit(s, MachOp::Label(finish));
                emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
                finish_result(s, dest, d)?;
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
            emit_flatmap_return_label(s, dest, done);
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(slow));
            // `args[1]` holds `map`, `args[2]` holds `key`. Stage `(ctx, key_id, key, map)`
            // directly for `CallBifDirect` (`args[2]` is already `key`).
            stage_flatmap_slow_context(s);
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
            emit_flatmap_return_label(s, dest, done);
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(slow));
            // Stage `(ctx, key_id, key, map, default)` (`args[2]` is already `key`).
            stage_flatmap_slow_context(s);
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
            emit_flatmap_return_label(s, dest, done);
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(slow));
            // `args[1]=map, args[2]=key, args[3]=val` -> stage `(ctx, key_id, key, val, map)`.
            stage_flatmap_slow_context(s);
            emit(s, MachOp::MovRR { dst: s.ri.args[4], src: s.ri.args[1] });
            emit(s, MachOp::MovRI { dst: s.ri.args[1], imm: u64::from(direct_key_id) });
            finish_direct_slow(s, dest, exc, done)?;
            s.in_cold = was_cold;
            Ok(())
        }
        _ => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::CTX_OFF_PID;
    use crate::lower_rt::{lower_function, LowProgram};
    use crate::ssa::{verify_function, CallConv, SsaBlock};
    use alloc::string::String;
    use alloc::vec;

    fn select_bif(
        target: Target,
        mod_name: &str,
        fun_name: &str,
        arity: usize,
        tail: bool,
        compact_cold: bool,
    ) -> Vec<MachOp> {
        select_bif_mode(target, mod_name, fun_name, arity, tail, compact_cold, false)
    }

    fn select_bif_mode(
        target: Target,
        mod_name: &str,
        fun_name: &str,
        arity: usize,
        tail: bool,
        compact_cold: bool,
        certified: bool,
    ) -> Vec<MachOp> {
        let mut atom_table = vec![
            String::from("false"),
            String::from("true"),
            String::from("ok"),
            String::from("error"),
            String::from("test_mod"),
            String::from("test_fn"),
        ];
        let mut intern = |s: &str| -> u32 {
            if let Some(pos) = atom_table.iter().position(|a| a == s) {
                return pos as u32;
            }
            let id = atom_table.len() as u32;
            atom_table.push(String::from(s));
            id
        };
        let m_atom = intern(mod_name);
        let f_atom = intern(fun_name);

        let mut val_types = vec![ValType::Term; arity];
        let params: Vec<ValId> = (0..arity as u32).map(ValId).collect();
        let mut instrs = vec![SsaInstr::RedsCheck { cost: 1 }];
        let term = if tail {
            SsaTerm::TailCallBif {
                mod_atom: m_atom,
                fun_atom: f_atom,
                args: params.clone(),
            }
        } else {
            let dst = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            instrs.push(SsaInstr::CallBif {
                dst,
                mod_atom: m_atom,
                fun_atom: f_atom,
                args: params.clone(),
                exc: None,
            });
            SsaTerm::Return(vec![dst])
        };
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 4,
            fun_atom: 5,
            arity: arity as u16,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term; arity],
            ret_types: vec![ValType::Term],
            val_types,
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params,
                instrs,
                term,
            }],
        };
        verify_function(&f).expect("valid SSA");
        let lf = lower_function(&f).expect("lower");
        let prog = LowProgram {
            atom_table,
            literals: vec![],
            functions: vec![lf],
            exports: vec![],
            on_load: vec![],
            records: vec![],
        };
        select_function_mode(&prog, 0, target, &[], &[false], compact_cold, 0, certified)
            .expect("select")
            .ops
    }

    /// The certified build calls `self/0` and `hd/1` directly and does not read `NIF_MODULES_PTR` for them. What it
    /// does not admit stays inline (`tl/1`, as in the default build).
    #[test]
    fn the_certified_build_calls_self_and_hd() {
        let direct = NativeThunk::CallBifDirect.func_id();
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            for tail in [false, true] {
                for (name, arity) in [("self", 0), ("hd", 1)] {
                    let ops = select_bif_mode(target, "erlang", name, arity, tail, false, true);
                    let calls = ops.iter().filter(|op| matches!(**op, MachOp::CallFunc { func, .. } if func == direct));
                    assert_eq!(calls.count(), 1, "{name} {target:?} tail={tail}: {ops:?}");
                    let inline = ops.iter().any(|op| {
                        matches!(*op, MachOp::Load { off, .. }
                            if off == NIF_MODULES_PTR || off == CTX_OFF_PID || off == -(TAG_PRIMARY_LIST as i32))
                    });
                    assert!(!inline, "{name} {target:?} tail={tail}: {ops:?}");
                }
                let certified = select_bif_mode(target, "erlang", "tl", 1, tail, false, true);
                // `tl` stays inline: the two builds differ only from the slow call's failure check on
                // (`direct_checks`).
                let plain = select_bif(target, "erlang", "tl", 1, tail, false);
                let same = certified.iter().zip(&plain).take_while(|(a, b)| a == b).count();
                assert!(
                    certified == plain
                        || matches!(
                            (&certified[same - 1], &certified[same], &certified[same + 1], &plain[same]),
                            (
                                MachOp::CmpRI { .. },
                                MachOp::Jcc { cond: Cond::Eq, .. },
                                MachOp::Jmp { label },
                                MachOp::Jcc { cond: Cond::Ne, label: past }
                            ) if label == past
                        ),
                    "tl {target:?} tail={tail}: {certified:?}"
                );
            }
        }
    }

    #[test]
    fn inline_self_hd_tl_not_and_map_find_on_both_arches() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            for tail in [false, true] {
                let ops_self = select_bif(target, "erlang", "self", 0, tail, false);
                let has_pid_load = ops_self.iter().any(|op| {
                    matches!(*op, MachOp::Load { off, .. } if off == CTX_OFF_PID)
                });
                assert!(has_pid_load, "erlang:self/0 must load CTX_OFF_PID on {target:?} tail={tail}");

                let ops_hd = select_bif(target, "erlang", "hd", 1, tail, false);
                let has_hd_load = ops_hd.iter().any(|op| {
                    matches!(*op, MachOp::Load { off, .. } if off == -(TAG_PRIMARY_LIST as i32))
                });
                assert!(has_hd_load, "erlang:hd/1 must load cons head on {target:?} tail={tail}");

                let ops_tl = select_bif(target, "erlang", "tl", 1, tail, false);
                let has_tl_load = ops_tl.iter().any(|op| {
                    matches!(*op, MachOp::Load { off, .. } if off == 8 - (TAG_PRIMARY_LIST as i32))
                });
                assert!(has_tl_load, "erlang:tl/1 must load cons tail on {target:?} tail={tail}");

                let ops_not = select_bif(target, "erlang", "not", 1, tail, false);
                let has_true_cmp = ops_not.iter().any(|op| {
                    matches!(*op, MachOp::MovRI { imm, .. } if imm == encode_atom(ATOM_TRUE))
                });
                assert!(has_true_cmp, "erlang:not/1 must inline bool check on {target:?} tail={tail}");

                let ops_find = select_bif(target, "maps", "find", 2, tail, false);
                let has_flatmap_get = ops_find.iter().any(|op| {
                    matches!(*op, MachOp::CallFunc { func, .. } if func == NativeThunk::FlatMapGet1.func_id())
                });
                let has_ok_tuple = ops_find.iter().any(|op| {
                    matches!(*op, MachOp::MovRI { imm, .. } if imm == encode_atom(ATOM_OK))
                });
                let has_err_atom = ops_find.iter().any(|op| {
                    matches!(*op, MachOp::MovRI { imm, .. } if imm == encode_atom(ATOM_ERROR))
                });
                assert!(
                    has_flatmap_get && has_ok_tuple && has_err_atom,
                    "maps:find/2 must inline FlatMapGet1 + {{ok, V}} / error on {target:?} tail={tail}"
                );
            }
        }
    }

    #[test]
    fn inline_single_digit_integer_binary_bifs_on_all_targets() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            for tail in [false, true] {
                let ops_i2b = select_bif(target, "erlang", "integer_to_binary", 1, tail, false);
                let has_heap_bin_hdr = ops_i2b.iter().any(|op| {
                    matches!(*op, MachOp::MovRI { imm, .. } if imm == make_header(HDR_HEAP_BIN, 2))
                });
                let has_ascii_zero = ops_i2b.iter().any(|op| {
                    matches!(*op, MachOp::AluRI { op: AluOp::Add, imm, .. } if imm == i32::from(b'0'))
                });
                assert!(
                    has_heap_bin_hdr && has_ascii_zero,
                    "erlang:integer_to_binary/1 must inline 1-byte HDR_HEAP_BIN on {target:?} tail={tail}"
                );

                let ops_b2i = select_bif(target, "erlang", "binary_to_integer", 1, tail, false);
                let has_byte_load = ops_b2i.iter().any(|op| {
                    matches!(*op, MachOp::LoadIdx { size: 1, .. })
                });
                let has_sub_zero = ops_b2i.iter().any(|op| {
                    matches!(*op, MachOp::AluRI { op: AluOp::Sub, imm, .. } if imm == i32::from(b'0'))
                });
                assert!(
                    has_byte_load && has_sub_zero,
                    "erlang:binary_to_integer/1 must inline 1-byte ASCII digit parse on {target:?} tail={tail}"
                );
            }
            // compact_cold functions stay on direct BIF call without inlining.
            let cold_i2b = select_bif(target, "erlang", "integer_to_binary", 1, false, true);
            assert!(
                !cold_i2b.iter().any(|op| matches!(*op, MachOp::MovRI { imm, .. } if imm == make_header(HDR_HEAP_BIN, 2))),
                "compact_cold integer_to_binary/1 must not inline on {target:?}"
            );
        }
    }
}
