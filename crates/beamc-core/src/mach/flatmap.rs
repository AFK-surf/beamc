//! Inline exact lookups and presence tests of static immediate keys in a flat map.

use super::hot_path::{boxed_word_offset, call_scratch, prim_nargs};
use super::*;
use crate::abi::{
    IMMED2_SHIFT, SMALL_SHIFT, TAG_ATOM, TAG_IMMED2_MASK, TAG_PID, TAG_PORT, TAG_PRIMARY_IMMED,
    TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK,
};
use crate::abi_names::native_thunk::{FLATMAP_GET_MISS, FLATMAP_SLOW, NativeThunk};
use crate::abi_names::PRIM_BRANCH_ONLY;
use crate::abi_names::term_layout::{MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_SHIFT, MAP_META};
use core::cmp::Ordering;

// Bound the inline code at each site. Wider matches use the ordinary primitive.
const MAX_KEYS: usize = 8;

pub(super) fn immediate_keys(consts: &[Option<u64>], args: &[ValId], n: usize) -> bool {
    if !(n > 0
        && n <= MAX_KEYS
        && args.len() == n + 1) {
        return false;
    }
    let mut i = 1;
    while i < args.len() {
        let key = consts[args[i].0 as usize];
        if !matches!(key, Some(bits) if bits & TAG_PRIMARY_MASK == TAG_PRIMARY_IMMED) {
            break;
        }
        i += 1;
    }
    i == args.len()
}

/// Prefer the runtime map's term order. Packed literals can retain a different
/// order, so scanning a suffix alone cannot establish that a key is missing.
fn compare(names: &[String], a: u64, b: u64) -> Ordering {
    let a_small = a & TAG_SMALL_MASK == TAG_SMALL;
    let b_small = b & TAG_SMALL_MASK == TAG_SMALL;
    match (a_small, b_small) {
        (true, true) => (a as i64).cmp(&(b as i64)),
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => {
            match (atom_name(names, a), atom_name(names, b)) {
                (Some(lhs), Some(rhs)) => match compare_atom_text(lhs.as_bytes(), rhs.as_bytes()) {
                    Ordering::Equal => a.cmp(&b),
                    order => order,
                },
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (None, None) => a.cmp(&b),
            }
        }
    }
}

// Rust str ordering compares the underlying UTF-8 bytes lexicographically.
fn compare_atom_text(lhs: &[u8], rhs: &[u8]) -> Ordering {
    let shared_len = lhs.len().min(rhs.len());
    let mut index = 0;
    let mut order = Ordering::Equal;
    while index < shared_len {
        order = lhs[index].cmp(&rhs[index]);
        if !matches!(order, Ordering::Equal) {
            break;
        }
        index += 1;
    }
    if index == shared_len {
        lhs.len().cmp(&rhs.len())
    } else {
        order
    }
}

fn atom_name(names: &[String], bits: u64) -> Option<&str> {
    if bits & TAG_IMMED2_MASK != TAG_ATOM {
        return None;
    }
    match names.get((bits >> IMMED2_SHIFT) as usize) {
        Some(name) => Some(name.as_str()),
        None => None,
    }
}

pub(super) fn select(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    select_inner(s, op, dsts, args, fail, None)
}

pub(super) fn select_branch(
    s: &mut Sel,
    args: &[ValId],
    fail: Option<BlockId>,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    let op = PrimOp::HasMapFields;
    if select_inner(s, &op, &[], args, fail, Some((yes, no, next)))? {
        return Ok(());
    }
    store_xargs(s, args)?;
    let nargs = prim_nargs(s, &op, args.len(), fail);
    sel_prim_branch_staged(s, &op, nargs, yes, no)
}

fn select_inner(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    branch: Option<(u32, u32, u32)>,
) -> Result<bool, CompileError> {
    let presence = *op == PrimOp::HasMapFields;
    let n = if presence {
        if branch.is_none() {
            require(
                map_presence_has_bool(&s.f.val_types, dsts),
                "map presence result must be Bool",
            )?;
        }
        args.len().saturating_sub(1)
    } else {
        dsts.len()
    };
    if !immediate_keys(&s.plan.consts, args, n) {
        if n == 1 && args.len() == 2 {
            return select_dynamic_single(s, op, dsts, args, fail, branch);
        }
        return Ok(false);
    }
    select_static(s, op, dsts, args, fail, branch, n, presence)
}

fn map_presence_has_bool(types: &[ValType], dsts: &[ValId]) -> bool {
    dsts.len() == 1 && types[dsts[0].0 as usize] == ValType::Bool
}

fn map_put_has_terms(types: &[ValType], dst: ValId, args: &[ValId]) -> bool {
    types[dst.0 as usize] == ValType::Term && all_type(types, args, ValType::Term)
}

fn map_labels(
    s: &mut Sel,
    branch: Option<(u32, u32, u32)>,
    presence: bool,
    nargs: u64,
    fail: Option<BlockId>,
) -> (u32, u32, u32) {
    let slow = new_label(s);
    if let Some((_, no, _)) = branch {
        return (slow, 0, no);
    }
    let done = new_label(s);
    if presence {
        return (slow, done, new_label(s));
    }
    if nargs & PRIM_BRANCH_ONLY != 0 {
        return (slow, done, exc_target(s, fail));
    }
    (slow, done, slow)
}

struct StaticMapKeys {
    keys: [(u64, usize); MAX_KEYS],
    wide: bool,
}

fn static_map_keys(
    consts: &[Option<u64>],
    names: &[String],
    args: &[ValId],
    n: usize,
) -> Result<StaticMapKeys, CompileError> {
    let mut keys = [(0, 0); MAX_KEYS];
    let mut i = 0;
    let mut wide = false;
    while i < n {
        let constant = consts[args[i + 1].0 as usize];
        let Some(key) = constant else {
            break;
        };
        wide |= imm32(Some(key)).is_none();
        let mut at = i;
        while at > 0 {
            let previous = keys[at - 1];
            if !matches!(compare(names, key, previous.0), Ordering::Less) {
                break;
            }
            keys[at] = previous;
            at -= 1;
        }
        keys[at] = (key, i);
        i += 1;
    }
    if i < n {
        return Err(err("static map key missing constant"));
    }
    Ok(StaticMapKeys { keys, wide })
}

#[allow(clippy::too_many_arguments)]
fn select_static(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    branch: Option<(u32, u32, u32)>,
    n: usize,
    presence: bool,
) -> Result<bool, CompileError> {
    let StaticMapKeys { keys, wide } = static_map_keys(&s.plan.consts, &s.prog.atom_table, args, n)?;
    let nargs = prim_nargs(s, op, args.len(), fail);
    let direct_result = map_has_direct_result(branch);
    let (slow, done, missing) = map_labels(s, branch, presence, nargs, fail);
    let index = s.ri.s0;
    let key_base = s.ri.s1;
    let map = get(s, args[0], key_base)?;
    // The allocator spills every value live across the generic call. Key
    // inputs can be rematerialized, so only the original map must survive.
    let key_bytes = call_scratch(s, &args[..1], &[])?;
    let entry = call_scratch(s, &args[..1], &[key_bytes])?;
    let wide_key = if wide {
        call_scratch(s, &args[..1], &[key_bytes, entry])?
    } else {
        entry
    };
    let scan = ScanRegs { index, key_base, key_bytes, entry, wide_key };
    emit_scan_header(s, scan, map, slow, missing);
    let retry = emit_keys(s, scan, &keys[..n], dsts, (slow, missing), presence)?;
    let ctx = s.ri.ctx;
    emit_static_success(s, dsts, &keys[..n], presence, branch, index, ctx)?;

    emit_map_done_label(s, direct_result, done);
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit_retries(s, scan, &retry, &keys[..n], slow, missing);
    emit_map_missing_result(s, presence & direct_result, dsts, missing, done)?;
    emit(s, MachOp::Label(slow));
    store_xargs(s, &args[..1])?;
    stage_constant_keys(s, args, index, ctx)?;
    match branch {
        Some((yes, no, _)) => sel_prim_branch_staged(s, op, nargs, yes, no)?,
        None => {
            sel_prim_staged(s, dsts, op, nargs, fail)?;
            emit(s, MachOp::Jmp { label: done });
        }
    }
    s.in_cold = was_cold;
    Ok(true)
}

fn map_has_direct_result(branch: Option<(u32, u32, u32)>) -> bool {
    branch.is_none()
}

fn emit_map_done_label(s: &mut Sel, done_needed: bool, done: u32) {
    if done_needed {
        emit(s, MachOp::Label(done));
    }
}

fn emit_map_hit_jump(s: &mut Sel, yes: u32, next: u32) {
    if next != yes {
        emit(s, MachOp::Jmp { label: yes });
    }
}

fn emit_map_missing_result(
    s: &mut Sel,
    presence_result: bool,
    dsts: &[ValId],
    missing: u32,
    done: u32,
) -> Result<(), CompileError> {
    if presence_result {
        let index = s.ri.s0;
        emit(s, MachOp::Label(missing));
        emit(s, MachOp::MovRI { dst: index, imm: 0 });
        finish_bool(s, dsts[0], index)?;
        emit(s, MachOp::Jmp { label: done });
    }
    Ok(())
}

fn emit_static_success(
    s: &mut Sel,
    dsts: &[ValId],
    keys: &[(u64, usize)],
    presence: bool,
    branch: Option<(u32, u32, u32)>,
    index: u8,
    ctx: u8,
) -> Result<(), CompileError> {
    if let Some((yes, _, next)) = branch {
        emit_map_hit_jump(s, yes, next);
    } else if presence {
        emit(s, MachOp::MovRI { dst: index, imm: 1 });
        return finish_bool(s, dsts[0], index);
    } else if keys.len() > 1 {
        let last_output = keys[keys.len() - 1].1;
        return load_prim_results(s, dsts, index, ctx, Some(last_output));
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct ScanRegs {
    index: u8,
    key_base: u8,
    key_bytes: u8,
    entry: u8,
    wide_key: u8,
}

struct RetryScan {
    entry: Option<u32>,
    labels: [u32; MAX_KEYS],
}

fn emit_scan_header(s: &mut Sel, regs: ScanRegs, map: u8, slow: u32, missing: u32) {
    let ScanRegs { index, key_base, key_bytes, .. } = regs;
    boxed_subtag_check(s, map, index, HDR_MAP, slow);
    emit(
        s,
        MachOp::Load {
            dst: key_bytes,
            base: map,
            off: boxed_word_offset(MAP_META),
        },
    );
    tag_check(
        s,
        key_bytes,
        index,
        (MAP_KIND_MASK << SMALL_SHIFT) as i32,
        (MAP_KIND_FLAT << SMALL_SHIFT) as i32,
        slow,
    );
    // Key count times eight is both the end of the scan and the distance
    // from a key to its value. The index is monotone across the entire match.
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shr,
            dst: key_bytes,
            amt: MAP_KIND_SHIFT + SMALL_SHIFT as u8,
        },
    );
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shl,
            dst: key_bytes,
            amt: 3,
        },
    );
    emit(
        s,
        MachOp::Lea {
            dst: key_base,
            base: map,
            off: boxed_word_offset(MAP_META + 1),
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: key_bytes,
            imm: 0,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: missing,
        },
    );
    emit(s, MachOp::MovRI { dst: index, imm: 0 });
}

fn emit_keys(
    s: &mut Sel,
    regs: ScanRegs,
    keys: &[(u64, usize)],
    dsts: &[ValId],
    labels: (u32, u32),
    presence: bool,
) -> Result<RetryScan, CompileError> {
    let mut output = take_emission(s);
    let inputs = KeyScanInputs {
        locs: &s.locs, dsts, regs, ctx: s.ri.ctx, sp: s.ri.sp, labels, presence,
    };
    let result = emit_keys_into(&mut output, inputs, keys);
    restore_emission(s, output);
    result
}

#[derive(Clone, Copy)]
struct KeyScanInputs<'a> {
    locs: &'a [Option<PhysLoc>],
    dsts: &'a [ValId],
    regs: ScanRegs,
    ctx: u8,
    sp: u8,
    labels: (u32, u32),
    presence: bool,
}

fn emit_keys_into(
    output: &mut MachEmission,
    inputs: KeyScanInputs<'_>,
    keys: &[(u64, usize)],
) -> Result<RetryScan, CompileError> {
    let mut retry = RetryScan { entry: None, labels: [inputs.labels.0; MAX_KEYS] };
    let mut ordinal = 0;
    let mut failure = None;
    while ordinal < keys.len() {
        let key = keys[ordinal];
        if let Err(error) = emit_key(output, inputs, &mut retry, key, (ordinal, keys.len())) {
            failure = Some(error);
            break;
        }
        ordinal += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(retry),
    }
}

fn emit_key(
    emitter: &mut MachEmission,
    inputs: KeyScanInputs<'_>,
    retry: &mut RetryScan,
    (key, output): (u64, usize),
    (ordinal, n): (usize, usize),
) -> Result<(), CompileError> {
    let KeyScanInputs { locs, dsts, regs, ctx, sp, labels: (slow, missing), presence } = inputs;
    let ScanRegs { index, key_base, key_bytes, entry, .. } = regs;
    let hit = emit_key_search(emitter, regs, key);
    let exhausted = scan_exhausted_label(&mut emitter.next_label, retry, key, ordinal, slow, missing);
    emit_mach_op(emitter, MachOp::Jmp { label: exhausted });
    emit_mach_op(emitter, MachOp::Label(hit));
    if presence {
        return Ok(());
    }
    let value_index = scan_value_index(emitter, n, index, entry);
    emit_mach_op(
        emitter,
        MachOp::AluRR {
            op: AluOp::Add,
            dst: value_index,
            src: key_bytes,
        },
    );
    let location = if ordinal + 1 == n {
        Some(value_loc(locs, dsts[output])?)
    } else {
        None
    };
    let load_dst = scan_load_register(location, key_base, value_index, entry);
    emit_mach_op(
        emitter,
        MachOp::LoadIdx {
            dst: load_dst,
            base: key_base,
            index: value_index,
            size: 8,
        },
    );
    if let Some(location) = location {
        // All previous keys are present, so the final value can be written directly.
        let ops = if emitter.in_cold { &mut emitter.cold } else { &mut emitter.hot };
        return put_location_into(ops, location, sp, load_dst);
    }
    // Do not overwrite a failure-edge location until all keys are present.
    emit_mach_op(emitter, MachOp::Store {
        src: entry, base: ctx, off: CTX_OFF_X_REGS + 8 * output as i32,
    });
    Ok(())
}

fn scan_load_register(location: Option<MLoc>, key_base: u8, value_index: u8, entry: u8) -> u8 {
    match location {
        Some(MLoc::Reg(reg)) if reg != key_base && reg != value_index => reg,
        _ => entry,
    }
}

fn scan_exhausted_label(
    next_label: &mut u32,
    retry: &mut RetryScan,
    key: u64,
    ordinal: usize,
    slow: u32,
    missing: u32,
) -> u32 {
    let tag = key & TAG_IMMED2_MASK;
    // Local pid and port keys can compare equal to boxed identifiers.
    if missing == slow || tag == TAG_PID || tag == TAG_PORT {
        return slow;
    }
    if ordinal == 0 {
        return missing;
    }
    if retry.entry.is_none() {
        retry.entry = Some(take_label(next_label));
    }
    let label = take_label(next_label);
    retry.labels[ordinal] = label;
    label
}

fn scan_value_index(output: &mut MachEmission, n: usize, index: u8, entry: u8) -> u8 {
    if n == 1 {
        return index;
    }
    emit_mach_op(output, MachOp::MovRR { dst: entry, src: index });
    entry
}

fn emit_key_search(output: &mut MachEmission, regs: ScanRegs, key: u64) -> u32 {
    let ScanRegs { index, key_base, key_bytes, entry, wide_key } = regs;
    let search = take_label(&mut output.next_label);
    let hit = take_label(&mut output.next_label);
    let immediate = imm32(Some(key));
    if immediate.is_none() {
        let ops = if output.in_cold { &mut output.cold } else { &mut output.hot };
        emit_const_bits_into(ops, index, wide_key, key);
    }
    emit_mach_op(output, MachOp::Label(search));
    emit_mach_op(
        output,
        MachOp::LoadIdx {
            dst: entry,
            base: key_base,
            index,
            size: 8,
        },
    );
    match immediate {
        Some(imm) => emit_mach_op(output, MachOp::CmpRI { a: entry, imm }),
        None => emit_mach_op(
            output,
            MachOp::CmpRR {
                a: entry,
                b: wide_key,
            },
        ),
    }
    emit_mach_op(
        output,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: hit,
        },
    );
    emit_mach_op(
        output,
        MachOp::AluRI {
            op: AluOp::Add,
            dst: index,
            imm: 8,
        },
    );
    emit_mach_op(
        output,
        MachOp::CmpRR {
            a: index,
            b: key_bytes,
        },
    );
    emit_mach_op(
        output,
        MachOp::Jcc {
            cond: Cond::Ult,
            label: search,
        },
    );
    hit
}

fn emit_retries(
    s: &mut Sel,
    regs: ScanRegs,
    retry: &RetryScan,
    keys: &[(u64, usize)],
    slow: u32,
    missing: u32,
) {
    let ScanRegs { index, key_base, key_bytes, entry, .. } = regs;
    if let Some(retry_scan) = retry.entry {
        let mut output = take_emission(s);
        emit_retry_entries(&mut output, index, retry, keys, slow, retry_scan);
        restore_emission(s, output);
        // The forward cursor has reached the end. Check the whole array in
        // reverse so a key skipped due to literal order still uses the lookup.
        emit(s, MachOp::Label(retry_scan));
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Sub,
                dst: key_bytes,
                imm: 8,
            },
        );
        emit(
            s,
            MachOp::LoadIdx {
                dst: entry,
                base: key_base,
                index: key_bytes,
                size: 8,
            },
        );
        emit(s, MachOp::CmpRR { a: entry, b: index });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Eq,
                label: slow,
            },
        );
        emit(
            s,
            MachOp::CmpRI {
                a: key_bytes,
                imm: 0,
            },
        );
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Ne,
                label: retry_scan,
            },
        );
        emit(s, MachOp::Jmp { label: missing });
    }
}

fn emit_retry_entries(
    output: &mut MachEmission,
    index: u8,
    retry: &RetryScan,
    keys: &[(u64, usize)],
    slow: u32,
    retry_scan: u32,
) {
    let mut key_index = 1;
    while key_index < keys.len() {
        let (key, _) = keys[key_index];
        let retry = retry.labels[key_index];
        key_index += 1;
        emit_retry_entry(output, index, key, retry, slow, retry_scan);
    }
}

fn emit_retry_entry(output: &mut MachEmission, index: u8, key: u64, retry: u32, slow: u32, retry_scan: u32) {
    if retry != slow {
        emit_mach_op(output, MachOp::Label(retry));
        let ops = if output.in_cold { &mut output.cold } else { &mut output.hot };
        emit_const_bits_into(ops, index, index, key);
        emit_mach_op(output, MachOp::Jmp { label: retry_scan });
    }
}

fn stage_constant_keys(s: &mut Sel, args: &[ValId], index: u8, ctx: u8) -> Result<(), CompileError> {
    let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
    stage_constant_keys_into(ops, &s.plan.consts, args, (s.ri.s0, index, ctx))
}

fn stage_constant_keys_into(
    ops: &mut Vec<MachOp>,
    consts: &[Option<u64>],
    args: &[ValId],
    (scratch, index, ctx): (u8, u8, u8),
) -> Result<(), CompileError> {
    let mut i = 1;
    let mut failure = None;
    while i < args.len() {
        let key = args[i];
        let bits = consts[key.0 as usize];
        if let Err(error) = stage_constant_key(ops, bits, (scratch, index, ctx), i) {
            failure = Some(error);
            break;
        }
        i += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn stage_constant_key(
    ops: &mut Vec<MachOp>,
    bits: Option<u64>,
    (scratch, index, ctx): (u8, u8, u8),
    i: usize,
) -> Result<(), CompileError> {
    let Some(bits) = bits else { return Err(err("static map key missing constant")); };
    emit_const_bits_into(ops, scratch, index, bits);
    ops.push(MachOp::Store { src: index, base: ctx, off: CTX_OFF_X_REGS + 8 * i as i32 });
    Ok(())
}

/// Stage up to 3 operands directly into `args[1..]` for process-stack flat-map
/// thunks (`ctx` is already pinned in `r15`/`x28`, so `args[0]` needs no setup).
pub(super) fn prepare_thunk_args(s: &mut Sel, vals: &[ValId]) -> Result<(), CompileError> {
    let registers = s.ri.args;
    let (srcs, dsts, count) = thunk_move_locations(
        &s.locs, vals, registers, &s.plan.consts, &s.plan.skip_def,
    )?;
    parallel_move(s, &srcs[..count], &dsts[..count]);
    if s.in_cold {
        emit_thunk_constants(&mut s.cold, vals, registers, &s.plan.consts, &s.plan.skip_def);
    } else {
        emit_thunk_constants(&mut s.ops, vals, registers, &s.plan.consts, &s.plan.skip_def);
    }
    Ok(())
}

fn thunk_move_locations(
    locs: &[Option<PhysLoc>],
    vals: &[ValId],
    registers: &[u8],
    consts: &[Option<u64>],
    skip_def: &[bool],
) -> Result<([MLoc; 3], [MLoc; 3], usize), CompileError> {
    let mut srcs = [MLoc::Reg(0); 3];
    let mut dsts = [MLoc::Reg(0); 3];
    let mut count = 0;
    let mut failure = None;
    let mut i = 0;
    while i < vals.len() {
        if let RtArg::Val(value) = planned_rt_arg(consts, skip_def, vals[i]) {
            match value_loc(locs, value) {
                Ok(loc) => {
                    srcs[count] = loc;
                    dsts[count] = MLoc::Reg(registers[i + 1]);
                    count += 1;
                }
                Err(error) => {
                    failure = Some(error);
                    break;
                }
            }
        }
        i += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok((srcs, dsts, count)),
    }
}

fn emit_thunk_constants(
    ops: &mut Vec<MachOp>,
    vals: &[ValId],
    registers: &[u8],
    consts: &[Option<u64>],
    skip_def: &[bool],
) {
    let mut i = 0;
    while i < vals.len() {
        if let RtArg::Imm(bits) = planned_rt_arg(consts, skip_def, vals[i]) {
            ops.push(MachOp::MovRI { dst: registers[i + 1], imm: bits });
        }
        i += 1;
    }
}

fn select_dynamic_single(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    branch: Option<(u32, u32, u32)>,
) -> Result<bool, CompileError> {
    if let Some(bits) = s.plan.consts[args[1].0 as usize] {
        if bits & TAG_PRIMARY_MASK != TAG_PRIMARY_IMMED {
            return Ok(false);
        }
    }
    let presence = *op == PrimOp::HasMapFields;
    let nargs = prim_nargs(s, op, args.len(), fail);
    let direct_result = map_has_direct_result(branch);
    let (slow, done, missing) = map_labels(s, branch, presence, nargs, fail);

    prepare_thunk_args(s, &args[..2])?;
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::FlatMapGet1.func_id(),
            safepoint: NO_SAFEPOINT,
        },
    );
    let cret = s.ri.cret;
    emit(s, MachOp::CmpRI { a: cret, imm: FLATMAP_SLOW as i32 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: slow,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: cret,
            imm: FLATMAP_GET_MISS as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: missing,
        },
    );
    if let Some((yes, _, next)) = branch {
        emit_map_hit_jump(s, yes, next);
    } else if presence {
        emit(s, MachOp::MovRI { dst: s.ri.s0, imm: 1 });
        finish_bool(s, dsts[0], s.ri.s0)?;
    } else {
        put(s, dsts[0], cret)?;
    }

    emit_map_done_label(s, direct_result, done);
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit_map_missing_result(s, presence & direct_result, dsts, missing, done)?;
    emit(s, MachOp::Label(slow));
    // `FlatMapGet1`'s slow path already staged `(map, key)` into `ctx.x_regs[0..2]`.
    match branch {
        Some((yes, no, _)) => sel_prim_branch_staged(s, op, nargs, yes, no)?,
        None => {
            sel_prim_staged(s, dsts, op, nargs, fail)?;
            emit(s, MachOp::Jmp { label: done });
        }
    }
    s.in_cold = was_cold;
    Ok(true)
}

/// Process-stack thunk fast path for single-key existing-entry flat-map updates
/// (`MapPutExact` and `MapPutAssoc`, both static and dynamic immediate keys).
pub(super) fn select_put(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    if !matches!(op, PrimOp::MapPutAssoc | PrimOp::MapPutExact) || dsts.len() != 1 || args.len() != 3
    {
        return Ok(false);
    }
    if let Some(bits) = s.plan.consts[args[1].0 as usize] {
        if bits & TAG_PRIMARY_MASK != TAG_PRIMARY_IMMED {
            return Ok(false);
        }
    }
    require(
        map_put_has_terms(&s.f.val_types, dsts[0], args),
        "MapPut requires Term operands and result",
    )?;

    let slow = new_label(s);
    let done = new_label(s);
    prepare_thunk_args(s, &args[..3])?;
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::FlatMapPut1.func_id(),
            safepoint: NO_SAFEPOINT,
        },
    );
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_SLOW as i32 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: slow,
        },
    );
    put(s, dsts[0], s.ri.cret)?;
    emit(s, MachOp::Label(done));

    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    // `FlatMapPut1`'s slow path already staged `(map, key, val)` into `ctx.x_regs[0..3]`.
    let nargs = prim_nargs(s, op, args.len(), fail);
    sel_prim_staged(s, dsts, op, nargs, fail)?;
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_rt::{LowProgram, lower_function};
    use crate::ssa::{CallConv, SsaBlock, verify_function};
    use alloc::vec;

    fn map_op(
        target: Target,
        op: PrimOp,
        keys: usize,
        fail: Option<BlockId>,
        catches: bool,
    ) -> Vec<MachOp> {
        let presence = op == PrimOp::HasMapFields;
        let ret = if presence {
            ValType::Bool
        } else {
            ValType::Term
        };
        let mut val_types = vec![ValType::Term; 1 + keys];
        let mut args = vec![ValId(0)];
        let mut instrs = vec![SsaInstr::RedsCheck { cost: 1 }];
        let mut dsts = Vec::new();
        for k in 1..=keys as u32 {
            let dst = ValId(k);
            instrs.push(SsaInstr::ConstSmall {
                dst,
                val: i64::from(k),
            });
            args.push(dst);
        }
        for _ in 0..if presence { 1 } else { keys } {
            dsts.push(ValId(val_types.len() as u32));
            val_types.push(ret);
        }
        instrs.push(SsaInstr::Prim {
            dsts: dsts.clone(),
            op,
            args,
            fail,
        });
        let mut blocks = vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs,
            term: SsaTerm::Return(vec![dsts[0]]),
        }];
        if let Some(id) = fail {
            let mut instrs = Vec::new();
            let mut value = ValId(0);
            if catches {
                let next = val_types.len() as u32;
                val_types.extend_from_slice(&[ValType::Term; 3]);
                value = ValId(next + 1);
                instrs.push(SsaInstr::Prim {
                    dsts: vec![ValId(next), value, ValId(next + 2)],
                    op: PrimOp::GetException,
                    args: vec![],
                    fail: None,
                });
            }
            blocks.push(SsaBlock {
                id,
                params: vec![],
                instrs,
                term: SsaTerm::Return(vec![value]),
            });
        }
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ret],
            blocks,
            val_types,
        };
        verify_function(&f).expect("valid SSA for a map match");
        let prog = LowProgram {
            atom_table: vec![],
            functions: vec![lower_function(&f).expect("lower map match")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        select_function(&prog, 0, target, &[], &[false], false)
            .expect("select map match")
            .ops
    }

    fn primitive_call(ops: &[MachOp]) -> usize {
        ops.iter()
            .position(|op| {
                matches!(
                    op,
                    MachOp::CallRt {
                        sym: RtSym::Prim,
                        ..
                    }
                )
            })
            .expect("native fallback retains the primitive")
    }

    #[test]
    fn branch_only_lookup_jumps_directly_on_a_complete_miss() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ops = map_op(target, PrimOp::MapGetElements, 1, Some(BlockId(1)), false);
            assert!(
                ops[..primitive_call(&ops)]
                    .iter()
                    .any(|op| matches!(op, MachOp::Jmp { label: 1 }))
            );
        }
    }

    #[test]
    fn exceptional_lookup_preserves_the_runtime_failure_path() {
        let catch = map_op(
            Target::LinuxX86_64,
            PrimOp::MapGetElements,
            1,
            Some(BlockId(1)),
            true,
        );
        assert!(
            !catch[..primitive_call(&catch)]
                .iter()
                .any(|op| matches!(op, MachOp::Jmp { label: 1 }))
        );
        let propagate = map_op(Target::LinuxX86_64, PrimOp::MapGetElements, 1, None, false);
        assert!(
            propagate[primitive_call(&propagate) + 1..]
                .iter()
                .any(|op| { matches!(op, MachOp::Jcc { cond: Cond::Eq, .. }) })
        );
    }

    #[test]
    fn later_key_requires_a_complete_scan_before_direct_failure() {
        let target = Target::LinuxAArch64;
        let ops = map_op(target, PrimOp::MapGetElements, 2, Some(BlockId(1)), false);
        let cold = &ops[..primitive_call(&ops)];
        assert!(cold.windows(3).any(|window| matches!(window, [
            MachOp::Label(scan),
            MachOp::AluRI { op: AluOp::Sub, dst, imm: 8 },
            MachOp::LoadIdx { index, size: 8, .. },
        ] if dst == index && cold.iter().any(|op| matches!(op, MachOp::Jcc { cond: Cond::Ne, label } if label == scan)))));
    }

    #[test]
    fn empty_flatmap_presence_writes_false_before_the_slow_path() {
        let ops = map_op(Target::LinuxAArch64, PrimOp::HasMapFields, 1, None, false);
        let fast = &ops[..primitive_call(&ops)];
        let miss = fast
            .windows(3)
            .find_map(|window| match window {
                [
                    MachOp::Lea { off, .. },
                    MachOp::CmpRI { imm: 0, .. },
                    MachOp::Jcc {
                        cond: Cond::Eq,
                        label,
                    },
                ] if *off == boxed_word_offset(MAP_META + 1) => Some(*label),
                _ => None,
            })
            .expect("empty-map check has a distinct false path");
        assert!(fast.windows(2).any(|window| matches!(window,
            [MachOp::Label(label), MachOp::MovRI { imm: 0, .. }] if *label == miss)));
    }
}
