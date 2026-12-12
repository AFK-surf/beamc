//! Pool adjacent switch edges, then select a jump table or balanced comparisons.

use super::*;
use super::match_read::{self, SmallRange};

#[derive(Clone, Copy)]
struct Run {
    first: i32,
    last: i32,
    case: usize,
}

/// Classify in one pass. The fallback keeps source order for unsorted or repeated
/// keys. Only collapse ranges sharing both a destination and its edge arguments.
fn runs(kind: SwitchKind, raw: bool, cases: &[SwitchCase]) -> Option<Vec<Run>> {
    let mut out: Vec<Run> = Vec::new();
    let mut i = 0;
    while i < cases.len() {
        let case = &cases[i];
        let Some(bits) = run_key_bits(kind, raw, case.key) else { break };
        if !out.is_empty() {
            let last_index = out.len() - 1;
            let last = out[last_index];
            if bits <= last.last {
                break;
            }
            let step = if kind == SwitchKind::Exact && !raw {
                1 << crate::abi::SMALL_SHIFT
            } else {
                1
            };
            let edge = &cases[last.case];
            if bits.checked_sub(last.last) == Some(step)
                && bits.checked_sub(last.first).is_some()
                && edge.target == case.target
                && edge.args == case.args
            {
                out[last_index].last = bits;
                i += 1;
                continue;
            }
        }
        out.push(Run {
            first: bits,
            last: bits,
            case: i,
        });
        i += 1;
    }
    if i == cases.len() { Some(out) } else { None }
}

#[derive(Clone, Copy)]
struct EdgeInputs<'a> {
    f: &'a SsaFunction,
    locs: &'a [Option<PhysLoc>],
    consts: &'a [Option<u64>],
    skip_def: &'a [bool],
    regs: MoveRegs,
}

pub(super) fn emit_linear_cases(
    s: &mut Sel,
    kind: SwitchKind,
    key_reg: u8,
    scratch: u8,
    cases: &[SwitchCase],
) -> Result<(), CompileError> {
    let mut output = take_emission(s);
    let result = lower_linear_cases(
        &mut output,
        s.f,
        &s.locs,
        &s.plan.consts,
        &s.plan.skip_def,
        MoveRegs::new(&s.ri),
        kind,
        key_reg,
        scratch,
        cases,
    );
    restore_emission(s, output);
    result
}

fn lower_linear_cases(
    output: &mut MachEmission,
    f: &SsaFunction,
    locs: &[Option<PhysLoc>],
    consts: &[Option<u64>],
    skip_def: &[bool],
    regs: MoveRegs,
    kind: SwitchKind,
    key_reg: u8,
    scratch: u8,
    cases: &[SwitchCase],
) -> Result<(), CompileError> {
    let mut failure = None;
    let mut index = 0;
    while index < cases.len() {
        let inputs = EdgeInputs { f, locs, consts, skip_def, regs };
        if let Err(error) = emit_linear_case(output, inputs, kind, key_reg, scratch, cases, index) {
            failure = Some(error);
            break;
        }
        index += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn emit_linear_case(
    output: &mut MachEmission,
    inputs: EdgeInputs<'_>,
    kind: SwitchKind,
    key_reg: u8,
    scratch: u8,
    cases: &[SwitchCase],
    index: usize,
) -> Result<(), CompileError> {
    let case = &cases[index];
    let bits = switch_key_bits(kind, case.key)?;
    let ops = if output.in_cold { &mut output.cold } else { &mut output.hot };
    match imm32(Some(bits)) {
        Some(imm) => ops.push(MachOp::CmpRI { a: key_reg, imm }),
        None => {
            ops.push(MachOp::MovRI { dst: scratch, imm: bits });
            ops.push(MachOp::CmpRR { a: key_reg, b: scratch });
        }
    }
    let label = switch_output_edge(output, inputs, case)?;
    emit_mach_op(output, MachOp::Jcc { cond: Cond::Eq, label });
    Ok(())
}

fn switch_output_edge(
    output: &mut MachEmission,
    inputs: EdgeInputs<'_>,
    case: &SwitchCase,
) -> Result<u32, CompileError> {
    if case.args.is_empty() {
        return Ok(case.target.0);
    }
    let was = output.in_cold;
    output.in_cold = true;
    let label = emit_edge_stub(
        &mut output.cold,
        &mut output.next_label,
        output.propagate,
        &mut output.propagate_used,
        inputs,
        case.target,
        &case.args,
    )?;
    output.in_cold = was;
    Ok(label)
}

fn run_key_bits(kind: SwitchKind, raw: bool, key: SwitchKey) -> Option<i32> {
    let SwitchKey::Small(value) = key else { return None };
    if raw {
        imm32(Some(value as u64))
    } else {
        match switch_key_bits(kind, key) {
            Ok(bits) => imm32(Some(bits)),
            Err(_) => None,
        }
    }
}

pub(super) fn select(
    s: &mut Sel,
    key: u8,
    kind: SwitchKind,
    cases: &[SwitchCase],
    default: BlockId,
    default_args: &[ValId],
) -> Result<bool, CompileError> {
    let SsaTerm::Switch { val, .. } = s.f.blocks[s.cur_b].term else {
        return Ok(false);
    };
    let raw = match_read::raw_switch(s, val);
    // 1. Contiguous integer ranges (`compressed` runs or `dense` jump table) first:
    //    range-compressed switches (e.g. Unicode category tables) collapse thousands of
    //    codepoints into a handful of range tests and must not be expanded into flat tables.
    if cases.len() >= 6 {
        if let Some(runs) = runs(kind, raw.is_some(), cases) {
            let first = runs[0].first;
            let last = runs[runs.len() - 1].last;
            let shift = if kind == SwitchKind::Exact && raw.is_none() { crate::abi::SMALL_SHIFT } else { 0 };
            let span = ((i64::from(last) - i64::from(first)) as u64 >> shift) + 1;
            let dense = span <= 2 * cases.len() as u64 && cases.len() >= 6;
            let full = dense && span == cases.len() as u64 && runs.len() > 4;
            let compressed = runs.len() <= cases.len() / 2;
            if compressed || dense {
                let range = switch_range(s, val, kind, raw);
                let lower_proven = range.is_some_and(|r| r.min >= i64::from(first) >> shift);
                let upper_proven = range.is_some_and(|r| r.max <= i64::from(last) >> shift);
                let default_label = switch_edge(s, default, default_args)?;
                // Charge four bytes per entry plus the bounds and dispatch sequence.
                // Keep runs with few destinations on the comparison path.
                if dense && 4 * span + 32 <= 8 * runs.len() as u64 + 24 && !s.no_tables {
                    return jump_table(s, cases, &runs, key, shift as u8, default_label, range);
                }
                let tag_test = tree_needs_tag_test(shift, range.is_none(), full, runs.len(), cases.len());
                let lo = unproven_tree_bound(full, lower_proven, first);
                let hi = unproven_tree_bound(full, upper_proven, last);
                emit_switch_tree_checks(s, key, default_label, tag_test, lo, hi);
                let mut output = take_emission(s);
                let result = emit_compare_tree(
                    &mut output, s.f, &s.locs, &s.plan.consts, &s.plan.skip_def, MoveRegs::new(&s.ri),
                    key, s.ri.s0, &runs, cases, default_label, full,
                );
                restore_emission(s, output);
                result?;
                return Ok(true);
            }
        }
    }
    // 2. Sparse constant-return / single-join constant-arg (`Value`, cases >= 5) or
    //    large general sparse (`BSearch`, cases >= 14) binary-search tables: extract and
    //    sort 32-bit keys once and share the deduplicated table across both paths.
    if cases.len() >= 5 && !s.no_tables {
        if let Some((signed, pairs)) = extract_keys_32(kind, raw, cases, 5)? {
            if try_value_table(s, key, raw, signed, &pairs, cases, default, default_args)? {
                return Ok(true);
            }
            if pairs.len() >= 14
                && try_bsearch_table(s, key, raw, signed, &pairs, cases, default, default_args)?
            {
                return Ok(true);
            }
        }
    }
    raw_cases(s, key, raw, cases, default, default_args)
}

fn tree_needs_tag_test(shift: u32, unknown_range: bool, full: bool, runs: usize, cases: usize) -> bool {
    shift != 0 && unknown_range && (full || runs < cases)
}

fn unproven_tree_bound(full: bool, proven: bool, bound: i32) -> Option<i32> {
    if full && !proven { Some(bound) } else { None }
}

fn emit_switch_tree_checks(
    s: &mut Sel, key: u8, fallback: u32, tag_test: bool, lo: Option<i32>, hi: Option<i32>,
) {
    let scratch = s.ri.s0;
    if s.in_cold {
        emit_tree_checks(&mut s.cold, key, scratch, fallback, tag_test, lo, hi);
    } else {
        emit_tree_checks(&mut s.ops, key, scratch, fallback, tag_test, lo, hi);
    }
    record_switch_propagation(s, fallback, tag_test || lo.is_some() || hi.is_some());
}

fn record_switch_propagation(s: &mut Sel, label: u32, used: bool) {
    if label == s.propagate && used {
        s.propagate_used = true;
    }
}

fn emit_tree_checks(
    ops: &mut Vec<MachOp>,
    key: u8,
    scratch: u8,
    fallback: u32,
    tag_test: bool,
    lo: Option<i32>,
    hi: Option<i32>,
) {
    if tag_test {
        tag_check_into(
            ops,
            key,
            scratch,
            crate::abi::TAG_SMALL_MASK as i32,
            crate::abi::TAG_SMALL as i32,
            fallback,
        );
    }
    if let Some(first) = lo {
        ops.push(MachOp::CmpRI { a: key, imm: first });
        ops.push(MachOp::Jcc { cond: Cond::Lt, label: fallback });
    }
    if let Some(last) = hi {
        ops.push(MachOp::CmpRI { a: key, imm: last });
        ops.push(MachOp::Jcc { cond: Cond::Gt, label: fallback });
    }
}

fn emit_compare_tree(
    output: &mut MachEmission,
    f: &SsaFunction,
    locs: &[Option<PhysLoc>],
    consts: &[Option<u64>],
    skip_def: &[bool],
    regs: MoveRegs,
    key: u8,
    scratch: u8,
    runs: &[Run],
    cases: &[SwitchCase],
    default_label: u32,
    full: bool,
) -> Result<(), CompileError> {
    // After checking the bounds of a fully covered range, comparisons at
    // the split points alone identify its leaf. Other ranges need a test at
    // each leaf to preserve holes.
    let leaf_size = if full { 1 } else { 4 };
    let mut pending = Vec::new();
    let mut start = 0;
    let mut end = runs.len();
    let mut failure = None;
    loop {
        while end - start > leaf_size {
            let mid = start + (end - start) / 2;
            let upper = output.next_label;
            output.next_label += 1;
            emit_mach_op(output, MachOp::CmpRI { a: key, imm: runs[mid].first });
            emit_mach_op(output, MachOp::Jcc { cond: Cond::Ge, label: upper });
            pending.push((upper, mid, end));
            end = mid;
        }
        let inputs = EdgeInputs { f, locs, consts, skip_def, regs };
        if let Err(error) = emit_tree_leaf(output, inputs, key, scratch, runs, start, end, cases, default_label, full) {
            failure = Some(error);
            break;
        }
        if pending.is_empty() {
            break;
        }
        let last = pending.len() - 1;
        let (label, next_start, next_end) = pending[last];
        pending.resize(last, (0, 0, 0));
        emit_mach_op(output, MachOp::Label(label));
        start = next_start;
        end = next_end;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn switch_range(s: &Sel, value: ValId, kind: SwitchKind, raw: Option<SmallRange>) -> Option<SmallRange> {
    if kind != SwitchKind::Exact {
        return None;
    }
    match raw {
        Some(range) => Some(range),
        None => match_read::small_before(s, value),
    }
}

fn emit_tree_leaf(
    output: &mut MachEmission,
    inputs: EdgeInputs<'_>,
    key: u8,
    scratch: u8,
    runs: &[Run],
    start: usize,
    end: usize,
    cases: &[SwitchCase],
    default: u32,
    full: bool,
) -> Result<(), CompileError> {
    if full {
        let label = switch_output_edge(output, inputs, &cases[runs[start].case])?;
        emit_mach_op(output, MachOp::Jmp { label });
        return Ok(());
    }
    let EdgeInputs { f, locs, consts, skip_def, regs } = inputs;
    let mut failure = None;
    let mut i = start;
    while i < end {
        let inputs = EdgeInputs { f, locs, consts, skip_def, regs };
        if let Err(error) = emit_run_test(output, inputs, key, scratch, runs[i], cases) {
            failure = Some(error);
            break;
        }
        i += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    emit_mach_op(output, MachOp::Jmp { label: default });
    Ok(())
}

fn raw_cases(
    s: &mut Sel,
    key: u8,
    raw: Option<SmallRange>,
    cases: &[SwitchCase],
    default: BlockId,
    default_args: &[ValId],
) -> Result<bool, CompileError> {
    let Some(range) = raw else { return Ok(false) };
    let mut output = take_emission(s);
    let result = emit_raw_cases(
        &mut output, s.f, &s.locs, &s.plan.consts, &s.plan.skip_def, MoveRegs::new(&s.ri),
        key, s.ri.s0, range, cases,
    );
    restore_emission(s, output);
    result?;
    edge_moves(s, default, default_args)?;
    emit(s, MachOp::Jmp { label: default.0 });
    Ok(true)
}

fn emit_raw_cases(
    output: &mut MachEmission,
    f: &SsaFunction,
    locs: &[Option<PhysLoc>],
    consts: &[Option<u64>],
    skip_def: &[bool],
    regs: MoveRegs,
    key: u8,
    scratch: u8,
    range: SmallRange,
    cases: &[SwitchCase],
) -> Result<(), CompileError> {
    let mut failure = None;
    let mut i = 0;
    while i < cases.len() {
        let inputs = EdgeInputs { f, locs, consts, skip_def, regs };
        if let Err(error) = emit_raw_case(output, inputs, key, scratch, range, cases, i) {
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

fn emit_raw_case(
    output: &mut MachEmission,
    inputs: EdgeInputs<'_>,
    key: u8,
    scratch: u8,
    range: SmallRange,
    cases: &[SwitchCase],
    index: usize,
) -> Result<(), CompileError> {
    let case = &cases[index];
    switch_key_bits(SwitchKind::Exact, case.key)?;
    let SwitchKey::Small(value) = case.key else { return Ok(()) };
    if value < range.min || value > range.max {
        return Ok(());
    }
    if let Some(imm) = imm32(Some(value as u64)) {
        emit_mach_op(output, MachOp::CmpRI { a: key, imm });
    } else {
        emit_mach_op(output, MachOp::MovRI { dst: scratch, imm: value as u64 });
        emit_mach_op(output, MachOp::CmpRR { a: key, b: scratch });
    }
    let label = switch_output_edge(output, inputs, case)?;
    emit_mach_op(output, MachOp::Jcc { cond: Cond::Eq, label });
    Ok(())
}

fn jump_table(
    s: &mut Sel,
    cases: &[SwitchCase],
    runs: &[Run],
    key: u8,
    shift: u8,
    default: u32,
    range: Option<SmallRange>,
) -> Result<bool, CompileError> {
    let first = runs[0].first;
    let index = s.ri.s0;
    let last = runs[runs.len() - 1].last;
    let end = i64::from(last) - i64::from(first);
    let tag_test = shift != 0 && range.is_none();
    let bounds = match range {
        Some(range) => range.min < i64::from(first) >> shift || range.max > i64::from(last) >> shift,
        None => true,
    };
    let tmp = s.ri.s1;
    if s.in_cold {
        emit_table_index(&mut s.cold, key, index, tmp, (first, end), shift, default, (tag_test, bounds));
    } else {
        emit_table_index(&mut s.ops, key, index, tmp, (first, end), shift, default, (tag_test, bounds));
    }
    record_switch_propagation(s, default, tag_test || bounds);
    let mut targets = alloc::vec![default; ((end as usize) >> shift) + 1];
    let mut output = take_emission(s);
    let filled = fill_jump_targets(
        &mut output, s.f, &s.locs, &s.plan.consts, &s.plan.skip_def, MoveRegs::new(&s.ri),
        cases, runs, first, shift, &mut targets,
    );
    restore_emission(s, output);
    filled?;
    let dispatch = new_label(s);
    emit(s, MachOp::Label(dispatch));
    emit(s, MachOp::TailJmpInd { reg: s.ri.s1 });
    s.jump_tables.push(JumpTable::dense(dispatch, targets));
    Ok(true)
}

fn fill_jump_targets(
    output: &mut MachEmission,
    f: &SsaFunction,
    locs: &[Option<PhysLoc>],
    consts: &[Option<u64>],
    skip_def: &[bool],
    regs: MoveRegs,
    cases: &[SwitchCase],
    runs: &[Run],
    first: i32,
    shift: u8,
    targets: &mut [u32],
) -> Result<(), CompileError> {
    let mut run_index = 0;
    let mut failure = None;
    while run_index < runs.len() {
        let run = runs[run_index];
        let inputs = EdgeInputs { f, locs, consts, skip_def, regs };
        match switch_output_edge(output, inputs, &cases[run.case]) {
            Ok(label) => fill_jump_target_range(targets, run, first, shift, label),
            Err(error) => {
                failure = Some(error);
                break;
            }
        }
        run_index += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn fill_jump_target_range(targets: &mut [u32], run: Run, first: i32, shift: u8, label: u32) {
    let mut i = ((i64::from(run.first) - i64::from(first)) >> shift) as usize;
    let last = ((i64::from(run.last) - i64::from(first)) >> shift) as usize;
    while i <= last {
        targets[i] = label;
        i += 1;
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_table_index(
    ops: &mut Vec<MachOp>,
    key: u8,
    index: u8,
    tmp: u8,
    (first, end): (i32, i64),
    shift: u8,
    default: u32,
    (tag_test, bounds): (bool, bool),
) {
    if tag_test {
        tag_check_into(ops, key, index, crate::abi::TAG_SMALL_MASK as i32, crate::abi::TAG_SMALL as i32, default);
    }
    ops.push(MachOp::MovRR { dst: index, src: key });
    if first != 0 {
        ops.push(MachOp::AluRI { op: AluOp::Sub, dst: index, imm: first });
    }
    if bounds {
        if end <= i64::from(i32::MAX) {
            ops.push(MachOp::CmpRI { a: index, imm: end as i32 });
        } else {
            ops.push(MachOp::MovRI { dst: tmp, imm: end as u64 });
            ops.push(MachOp::CmpRR { a: index, b: tmp });
        }
        // Unsigned bounds on the unshifted difference also reject lower values.
        ops.push(MachOp::Jcc { cond: Cond::Ugt, label: default });
    }
    if shift != 0 {
        ops.push(MachOp::Shift { op: ShiftOp::Shr, dst: index, amt: shift });
    }
}

fn emit_run_test(output: &mut MachEmission, inputs: EdgeInputs<'_>, key: u8, tmp: u8, run: Run, cases: &[SwitchCase]) -> Result<(), CompileError> {
    let case = &cases[run.case];
    let label = switch_output_edge(output, inputs, case)?;
    if run.first == run.last {
        emit_mach_op(output, MachOp::CmpRI { a: key, imm: run.first });
        emit_mach_op(output, MachOp::Jcc { cond: Cond::Eq, label });
    } else {
        emit_mach_op(output, MachOp::MovRR { dst: tmp, src: key });
        emit_mach_op(output, MachOp::AluRI { op: AluOp::Sub, dst: tmp, imm: run.first });
        emit_mach_op(output, MachOp::CmpRI { a: tmp, imm: run.last - run.first });
        emit_mach_op(output, MachOp::Jcc { cond: Cond::Ule, label });
    }
    Ok(())
}

/// A case with parallel copies needs a private entry stub.
pub(super) fn switch_edge(s: &mut Sel, target: BlockId, args: &[ValId]) -> Result<u32, CompileError> {
    if args.is_empty() {
        return Ok(target.0);
    }
    let was = s.in_cold;
    s.in_cold = true;
    let inputs = EdgeInputs {
        f: s.f,
        locs: &s.locs,
        consts: &s.plan.consts,
        skip_def: &s.plan.skip_def,
        regs: MoveRegs::new(&s.ri),
    };
    let label = emit_edge_stub(
        &mut s.cold, &mut s.next_label, s.propagate, &mut s.propagate_used, inputs, target, args,
    )?;
    s.in_cold = was;
    Ok(label)
}

fn emit_edge_stub(
    cold: &mut Vec<MachOp>,
    next_label: &mut u32,
    propagate: u32,
    propagate_used: &mut bool,
    inputs: EdgeInputs<'_>,
    target: BlockId,
    args: &[ValId],
) -> Result<u32, CompileError> {
    let label = *next_label;
    *next_label += 1;
    cold.push(MachOp::Label(label));
    let dsts = edge_destinations(inputs.f, inputs.locs, target, args)?;
    move_vals_into(cold, inputs.regs, inputs.locs, inputs.consts, inputs.skip_def, args, &dsts)?;
    emit_with_propagation(cold, MachOp::Jmp { label: target.0 }, propagate, propagate_used);
    Ok(label)
}

#[derive(Clone, Copy)]
struct KeyIdx {
    key: u32,
    idx: usize,
}

fn key_idx_lt(a: KeyIdx, b: KeyIdx, signed: bool) -> bool {
    if signed {
        let ka = a.key as i32;
        let kb = b.key as i32;
        ka < kb || (ka == kb && a.idx < b.idx)
    } else {
        a.key < b.key || (a.key == b.key && a.idx < b.idx)
    }
}

#[allow(clippy::manual_swap)]
fn sift_down_key_idx(arr: &mut [KeyIdx], mut root: usize, end: usize, signed: bool) {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            break;
        }
        let mut best = root;
        if key_idx_lt(arr[best], arr[left], signed) {
            best = left;
        }
        let right = left + 1;
        if right < end && key_idx_lt(arr[best], arr[right], signed) {
            best = right;
        }
        if best == root {
            break;
        }
        let tmp = arr[root];
        arr[root] = arr[best];
        arr[best] = tmp;
        root = best;
    }
}

/// Iterative O(N log N) heapsort keeping original case index as tie-breaker.
#[allow(clippy::manual_swap)]
fn sort_key_idx(arr: &mut [KeyIdx], signed: bool) {
    let n = arr.len();
    if n < 2 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        sift_down_key_idx(arr, start, n, signed);
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        let tmp = arr[0];
        arr[0] = arr[end];
        arr[end] = tmp;
        sift_down_key_idx(arr, 0, end, signed);
    }
}

/// Extract 32-bit switch keys, sort by `(key, orig_idx)`, and deduplicate keeping
/// the first occurrence (matching BEAM `select_val` first-match semantics).
fn extract_keys_32(
    kind: SwitchKind,
    raw: Option<SmallRange>,
    cases: &[SwitchCase],
    min_unique: usize,
) -> Result<Option<(bool, Vec<KeyIdx>)>, CompileError> {
    let mut raw_bits: Vec<(u64, usize)> = Vec::with_capacity(cases.len());
    let mut all_u32 = true;
    let mut all_i32 = true;
    let mut i = 0;
    while i < cases.len() {
        let case_key = cases[i].key;
        let bits = match raw {
            Some(range) => {
                switch_key_bits(SwitchKind::Exact, case_key)?;
                match case_key {
                    SwitchKey::Small(value) if value >= range.min && value <= range.max => {
                        value as u64
                    }
                    _ => {
                        i += 1;
                        continue;
                    }
                }
            }
            None => switch_key_bits(kind, case_key)?,
        };
        all_u32 &= bits <= u32::MAX as u64;
        let sbits = bits as i64;
        all_i32 &= sbits as i32 as i64 == sbits;
        raw_bits.push((bits, i));
        i += 1;
    }
    if !all_u32 && !all_i32 {
        return Ok(None);
    }
    let signed = !all_u32;
    let mut pairs: Vec<KeyIdx> = Vec::with_capacity(raw_bits.len());
    let mut j = 0;
    while j < raw_bits.len() {
        pairs.push(KeyIdx { key: raw_bits[j].0 as u32, idx: raw_bits[j].1 });
        j += 1;
    }
    sort_key_idx(&mut pairs, signed);
    let mut dedup: Vec<KeyIdx> = Vec::with_capacity(pairs.len());
    let mut k = 0;
    while k < pairs.len() {
        if dedup.is_empty() || dedup[dedup.len() - 1].key != pairs[k].key {
            dedup.push(pairs[k]);
        }
        k += 1;
    }
    if dedup.len() < min_unique {
        return Ok(None);
    }
    Ok(Some((signed, dedup)))
}

fn emit_key_range_check(
    s: &mut Sel,
    key: u8,
    raw: Option<SmallRange>,
    signed: bool,
    default_label: u32,
) {
    let proven = match raw {
        Some(range) => {
            if signed {
                range.min >= i32::MIN as i64 && range.max <= i32::MAX as i64
            } else {
                range.min >= 0 && range.max <= u32::MAX as i64
            }
        }
        None => false,
    };
    if proven {
        return;
    }
    let s0 = s.ri.s0;
    if signed {
        emit(s, MachOp::MovRR { dst: s0, src: key });
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: s0, amt: 32 });
        emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: s0, amt: 32 });
        emit(s, MachOp::CmpRR { a: s0, b: key });
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: default_label });
    } else {
        emit(s, MachOp::MovRR { dst: s0, src: key });
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: s0, amt: 32 });
        emit(s, MachOp::CmpRI { a: s0, imm: 0 });
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: default_label });
    }
    record_switch_propagation(s, default_label, true);
}

fn select_val_kind(values: &[u64]) -> SwitchValKind {
    let mut all_u32 = true;
    let mut all_i32 = true;
    let mut i = 0;
    while i < values.len() {
        let v = values[i];
        if v > u32::MAX as u64 {
            all_u32 = false;
        }
        let sv = v as i64;
        if sv < i32::MIN as i64 || sv > i32::MAX as i64 {
            all_i32 = false;
        }
        i += 1;
    }
    if all_u32 {
        SwitchValKind::U32
    } else if all_i32 {
        SwitchValKind::I32
    } else {
        SwitchValKind::U64
    }
}

fn const_return_instrs(instrs: &[SsaInstr]) -> bool {
    let mut valid = true;
    let mut i = 0;
    while valid && i < instrs.len() {
        valid = matches!(
            instrs[i],
            SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. } | SsaInstr::ConstNil { .. }
        );
        i += 1;
    }
    valid
}

/// If `target` is a pure side-effect-free block returning a single non-F64 compile-time
/// constant, return its 64-bit representation.
fn const_return_value(f: &SsaFunction, consts: &[Option<u64>], target: BlockId) -> Option<u64> {
    let blk = &f.blocks[target.0 as usize];
    if !blk.params.is_empty() || !const_return_instrs(&blk.instrs) {
        return None;
    }
    let SsaTerm::Return(vals) = &blk.term else { return None };
    if vals.len() != 1 {
        return None;
    }
    let v = vals[0];
    if f.val_types[v.0 as usize] == ValType::F64 {
        return None;
    }
    consts[v.0 as usize]
}

fn return_table_values(
    f: &SsaFunction,
    consts: &[Option<u64>],
    pairs: &[KeyIdx],
    cases: &[SwitchCase],
) -> Option<Vec<u64>> {
    if f.ret_types.len() != 1 || f.ret_types[0] == ValType::F64 {
        return None;
    }
    let mut values = Vec::with_capacity(pairs.len());
    let mut i = 0;
    while i < pairs.len() {
        let index = pairs[i].idx;
        if !cases[index].args.is_empty() {
            break;
        }
        let Some(value) = const_return_value(f, consts, cases[index].target) else { break };
        values.push(value);
        i += 1;
    }
    if i == pairs.len() { Some(values) } else { None }
}

fn join_table_value(
    f: &SsaFunction,
    consts: &[Option<u64>],
    case: &SwitchCase,
    target: BlockId,
) -> Option<u64> {
    if case.target != target || case.args.len() != 1 {
        return None;
    }
    let arg = case.args[0].0 as usize;
    if f.val_types[arg] == ValType::F64 {
        return None;
    }
    consts[arg]
}

fn join_table_values(
    f: &SsaFunction,
    consts: &[Option<u64>],
    pairs: &[KeyIdx],
    cases: &[SwitchCase],
) -> Option<(BlockId, ValId, Vec<u64>)> {
    let first_case = &cases[pairs[0].idx];
    let target = first_case.target;
    let blk = &f.blocks[target.0 as usize];
    if first_case.args.len() != 1 || blk.params.len() != 1 {
        return None;
    }
    let param = blk.params[0];
    if f.val_types[param.0 as usize] == ValType::F64 {
        return None;
    }

    let mut values = Vec::with_capacity(pairs.len());
    let mut i = 0;
    while i < pairs.len() {
        let Some(value) = join_table_value(f, consts, &cases[pairs[i].idx], target) else { break };
        values.push(value);
        i += 1;
    }
    if i == pairs.len() { Some((target, param, values)) } else { None }
}

fn emit_table_key(s: &mut Sel, key: u8) {
    let scratch = s.ri.s1;
    if key != scratch {
        emit(s, MachOp::MovRR { dst: scratch, src: key });
    }
}

#[allow(clippy::too_many_arguments)]
fn try_value_table(
    s: &mut Sel,
    key: u8,
    raw: Option<SmallRange>,
    signed: bool,
    pairs: &[KeyIdx],
    cases: &[SwitchCase],
    default: BlockId,
    default_args: &[ValId],
) -> Result<bool, CompileError> {
    // Prefer pure constant-return blocks before looking for a shared join.
    let (join, values) = match return_table_values(s.f, &s.plan.consts, pairs, cases) {
        Some(values) => (None, values),
        None => {
            let Some((target, param, values)) = join_table_values(s.f, &s.plan.consts, pairs, cases) else {
                return Ok(false);
            };
            (Some((target, param)), values)
        }
    };
    let val_kind = select_val_kind(&values);
    let mut keys: Vec<u32> = Vec::with_capacity(pairs.len());
    let mut i = 0;
    while i < pairs.len() {
        keys.push(pairs[i].key);
        i += 1;
    }

    let default_label = switch_edge(s, default, default_args)?;
    emit_key_range_check(s, key, raw, signed, default_label);
    emit_table_key(s, key);
    let dispatch = new_label(s);
    let hit = new_label(s);
    emit(s, MachOp::Label(dispatch));
    emit(s, MachOp::TailJmpInd { reg: s.ri.s1 });

    // Emit the shared hit epilogue / join right after dispatch.
    emit(s, MachOp::Label(hit));
    if let Some((target, param)) = join {
        put(s, param, s.ri.s0)?;
        emit(s, MachOp::Jmp { label: target.0 });
    } else {
        let ret0 = s.ri.rets[0];
        emit(s, MachOp::MovRR { dst: ret0, src: s.ri.s0 });
        emit(s, MachOp::FrameExit { frame: s.frame });
        emit(s, MachOp::Ret);
    }

    s.jump_tables.push(JumpTable {
        dispatch,
        kind: SwitchTableKind::Value { signed, val_kind },
        keys,
        values,
        targets: [hit, default_label].to_vec(),
    });
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn bsearch_table_entries(
    output: &mut MachEmission,
    f: &SsaFunction,
    locs: &[Option<PhysLoc>],
    consts: &[Option<u64>],
    skip_def: &[bool],
    regs: MoveRegs,
    pairs: &[KeyIdx],
    cases: &[SwitchCase],
) -> Result<(Vec<u32>, Vec<u32>), CompileError> {
    let mut keys = Vec::with_capacity(pairs.len());
    let mut targets = Vec::with_capacity(pairs.len() + 1);
    let mut failure = None;
    let mut i = 0;
    while i < pairs.len() {
        let pair = pairs[i];
        keys.push(pair.key);
        let inputs = EdgeInputs { f, locs, consts, skip_def, regs };
        match switch_output_edge(output, inputs, &cases[pair.idx]) {
            Ok(label) => targets.push(label),
            Err(error) => {
                failure = Some(error);
                break;
            }
        }
        i += 1;
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok((keys, targets))
}

#[allow(clippy::too_many_arguments)]
fn try_bsearch_table(
    s: &mut Sel,
    key: u8,
    raw: Option<SmallRange>,
    signed: bool,
    pairs: &[KeyIdx],
    cases: &[SwitchCase],
    default: BlockId,
    default_args: &[ValId],
) -> Result<bool, CompileError> {
    if pairs.len() < 14 {
        return Ok(false);
    }

    let default_label = switch_edge(s, default, default_args)?;
    emit_key_range_check(s, key, raw, signed, default_label);
    emit_table_key(s, key);

    let mut output = take_emission(s);
    let result = bsearch_table_entries(
        &mut output, s.f, &s.locs, &s.plan.consts, &s.plan.skip_def,
        MoveRegs::new(&s.ri), pairs, cases,
    );
    restore_emission(s, output);
    let (keys, mut targets) = result?;
    targets.push(default_label);

    let dispatch = new_label(s);
    emit(s, MachOp::Label(dispatch));
    emit(s, MachOp::TailJmpInd { reg: s.ri.s1 });
    s.jump_tables.push(JumpTable {
        dispatch,
        kind: SwitchTableKind::BSearch { signed },
        keys,
        values: Vec::new(),
        targets,
    });
    Ok(true)
}
