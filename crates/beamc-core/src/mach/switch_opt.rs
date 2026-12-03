//! Pool adjacent switch edges, then select a jump table or balanced comparisons.

use super::*;
use super::match_read::{self, SmallRange};

struct Run {
    first: i32,
    last: i32,
    case: usize,
}

/// Classify in one pass. The fallback keeps source order for unsorted or repeated
/// keys. Only collapse ranges sharing both a destination and its edge arguments.
fn runs(kind: SwitchKind, raw: bool, cases: &[SwitchCase]) -> Option<Vec<Run>> {
    let mut out: Vec<Run> = Vec::new();
    for (i, case) in cases.iter().enumerate() {
        let SwitchKey::Small(value) = case.key else { return None };
        let bits = if raw {
            i32::try_from(value).ok()?
        } else {
            imm32(switch_key_bits(kind, case.key).ok())?
        };
        if let Some(last) = out.last_mut() {
            if bits <= last.last {
                return None;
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
                last.last = bits;
                continue;
            }
        }
        out.push(Run {
            first: bits,
            last: bits,
            case: i,
        });
    }
    Some(out)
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
    if cases.len() < 6 {
        return raw_cases(s, key, raw, cases, default, default_args);
    }
    let Some(runs) = runs(kind, raw.is_some(), cases) else {
        return raw_cases(s, key, raw, cases, default, default_args);
    };
    let first = runs[0].first;
    let last = runs[runs.len() - 1].last;
    let shift = if kind == SwitchKind::Exact && raw.is_none() { crate::abi::SMALL_SHIFT } else { 0 };
    let span = ((i64::from(last) - i64::from(first)) as u64 >> shift) + 1;
    let dense = span <= 2 * cases.len() as u64 && cases.len() >= 16;
    let full = dense && span == cases.len() as u64 && runs.len() > 4;
    let compressed = runs.len() <= cases.len() / 2;
    if !compressed && !dense {
        return raw_cases(s, key, raw, cases, default, default_args);
    }

    let range = if kind == SwitchKind::Exact { raw.or_else(|| match_read::small_before(s, val)) } else { None };
    let lower_proven = range.is_some_and(|r| r.min >= i64::from(first) >> shift);
    let upper_proven = range.is_some_and(|r| r.max <= i64::from(last) >> shift);
    let default_label = switch_edge(s, default, default_args)?;
    // Charge four bytes per entry plus the bounds and dispatch sequence.
    // Keep runs with few destinations on the comparison path.
    if dense && 4 * span + 40 <= 9 * runs.len() as u64 {
        return jump_table(s, cases, &runs, key, shift as u8, default_label, range);
    }
    let tmp = s.ri.s0;
    if shift != 0 && range.is_none() && (full || runs.len() < cases.len()) {
        tag_check(
            s,
            key,
            tmp,
            crate::abi::TAG_SMALL_MASK as i32,
            crate::abi::TAG_SMALL as i32,
            default_label,
        );
    }

    if full && !lower_proven {
        emit(s, MachOp::CmpRI { a: key, imm: first });
        emit(s, MachOp::Jcc { cond: Cond::Lt, label: default_label });
    }
    if full && !upper_proven {
        emit(s, MachOp::CmpRI { a: key, imm: last });
        emit(s, MachOp::Jcc { cond: Cond::Gt, label: default_label });
    }
    // After checking the bounds of a fully covered range, comparisons at
    // the split points alone identify its leaf. Other ranges need a test at
    // each leaf to preserve holes.
    let leaf_size = if full { 1 } else { 4 };
    let mut pending = Vec::new();
    let mut start = 0;
    let mut end = runs.len();
    loop {
        while end - start > leaf_size {
            let mid = start + (end - start) / 2;
            let upper = new_label(s);
            emit(s, MachOp::CmpRI { a: key, imm: runs[mid].first });
            emit(s, MachOp::Jcc { cond: Cond::Ge, label: upper });
            pending.push((upper, mid, end));
            end = mid;
        }
        if full {
            let case = &cases[runs[start].case];
            let label = switch_edge(s, case.target, &case.args)?;
            emit(s, MachOp::Jmp { label });
        } else {
            run_tests(s, key, &runs[start..end], cases, default_label)?;
        }
        let Some(&(label, next_start, next_end)) = pending.last() else {
            break;
        };
        pending.resize(pending.len() - 1, (0, 0, 0));
        emit(s, MachOp::Label(label));
        start = next_start;
        end = next_end;
    }
    Ok(true)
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
    for case in cases {
        switch_key_bits(SwitchKind::Exact, case.key)?;
        let SwitchKey::Small(value) = case.key else { continue };
        if value < range.min || value > range.max {
            continue;
        }
        if let Ok(imm) = i32::try_from(value) {
            emit(s, MachOp::CmpRI { a: key, imm });
        } else {
            let tmp = s.ri.s0;
            emit(s, MachOp::MovRI { dst: tmp, imm: value as u64 });
            emit(s, MachOp::CmpRR { a: key, b: tmp });
        }
        let label = switch_edge(s, case.target, &case.args)?;
        emit(s, MachOp::Jcc { cond: Cond::Eq, label });
    }
    edge_moves(s, default, default_args)?;
    emit(s, MachOp::Jmp { label: default.0 });
    Ok(true)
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
    if shift != 0 && range.is_none() {
        tag_check(s, key, index, crate::abi::TAG_SMALL_MASK as i32, crate::abi::TAG_SMALL as i32, default);
    }
    emit(s, MachOp::MovRR { dst: index, src: key });
    if first != 0 {
        emit(s, MachOp::AluRI { op: AluOp::Sub, dst: index, imm: first });
    }
    let last = runs[runs.len() - 1].last;
    let end = i64::from(last) - i64::from(first);
    if !range.is_some_and(|r| r.min >= i64::from(first) >> shift && r.max <= i64::from(last) >> shift) {
        if end <= i64::from(i32::MAX) {
            emit(s, MachOp::CmpRI { a: index, imm: end as i32 });
        } else {
            emit(s, MachOp::MovRI { dst: s.ri.s1, imm: end as u64 });
            emit(s, MachOp::CmpRR { a: index, b: s.ri.s1 });
        }
        // Unsigned bounds on the unshifted difference also reject lower values.
        emit(s, MachOp::Jcc { cond: Cond::Ugt, label: default });
    }
    if shift != 0 {
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: index, amt: shift });
    }
    let mut targets = alloc::vec![default; ((end as usize) >> shift) + 1];
    for run in runs {
        let case = &cases[run.case];
        let label = switch_edge(s, case.target, &case.args)?;
        let lo = ((i64::from(run.first) - i64::from(first)) >> shift) as usize;
        let hi = ((i64::from(run.last) - i64::from(first)) >> shift) as usize;
        targets[lo..=hi].fill(label);
    }
    let dispatch = new_label(s);
    emit(s, MachOp::Label(dispatch));
    emit(s, MachOp::TailJmpInd { reg: s.ri.s1 });
    s.jump_tables.push(JumpTable { dispatch, targets });
    Ok(true)
}

fn run_tests(
    s: &mut Sel,
    key: u8,
    runs: &[Run],
    cases: &[SwitchCase],
    default: u32,
) -> Result<(), CompileError> {
    let tmp = s.ri.s0;
    for run in runs {
        let case = &cases[run.case];
        let label = switch_edge(s, case.target, &case.args)?;
        if run.first == run.last {
            emit(s, MachOp::CmpRI { a: key, imm: run.first });
            emit(s, MachOp::Jcc { cond: Cond::Eq, label });
        } else {
            emit(s, MachOp::MovRR { dst: tmp, src: key });
            emit(s, MachOp::AluRI { op: AluOp::Sub, dst: tmp, imm: run.first });
            emit(s, MachOp::CmpRI { a: tmp, imm: run.last - run.first });
            emit(s, MachOp::Jcc { cond: Cond::Ule, label });
        }
    }
    emit(s, MachOp::Jmp { label: default });
    Ok(())
}

/// A case with parallel copies needs a private entry stub.
pub(super) fn switch_edge(s: &mut Sel, target: BlockId, args: &[ValId]) -> Result<u32, CompileError> {
    if args.is_empty() {
        return Ok(target.0);
    }
    let label = new_label(s);
    let was = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(label));
    edge_moves(s, target, args)?;
    emit(s, MachOp::Jmp { label: target.0 });
    s.in_cold = was;
    Ok(label)
}
