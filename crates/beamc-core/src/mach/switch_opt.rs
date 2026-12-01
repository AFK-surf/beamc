//! Pool adjacent switch edges, then select a jump table or balanced comparisons.

use super::*;

struct Run {
    first: i32,
    last: i32,
    case: usize,
}

/// Classify in one pass. The fallback keeps source order for unsorted or repeated
/// keys. Only collapse ranges sharing both a destination and its edge arguments.
fn runs(kind: SwitchKind, cases: &[SwitchCase]) -> Option<Vec<Run>> {
    let mut out: Vec<Run> = Vec::new();
    for (i, case) in cases.iter().enumerate() {
        if !matches!(case.key, SwitchKey::Small(_)) {
            return None;
        }
        let bits = imm32(switch_key_bits(kind, case.key).ok())?;
        if let Some(last) = out.last_mut() {
            if bits <= last.last {
                return None;
            }
            let step = if kind == SwitchKind::Exact {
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
    if cases.len() < 6 {
        return Ok(false);
    }
    let Some(runs) = runs(kind, cases) else {
        return Ok(false);
    };
    let first = runs[0].first;
    let last = runs[runs.len() - 1].last;
    let shift = if kind == SwitchKind::Exact { crate::abi::SMALL_SHIFT } else { 0 };
    let span = ((i64::from(last) - i64::from(first)) as u64 >> shift) + 1;
    let dense = span <= 2 * cases.len() as u64 && cases.len() >= 16;
    let full = dense && span == cases.len() as u64 && runs.len() > 4;
    let compressed = runs.len() <= cases.len() / 2;
    if !compressed && !dense {
        return Ok(false);
    }

    let default_label = switch_edge(s, default, default_args)?;
    // Charge four bytes per entry plus the bounds and dispatch sequence.
    // Keep runs with few destinations on the comparison path.
    if dense && 4 * span + 40 <= 9 * runs.len() as u64 {
        return jump_table(s, cases, &runs, key, shift as u8, span as usize, default_label);
    }
    let tmp = s.ri.s0;
    if kind == SwitchKind::Exact && (full || runs.len() < cases.len()) {
        tag_check(
            s,
            key,
            tmp,
            crate::abi::TAG_SMALL_MASK as i32,
            crate::abi::TAG_SMALL as i32,
            default_label,
        );
    }

    if full {
        emit(s, MachOp::CmpRI { a: key, imm: first });
        emit(s, MachOp::Jcc { cond: Cond::Lt, label: default_label });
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

fn jump_table(
    s: &mut Sel,
    cases: &[SwitchCase],
    runs: &[Run],
    key: u8,
    shift: u8,
    span: usize,
    default: u32,
) -> Result<bool, CompileError> {
    let first = runs[0].first;
    let index = s.ri.s0;
    if shift != 0 {
        tag_check(s, key, index, crate::abi::TAG_SMALL_MASK as i32, crate::abi::TAG_SMALL as i32, default);
    }
    emit(s, MachOp::MovRR { dst: index, src: key });
    if first != 0 {
        emit(s, MachOp::AluRI { op: AluOp::Sub, dst: index, imm: first });
    }
    let end = i64::from(runs[runs.len() - 1].last) - i64::from(first);
    if end <= i64::from(i32::MAX) {
        emit(s, MachOp::CmpRI { a: index, imm: end as i32 });
    } else {
        emit(s, MachOp::MovRI { dst: s.ri.s1, imm: end as u64 });
        emit(s, MachOp::CmpRR { a: index, b: s.ri.s1 });
    }
    // Unsigned bounds on the unshifted difference reject lower values as
    // well as upper values. Holes point to the ordinary default edge.
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: default });
    if shift != 0 {
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: index, amt: shift });
    }
    let mut targets = alloc::vec![default; span];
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
