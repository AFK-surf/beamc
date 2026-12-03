//! Post-selection machine IR peephole optimizations (Wave 58B).
//!
//! Runs after `forward_spill_loads` and before x86-64 `sls_barriers`:
//! 1. Jump-to-jump trampoline threading across `Jmp`, `Jcc`, and `JumpTable.targets`.
//! 2. `Jcc`-over-`Jmp` inversion (when `cond` is invertible and `Jcc` targets the next label).
//! 3. `Jmp`-to-next-`Label` removal, unreferenced `Label` removal, and dead-code removal
//!    after unconditional transfers (never deleting calls/safepoints, `GrowStack`, or
//!    `JumpTable.dispatch` labels).
//! 4. Local straight-line register & flag peephole: redundant `MovRR` (self-copy and
//!    tracked copies), redundant `MovRI` (same immediate in same register, or multi-byte
//!    immediate already live in another GPR), and x86-64 `CmpRI 0` elision after
//!    flag-setting ALU/shift ops.

use super::{
    freg_allowed, negate_cond, op_writes, reg_allowed, AluOp, Cond, JumpTable, MachOp, RegInfo,
    FPR_BASE, REG_LIMIT,
};
use crate::Target;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

const NO_LABEL: u32 = u32::MAX;
const NO_REG: u8 = u8::MAX;
const MAX_TAIL_OPS: usize = 24;

/// Remove `Jmp(L)` directly followed by `Label(L)` before `forward_spill_loads` so
/// straight-line spill forwarding is not broken by redundant fall-through jumps.
pub(super) fn elide_fallthrough_jmps(ops: &[MachOp]) -> Vec<MachOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        if let MachOp::Jmp { label } = ops[i] {
            if label_follows(ops, i + 1, label) {
                i += 1;
                continue;
            }
        }
        out.push(ops[i].clone());
        i += 1;
    }
    out
}

fn simplify_cfg_fixpoint(
    mut cur: Vec<MachOp>,
    jump_tables: &mut [JumpTable],
    num_labels: u32,
) -> Vec<MachOp> {
    let mut iter = 0usize;
    while iter < 3 {
        let mut changed = false;
        if thread_jumps(&mut cur, jump_tables, num_labels) {
            changed = true;
        }
        let (next, cfg_changed) = simplify_cfg(&cur, jump_tables, num_labels);
        cur = next;
        if cfg_changed {
            changed = true;
        }
        if !changed {
            break;
        }
        iter += 1;
    }
    cur
}

/// Run all post-selection peephole optimizations on `ops` and update `jump_tables` and
/// `next_label` in place.
pub(super) fn run(
    ops: &[MachOp],
    jump_tables: &mut [JumpTable],
    next_label: &mut u32,
    ri: &RegInfo,
    target: Target,
) -> Vec<MachOp> {
    let cur = simplify_cfg_fixpoint(ops.to_vec(), jump_tables, *next_label);
    let cur = peephole_local(&cur, ri, target);
    let (merged, tail_changed) = merge_tails(&cur, jump_tables, next_label, target);
    if tail_changed {
        simplify_cfg_fixpoint(merged, jump_tables, *next_label)
    } else {
        merged
    }
}

fn is_dispatch_table(jump_tables: &[JumpTable], num_labels: u32) -> Vec<bool> {
    let mut is_dispatch = vec![false; num_labels as usize];
    let mut i = 0;
    while i < jump_tables.len() {
        let l = jump_tables[i].dispatch as usize;
        if l < is_dispatch.len() {
            is_dispatch[l] = true;
        }
        i += 1;
    }
    is_dispatch
}

fn alias_of(alias: &[u32], l: u32) -> u32 {
    let idx = l as usize;
    if idx < alias.len() {
        alias[idx]
    } else {
        NO_LABEL
    }
}

/// Follow a trampoline chain with Floyd's cycle detection so cycles always terminate
/// on a valid label inside the cycle.
fn resolve_label(alias: &[u32], start: u32) -> u32 {
    let mut slow = start;
    let mut fast = start;
    loop {
        let next = alias_of(alias, fast);
        if next == NO_LABEL || next == fast {
            return fast;
        }
        fast = next;
        let next2 = alias_of(alias, fast);
        if next2 == NO_LABEL || next2 == fast {
            return fast;
        }
        fast = next2;
        slow = alias_of(alias, slow);
        if slow == fast {
            return slow;
        }
    }
}

/// Thread `Jmp`, `Jcc`, and `JumpTable.targets` through jump-only trampoline labels
/// (`Label(L) -> [Label(_)*] -> Jmp { label: T }`).
fn thread_jumps(ops: &mut [MachOp], jump_tables: &mut [JumpTable], num_labels: u32) -> bool {
    let n = num_labels as usize;
    if n == 0 {
        return false;
    }
    let is_dispatch = is_dispatch_table(jump_tables, num_labels);
    let mut alias = vec![NO_LABEL; n];
    let mut i = 0;
    while i < ops.len() {
        if let MachOp::Label(l) = ops[i] {
            let lu = l as usize;
            if lu < n && !is_dispatch[lu] {
                let mut k = i + 1;
                while k < ops.len() && matches!(ops[k], MachOp::Label(_)) {
                    k += 1;
                }
                if k < ops.len() {
                    if let MachOp::Jmp { label: target } = ops[k] {
                        alias[lu] = target;
                    }
                }
            }
        }
        i += 1;
    }

    let mut changed = false;
    i = 0;
    while i < ops.len() {
        match &mut ops[i] {
            MachOp::Jmp { label } | MachOp::Jcc { label, .. } => {
                let resolved = resolve_label(&alias, *label);
                if resolved != *label {
                    *label = resolved;
                    changed = true;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let mut t = 0;
    while t < jump_tables.len() {
        let targets = &mut jump_tables[t].targets;
        let mut j = 0;
        while j < targets.len() {
            let resolved = resolve_label(&alias, targets[j]);
            if resolved != targets[j] {
                targets[j] = resolved;
                changed = true;
            }
            j += 1;
        }
        t += 1;
    }
    changed
}

fn label_follows(ops: &[MachOp], start: usize, target: u32) -> bool {
    let mut next = start;
    while next < ops.len() {
        match ops[next] {
            MachOp::Label(l) => {
                if l == target {
                    return true;
                }
                next += 1;
            }
            _ => return false,
        }
    }
    false
}

fn is_unconditional_transfer(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::Jmp { .. }
            | MachOp::Ret
            | MachOp::TailJmpFunc { .. }
            | MachOp::TailJmpInd { .. }
            | MachOp::Trap
    )
}

/// Ops that must never be dropped by dead-code elimination:
/// - `CallFunc`/`CallRt`/`CallInd` carry safepoint indices that must stay 1:1 with `safepoints`.
/// - `GrowStack` marks the hot/cold boundary for AArch64 out-of-line cold encoding.
fn must_preserve_in_dead_region(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::CallFunc { .. }
            | MachOp::CallRt { .. }
            | MachOp::CallInd { .. }
            | MachOp::GrowStack { .. }
    )
}

fn cond_invertible(c: Cond) -> bool {
    !matches!(c, Cond::MulOvf)
}

/// Simplify `Jcc`-over-`Jmp`, `Jmp`-to-next-`Label`, unreferenced `Label`s, and
/// dead code (notably orphaned trampolines) after unconditional transfers.
fn simplify_cfg(
    ops: &[MachOp],
    jump_tables: &[JumpTable],
    num_labels: u32,
) -> (Vec<MachOp>, bool) {
    let n = num_labels as usize;
    let mut referenced = vec![false; n];
    let mut t = 0;
    while t < jump_tables.len() {
        let d = jump_tables[t].dispatch as usize;
        if d < n {
            referenced[d] = true;
        }
        let targets = &jump_tables[t].targets;
        let mut j = 0;
        while j < targets.len() {
            let lbl = targets[j] as usize;
            if lbl < n {
                referenced[lbl] = true;
            }
            j += 1;
        }
        t += 1;
    }
    let mut i = 0;
    while i < ops.len() {
        match ops[i] {
            MachOp::Jmp { label } | MachOp::Jcc { label, .. } => {
                let lbl = label as usize;
                if lbl < n {
                    referenced[lbl] = true;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let mut out = Vec::with_capacity(ops.len());
    let mut changed = false;
    i = 0;
    while i < ops.len() {
        // Rule A: `Jcc(c, L_yes); Jmp(L_no); ... Label(L_yes)` -> `Jcc(!c, L_no); ... Label(L_yes)`.
        if let MachOp::Jcc { cond, label: l_yes } = ops[i] {
            if cond_invertible(cond) && i + 1 < ops.len() {
                if let MachOp::Jmp { label: l_no } = ops[i + 1] {
                    if label_follows(ops, i + 2, l_yes) {
                        if l_no != l_yes {
                            out.push(MachOp::Jcc {
                                cond: negate_cond(cond),
                                label: l_no,
                            });
                        }
                        changed = true;
                        i += 2;
                        continue;
                    }
                }
            }
        }

        // Rule B: `Jmp(L)` directly followed by `Label(L)`.
        if let MachOp::Jmp { label } = ops[i] {
            if label_follows(ops, i + 1, label) {
                changed = true;
                i += 1;
                continue;
            }
        }

        // Rule C: Unreferenced `Label`.
        if let MachOp::Label(l) = ops[i] {
            let lu = l as usize;
            if lu < n && !referenced[lu] {
                changed = true;
                i += 1;
                continue;
            }
        }

        let is_xfer = is_unconditional_transfer(&ops[i]);
        out.push(ops[i].clone());
        i += 1;

        // Rule D: Drop unreachable ops after an unconditional transfer up to the next
        // referenced `Label`, provided no call/safepoint or `GrowStack` is in the span.
        if is_xfer {
            let mut k = i;
            let mut safe = true;
            while k < ops.len() {
                if let MachOp::Label(l) = ops[k] {
                    let lu = l as usize;
                    if lu < n && referenced[lu] {
                        break;
                    }
                } else if must_preserve_in_dead_region(&ops[k]) {
                    safe = false;
                    break;
                }
                k += 1;
            }
            if safe && k > i {
                changed = true;
                i = k;
            }
        }
    }

    (out, changed)
}

fn is_wide_imm(target: Target, imm: u64) -> bool {
    match target {
        // On x86-64, `xor r32, r32` (imm == 0) is 2 bytes and breaks dependencies, so keep it.
        // Any non-zero immediate is 5-10 bytes vs 3 bytes for `mov r64, r64`.
        Target::LinuxX86_64 => imm != 0,
        // On AArch64, `movz` (imm <= 0xFFFF) and `movn` (!imm <= 0xFFFF) are already 4 bytes.
        // Wider constants take 2-4 instructions (8-16 bytes) vs 4 bytes for `mov reg, reg`.
        Target::LinuxAArch64 | Target::MacOSAArch64 => imm > 0xFFFF && (!imm) > 0xFFFF,
    }
}

fn invalidate_reg(
    reg: usize,
    imm_known: &mut [bool; REG_LIMIT as usize],
    copy_of: &mut [u8; REG_LIMIT as usize],
) {
    imm_known[reg] = false;
    copy_of[reg] = NO_REG;
    let r = reg as u8;
    let mut k = 0;
    while k < REG_LIMIT as usize {
        if copy_of[k] == r {
            copy_of[k] = NO_REG;
        }
        k += 1;
    }
}

fn clear_all(
    imm_known: &mut [bool; REG_LIMIT as usize],
    copy_of: &mut [u8; REG_LIMIT as usize],
) {
    imm_known.fill(false);
    copy_of.fill(NO_REG);
}

/// Straight-line register & flag peephole pass.
fn peephole_local(ops: &[MachOp], ri: &RegInfo, target: Target) -> Vec<MachOp> {
    let mut trackable_gpr = [false; REG_LIMIT as usize];
    let mut trackable_any = [false; REG_LIMIT as usize];
    let mut r = 0usize;
    while r < REG_LIMIT as usize {
        let reg = r as u8;
        let gpr = reg < FPR_BASE && (reg_allowed(ri, reg) || reg == ri.s0 || reg == ri.s1);
        let fpr = reg >= FPR_BASE && (freg_allowed(ri, reg) || reg == ri.fs0);
        trackable_gpr[r] = gpr;
        trackable_any[r] = gpr || fpr;
        r += 1;
    }

    let mut imm_known = [false; REG_LIMIT as usize];
    let mut imm_val = [0u64; REG_LIMIT as usize];
    let mut copy_of = [NO_REG; REG_LIMIT as usize];

    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        let op = &ops[i];
        match op {
            MachOp::Load { dst, base, off }
                if (*dst == ri.s0 || *dst == ri.s1)
                    && matches!(
                        ops.get(i + 1),
                        Some(MachOp::MovRR { dst: d2, src: s2 })
                            if *s2 == *dst && *d2 != *dst && *d2 < FPR_BASE
                    )
                    && matches!(
                        ops.get(i + 2),
                        Some(
                            MachOp::FrameExit { .. }
                                | MachOp::Ret
                                | MachOp::TailJmpFunc { .. }
                                | MachOp::CallFunc { .. }
                                | MachOp::CallRt { .. }
                        )
                    ) =>
            {
                let d2 = match ops[i + 1] {
                    MachOp::MovRR { dst: d2, .. } => d2,
                    _ => *dst,
                };
                out.push(MachOp::Load {
                    dst: d2,
                    base: *base,
                    off: *off,
                });
                invalidate_reg((d2 & 63) as usize, &mut imm_known, &mut copy_of);
                i += 2;
                continue;
            }
            MachOp::Lea { dst, base, off }
                if (*dst == ri.s0 || *dst == ri.s1)
                    && matches!(
                        ops.get(i + 1),
                        Some(MachOp::MovRR { dst: d2, src: s2 })
                            if *s2 == *dst && *d2 != *dst && *d2 < FPR_BASE
                    )
                    && matches!(
                        ops.get(i + 2),
                        Some(
                            MachOp::FrameExit { .. }
                                | MachOp::Ret
                                | MachOp::TailJmpFunc { .. }
                                | MachOp::CallFunc { .. }
                                | MachOp::CallRt { .. }
                        )
                    ) =>
            {
                let d2 = match ops[i + 1] {
                    MachOp::MovRR { dst: d2, .. } => d2,
                    _ => *dst,
                };
                out.push(MachOp::Lea {
                    dst: d2,
                    base: *base,
                    off: *off,
                });
                invalidate_reg((d2 & 63) as usize, &mut imm_known, &mut copy_of);
                i += 2;
                continue;
            }
            MachOp::MovRR { dst, src } => {
                let d = (*dst & 63) as usize;
                let s = (*src & 63) as usize;
                if dst == src
                    || (trackable_any[d]
                        && trackable_any[s]
                        && (*dst < FPR_BASE) == (*src < FPR_BASE)
                        && (copy_of[d] == *src || copy_of[s] == *dst))
                {
                    i += 1;
                    continue;
                }
                out.push(op.clone());
                let src_had_imm = trackable_gpr[s] && imm_known[s];
                let src_imm = imm_val[s];
                invalidate_reg(d, &mut imm_known, &mut copy_of);
                if trackable_any[d] && trackable_any[s] && (*dst < FPR_BASE) == (*src < FPR_BASE) {
                    copy_of[d] = *src;
                }
                if trackable_gpr[d] && src_had_imm {
                    imm_known[d] = true;
                    imm_val[d] = src_imm;
                }
            }
            MachOp::MovRI { dst, imm } => {
                let d = (*dst & 63) as usize;
                if trackable_gpr[d] && imm_known[d] && imm_val[d] == *imm {
                    i += 1;
                    continue;
                }
                let mut found_src = NO_REG;
                if trackable_gpr[d] && is_wide_imm(target, *imm) {
                    let mut k = 0usize;
                    while k < FPR_BASE as usize {
                        if k != d && trackable_gpr[k] && imm_known[k] && imm_val[k] == *imm {
                            found_src = k as u8;
                            break;
                        }
                        k += 1;
                    }
                }
                if found_src != NO_REG {
                    out.push(MachOp::MovRR {
                        dst: *dst,
                        src: found_src,
                    });
                    invalidate_reg(d, &mut imm_known, &mut copy_of);
                    copy_of[d] = found_src;
                    imm_known[d] = true;
                    imm_val[d] = *imm;
                } else {
                    out.push(op.clone());
                    invalidate_reg(d, &mut imm_known, &mut copy_of);
                    if trackable_gpr[d] {
                        imm_known[d] = true;
                        imm_val[d] = *imm;
                    }
                }
            }
            MachOp::CmpRI { a, imm: 0 } if target == Target::LinuxX86_64 => {
                // Logical ops set all tested flags identically to `cmp a, 0`.
                let logic_prev = matches!(
                    out.last(),
                    Some(
                        MachOp::AluRI {
                            op: AluOp::And | AluOp::Or | AluOp::Xor,
                            dst,
                            ..
                        } | MachOp::AluRR {
                            op: AluOp::And | AluOp::Or | AluOp::Xor,
                            dst,
                            ..
                        }
                    ) if a == dst
                );
                // `add`/`sub` and non-zero shifts set ZF identically to `cmp a, 0`.
                let zf_only_prev = !logic_prev
                    && matches!(
                        out.last(),
                        Some(
                            MachOp::AluRI {
                                op: AluOp::Add | AluOp::Sub,
                                dst,
                                ..
                            } | MachOp::AluRR {
                                op: AluOp::Add | AluOp::Sub,
                                dst,
                                ..
                            } | MachOp::Shift { dst, amt: 1..=63, .. }
                        ) if a == dst
                    )
                    && matches!(
                        ops.get(i + 1),
                        Some(
                            MachOp::Jcc {
                                cond: Cond::Eq | Cond::Ne,
                                ..
                            } | MachOp::SetCC {
                                cond: Cond::Eq | Cond::Ne,
                                ..
                            }
                        )
                    )
                    && !matches!(
                        ops.get(i + 2),
                        Some(MachOp::Jcc { .. } | MachOp::SetCC { .. })
                    );
                if !logic_prev && !zf_only_prev {
                    out.push(op.clone());
                }
            }
            _ => {
                out.push(op.clone());
                let mut all = false;
                if let Some(d) = op_writes(op, &mut all) {
                    invalidate_reg((d & 63) as usize, &mut imm_known, &mut copy_of);
                }
                if all {
                    clear_all(&mut imm_known, &mut copy_of);
                }
            }
        }
        i += 1;
    }
    out
}

fn is_tail_terminator(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::Ret | MachOp::Jmp { .. } | MachOp::TailJmpFunc { .. } | MachOp::TailJmpInd { .. }
    )
}

/// Ops permitted inside a call-free, flag-independent mergeable tail suffix.
fn is_tail_body_op(op: &MachOp) -> bool {
    !matches!(
        op,
        MachOp::Label(_)
            | MachOp::Jmp { .. }
            | MachOp::Jcc { .. }
            | MachOp::Ret
            | MachOp::TailJmpFunc { .. }
            | MachOp::TailJmpInd { .. }
            | MachOp::Trap
            | MachOp::CallFunc { .. }
            | MachOp::CallRt { .. }
            | MachOp::CallInd { .. }
            | MachOp::GrowStack { .. }
            | MachOp::FrameEnter { .. }
            | MachOp::SetCC { .. }
    )
}

/// Conservative encoded byte estimate for a tail-body op.
fn est_op_bytes(op: &MachOp, target: Target) -> u32 {
    match target {
        Target::LinuxX86_64 => match op {
            MachOp::MovRR { .. } => 3,
            MachOp::MovRI { imm, .. } => {
                if *imm == 0 {
                    2
                } else if *imm <= u32::MAX as u64 {
                    5
                } else {
                    10
                }
            }
            MachOp::Load { off, .. } | MachOp::Store { off, .. } | MachOp::Lea { off, .. } => {
                if *off == 0 {
                    3
                } else if *off >= -128 && *off <= 127 {
                    4
                } else {
                    7
                }
            }
            MachOp::FrameExit { frame } => {
                if *frame == 0 {
                    0
                } else if *frame <= 127 {
                    4
                } else {
                    7
                }
            }
            MachOp::LeaSym { .. } => 7,
            MachOp::PrimDesc { .. } => 5,
            MachOp::AluRI { imm, .. } | MachOp::CmpRI { imm, .. } => {
                if *imm >= -128 && *imm <= 127 {
                    4
                } else {
                    7
                }
            }
            _ => 3,
        },
        Target::LinuxAArch64 | Target::MacOSAArch64 => match op {
            MachOp::MovRI { imm, .. } => {
                if *imm <= 0xFFFF || (!*imm) <= 0xFFFF {
                    4
                } else if *imm <= u32::MAX as u64 {
                    8
                } else {
                    12
                }
            }
            MachOp::FrameExit { frame } => {
                if *frame == 0 {
                    0
                } else if *frame <= 4095 {
                    4
                } else {
                    8
                }
            }
            MachOp::LeaSym { .. } => 8,
            _ => 4,
        },
    }
}

/// Net bytes saved by replacing `ops[start..=end]` (a tail ending in an unconditional
/// terminator at `end`) with a single `MachOp::Jmp`.
fn suffix_net_saved(ops: &[MachOp], start: usize, end: usize, target: Target) -> i32 {
    let mut prefix_bytes = 0u32;
    let mut i = start;
    while i < end {
        prefix_bytes += est_op_bytes(&ops[i], target);
        i += 1;
    }
    let term_overhead: i32 = match target {
        Target::LinuxX86_64 => match ops[end] {
            // `ret` (1 B) -> `jmp rel32` (5 B); both already carry a 2 B SLS `ud2`.
            MachOp::Ret => 4,
            // `jmp *reg` (3 B) -> `jmp rel32` (5 B).
            MachOp::TailJmpInd { .. } => 2,
            // `jmp rel32` / `TailJmpFunc` (5 B) -> `jmp rel32` (5 B).
            _ => 0,
        },
        Target::LinuxAArch64 | Target::MacOSAArch64 => 0,
    };
    prefix_bytes as i32 - term_overhead
}

fn cmp_tails_rev(ops: &[MachOp], a: (usize, usize), b: (usize, usize)) -> Ordering {
    let mut ai = a.1;
    let mut bi = b.1;
    let a_len = a.1 - a.0 + 1;
    let b_len = b.1 - b.0 + 1;
    let min_len = if a_len < b_len { a_len } else { b_len };
    let mut k = 0;
    while k < min_len {
        let ord = ops[ai].cmp(&ops[bi]);
        if ord != Ordering::Equal {
            return ord;
        }
        if k + 1 < min_len {
            ai -= 1;
            bi -= 1;
        }
        k += 1;
    }
    // Sort longer tail first when one reversed tail is a prefix of the other so the
    // canonical block owns the longest suffix for all shorter matches.
    let len_ord = b_len.cmp(&a_len);
    if len_ord != Ordering::Equal {
        len_ord
    } else {
        a.0.cmp(&b.0)
    }
}

fn common_suffix_len(ops: &[MachOp], a: (usize, usize), b: (usize, usize)) -> usize {
    let a_len = a.1 - a.0 + 1;
    let b_len = b.1 - b.0 + 1;
    let max_len = if a_len < b_len { a_len } else { b_len };
    let mut k = 0;
    while k < max_len && ops[a.1 - k] == ops[b.1 - k] {
        k += 1;
    }
    k
}

/// Intra-function call-free suffix tail merging.
///
/// Sorts eligible tails in reversed-op order so tails sharing the longest common suffix
/// are adjacent, keeps the first (longest) tail as canonical, inserts a shared label at
/// the suffix boundary, and replaces duplicate suffixes with `Jmp { label: shared }`.
/// A subsequent `thread_jumps` + `simplify_cfg` pass threads whole-block duplicates
/// directly to the shared label with zero extra jump overhead.
fn merge_tails(
    ops: &[MachOp],
    jump_tables: &[JumpTable],
    next_label: &mut u32,
    target: Target,
) -> (Vec<MachOp>, bool) {
    let is_dispatch = is_dispatch_table(jump_tables, *next_label);
    let mut tails: Vec<(usize, usize)> = Vec::new();
    let mut end = 0usize;
    while end < ops.len() {
        if is_tail_terminator(&ops[end]) {
            let is_jt_dispatch = matches!(ops[end], MachOp::TailJmpInd { .. })
                && end > 0
                && matches!(
                    ops[end - 1],
                    MachOp::Label(l) if (l as usize) < is_dispatch.len() && is_dispatch[l as usize]
                );
            if !is_jt_dispatch {
                let mut start = end;
                while start > 0
                    && (end - start + 1) < MAX_TAIL_OPS
                    && is_tail_body_op(&ops[start - 1])
                {
                    start -= 1;
                }
                if start < end {
                    tails.push((start, end));
                }
            }
        }
        end += 1;
    }

    if tails.len() < 2 {
        return (ops.to_vec(), false);
    }

    tails.sort_by(|&a, &b| cmp_tails_rev(ops, a, b));

    let min_saved: i32 = match target {
        Target::LinuxX86_64 => 5,
        Target::LinuxAArch64 | Target::MacOSAArch64 => 8,
    };

    let mut label_at_pos = vec![NO_LABEL; ops.len()];
    let mut rep_end = vec![usize::MAX; ops.len()];
    let mut rep_lbl = vec![NO_LABEL; ops.len()];
    let mut changed = false;

    let mut canon = tails[0];
    let mut k = 1usize;
    while k < tails.len() {
        let t = tails[k];
        let lcp = common_suffix_len(ops, canon, t);
        if lcp >= 2 {
            let canon_pos = canon.1 + 1 - lcp;
            if suffix_net_saved(ops, canon_pos, canon.1, target) >= min_saved {
                let lbl = if label_at_pos[canon_pos] != NO_LABEL {
                    label_at_pos[canon_pos]
                } else if canon_pos > 0 {
                    match ops[canon_pos - 1] {
                        MachOp::Label(existing)
                            if (existing as usize) >= is_dispatch.len()
                                || !is_dispatch[existing as usize] =>
                        {
                            existing
                        }
                        _ => {
                            let l = *next_label;
                            *next_label += 1;
                            label_at_pos[canon_pos] = l;
                            l
                        }
                    }
                } else {
                    let l = *next_label;
                    *next_label += 1;
                    label_at_pos[canon_pos] = l;
                    l
                };
                let rep_start = t.1 + 1 - lcp;
                rep_end[rep_start] = t.1;
                rep_lbl[rep_start] = lbl;
                changed = true;
                k += 1;
                continue;
            }
        }
        canon = t;
        k += 1;
    }

    if !changed {
        return (ops.to_vec(), false);
    }

    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0usize;
    while i < ops.len() {
        if label_at_pos[i] != NO_LABEL {
            out.push(MachOp::Label(label_at_pos[i]));
        }
        if rep_lbl[i] != NO_LABEL {
            out.push(MachOp::Jmp { label: rep_lbl[i] });
            i = rep_end[i] + 1;
        } else {
            out.push(ops[i].clone());
            i += 1;
        }
    }
    (out, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::reg_info;

    #[test]
    fn threads_trampolines_and_drops_dead_jumps() {
        let ri = reg_info(Target::LinuxX86_64);
        let ops = vec![
            MachOp::CmpRI { a: ri.args[0], imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::Jmp { label: 2 },
            MachOp::Label(1),
            MachOp::Jmp { label: 3 },
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: 1 },
            MachOp::Ret,
            MachOp::Label(3),
            MachOp::MovRI { dst: ri.rets[0], imm: 2 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 4;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // Jcc(Eq, 1) threads to 3; Jmp(2) skips to next Label(2) after dead Label(1);Jmp(3) is removed.
        assert_eq!(
            out,
            vec![
                MachOp::CmpRI { a: ri.args[0], imm: 0 },
                MachOp::Jcc { cond: Cond::Eq, label: 3 },
                MachOp::MovRI { dst: ri.rets[0], imm: 1 },
                MachOp::Ret,
                MachOp::Label(3),
                MachOp::MovRI { dst: ri.rets[0], imm: 2 },
                MachOp::Ret,
            ]
        );
    }

    #[test]
    fn inverts_jcc_over_jmp_but_not_mulovf() {
        let ri = reg_info(Target::LinuxX86_64);
        let ops = vec![
            MachOp::CmpRI { a: ri.args[0], imm: 5 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::Jmp { label: 2 },
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 1 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: 2 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(
            out,
            vec![
                MachOp::CmpRI { a: ri.args[0], imm: 5 },
                MachOp::Jcc { cond: Cond::Ne, label: 2 },
                MachOp::MovRI { dst: ri.rets[0], imm: 1 },
                MachOp::Ret,
                MachOp::Label(2),
                MachOp::MovRI { dst: ri.rets[0], imm: 2 },
                MachOp::Ret,
            ]
        );

        // MulOvf must never be inverted.
        let mul_ops = vec![
            MachOp::MulOvf { dst: ri.args[0], src: ri.args[1] },
            MachOp::Jcc { cond: Cond::MulOvf, label: 1 },
            MachOp::Jmp { label: 2 },
            MachOp::Label(1),
            MachOp::Trap,
            MachOp::Label(2),
            MachOp::Ret,
        ];
        let mut nl_mul = 3;
        let out_mul = run(&mul_ops, &mut tables, &mut nl_mul, &ri, Target::LinuxAArch64);
        assert!(out_mul.iter().any(|op| matches!(op, MachOp::Jcc { cond: Cond::MulOvf, label: 1 })));
    }

    #[test]
    fn handles_trampoline_cycle_safely() {
        let ri = reg_info(Target::LinuxX86_64);
        let ops = vec![
            MachOp::Jmp { label: 1 },
            MachOp::Label(1),
            MachOp::Jmp { label: 2 },
            MachOp::Label(2),
            MachOp::Jmp { label: 1 },
        ];
        let mut tables = Vec::new();
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert!(!out.is_empty());
    }

    #[test]
    fn preserves_safepoint_calls_and_jump_table_dispatch() {
        let ri = reg_info(Target::LinuxAArch64);
        let ops = vec![
            MachOp::Label(0),
            MachOp::TailJmpInd { reg: ri.s0 },
            MachOp::Label(1),
            MachOp::Jmp { label: 2 },
            MachOp::Label(2),
            MachOp::CallFunc { func: 0, safepoint: 0 },
            MachOp::Ret,
        ];
        let mut tables = vec![JumpTable {
            dispatch: 0,
            targets: vec![1, 2],
        }];
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxAArch64);
        assert_eq!(tables[0].dispatch, 0);
        assert_eq!(tables[0].targets, vec![2, 2]);
        assert_eq!(out[0], MachOp::Label(0));
        assert_eq!(out[1], MachOp::TailJmpInd { reg: ri.s0 });
        assert!(out.iter().any(|op| matches!(op, MachOp::CallFunc { func: 0, safepoint: 0 })));
    }

    #[test]
    fn eliminates_redundant_mov_and_wide_imm() {
        let ri = reg_info(Target::LinuxX86_64);
        let a = ri.args[0];
        let b = ri.args[1];
        let ops = vec![
            MachOp::MovRI { dst: a, imm: 0x1_0000_0000 },
            MachOp::MovRI { dst: a, imm: 0x1_0000_0000 }, // redundant
            MachOp::MovRI { dst: b, imm: 0x1_0000_0000 }, // reuse a via MovRR
            MachOp::MovRR { dst: a, src: b },              // redundant (b is copy of a)
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 0;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(
            out,
            vec![
                MachOp::MovRI { dst: a, imm: 0x1_0000_0000 },
                MachOp::MovRR { dst: b, src: a },
                MachOp::Ret,
            ]
        );
    }

    #[test]
    fn elides_x86_cmp_zero_after_sub_before_eq_branch() {
        let ri = reg_info(Target::LinuxX86_64);
        let a = ri.args[0];
        let ops = vec![
            MachOp::AluRI { op: AluOp::Sub, dst: a, imm: 1 },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert!(!out.iter().any(|op| matches!(op, MachOp::CmpRI { .. })));

        // Must NOT elide before Cond::Lt (SF/OF could differ on signed overflow).
        let ops_lt = vec![
            MachOp::AluRI { op: AluOp::Sub, dst: a, imm: 1 },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: Cond::Lt, label: 1 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::Ret,
        ];
        let mut nl_lt = 2;
        let out_lt = run(&ops_lt, &mut tables, &mut nl_lt, &ri, Target::LinuxX86_64);
        assert!(out_lt.iter().any(|op| matches!(op, MachOp::CmpRI { .. })));
    }

    #[test]
    fn forward_spill_loads_propagates_movrr_copies() {
        let ri = reg_info(Target::LinuxX86_64);
        let r1 = ri.args[0];
        let r2 = ri.args[1];
        let r3 = ri.args[2];
        let ops = vec![
            MachOp::Load { dst: r1, base: ri.sp, off: 16 },
            MachOp::MovRR { dst: r2, src: r1 },
            MachOp::AluRI { op: AluOp::Add, dst: r1, imm: 1 },
            MachOp::Load { dst: r3, base: ri.sp, off: 16 },
            MachOp::Ret,
        ];
        let out = super::super::forward_spill_loads(&ops, &ri, &[], 0, &[]);
        assert_eq!(
            out,
            vec![
                MachOp::Load { dst: r1, base: ri.sp, off: 16 },
                MachOp::MovRR { dst: r2, src: r1 },
                MachOp::AluRI { op: AluOp::Add, dst: r1, imm: 1 },
                MachOp::MovRR { dst: r3, src: r2 },
                MachOp::Ret,
            ]
        );
    }

    #[test]
    fn merges_duplicate_tails_and_threads_whole_blocks() {
        let ri = reg_info(Target::LinuxX86_64);
        let a = ri.args[0];
        let b = ri.args[1];
        // Two switch arms with identical 4-op tail before Jmp(3).
        let ops = vec![
            MachOp::CmpRI { a, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::CmpRI { a, imm: 2 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::Jmp { label: 4 },
            MachOp::Label(1),
            MachOp::Store { src: a, base: ri.sp, off: 8 },
            MachOp::MovRR { dst: b, src: a },
            MachOp::MovRI { dst: ri.rets[0], imm: 99 },
            MachOp::Jmp { label: 3 },
            MachOp::Label(2),
            MachOp::Store { src: a, base: ri.sp, off: 8 },
            MachOp::MovRR { dst: b, src: a },
            MachOp::MovRI { dst: ri.rets[0], imm: 99 },
            MachOp::Jmp { label: 3 },
            MachOp::Label(4),
            MachOp::MovRI { dst: ri.rets[0], imm: 0 },
            MachOp::Ret,
            MachOp::Label(3),
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 5;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // Whole duplicate block Label(2) is merged and threaded so both Jcc target Label(1),
        // and only one Store/MovRR/MovRI copy remains.
        let store_count = out.iter().filter(|op| matches!(op, MachOp::Store { .. })).count();
        assert_eq!(store_count, 1);
        assert!(out.iter().any(|op| matches!(op, MachOp::Jcc { cond: Cond::Eq, label: 1 })));
        assert!(!out.iter().any(|op| matches!(op, MachOp::Label(2))));
    }

    #[test]
    fn merges_partial_common_suffixes_with_longest_canonical() {
        let ri = reg_info(Target::LinuxAArch64);
        let r0 = ri.rets[0];
        let a = ri.args[1];
        // Block 1 has 4-op tail, Block 2 has identical 3-op suffix.
        let ops = vec![
            MachOp::CmpRI { a, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::MovRI { dst: a, imm: 7 },
            MachOp::Store { src: a, base: ri.sp, off: 16 },
            MachOp::MovRI { dst: r0, imm: 0x1_0000_0001 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: a, imm: 8 },
            MachOp::Store { src: a, base: ri.sp, off: 16 },
            MachOp::MovRI { dst: r0, imm: 0x1_0000_0001 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxAArch64);
        // Only one FrameExit + Ret remains; the other tail jumps to the shared suffix label.
        let ret_count = out.iter().filter(|op| matches!(op, MachOp::Ret)).count();
        assert_eq!(ret_count, 1);
        assert!(nl > 2);
    }

    #[test]
    fn does_not_merge_trivial_frame_exit_ret_or_setcc_tail() {
        let ri = reg_info(Target::LinuxX86_64);
        let a = ri.args[0];
        // Trivial FrameExit(16) + Ret (4 B prefix < 9 B needed on x86-64) must not be merged.
        let ops = vec![
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::MovRI { dst: ri.rets[0], imm: 1 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 2 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Ret)).count(), 2);

        // SetCC reads CPU flags and must never be included in a merged suffix.
        let ops_setcc = vec![
            MachOp::CmpRI { a, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::CmpRI { a, imm: 2 },
            MachOp::SetCC { cond: Cond::Eq, dst: ri.rets[0] },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::CmpRI { a, imm: 3 },
            MachOp::SetCC { cond: Cond::Eq, dst: ri.rets[0] },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
        ];
        let mut nl2 = 2;
        let out_setcc = run(&ops_setcc, &mut tables, &mut nl2, &ri, Target::LinuxX86_64);
        assert_eq!(out_setcc.iter().filter(|op| matches!(op, MachOp::SetCC { .. })).count(), 2);
    }

    #[test]
    fn fuses_scratch_load_followed_by_movrr_before_ret() {
        let ri = reg_info(Target::LinuxX86_64);
        let ops = vec![
            MachOp::Load { dst: ri.s0, base: ri.ctx, off: 0x68 },
            MachOp::MovRR { dst: ri.rets[0], src: ri.s0 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 0;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(
            out,
            vec![
                MachOp::Load { dst: ri.rets[0], base: ri.ctx, off: 0x68 },
                MachOp::FrameExit { frame: 32 },
                MachOp::Ret,
            ]
        );
    }
}
