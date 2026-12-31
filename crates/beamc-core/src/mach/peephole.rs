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
    negate_cond, op_writes, register_allowed, skip_labels, reg_effect, reg_read, ends_path, RegEffect, AluOp,
    Cond, JumpTable, MachOp, RegInfo, FPR_BASE, REG_LIMIT,
};
use crate::Target;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

const NO_LABEL: u32 = u32::MAX;
const NO_REG: u8 = u8::MAX;
const NO_SLOT_OFF: i32 = i32::MIN;
const SLOT_CACHE: usize = 8;
const MAX_TAIL_OPS: usize = 32;

/// Remove `Jmp(L)` directly followed by `Label(L)` before `forward_spill_loads` so
/// straight-line spill forwarding is not broken by redundant fall-through jumps.
pub(super) fn elide_fallthrough_jmps(ops: &[MachOp]) -> Vec<MachOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        if !is_fallthrough_jmp(ops, i) {
            out.push(ops[i].clone());
        }
        i += 1;
    }
    out
}

fn is_fallthrough_jmp(ops: &[MachOp], i: usize) -> bool {
    match &ops[i] {
        MachOp::Jmp { label } => label_follows(ops, i + 1, *label),
        _ => false,
    }
}

/// Simplify `Jcc`-over-`Jmp`, `Jmp`-to-next-`Label`, unreferenced `Label`s, and
/// dead code (notably orphaned trampolines) after unconditional transfers.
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
    let mut cur = simplify_cfg_fixpoint(ops.to_vec(), jump_tables, *next_label);
    cur = peephole_local_twice(&cur, jump_tables, *next_label, ri, target);
    cur = simplify_cfg_fixpoint(cur, jump_tables, *next_label);
    let (ops, labels) = merge_tail_fixpoint(cur, jump_tables, *next_label, target);
    *next_label = labels;
    ops
}

fn merge_tail_fixpoint(
    mut ops: Vec<MachOp>,
    jump_tables: &mut [JumpTable],
    mut next_label: u32,
    target: Target,
) -> (Vec<MachOp>, u32) {
    let mut round = 0;
    while round < 6 {
        let (next, labels, changed) = merge_tail_round(ops, jump_tables, next_label, target);
        ops = next;
        next_label = labels;
        if !changed {
            break;
        }
        round += 1;
    }
    (ops, next_label)
}

fn merge_tail_round(
    ops: Vec<MachOp>,
    jump_tables: &mut [JumpTable],
    mut next_label: u32,
    target: Target,
) -> (Vec<MachOp>, u32, bool) {
    let (merged, changed) = merge_tails(&ops, jump_tables, &mut next_label, target);
    if changed {
        (simplify_cfg_fixpoint(merged, jump_tables, next_label), next_label, true)
    } else {
        (ops, next_label, false)
    }
}

fn peephole_local_twice(
    ops: &[MachOp],
    jump_tables: &[JumpTable],
    num_labels: u32,
    ri: &RegInfo,
    target: Target,
) -> Vec<MachOp> {
    let first = peephole_local(ops, jump_tables, num_labels, ri, target);
    if first.len() < ops.len() {
        peephole_local(&first, jump_tables, num_labels, ri, target)
    } else {
        first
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

fn label_of(op: &MachOp) -> Option<u32> {
    match op {
        MachOp::Label(label) => Some(*label),
        _ => None,
    }
}

fn direct_jump_target(op: &MachOp) -> Option<u32> {
    match op {
        MachOp::Jmp { label } => Some(*label),
        _ => None,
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
        if let Some(l) = label_of(&ops[i]) {
            let lu = l as usize;
            if lu < n && !is_dispatch[lu] {
                let mut k = i + 1;
                while k < ops.len() && label_of(&ops[k]).is_some() {
                    k += 1;
                }
                if k < ops.len() {
                    if let Some(target) = direct_jump_target(&ops[k]) {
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
        match label_of(&ops[next]) {
            Some(l) => {
                if l == target {
                    return true;
                }
                next += 1;
            }
            None => return false,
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

fn mark_reference(referenced: &mut [bool], label: u32) {
    let index = label as usize;
    if index < referenced.len() {
        referenced[index] = true;
    }
}

fn record_table_references(referenced: &mut [bool], table: &JumpTable) {
    mark_reference(referenced, table.dispatch);
    let mut i = 0;
    while i < table.targets.len() {
        mark_reference(referenced, table.targets[i]);
        i += 1;
    }
}

fn record_branch_reference(referenced: &mut [bool], op: &MachOp) {
    if let MachOp::Jmp { label } | MachOp::Jcc { label, .. } = op {
        mark_reference(referenced, *label);
    }
}

fn simplify_cfg(
    ops: &[MachOp],
    jump_tables: &[JumpTable],
    num_labels: u32,
) -> (Vec<MachOp>, bool) {
    let n = num_labels as usize;
    let mut referenced = vec![false; n];
    let mut t = 0;
    while t < jump_tables.len() {
        record_table_references(&mut referenced, &jump_tables[t]);
        t += 1;
    }
    let mut i = 0;
    while i < ops.len() {
        record_branch_reference(&mut referenced, &ops[i]);
        i += 1;
    }

    let dispatch = is_dispatch_table(jump_tables, num_labels);
    let mut ret_target = vec![false; n];
    let mut trap_target = vec![false; n];
    i = 0;
    while i < ops.len() {
        record_exit_target(ops, i, &dispatch, &mut ret_target, &mut trap_target);
        i += 1;
    }

    let mut out = Vec::with_capacity(ops.len());
    let mut changed = false;
    i = 0;
    while i < ops.len() {
        let (next, rewritten) = rewrite_cfg_op(
            ops, i, &referenced, &ret_target, &trap_target, &mut out,
        );
        i = next;
        changed |= rewritten;
    }
    (out, changed)
}

fn record_exit_target(
    ops: &[MachOp],
    index: usize,
    dispatch: &[bool],
    ret_target: &mut [bool],
    trap_target: &mut [bool],
) {
    let Some(label) = label_of(&ops[index]) else { return };
    let label = label as usize;
    if label >= dispatch.len() || dispatch[label] {
        return;
    }
    let next = skip_labels(ops, index + 1);
    if next < ops.len() {
        match &ops[next] {
            MachOp::Ret => ret_target[label] = true,
            MachOp::Trap => trap_target[label] = true,
            _ => {}
        }
    }
}

fn rewrite_cfg_op(
    ops: &[MachOp],
    index: usize,
    referenced: &[bool],
    ret_target: &[bool],
    trap_target: &[bool],
    out: &mut Vec<MachOp>,
) -> (usize, bool) {
    let next = index + 1;
    match &ops[index] {
        // Invert the conditional branch when its taken label follows the unconditional jump.
        MachOp::Jcc { cond, label: yes } if cond_invertible(*cond) && next < ops.len() => {
            if let MachOp::Jmp { label: no } = &ops[next] {
                if label_follows(ops, next + 1, *yes) {
                    if *no != *yes {
                        out.push(MachOp::Jcc { cond: negate_cond(*cond), label: *no });
                    }
                    return (next + 1, true);
                }
            }
        }
        MachOp::Jmp { label } => {
            if label_follows(ops, next, *label) {
                return (next, true);
            }
            let dest = *label as usize;
            if dest < referenced.len() && ret_target[dest] {
                out.push(MachOp::Ret);
                return (next, true);
            }
            if dest < referenced.len() && trap_target[dest] {
                out.push(MachOp::Trap);
                return (next, true);
            }
        }
        MachOp::Label(label) if (*label as usize) < referenced.len() && !referenced[*label as usize] => {
            return (next, true);
        }
        _ => {}
    }

    let transfer = is_unconditional_transfer(&ops[index]);
    out.push(ops[index].clone());
    if transfer {
        let end = dead_cfg_region_end(ops, next, referenced);
        return (end, end != next);
    }
    (next, false)
}

// Drop the span up to the next referenced label only if all its ops can be removed.
fn dead_cfg_region_end(ops: &[MachOp], start: usize, referenced: &[bool]) -> usize {
    let mut i = start;
    while i < ops.len() {
        if let Some(label) = label_of(&ops[i]) {
            let label = label as usize;
            if label < referenced.len() && referenced[label] {
                return i;
            }
        } else if must_preserve_in_dead_region(&ops[i]) {
            return start;
        }
        i += 1;
    }
    i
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

#[derive(Clone, Copy)]
struct SlotFact {
    off: i32,
    tag_mask: i32,
    tag_val: i32,
    hdr_off: i32,
    hdr_mask: i32,
    hdr_val: i32,
}

impl SlotFact {
    const EMPTY: Self = Self {
        off: NO_SLOT_OFF,
        tag_mask: 0,
        tag_val: 0,
        hdr_off: 0,
        hdr_mask: 0,
        hdr_val: 0,
    };
}

#[derive(Clone)]
struct LocalState {
    imm_known: [bool; REG_LIMIT as usize],
    imm_val: [u64; REG_LIMIT as usize],
    copy_of: [u8; REG_LIMIT as usize],
    /// Known `(gpr & tag_mask[r]) == tag_val[r]` facts (0 = unknown).
    tag_mask: [i32; FPR_BASE as usize],
    tag_val: [i32; FPR_BASE as usize],
    /// Known `([gpr + hdr_off[r]] & hdr_mask[r]) == hdr_val[r]` facts (0 = unknown).
    hdr_off: [i32; FPR_BASE as usize],
    hdr_mask: [i32; FPR_BASE as usize],
    hdr_val: [i32; FPR_BASE as usize],
    /// Stack-slot offset `[sp + off]` whose current value is held in `gpr` (`NO_SLOT_OFF` = none).
    reg_slot: [i32; FPR_BASE as usize],
    /// Small cache of known tag/boxed-header facts for stack slots `[sp + off]`.
    slots: [SlotFact; SLOT_CACHE],
    slot_next: usize,
}

impl LocalState {
    fn new() -> Self {
        Self {
            imm_known: [false; REG_LIMIT as usize],
            imm_val: [0; REG_LIMIT as usize],
            copy_of: [NO_REG; REG_LIMIT as usize],
            tag_mask: [0; FPR_BASE as usize],
            tag_val: [0; FPR_BASE as usize],
            hdr_off: [0; FPR_BASE as usize],
            hdr_mask: [0; FPR_BASE as usize],
            hdr_val: [0; FPR_BASE as usize],
            reg_slot: [NO_SLOT_OFF; FPR_BASE as usize],
            slots: [SlotFact::EMPTY; SLOT_CACHE],
            slot_next: 0,
        }
    }

    fn invalidate_reg(&mut self, reg: usize) {
        self.imm_known[reg] = false;
        self.copy_of[reg] = NO_REG;
        let r = reg as u8;
        let mut k = 0;
        while k < REG_LIMIT as usize {
            if self.copy_of[k] == r {
                self.copy_of[k] = NO_REG;
            }
            k += 1;
        }
        if reg < FPR_BASE as usize {
            self.tag_mask[reg] = 0;
            self.hdr_mask[reg] = 0;
            self.reg_slot[reg] = NO_SLOT_OFF;
        }
    }

    fn forget_slot(&mut self, off: i32) {
        if off == NO_SLOT_OFF {
            return;
        }
        let off64 = off as i64;
        let mut k = 0;
        while k < FPR_BASE as usize {
            let so = self.reg_slot[k];
            if so != NO_SLOT_OFF && (so as i64) > off64 - 8 && (so as i64) < off64 + 8 {
                self.reg_slot[k] = NO_SLOT_OFF;
            }
            k += 1;
        }
        k = 0;
        while k < SLOT_CACHE {
            let so = self.slots[k].off;
            if so != NO_SLOT_OFF && (so as i64) > off64 - 8 && (so as i64) < off64 + 8 {
                self.slots[k] = SlotFact::EMPTY;
            }
            k += 1;
        }
    }

    fn record_slot_from_reg(&mut self, off: i32, reg: usize) {
        if off == NO_SLOT_OFF || reg >= FPR_BASE as usize {
            return;
        }
        if self.tag_mask[reg] == 0 && self.hdr_mask[reg] == 0 {
            return;
        }
        let fact = SlotFact {
            off,
            tag_mask: self.tag_mask[reg],
            tag_val: self.tag_val[reg],
            hdr_off: self.hdr_off[reg],
            hdr_mask: self.hdr_mask[reg],
            hdr_val: self.hdr_val[reg],
        };
        let mut empty_idx = SLOT_CACHE;
        let mut k = 0;
        while k < SLOT_CACHE {
            if self.slots[k].off == off {
                self.slots[k] = fact;
                return;
            }
            if self.slots[k].off == NO_SLOT_OFF && empty_idx == SLOT_CACHE {
                empty_idx = k;
            }
            k += 1;
        }
        let idx = if empty_idx < SLOT_CACHE {
            empty_idx
        } else {
            let n = self.slot_next;
            self.slot_next = (n + 1) % SLOT_CACHE;
            n
        };
        self.slots[idx] = fact;
    }

    fn load_slot_into_reg(&mut self, reg: usize, off: i32) {
        if off == NO_SLOT_OFF || reg >= FPR_BASE as usize {
            return;
        }
        self.reg_slot[reg] = off;
        let mut k = 0;
        while k < SLOT_CACHE {
            if self.slots[k].off == off {
                self.tag_mask[reg] = self.slots[k].tag_mask;
                self.tag_val[reg] = self.slots[k].tag_val;
                self.hdr_off[reg] = self.slots[k].hdr_off;
                self.hdr_mask[reg] = self.slots[k].hdr_mask;
                self.hdr_val[reg] = self.slots[k].hdr_val;
                return;
            }
            k += 1;
        }
    }

    fn clear_hdrs(&mut self) {
        self.hdr_mask.fill(0);
        let mut k = 0;
        while k < SLOT_CACHE {
            self.slots[k].hdr_mask = 0;
            k += 1;
        }
    }

    fn clear_slots(&mut self) {
        self.reg_slot.fill(NO_SLOT_OFF);
        let mut k = 0;
        while k < SLOT_CACHE {
            self.slots[k] = SlotFact::EMPTY;
            k += 1;
        }
        self.slot_next = 0;
    }

    fn clear_all(&mut self) {
        self.imm_known.fill(false);
        self.copy_of.fill(NO_REG);
        self.tag_mask.fill(0);
        self.hdr_mask.fill(0);
        self.clear_slots();
    }
}

/// Conservative check: returns `true` if `op` may read register `r` ([`reg_effect`]).
fn op_reads_reg(op: &MachOp, r: u8, ri: PeepholeRegs) -> bool {
    reg_read(op, r, ri.s0, ri.s1)
}

/// The register fact of one op for a scratch-liveness walk: `Some(false)` when `r` may be
/// read (live), `Some(true)` when it is overwritten first or the path ends at `op` (dead),
/// `None` to go on. From [`reg_effect`] plus where a path ends (`Ret`, `Trap`, tail jumps).
///
/// A walk also stops live at `SetCC` (it reads the flags the guard being dropped sets) and at
/// `GrowStack`, `FrameEnter` and `DivRem`, whose encodings may use the flags.
fn scratch_fact(op: &MachOp, r: u8, ri: PeepholeRegs) -> Option<bool> {
    if matches!(
        op,
        MachOp::SetCC { .. } | MachOp::GrowStack { .. } | MachOp::FrameEnter { .. } | MachOp::DivRem { .. }
    ) {
        return Some(false);
    }
    match reg_effect(op, r, ri.s0, ri.s1) {
        RegEffect::Read | RegEffect::Opaque => Some(false),
        RegEffect::Write => Some(true),
        RegEffect::Pass => {
            if ends_path(op) {
                Some(true)
            } else {
                None
            }
        }
    }
}

/// Straight-line liveness check: returns `true` if scratch GPR `r` is overwritten or
/// reaches an exit/call/trap without being read within 12 ops. Does not follow branches.
fn scratch_dead_straight(ops: &[MachOp], start: usize, r: u8, ri: PeepholeRegs) -> bool {
    let limit = if start + 12 < ops.len() {
        start + 12
    } else {
        ops.len()
    };
    let mut k = start;
    while k < limit {
        let op = &ops[k];
        match op {
            MachOp::Jmp { .. } | MachOp::Jcc { .. } => return false,
            _ => {
                if let Some(dead) = scratch_fact(op, r, ri) {
                    return dead;
                }
            }
        }
        k += 1;
    }
    false
}

/// Conservative check: returns `true` if scratch GPR `r` (`ri.s0` or `ri.s1`) is guaranteed
/// dead at `ops[start..]` (overwritten without being read, or reaches a call/return/exit/trap,
/// including across one `Jmp` or `Jcc` using `label_pos`).
fn scratch_dead_after(
    ops: &[MachOp],
    start: usize,
    r: u8,
    ri: PeepholeRegs,
    label_pos: &[usize],
) -> bool {
    if r != ri.s0 && r != ri.s1 {
        return false;
    }
    let limit = if start + 12 < ops.len() {
        start + 12
    } else {
        ops.len()
    };
    let mut k = start;
    while k < limit {
        match &ops[k] {
            MachOp::Jmp { label } => {
                let lu = *label as usize;
                return lu < label_pos.len()
                    && label_pos[lu] != usize::MAX
                    && scratch_dead_straight(ops, label_pos[lu] + 1, r, ri);
            }
            MachOp::Jcc { label, .. } => {
                let lu = *label as usize;
                return lu < label_pos.len()
                    && label_pos[lu] != usize::MAX
                    && scratch_dead_straight(ops, k + 1, r, ri)
                    && scratch_dead_straight(ops, label_pos[lu] + 1, r, ri);
            }
            op => {
                if let Some(dead) = scratch_fact(op, r, ri) {
                    return dead;
                }
            }
        }
        k += 1;
    }
    false
}

/// Match a `(And t, mask; [CmpRI t, val;] Jcc Ne, fail)` guard suffix starting at `ops[idx]`.
/// Returns `Some((suffix_len, mask, val, fail_label))` where `suffix_len` is 2 (no `CmpRI`,
/// `val == 0`, x86-64 only) or 3. Requires `mask > 0 && val >= 0 && (val & !mask) == 0` so
/// negative sign-extended masks and unsatisfiable guards (`val` has bits outside `mask`) are
/// never matched or eliminated.
fn match_mask_ne_suffix(
    ops: &[MachOp],
    idx: usize,
    t: u8,
    target: Target,
) -> Option<(usize, i32, i32, u32)> {
    let mask = match ops.get(idx) {
        Some(MachOp::AluRI {
            op: AluOp::And,
            dst,
            imm,
        }) if *dst == t && *imm > 0 => *imm,
        _ => return None,
    };
    match (ops.get(idx + 1), ops.get(idx + 2)) {
        (
            Some(MachOp::CmpRI { a, imm }),
            Some(MachOp::Jcc {
                cond: Cond::Ne,
                label,
            }),
        ) if *a == t && *imm >= 0 && (*imm & !mask) == 0 => Some((3, mask, *imm, *label)),
        (
            Some(MachOp::Jcc {
                cond: Cond::Ne,
                label,
            }),
            _,
        ) if target == Target::LinuxX86_64 => Some((2, mask, 0, *label)),
        _ => None,
    }
}

fn snapshot_forward_target(
    target_lbl: u32,
    cur_pos: usize,
    pred_count: &[u32],
    label_pos: &[usize],
    saved_slot: &mut [u32],
    saved_pool: &mut Vec<LocalState>,
    st: &LocalState,
) {
    let lu = target_lbl as usize;
    if lu < pred_count.len()
        && pred_count[lu] == 1
        && label_pos[lu] != usize::MAX
        && label_pos[lu] > cur_pos
        && saved_slot[lu] == NO_LABEL
    {
        saved_slot[lu] = saved_pool.len() as u32;
        saved_pool.push(st.clone());
    }
}

type TrackedRegs = [bool; REG_LIMIT as usize];

fn tracked_registers(
    alloc: &[u8],
    falloc: &[u8],
    s0: u8,
    s1: u8,
    fs0: u8,
) -> (TrackedRegs, TrackedRegs) {
    let mut trackable_gpr = [false; REG_LIMIT as usize];
    let mut trackable_any = [false; REG_LIMIT as usize];
    let mut i = 0;
    while i < REG_LIMIT as usize {
        let reg = i as u8;
        if reg < FPR_BASE {
            if register_allowed(alloc, reg) || reg == s0 || reg == s1 {
                trackable_gpr[i] = true;
                trackable_any[i] = true;
            }
        } else if register_allowed(falloc, reg) || reg == fs0 {
            trackable_any[i] = true;
        }
        i += 1;
    }
    (trackable_gpr, trackable_any)
}

/// The register numbers needed by local rewrites, without the borrowed ABI tables.
#[derive(Clone, Copy)]
struct PeepholeRegs {
    sp: u8,
    ctx: u8,
    heap: u8,
    s0: u8,
    s1: u8,
    first_arg: u8,
}

/// Straight-line + forward single-predecessor register, tag-guard, stack-slot, and flag peephole pass.
fn peephole_local(
    ops: &[MachOp],
    jump_tables: &[JumpTable],
    num_labels: u32,
    ri: &RegInfo,
    target: Target,
) -> Vec<MachOp> {
    let (trackable_gpr, trackable_any) = tracked_registers(ri.alloc, ri.falloc, ri.s0, ri.s1, ri.fs0);

    // Count predecessors (branches + fall-through + jump tables) and locate each label.
    let n = num_labels as usize;
    let (pred_count, label_pos) = count_local_predecessors(ops, jump_tables, n);

    let regs = PeepholeRegs {
        sp: ri.sp, ctx: ri.ctx, heap: ri.heap, s0: ri.s0, s1: ri.s1, first_arg: ri.args[0],
    };
    let state = LocalPeephole {
        trackable_gpr,
        trackable_any,
        pred_count,
        label_pos,
        saved_slot: vec![NO_LABEL; n],
        saved_pool: Vec::new(),
        st: LocalState::new(),
        out: Vec::with_capacity(ops.len()),
    };
    emit_local_peephole(ops, regs, target, state)
}

fn emit_local_peephole(
    ops: &[MachOp], regs: PeepholeRegs, target: Target, mut state: LocalPeephole,
) -> Vec<MachOp> {
    let mut i = 0;
    while i < ops.len() {
        i += peephole_local_step(&mut state, ops, i, regs, target);
    }
    state.out
}

fn add_table_predecessors(pred_count: &mut [u32], label: u32) {
    let index = label as usize;
    if index < pred_count.len() {
        pred_count[index] = pred_count[index].saturating_add(2);
    }
}

fn count_table_predecessors(pred_count: &mut [u32], table: &JumpTable) {
    add_table_predecessors(pred_count, table.dispatch);
    let mut i = 0;
    while i < table.targets.len() {
        add_table_predecessors(pred_count, table.targets[i]);
        i += 1;
    }
}

fn count_local_predecessors(
    ops: &[MachOp],
    jump_tables: &[JumpTable],
    n: usize,
) -> (Vec<u32>, Vec<usize>) {
    let mut pred_count = vec![0u32; n];
    let mut label_pos = vec![usize::MAX; n];
    let mut jt = 0;
    while jt < jump_tables.len() {
        count_table_predecessors(&mut pred_count, &jump_tables[jt]);
        jt += 1;
    }
    let mut idx = 0;
    while idx < ops.len() {
        record_local_predecessors(ops, idx, &mut pred_count, &mut label_pos);
        idx += 1;
    }
    (pred_count, label_pos)
}

fn record_local_predecessors(
    ops: &[MachOp], idx: usize, pred_count: &mut [u32], label_pos: &mut [usize],
) {
    let n = pred_count.len();
    match &ops[idx] {
        MachOp::Jmp { label } | MachOp::Jcc { label, .. } => {
            let lu = *label as usize;
            if lu < n {
                pred_count[lu] = pred_count[lu].saturating_add(1);
            }
        }
        MachOp::Label(l) => {
            let lu = *l as usize;
            if lu < n {
                if label_pos[lu] == usize::MAX {
                    label_pos[lu] = idx;
                } else {
                    pred_count[lu] = pred_count[lu].saturating_add(2);
                }
                if idx > 0 && !is_unconditional_transfer(&ops[idx - 1]) {
                    pred_count[lu] = pred_count[lu].saturating_add(1);
                }
            }
        }
        _ => {}
    }
}

struct LocalPeephole {
    trackable_gpr: [bool; REG_LIMIT as usize],
    trackable_any: [bool; REG_LIMIT as usize],
    pred_count: Vec<u32>,
    label_pos: Vec<usize>,
    saved_slot: Vec<u32>,
    saved_pool: Vec<LocalState>,
    st: LocalState,
    out: Vec<MachOp>,
}

fn peephole_local_step(
    state: &mut LocalPeephole,
    ops: &[MachOp],
    i: usize,
    ri: PeepholeRegs,
    target: Target,
) -> usize {
    if dead_pure_write(ops, i, ri, &state.label_pos) {
        return 1;
    }
    let guard = fold_guard(state, ops, i, ri, target);
    if guard != 0 {
        return guard;
    }
    let mov = fold_move_into_next(state, ops, i, ri, target);
    if mov != 0 {
        return mov;
    }
    let load = fold_load_into_move(state, ops, i, ri);
    if load != 0 {
        return load;
    }
    apply_local_transfer(state, ops, i, ri, target);
    1
}

fn pure_write_register(op: &MachOp, stack: u8) -> Option<u8> {
    match op {
        MachOp::MovRR { dst, .. }
        | MachOp::MovRI { dst, .. }
        | MachOp::Lea { dst, .. }
        | MachOp::LeaSym { dst, .. } => Some(*dst),
        MachOp::Load { dst, base, .. } => {
            if *base == stack { Some(*dst) } else { None }
        }
        _ => None,
    }
}

fn dead_pure_write(ops: &[MachOp], i: usize, ri: PeepholeRegs, label_pos: &[usize]) -> bool {
    // Keep the first argument setup before calls.
    let Some(dst) = pure_write_register(&ops[i], ri.sp) else { return false };
    if scratch_dead_after(ops, i + 1, dst, ri, label_pos) {
        return true;
    }
    if i + 1 == ops.len() || dst == ri.first_arg {
        return false;
    }
    let next = &ops[i + 1];
    if op_reads_reg(next, dst, ri) {
        return false;
    }
    let mut all = false;
    op_writes(next, &mut all) == Some(dst)
}

// Match either a register tag guard or a boxed-header subtag guard.
fn guard_operand(op: &MachOp) -> Option<(u8, u8, Option<i32>)> {
    match op {
        MachOp::MovRR { dst, src } => Some((*dst, *src, None)),
        MachOp::Load { dst, base, off } => Some((*dst, *base, Some(*off))),
        _ => None,
    }
}

fn fold_guard(
    state: &mut LocalPeephole, ops: &[MachOp], i: usize, ri: PeepholeRegs, target: Target,
) -> usize {
    let Some((scratch, source, offset)) = guard_operand(&ops[i]) else { return 0 };
    if (scratch != ri.s0 && scratch != ri.s1)
        || source == scratch
        || source >= FPR_BASE
        || !state.trackable_gpr[source as usize]
    {
        return 0;
    }
    let Some((suffix, mask, value, failure)) = match_mask_ne_suffix(ops, i + 1, scratch, target) else {
        return 0;
    };
    let total = 1 + suffix;
    let reg = source as usize;
    let masked_value = value & mask;
    let already_known = guard_known(&state.st, reg, offset, mask, masked_value);
    if already_known && scratch_dead_after(ops, i + total, scratch, ri, &state.label_pos) {
        return total;
    }

    emit_guard_sequence(&mut state.out, ops, i, suffix, value, target);
    state.st.invalidate_reg((scratch & 63) as usize);
    // The guard failed on the taken edge. Snapshot its state before recording the fact.
    snapshot_forward_target(
        failure, i + total - 1, &state.pred_count, &state.label_pos,
        &mut state.saved_slot, &mut state.saved_pool, &state.st,
    );
    record_guard(&mut state.st, reg, offset, mask, masked_value);
    let slot = state.st.reg_slot[reg];
    if slot != NO_SLOT_OFF {
        state.st.record_slot_from_reg(slot, reg);
    }
    total
}

fn guard_known(st: &LocalState, reg: usize, offset: Option<i32>, mask: i32, value: i32) -> bool {
    match offset {
        Some(off) => st.hdr_mask[reg] != 0
            && st.hdr_off[reg] == off
            && (st.hdr_mask[reg] & mask) == mask
            && (st.hdr_val[reg] & mask) == value,
        None => st.tag_mask[reg] != 0
            && (st.tag_mask[reg] & mask) == mask
            && (st.tag_val[reg] & mask) == value,
    }
}

fn emit_guard_sequence(
    out: &mut Vec<MachOp>, ops: &[MachOp], i: usize, suffix: usize, value: i32, target: Target,
) {
    out.push(ops[i].clone());
    out.push(ops[i + 1].clone());
    // On x86-64 the And already sets the flags needed by a comparison with zero.
    if suffix == 3 {
        if !(target == Target::LinuxX86_64 && value == 0) {
            out.push(ops[i + 2].clone());
        }
        out.push(ops[i + 3].clone());
    } else {
        out.push(ops[i + 2].clone());
    }
}

fn record_guard(st: &mut LocalState, reg: usize, offset: Option<i32>, mask: i32, value: i32) {
    match offset {
        Some(off) => {
            if st.hdr_mask[reg] != 0 && st.hdr_off[reg] == off {
                st.hdr_mask[reg] |= mask;
                st.hdr_val[reg] = (st.hdr_val[reg] & !mask) | value;
            } else {
                st.hdr_off[reg] = off;
                st.hdr_mask[reg] = mask;
                st.hdr_val[reg] = value;
            }
        }
        None => {
            if st.tag_mask[reg] == 0 {
                st.tag_mask[reg] = mask;
                st.tag_val[reg] = value;
            } else {
                st.tag_mask[reg] |= mask;
                st.tag_val[reg] = (st.tag_val[reg] & !mask) | value;
            }
        }
    }
}

fn fold_move_into_next(
    state: &mut LocalPeephole, ops: &[MachOp], i: usize, ri: PeepholeRegs, target: Target,
) -> usize {
    if i + 1 == ops.len() {
        return 0;
    }
    match &ops[i] {
        MachOp::MovRR { dst, src }
            if (*dst == ri.s0 || *dst == ri.s1) && *src != *dst && *src < FPR_BASE =>
        {
            fold_register_move(state, ops, i, ri, *dst, *src)
        }
        MachOp::MovRI { dst, imm } if *dst == ri.s0 || *dst == ri.s1 => {
            let Some(out) = following_gpr_move(&ops[i + 1], *dst) else { return 0 };
            if out == ri.sp || !scratch_dead_after(ops, i + 2, *dst, ri, &state.label_pos) {
                return 0;
            }
            fold_immediate_move(state, *dst, out, *imm, target);
            2
        }
        _ => 0,
    }
}

fn fold_immediate_move(state: &mut LocalPeephole, scratch: u8, d2: u8, imm: u64, target: Target) {
    let du = (d2 & 63) as usize;
    let mut found_src = NO_REG;
    if state.trackable_gpr[du] && is_wide_imm(target, imm) {
        let mut k = 0usize;
        while k < FPR_BASE as usize {
            if k != du
                && k != (scratch & 63) as usize
                && state.trackable_gpr[k]
                && state.st.imm_known[k]
                && state.st.imm_val[k] == imm
            {
                found_src = k as u8;
                break;
            }
            k += 1;
        }
    }
    if found_src != NO_REG {
        state.out.push(MachOp::MovRR {
            dst: d2,
            src: found_src,
        });
        state.st.invalidate_reg(du);
        state.st.invalidate_reg((scratch & 63) as usize);
        state.st.copy_of[du] = found_src;
        state.st.imm_known[du] = true;
        state.st.imm_val[du] = imm;
    } else {
        state.out.push(MachOp::MovRI { dst: d2, imm });
        state.st.invalidate_reg(du);
        state.st.invalidate_reg((scratch & 63) as usize);
        if state.trackable_gpr[du] {
            state.st.imm_known[du] = true;
            state.st.imm_val[du] = imm;
        }
    }
}

fn replace_register(reg: u8, previous: u8, replacement: u8) -> u8 {
    if reg == previous { replacement } else { reg }
}

fn rewrite_register_use(op: &MachOp, scratch: u8, source: u8, stack: u8) -> Option<MachOp> {
    match op {
        MachOp::CmpRI { a, imm } if *a == scratch => Some(MachOp::CmpRI { a: source, imm: *imm }),
        MachOp::CmpRR { a, b } if *a == scratch || *b == scratch => Some(MachOp::CmpRR {
            a: replace_register(*a, scratch, source),
            b: replace_register(*b, scratch, source),
        }),
        _ if source == stack => None,
        _ => rewrite_nonstack_use(op, scratch, source),
    }
}

fn rewrite_nonstack_use(op: &MachOp, scratch: u8, source: u8) -> Option<MachOp> {
    match op {
        MachOp::Load { dst, base, off } if *base == scratch => {
            Some(MachOp::Load { dst: *dst, base: source, off: *off })
        }
        MachOp::Store { src, base, off } if *src == scratch || *base == scratch => Some(MachOp::Store {
            src: replace_register(*src, scratch, source),
            base: replace_register(*base, scratch, source),
            off: *off,
        }),
        MachOp::Lea { dst, base, off } if *base == scratch => {
            Some(MachOp::Lea { dst: *dst, base: source, off: *off })
        }
        MachOp::LoadIdx { dst, base, index, size } if *base == scratch || *index == scratch => {
            Some(MachOp::LoadIdx {
                dst: *dst,
                base: replace_register(*base, scratch, source),
                index: replace_register(*index, scratch, source),
                size: *size,
            })
        }
        MachOp::AluRR { op, dst, src } if *src == scratch && *dst != scratch => {
            Some(MachOp::AluRR { op: *op, dst: *dst, src: source })
        }
        _ => None,
    }
}

fn fold_register_move(
    state: &mut LocalPeephole, ops: &[MachOp], i: usize, ri: PeepholeRegs, scratch: u8, source: u8,
) -> usize {
    let Some(rewritten) = rewrite_register_use(&ops[i + 1], scratch, source, ri.sp) else { return 0 };
    let mut all = false;
    let written = op_writes(&rewritten, &mut all);
    if written != Some(scratch) && !scratch_dead_after(ops, i + 2, scratch, ri, &state.label_pos) {
        return 0;
    }
    if let Some(dst) = written {
        state.st.invalidate_reg((dst & 63) as usize);
    }
    state.st.invalidate_reg((scratch & 63) as usize);
    record_folded_store(state, &rewritten, ri.sp);
    state.out.push(rewritten);
    2
}

fn record_folded_store(state: &mut LocalPeephole, op: &MachOp, stack: u8) {
    if let MachOp::Store { src, base, off } = op {
        if *base == stack {
            state.st.forget_slot(*off);
            let su = (*src & 63) as usize;
            if *src < FPR_BASE && state.trackable_gpr[su] {
                state.st.reg_slot[su] = *off;
                state.st.record_slot_from_reg(*off, su);
            }
        } else {
            state.st.clear_hdrs();
            state.st.clear_slots();
        }
    }
}

fn following_gpr_move(op: &MachOp, source: u8) -> Option<u8> {
    match op {
        MachOp::MovRR { dst, src } if *src == source && *dst != source && *dst < FPR_BASE => Some(*dst),
        _ => None,
    }
}

// Write a load or address calculation directly to the destination of the following scratch move.
fn rewrite_load_destination(op: &MachOp, dst: u8) -> Option<(u8, MachOp)> {
    match op {
        MachOp::Load { dst: scratch, base, off } => {
            Some((*scratch, MachOp::Load { dst, base: *base, off: *off }))
        }
        MachOp::Lea { dst: scratch, base, off } => {
            Some((*scratch, MachOp::Lea { dst, base: *base, off: *off }))
        }
        MachOp::LoadIdx { dst: scratch, base, index, size } => {
            Some((*scratch, MachOp::LoadIdx { dst, base: *base, index: *index, size: *size }))
        }
        MachOp::LeaSym { dst: scratch, sym } => {
            Some((*scratch, MachOp::LeaSym { dst, sym: *sym }))
        }
        _ => None,
    }
}

fn fold_load_into_move(state: &mut LocalPeephole, ops: &[MachOp], i: usize, ri: PeepholeRegs) -> usize {
    if i + 1 == ops.len() {
        return 0;
    }
    let MachOp::MovRR { dst, src } = &ops[i + 1] else { return 0 };
    let (dst, src) = (*dst, *src);
    if (src != ri.s0 && src != ri.s1) || dst == src || dst >= FPR_BASE {
        return 0;
    }
    let Some((scratch, rewritten)) = rewrite_load_destination(&ops[i], dst) else { return 0 };
    if scratch != src || !scratch_dead_after(ops, i + 2, scratch, ri, &state.label_pos) {
        return 0;
    }
    let du = (dst & 63) as usize;
    state.st.invalidate_reg(du);
    state.st.invalidate_reg((scratch & 63) as usize);
    if let MachOp::Load { base, off, .. } = &rewritten {
        if *base == ri.sp && state.trackable_gpr[du] {
            state.st.load_slot_into_reg(du, *off);
        }
    }
    state.out.push(rewritten);
    2
}

fn apply_local_transfer(state: &mut LocalPeephole, ops: &[MachOp], i: usize, ri: PeepholeRegs, target: Target) {
    let op = &ops[i];
    let n = state.pred_count.len();
    match op {
        MachOp::Load { dst, base, off } if *base == ri.sp => {
            let du = (*dst & 63) as usize;
            if *dst < FPR_BASE && state.trackable_gpr[du] {
                if state.st.reg_slot[du] == *off {
                    return;
                }
                let mut found_src = NO_REG;
                let mut k = 0usize;
                while k < FPR_BASE as usize {
                    if k != du && state.trackable_gpr[k] && state.st.reg_slot[k] == *off {
                        found_src = k as u8;
                        break;
                    }
                    k += 1;
                }
                if found_src != NO_REG {
                    let s = found_src as usize;
                    let src_had_imm = state.st.imm_known[s];
                    let src_imm = state.st.imm_val[s];
                    let src_tmask = state.st.tag_mask[s];
                    let src_tval = state.st.tag_val[s];
                    let src_hoff = state.st.hdr_off[s];
                    let src_hmask = state.st.hdr_mask[s];
                    let src_hval = state.st.hdr_val[s];
                    state.out.push(MachOp::MovRR {
                        dst: *dst,
                        src: found_src,
                    });
                    state.st.invalidate_reg(du);
                    state.st.copy_of[du] = found_src;
                    if src_had_imm {
                        state.st.imm_known[du] = true;
                        state.st.imm_val[du] = src_imm;
                    }
                    state.st.tag_mask[du] = src_tmask;
                    state.st.tag_val[du] = src_tval;
                    state.st.hdr_off[du] = src_hoff;
                    state.st.hdr_mask[du] = src_hmask;
                    state.st.hdr_val[du] = src_hval;
                    state.st.reg_slot[du] = *off;
                    return;
                }
            }
            state.out.push(op.clone());
            state.st.invalidate_reg(du);
            if *dst < FPR_BASE && state.trackable_gpr[du] {
                state.st.load_slot_into_reg(du, *off);
            }
        }
        MachOp::MovRR { dst, src } => {
            let d = (*dst & 63) as usize;
            let s = (*src & 63) as usize;
            if dst == src
                || (state.trackable_any[d]
                    && state.trackable_any[s]
                    && (*dst < FPR_BASE) == (*src < FPR_BASE)
                    && (state.st.copy_of[d] == *src || state.st.copy_of[s] == *dst))
            {
                return;
            }
            state.out.push(op.clone());
            let src_had_imm = state.trackable_gpr[s] && state.st.imm_known[s];
            let src_imm = state.st.imm_val[s];
            let src_tmask = if state.trackable_gpr[s] { state.st.tag_mask[s] } else { 0 };
            let src_tval = if state.trackable_gpr[s] { state.st.tag_val[s] } else { 0 };
            let src_hoff = if state.trackable_gpr[s] { state.st.hdr_off[s] } else { 0 };
            let src_hmask = if state.trackable_gpr[s] { state.st.hdr_mask[s] } else { 0 };
            let src_hval = if state.trackable_gpr[s] { state.st.hdr_val[s] } else { 0 };
            let src_slot = if state.trackable_gpr[s] {
                state.st.reg_slot[s]
            } else {
                NO_SLOT_OFF
            };
            state.st.invalidate_reg(d);
            if state.trackable_any[d] && state.trackable_any[s] && (*dst < FPR_BASE) == (*src < FPR_BASE) {
                state.st.copy_of[d] = *src;
            }
            if state.trackable_gpr[d] {
                if src_had_imm {
                    state.st.imm_known[d] = true;
                    state.st.imm_val[d] = src_imm;
                }
                state.st.tag_mask[d] = src_tmask;
                state.st.tag_val[d] = src_tval;
                state.st.hdr_off[d] = src_hoff;
                state.st.hdr_mask[d] = src_hmask;
                state.st.hdr_val[d] = src_hval;
                state.st.reg_slot[d] = src_slot;
            }
        }
        MachOp::MovRI { dst, imm } => {
            let d = (*dst & 63) as usize;
            if state.trackable_gpr[d] && state.st.imm_known[d] && state.st.imm_val[d] == *imm {
                return;
            }
            let mut found_src = NO_REG;
            if state.trackable_gpr[d] && is_wide_imm(target, *imm) {
                let mut k = 0usize;
                while k < FPR_BASE as usize {
                    if k != d && state.trackable_gpr[k] && state.st.imm_known[k] && state.st.imm_val[k] == *imm {
                        found_src = k as u8;
                        break;
                    }
                    k += 1;
                }
            }
            if found_src != NO_REG {
                state.out.push(MachOp::MovRR {
                    dst: *dst,
                    src: found_src,
                });
                state.st.invalidate_reg(d);
                state.st.copy_of[d] = found_src;
                state.st.imm_known[d] = true;
                state.st.imm_val[d] = *imm;
            } else {
                state.out.push(op.clone());
                state.st.invalidate_reg(d);
                if state.trackable_gpr[d] {
                    state.st.imm_known[d] = true;
                    state.st.imm_val[d] = *imm;
                }
            }
        }
        MachOp::Lea { dst, base, off: 0 } if dst == base => {}
        MachOp::CmpRI { a, imm: 0 } if target == Target::LinuxX86_64 => {
            if !redundant_cmp_zero(ops, i, &state.out, *a) {
                state.out.push(op.clone());
            }
        }
        MachOp::Store { src, base, off } => {
            if *base == ri.sp {
                let su = (*src & 63) as usize;
                if *src < FPR_BASE && state.trackable_gpr[su] && state.st.reg_slot[su] == *off {
                    return;
                }
                state.out.push(op.clone());
                state.st.forget_slot(*off);
                if *src < FPR_BASE && state.trackable_gpr[su] {
                    state.st.reg_slot[su] = *off;
                    state.st.record_slot_from_reg(*off, su);
                }
            } else if *base == ri.ctx {
                // ProcessCtx fields (x_regs, etc.) never alias heap headers or stack slots.
                state.out.push(op.clone());
            } else if *base == ri.heap {
                // Young-heap writes never alias process stack frame slots.
                state.out.push(op.clone());
                state.st.clear_hdrs();
            } else {
                state.out.push(op.clone());
                state.st.clear_hdrs();
                state.st.clear_slots();
            }
        }
        MachOp::Jmp { label } => {
            state.out.push(op.clone());
            snapshot_forward_target(
                *label,
                i,
                &state.pred_count,
                &state.label_pos,
                &mut state.saved_slot,
                &mut state.saved_pool,
                &state.st,
            );
            state.st.clear_all();
        }
        MachOp::Jcc { label, .. } => {
            state.out.push(op.clone());
            snapshot_forward_target(
                *label,
                i,
                &state.pred_count,
                &state.label_pos,
                &mut state.saved_slot,
                &mut state.saved_pool,
                &state.st,
            );
        }
        MachOp::Label(l) => {
            state.out.push(op.clone());
            let lu = *l as usize;
            if lu < n && state.pred_count[lu] == 1 {
                if i > 0 && is_unconditional_transfer(&ops[i - 1]) {
                    let slot = state.saved_slot[lu];
                    if slot != NO_LABEL {
                        state.st = state.saved_pool[slot as usize].clone();
                    } else {
                        state.st.clear_all();
                    }
                } else if i == 0 {
                    state.st.clear_all();
                }
            } else {
                state.st.clear_all();
            }
        }
        _ => {
            state.out.push(op.clone());
            invalidate_written_registers(&mut state.st, op);
        }
    }
}


enum CmpZeroFlags {
    None,
    ZeroOnly,
    All,
}

fn redundant_cmp_zero(ops: &[MachOp], index: usize, out: &[MachOp], reg: u8) -> bool {
    match flags_before_cmp_zero(out, reg) {
        CmpZeroFlags::None => false,
        CmpZeroFlags::ZeroOnly => sole_zero_flag_consumer(ops, index + 1),
        CmpZeroFlags::All => true,
    }
}

fn flags_before_cmp_zero(out: &[MachOp], reg: u8) -> CmpZeroFlags {
    let mut back = out.len();
    while back > 0 {
        back -= 1;
        let op = &out[back];
        if !preserves_flags_and_register(op, reg) {
            return flags_set_by(op, reg);
        }
    }
    CmpZeroFlags::None
}

fn preserves_flags_and_register(op: &MachOp, reg: u8) -> bool {
    match op {
        MachOp::Lea { dst, .. } | MachOp::Load { dst, .. } | MachOp::MovRR { dst, .. } => *dst != reg,
        MachOp::Store { .. } => true,
        _ => false,
    }
}

fn flags_set_by(op: &MachOp, reg: u8) -> CmpZeroFlags {
    match op {
        // Logical ops set all tested flags identically to `cmp reg, 0`.
        MachOp::AluRI { op, dst, .. } | MachOp::AluRR { op, dst, .. } if *dst == reg => match op {
            AluOp::And | AluOp::Or | AluOp::Xor => CmpZeroFlags::All,
            AluOp::Add | AluOp::Sub => CmpZeroFlags::ZeroOnly,
            _ => CmpZeroFlags::None,
        },
        // Nonzero shifts also leave the same ZF.
        MachOp::Shift { dst, amt: 1..=63, .. } if *dst == reg => CmpZeroFlags::ZeroOnly,
        _ => CmpZeroFlags::None,
    }
}

fn sole_zero_flag_consumer(ops: &[MachOp], index: usize) -> bool {
    match flag_condition_at(ops, index) {
        Some(Cond::Eq | Cond::Ne) => flag_condition_at(ops, index + 1).is_none(),
        _ => false,
    }
}

fn flag_condition_at(ops: &[MachOp], index: usize) -> Option<Cond> {
    if index >= ops.len() {
        return None;
    }
    match &ops[index] {
        MachOp::Jcc { cond, .. } | MachOp::SetCC { cond, .. } => Some(*cond),
        _ => None,
    }
}

fn invalidate_written_registers(st: &mut LocalState, op: &MachOp) {
    let mut all = false;
    let written = op_writes(op, &mut all);
    if all {
        st.clear_all();
    } else if let Some(dst) = written {
        st.invalidate_reg((dst & 63) as usize);
    }
}

fn is_tail_terminator(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::Ret | MachOp::Jmp { .. } | MachOp::TailJmpFunc { .. } | MachOp::TailJmpInd { .. }
    )
}

/// Ops permitted inside a call-free mergeable tail suffix.
fn is_tail_body_op(op: &MachOp) -> bool {
    !matches!(
        op,
        MachOp::Label(_)
            | MachOp::Jmp { .. }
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

/// Returns `true` if splitting right before `pos` would separate a call from its immediately
/// following exception check (`CmpRI ..; Jcc Eq ..`), which `segprod::p_prop` expects adjacent.
fn splits_call_check(ops: &[MachOp], pos: usize) -> bool {
    if pos == 0 || pos + 1 >= ops.len() {
        return false;
    }
    let after_call = match &ops[pos - 1] {
        MachOp::CallFunc { .. } | MachOp::CallInd { .. } | MachOp::CallRt { .. } => true,
        _ => false,
    };
    let is_cmp = match &ops[pos] {
        MachOp::CmpRI { .. } => true,
        _ => false,
    };
    let is_jcc_eq = match &ops[pos + 1] {
        MachOp::Jcc { cond, .. } => match cond {
            Cond::Eq => true,
            _ => false,
        },
        _ => false,
    };
    after_call && is_cmp && is_jcc_eq
}

/// Do not insert a shared-tail label or replace the duplicate suffix with `Jmp` between a
/// resolver call's failure check (`ApplyMfa`/`ApplyFun`/`ApplyMfaPacked; CmpRI 0; Jcc Eq`) and
/// its `FrameExit; TailJmpInd`: `segprod`'s `tail_mfa_at` expects those five ops contiguously.
fn splits_resolver_tail(ops: &[MachOp], pos: usize) -> bool {
    if pos < 3 || pos + 1 >= ops.len() {
        return false;
    }
    let after_resolver = match &ops[pos - 3] {
        MachOp::CallFunc { func, .. } => {
            *func == crate::abi_names::native_thunk::NativeThunk::ApplyMfaPacked.func_id()
        }
        MachOp::CallRt { sym: crate::mach::RtSym::ApplyMfa | crate::mach::RtSym::ApplyFun, .. } => true,
        _ => false,
    };
    let is_cmp_zero = matches!(&ops[pos - 2], MachOp::CmpRI { imm: 0, .. });
    let is_jcc_eq = matches!(&ops[pos - 1], MachOp::Jcc { cond: Cond::Eq, .. });
    let is_frame_exit = matches!(&ops[pos], MachOp::FrameExit { .. });
    let is_tail_ind = matches!(&ops[pos + 1], MachOp::TailJmpInd { .. });
    after_resolver && is_cmp_zero && is_jcc_eq && is_frame_exit && is_tail_ind
}

/// Returns `true` if `ops[start..=end]` does not depend on CPU flags set before `start`.
fn suffix_flags_self_contained(ops: &[MachOp], start: usize, end: usize, target: Target) -> bool {
    let mut flags_defined = false;
    let mut i = start;
    while i <= end {
        match &ops[i] {
            MachOp::Jcc { .. } | MachOp::SetCC { .. } => {
                if !flags_defined {
                    return false;
                }
            }
            MachOp::CmpRI { .. }
            | MachOp::CmpRR { .. }
            | MachOp::FloatCmp { .. }
            | MachOp::MulOvf { .. } => {
                flags_defined = true;
            }
            MachOp::AluRI { .. } | MachOp::AluRR { .. } | MachOp::Shift { .. }
                if target == Target::LinuxX86_64 =>
            {
                flags_defined = true;
            }
            _ => {}
        }
        i += 1;
    }
    true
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
        if !matches!(ord, Ordering::Equal) {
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
    if !matches!(len_ord, Ordering::Equal) {
        len_ord
    } else {
        a.0.cmp(&b.0)
    }
}

fn sort_tails(ops: &[MachOp], mut tails: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let len = tails.len();
    let mut scratch = vec![(0, 0); len];
    let mut width = 1;
    while width < len {
        let mut start = 0;
        while start < len {
            let mid = (start + width).min(len);
            let end = (mid + width).min(len);
            merge_tail_runs(ops, &tails, &mut scratch, start, mid, end);
            start = end;
        }
        scratch = core::mem::replace(&mut tails, scratch);
        width *= 2;
    }
    tails
}

fn merge_tail_runs(
    ops: &[MachOp],
    tails: &[(usize, usize)],
    out: &mut [(usize, usize)],
    start: usize,
    mid: usize,
    end: usize,
) {
    let mut left = start;
    let mut right = mid;
    let mut dst = start;
    while dst < end {
        if left < mid && (right == end || !matches!(cmp_tails_rev(ops, tails[left], tails[right]), Ordering::Greater)) {
            out[dst] = tails[left];
            left += 1;
        } else {
            out[dst] = tails[right];
            right += 1;
        }
        dst += 1;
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

fn is_jump_table_dispatch(ops: &[MachOp], end: usize, is_dispatch: &[bool]) -> bool {
    if end == 0 || !matches!(&ops[end], MachOp::TailJmpInd { .. }) {
        return false;
    }
    match label_of(&ops[end - 1]) {
        Some(label) => (label as usize) < is_dispatch.len() && is_dispatch[label as usize],
        None => false,
    }
}

fn eligible_tails(ops: &[MachOp], is_dispatch: &[bool]) -> Vec<(usize, usize)> {
    let mut tails = Vec::new();
    let mut end = 0;
    while end < ops.len() {
        if is_tail_terminator(&ops[end]) && !is_jump_table_dispatch(ops, end, is_dispatch) {
            let start = tail_start(ops, end);
            if start < end {
                tails.push((start, end));
            }
        }
        end += 1;
    }
    tails
}

fn tail_start(ops: &[MachOp], end: usize) -> usize {
    let mut start = end;
    while start > 0 && end - start + 1 < MAX_TAIL_OPS && is_tail_body_op(&ops[start - 1]) {
        start -= 1;
    }
    start
}

fn is_whole_tail_block(ops: &[MachOp], is_dispatch: &[bool], start: usize) -> bool {
    let mut p = start;
    let mut has_dispatch = false;
    while p > 0 {
        let Some(label) = label_of(&ops[p - 1]) else { break };
        if (label as usize) < is_dispatch.len() && is_dispatch[label as usize] {
            has_dispatch = true;
        }
        p -= 1;
    }
    p < start && !has_dispatch && (p == 0 || is_unconditional_transfer(&ops[p - 1]))
}

fn shared_tail_label(
    label_at_pos: &mut [u32],
    next_label: &mut u32,
    pos: usize,
) -> u32 {
    let assigned = label_at_pos[pos];
    if assigned != NO_LABEL {
        return assigned;
    }
    // Always allocate a fresh label instead of reusing an existing block/dispatch/exception
    // label, so a merged non-exception jump never creates a spurious edge into another cut block.
    let label = *next_label;
    *next_label += 1;
    label_at_pos[pos] = label;
    label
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
    let tails = eligible_tails(ops, &is_dispatch);
    if tails.len() < 2 {
        return (ops.to_vec(), false);
    }
    let tails = sort_tails(ops, tails);

    let mut cold_start = ops.len();
    let mut gi = 0usize;
    while gi < ops.len() {
        if matches!(ops[gi], MachOp::GrowStack { .. }) {
            cold_start = gi;
            break;
        }
        gi += 1;
    }

    let min_saved_hot: i32 = match target {
        Target::LinuxX86_64 => 5,
        Target::LinuxAArch64 | Target::MacOSAArch64 => 8,
    };
    let min_saved_cold: i32 = match target {
        Target::LinuxX86_64 => 3,
        Target::LinuxAArch64 | Target::MacOSAArch64 => 4,
    };

    let mut label_at_pos = vec![NO_LABEL; ops.len()];
    let mut rep_end = vec![usize::MAX; ops.len()];
    let mut rep_lbl = vec![NO_LABEL; ops.len()];
    let mut changed = false;

    let mut canon = tails[0];
    let mut k = 1usize;
    while k < tails.len() {
        let t = tails[k];
        let mut lcp = common_suffix_len(ops, canon, t);
        while lcp >= 2
            && (!suffix_flags_self_contained(ops, canon.1 + 1 - lcp, canon.1, target)
                || splits_call_check(ops, canon.1 + 1 - lcp)
                || splits_call_check(ops, t.1 + 1 - lcp)
                || splits_resolver_tail(ops, canon.1 + 1 - lcp)
                || splits_resolver_tail(ops, t.1 + 1 - lcp))
        {
            lcp -= 1;
        }
        if lcp >= 2 {
            let canon_pos = canon.1 + 1 - lcp;
            let rep_start = t.1 + 1 - lcp;
            let whole_block = is_whole_tail_block(ops, &is_dispatch, rep_start);
            let min_saved = if rep_start >= cold_start {
                min_saved_cold
            } else {
                min_saved_hot
            };
            if whole_block || suffix_net_saved(ops, canon_pos, canon.1, target) >= min_saved {
                let lbl = shared_tail_label(&mut label_at_pos, next_label, canon_pos);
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
        let mut tables = vec![JumpTable::dense(0, vec![1, 2])];
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxAArch64);
        assert_eq!(tables[0].dispatch, 0);
        assert_eq!(tables[0].targets, vec![2, 2]);
        assert_eq!(out[0], MachOp::Label(0));
        assert_eq!(out[1], MachOp::TailJmpInd { reg: ri.s0 });
        assert!(out.iter().any(|op| matches!(op, MachOp::CallFunc { func: 0, safepoint: 0 })));
    }

    #[test]
    fn keeps_the_dense_jump_table_index_copy() {
        // A dense dispatch reads `s0` as its index: the copy of the key into `s0` must
        // survive even when no explicit op reads `s0` before the `TailJmpInd`.
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ri = reg_info(target);
            let key = ri.alloc[0];
            let ops = vec![
                MachOp::MovRR { dst: ri.s0, src: key },
                MachOp::CmpRI { a: ri.s0, imm: 10 },
                MachOp::Jcc { cond: Cond::Ugt, label: 1 },
                MachOp::Label(0),
                MachOp::TailJmpInd { reg: ri.s1 },
                MachOp::Label(1),
                MachOp::Ret,
                MachOp::Label(2),
                MachOp::MovRI { dst: ri.rets[0], imm: 7 },
                MachOp::Ret,
            ];
            let mut targets = vec![1; 10];
            targets.push(2);
            let mut tables = vec![JumpTable::dense(0, targets)];
            let mut nl = 3;
            let out = run(&ops, &mut tables, &mut nl, &ri, target);
            let dispatch = out.iter().position(|op| *op == MachOp::Label(0)).unwrap();
            let copy = MachOp::MovRR { dst: ri.s0, src: key };
            assert!(out[..dispatch].contains(&copy), "{target:?}: {out:?}");
        }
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

    #[test]
    fn eliminates_redundant_straight_line_tag_and_boxed_subtag_guards() {
        let ri = reg_info(Target::LinuxX86_64);
        let r = ri.args[0];
        let t = ri.s0;
        let ops = vec![
            // First is_map check on `r`
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Load { dst: t, base: r, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            // Duplicate is_map check on `r` (e.g. flatmap after type_guard)
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 2 },
            MachOp::Load { dst: t, base: r, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 2 },
            MachOp::Load { dst: ri.rets[0], base: r, off: 6 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 0 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: 1 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // Only the first tag + subtag check (2 Jcc ops) should remain; label 2 becomes dead!
        let jcc_count = out.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count();
        assert_eq!(jcc_count, 2);
        assert!(!out.iter().any(|op| matches!(op, MachOp::Label(2))));
    }

    #[test]
    fn store_invalidates_header_subtag_fact_but_keeps_register_tag_fact() {
        let ri = reg_info(Target::LinuxX86_64);
        let r = ri.args[0];
        let t = ri.s0;
        let ops = vec![
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Load { dst: t, base: r, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Store { src: r, base: ri.args[1], off: 8 },
            // Register tag check is still redundant, but non-sp heap store invalidates boxed header check.
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Load { dst: t, base: r, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // 3 Jcc ops remain: first tag, first subtag, second subtag (second tag elided).
        let jcc_count = out.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count();
        assert_eq!(jcc_count, 3);
    }

    #[test]
    fn multi_round_tail_merging_cascades_after_threading() {
        let ri = reg_info(Target::LinuxX86_64);
        let a = ri.args[0];
        let b = ri.args[1];
        // Predecessors 1 & 2 do identical work then jump to 3 & 4 respectively.
        // Round 1 merges 3 & 4 -> threads 1 & 2 to both jump to 3.
        // Round 2 then sees 1 & 2 have identical tails and merges them too!
        let ops = vec![
            MachOp::CmpRI { a, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::CmpRI { a, imm: 2 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::Jmp { label: 5 },
            MachOp::Label(1),
            MachOp::MovRI { dst: b, imm: 100 },
            MachOp::Store { src: b, base: ri.sp, off: 8 },
            MachOp::Jmp { label: 3 },
            MachOp::Label(2),
            MachOp::MovRI { dst: b, imm: 100 },
            MachOp::Store { src: b, base: ri.sp, off: 8 },
            MachOp::Jmp { label: 4 },
            MachOp::Label(5),
            MachOp::MovRI { dst: ri.rets[0], imm: 0 },
            MachOp::Ret,
            MachOp::Label(3),
            MachOp::MovRI { dst: ri.rets[0], imm: 0x1_0000_0001 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(4),
            MachOp::MovRI { dst: ri.rets[0], imm: 0x1_0000_0001 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 6;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // Round 1 merges 3 & 4 via a fresh label past Label(3) so 1 keeps jumping to 3 and 2 jumps
        // to the fresh label (avoiding a spurious edge into block 3). Round 2 therefore keeps both
        // Store blocks separate while FrameExit is still merged.
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Store { .. })).count(), 2);
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::FrameExit { .. })).count(), 1);
    }

    #[test]
    fn impossible_guard_val_outside_mask_is_never_eliminated() {
        let ri = reg_info(Target::LinuxX86_64);
        let r = ri.args[0];
        let t = ri.s0;
        // First guard establishes (r & 0x3) == 0x3.
        // Second guard tests (r & 0x3) == 0x7, which is always false (0x7 has bit 2 outside 0x3)
        // and MUST NOT be eliminated!
        let ops = vec![
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x3 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x7 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count(), 2);
        assert!(out.iter().any(|op| matches!(op, MachOp::CmpRI { imm: 0x7, .. })));
    }

    #[test]
    fn guard_followed_by_setcc_or_frame_exit_tailjmpind_is_not_eliminated() {
        let ri = reg_info(Target::LinuxX86_64);
        let r = ri.args[0];
        let t = ri.s0;

        // Case A: duplicate guard followed immediately by SetCC (reads flags).
        let ops_setcc = vec![
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::SetCC { cond: Cond::Eq, dst: ri.rets[0] },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out_setcc = run(&ops_setcc, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(out_setcc.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count(), 2);

        // Case B: duplicate guard followed by FrameExit + TailJmpInd { reg: t } (reads t).
        let ops_tailind = vec![
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::FrameExit { frame: 32 },
            MachOp::TailJmpInd { reg: t },
            MachOp::Label(1),
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let mut nl2 = 2;
        let out_tailind = run(&ops_tailind, &mut tables, &mut nl2, &ri, Target::LinuxX86_64);
        assert_eq!(out_tailind.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count(), 2);
    }

    #[test]
    fn propagates_state_across_forward_single_pred_label_only() {
        let ri = reg_info(Target::LinuxX86_64);
        let r = ri.args[0];
        let t = ri.s0;
        // Establish (r & 0x3) == 0x2, then branch to single-pred label 2 (no fall-through).
        // At label 2, the redundant guard on r MUST be eliminated; at label 1 (guard fail),
        // the guard on r MUST NOT be eliminated!
        let ops = vec![
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::CmpRI { a: ri.args[1], imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::MovRI { dst: ri.rets[0], imm: 10 },
            MachOp::Ret,
            MachOp::Label(1),
            // Guard failed on edge -> label 1: MUST NOT elide guard here!
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 3 },
            MachOp::MovRI { dst: ri.rets[0], imm: 20 },
            MachOp::Ret,
            MachOp::Label(2),
            // Forward single-predecessor from after guard: MUST elide guard!
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 3 },
            MachOp::MovRI { dst: ri.rets[0], imm: 30 },
            MachOp::Ret,
            MachOp::Label(3),
            MachOp::MovRI { dst: ri.rets[0], imm: 40 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 4;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // Should have 3 Jcc total: original guard, CmpRI/Jcc to 2, and label 1's guard (label 2's guard elided).
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count(), 3);
    }

    #[test]
    fn multi_pred_and_backward_labels_do_not_inherit_state() {
        let ri = reg_info(Target::LinuxX86_64);
        let r = ri.args[0];
        let t = ri.s0;
        // Label 1 is a join (reached via fall-through AND jump), so guard at label 1 must stay.
        let ops = vec![
            MachOp::CmpRI { a: ri.args[1], imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 2 },
            MachOp::Label(1),
            MachOp::MovRR { dst: t, src: r },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 2 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: 99 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count(), 3);
    }

    #[test]
    fn stack_slot_preserves_tag_and_hdr_facts_across_spill_reload() {
        let ri = reg_info(Target::LinuxX86_64);
        let r0 = ri.args[0];
        let r1 = ri.args[1];
        let t = ri.s0;
        let ops = vec![
            // Check r0 is boxed + map header, spill to [sp + 8], reload into r1, re-check r1.
            MachOp::MovRR { dst: t, src: r0 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Load { dst: t, base: r0, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Store { src: r0, base: ri.sp, off: 8 },
            MachOp::Load { dst: r1, base: ri.sp, off: 8 },
            // Both guards on r1 should be eliminated!
            MachOp::MovRR { dst: t, src: r1 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3 },
            MachOp::CmpRI { a: t, imm: 0x2 },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Load { dst: t, base: r1, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            // Heap store invalidates hdr_mask & slots, so a subsequent reload+guard MUST stay!
            MachOp::Store { src: r1, base: r0, off: 6 },
            MachOp::Load { dst: r1, base: ri.sp, off: 8 },
            MachOp::Load { dst: t, base: r1, off: -2 },
            MachOp::AluRI { op: AluOp::And, dst: t, imm: 0x3c },
            MachOp::CmpRI { a: t, imm: 0x2c },
            MachOp::Jcc { cond: Cond::Ne, label: 1 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 0 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        // 2 initial guards + 1 post-heap-store guard = 3 Jcc (2 middle guards elided).
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Jcc { .. })).count(), 3);
    }

    #[test]
    fn fuses_scratch_load_and_loadidx_movrr_before_normal_ops_when_dead() {
        let ri = reg_info(Target::LinuxX86_64);
        let d = ri.rets[0];
        let ops = vec![
            MachOp::Load { dst: ri.s0, base: ri.args[0], off: 8 },
            MachOp::MovRR { dst: d, src: ri.s0 },
            MachOp::MovRI { dst: ri.s0, imm: 0 },
            MachOp::LoadIdx { dst: ri.s1, base: ri.args[0], index: ri.args[1], size: 8 },
            MachOp::MovRR { dst: d, src: ri.s1 },
            MachOp::MovRI { dst: ri.s1, imm: 1 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 1;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert!(out.iter().any(|op| matches!(op, MachOp::Load { dst, .. } if *dst == d)));
        assert!(out.iter().any(|op| matches!(op, MachOp::LoadIdx { dst, .. } if *dst == d)));
        assert!(!out.iter().any(|op| matches!(op, MachOp::MovRR { .. })));
    }

    #[test]
    fn merges_whole_block_and_cold_single_op_tails_and_self_contained_jcc() {
        let ri = reg_info(Target::LinuxAArch64);
        let r0 = ri.args[0];
        let r1 = ri.args[1];
        let ops = vec![
            MachOp::CmpRI { a: r0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::CmpRI { a: r0, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::CmpRI { a: r0, imm: 2 },
            MachOp::Jcc { cond: Cond::Eq, label: 3 },
            MachOp::MovRI { dst: ri.rets[0], imm: 0 },
            MachOp::Ret,
            MachOp::Label(4),
            MachOp::MovRR { dst: ri.rets[0], src: r1 },
            MachOp::Ret,
            // Cold region starts at GrowStack.
            MachOp::GrowStack { frame: 32 },
            // Block 1 & Block 2 are identical 2-op whole blocks: `Load + Jmp`.
            MachOp::Label(1),
            MachOp::Load { dst: r1, base: ri.sp, off: 8 },
            MachOp::Jmp { label: 4 },
            MachOp::Label(2),
            MachOp::Load { dst: r1, base: ri.sp, off: 8 },
            MachOp::Jmp { label: 4 },
            // Block 3 has a unique prefix + shared `Load + Jmp` suffix in cold code.
            MachOp::Label(3),
            MachOp::MovRI { dst: r0, imm: 7 },
            MachOp::Load { dst: r1, base: ri.sp, off: 8 },
            MachOp::Jmp { label: 4 },
        ];
        let mut tables = Vec::new();
        let mut nl = 5;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxAArch64);
        // All three cold blocks share a single `Load { dst: r1, base: sp, off: 8 }`.
        let loads = out
            .iter()
            .filter(|op| matches!(op, MachOp::Load { dst, base, off: 8 } if *dst == r1 && *base == ri.sp))
            .count();
        assert_eq!(loads, 1);
    }

    #[test]
    fn merges_flag_self_contained_jcc_suffix_but_not_bare_jcc() {
        let ri = reg_info(Target::LinuxX86_64);
        let r0 = ri.args[0];
        let ops = vec![
            MachOp::CmpRI { a: r0, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::CmpRI { a: r0, imm: 2 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::Label(3),
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 10 },
            MachOp::CmpRI { a: r0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 3 },
            MachOp::MovRI { dst: ri.rets[0], imm: 99 },
            MachOp::Jmp { label: 3 },
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: 20 },
            MachOp::CmpRI { a: r0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 3 },
            MachOp::MovRI { dst: ri.rets[0], imm: 99 },
            MachOp::Jmp { label: 3 },
        ];
        let mut tables = Vec::new();
        let mut nl = 4;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        let cmp0 = out
            .iter()
            .filter(|op| matches!(op, MachOp::CmpRI { a, imm: 0 } if *a == r0))
            .count();
        assert_eq!(cmp0, 1);
    }

    #[test]
    fn fuses_scratch_movrr_before_cmp_jcc_and_load_store_only_when_dead() {
        let ri = reg_info(Target::LinuxAArch64);
        let r0 = ri.args[0];
        let r1 = ri.args[1];
        let ops = vec![
            // Dead scratch after CmpRR + Jcc: fuses `MovRR s0, r0; CmpRR r1, s0` -> `CmpRR r1, r0`.
            MachOp::MovRR { dst: ri.s0, src: r0 },
            MachOp::CmpRR { a: r1, b: ri.s0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            // Dead scratch after Load/Store: fuses both.
            MachOp::MovRR { dst: ri.s0, src: r0 },
            MachOp::Load { dst: ri.s0, base: ri.s0, off: 8 },
            MachOp::MovRR { dst: ri.s1, src: r1 },
            MachOp::Store { src: ri.s1, base: r0, off: 16 },
            MachOp::MovRR { dst: ri.rets[0], src: ri.s0 },
            MachOp::Ret,
            // Live scratch on Jcc fallthrough must NOT fuse `MovRR s0, r1`.
            MachOp::Label(1),
            MachOp::MovRR { dst: ri.s0, src: r1 },
            MachOp::CmpRI { a: ri.s0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::MovRR { dst: ri.rets[0], src: ri.s0 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::MovRI { dst: ri.rets[0], imm: 1 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 3;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxAArch64);
        assert!(out.iter().any(|op| matches!(op, MachOp::CmpRR { a, b } if *a == r1 && *b == r0)));
        assert!(out.iter().any(|op| matches!(op, MachOp::Load { dst, base, off: 8 } if *dst == ri.s0 && *base == r0)));
        assert!(out.iter().any(|op| matches!(op, MachOp::Store { src, base, off: 16 } if *src == r1 && *base == r0)));
        // Live scratch at Label(1) preserved: CmpRI still tests s0 (or MovRR into s0 stays).
        assert!(out.iter().any(|op| matches!(op, MachOp::CmpRI { a, imm: 0 } if *a == ri.s0)));
    }

    #[test]
    fn elides_redundant_stack_slot_load_and_store_across_forward_branch() {
        let ri = reg_info(Target::LinuxX86_64);
        let r0 = ri.args[0];
        let r1 = ri.args[1];
        let ops = vec![
            MachOp::Store { src: r0, base: ri.sp, off: 8 },
            MachOp::CmpRI { a: r1, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            // Same slot already in r0 -> redundant Load and Store both elided.
            MachOp::Load { dst: r0, base: ri.sp, off: 8 },
            MachOp::Store { src: r0, base: ri.sp, off: 8 },
            MachOp::Ret,
            // Single-pred forward branch inherits `r0 == [sp+8]`: Load into r1 becomes MovRR r1, r0.
            MachOp::Label(1),
            MachOp::Load { dst: r1, base: ri.sp, off: 8 },
            MachOp::MovRR { dst: ri.rets[0], src: r1 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 2;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Load { base, off: 8, .. } if *base == ri.sp)).count(), 0);
        assert_eq!(out.iter().filter(|op| matches!(op, MachOp::Store { base, off: 8, .. } if *base == ri.sp)).count(), 1);
    }

    #[test]
    fn replaces_jmp_to_ret_or_trap_and_elides_dead_defs() {
        let ri = reg_info(Target::LinuxX86_64);
        let r0 = ri.args[0];
        let r1 = ri.args[1];
        let ops = vec![
            // Dead scratch write + overwritten register write are both elided.
            MachOp::MovRI { dst: ri.s0, imm: 123 },
            MachOp::MovRI { dst: r1, imm: 456 },
            MachOp::MovRI { dst: r1, imm: 789 },
            MachOp::CmpRI { a: r0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::MovRR { dst: ri.rets[0], src: r1 },
            MachOp::Jmp { label: 2 },
            MachOp::Label(1),
            MachOp::Jmp { label: 3 },
            MachOp::Label(2),
            MachOp::Ret,
            MachOp::Label(3),
            MachOp::Trap,
        ];
        let mut tables = Vec::new();
        let mut nl = 4;
        let out = run(&ops, &mut tables, &mut nl, &ri, Target::LinuxX86_64);
        assert!(!out.iter().any(|op| matches!(op, MachOp::MovRI { imm: 123 | 456, .. })));
        assert!(!out.iter().any(|op| matches!(op, MachOp::Jmp { .. })));
        assert!(out.iter().any(|op| matches!(op, MachOp::Ret)));
        assert!(out.iter().any(|op| matches!(op, MachOp::Trap)));
    }

    #[test]
    fn merge_tails_keeps_call_exc_check_adjacent() {
        let ri = reg_info(Target::LinuxX86_64);
        let ops = vec![
            MachOp::CallFunc { func: 1, safepoint: 0 },
            MachOp::CmpRI { a: ri.cret, imm: 19 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::MovRI { dst: ri.rets[0], imm: 42 },
            MachOp::Ret,
            MachOp::Label(2),
            MachOp::CallFunc { func: 2, safepoint: 0 },
            MachOp::CmpRI { a: ri.cret, imm: 19 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::MovRI { dst: ri.rets[0], imm: 42 },
            MachOp::Ret,
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 19 },
            MachOp::Ret,
        ];
        let mut tables = Vec::new();
        let mut nl = 3;
        let (out, _changed) = merge_tails(&ops, &tables, &mut nl, Target::LinuxX86_64);
        for (i, op) in out.iter().enumerate() {
            if matches!(op, MachOp::CallFunc { .. }) {
                assert!(
                    matches!(out.get(i + 1), Some(MachOp::CmpRI { imm: 19, .. })),
                    "call at {i} was split from its exception check: {:?}",
                    out.get(i + 1)
                );
            }
        }
        let _ = &mut tables;
    }

    #[test]
    fn merge_tails_allocates_fresh_label_past_call_exc_target() {
        let ri = reg_info(Target::LinuxX86_64);
        // Label(1) is targeted by a call exception check (CallFunc; CmpRI; Jcc Eq 1).
        // Merging a duplicate Ret tail with it must jump to a fresh label (>= 3), not Label(1).
        let ops = vec![
            MachOp::CallFunc { func: 0, safepoint: 0 },
            MachOp::CmpRI { a: ri.rets[0], imm: 19 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.rets[0], imm: 0x1_0000_0001 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::MovRI { dst: ri.rets[0], imm: 0x1_0000_0001 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let tables = Vec::new();
        let mut nl = 3;
        let (out, changed) = merge_tails(&ops, &tables, &mut nl, Target::LinuxX86_64);
        assert!(changed, "expected tail merge");
        assert!(nl > 3, "expected a fresh label to be allocated, got next_label={nl}");
        assert!(
            out.iter().any(|o| matches!(o, MachOp::Jmp { label } if *label >= 3)),
            "expected merged duplicate to jump to fresh label >= 3: {out:?}"
        );
        assert!(
            !out.iter().any(|o| matches!(o, MachOp::Jmp { label: 1 })),
            "merged tail must not alias call exc target label 1: {out:?}"
        );
    }

    #[test]
    fn merge_tails_preserves_resolver_tail() {
        let ri = reg_info(Target::LinuxX86_64);
        let ops = vec![
            MachOp::CallRt { sym: crate::mach::RtSym::ApplyMfa, safepoint: 0 },
            MachOp::CmpRI { a: ri.cret, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::FrameExit { frame: 136 },
            MachOp::TailJmpInd { reg: ri.cret },
            MachOp::CallRt { sym: crate::mach::RtSym::ApplyMfa, safepoint: 1 },
            MachOp::CmpRI { a: ri.cret, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 1 },
            MachOp::FrameExit { frame: 136 },
            MachOp::TailJmpInd { reg: ri.cret },
            MachOp::Label(1),
            MachOp::MovRI { dst: ri.cret, imm: 19 },
            MachOp::FrameExit { frame: 136 },
            MachOp::Ret,
        ];
        let tables = Vec::new();
        let mut nl = 2;
        let (out, changed) = merge_tails(&ops, &tables, &mut nl, Target::LinuxX86_64);
        assert!(!changed, "resolver tail must not be split or merged: {out:?}");
        for (i, op) in out.iter().enumerate() {
            if matches!(op, MachOp::CallRt { sym: crate::mach::RtSym::ApplyMfa, .. }) {
                assert!(matches!(out.get(i + 3), Some(MachOp::FrameExit { frame: 136 })));
                assert!(matches!(out.get(i + 4), Some(MachOp::TailJmpInd { .. })));
            }
        }
    }
}
