//! Bounded all-paths liveness of the flags and of a scratch register in a function's Mach ops,
//! for the fusions that drop or change a flag write (`a64_pairs`, `x64_setup`) or drop a scratch
//! register write (`a64_pairs` `tbz`). The emitter fuses only when the value is dead on every
//! path, and `verify_encoded` re-runs the same rule, so it rejects a fused step whose value is
//! live (fail-closed).
//!
//! From the successors of an op, every path is followed (fall-through, `Jmp` / `Jcc` targets,
//! the targets of a jump-table dispatch) until the value is written or the path leaves the
//! function. A read, an unknown label, a path past the last op, a table whose dispatch cannot be
//! found (`Flow::poisoned`), more than `BUDGET` visited ops, or (for a register) an op that may
//! read it, is "live". A register query is only answered for the target's scratch registers
//! (`s0` / `s1`); any other register is live.
//!
//! Written in the Aeneas subset and extracted with the `verify` slice: `verify_encoded` calls
//! `flags_dead_after` / `reg_dead_after` itself on every AArch64 fused pair
//! (`verify::a64::pair_dead_ok`).

use alloc::vec::Vec;

use crate::mach::{AluOp, JumpTable, MachOp, A64_REGS, X86_REGS};

/// Ops visited per query before giving up (live).
const BUDGET: usize = 64;

/// Path ends: the value is dead on it.
const END: usize = usize::MAX;
/// The value is (or may be) live.
const LIVE: usize = usize::MAX - 1;

/// Label positions and jump-table dispatches of one function.
pub(in crate::encode) struct Flow {
    /// `label_pos[l]`: index of `Label(l)` (`usize::MAX`: none).
    pub label_pos: Vec<usize>,
    /// Index of each dispatch `TailJmpInd` (after its `Label(table.dispatch)`), by table.
    pub dispatch_at: Vec<usize>,
    /// The target labels of each table.
    pub targets: Vec<Vec<u32>>,
    /// Some table's dispatch cannot be found (its label unbound, or the op after it not a
    /// `TailJmpInd`), or nothing is known (`empty`): every query answers live.
    pub poisoned: bool,
}

/// The label `op` binds (`usize::MAX`: none).
fn label_of(op: &MachOp) -> usize {
    match op {
        MachOp::Label(l) => *l as usize,
        _ => usize::MAX,
    }
}

/// Record that label `li` is at `k`, if it has a slot (kept out of the loop of
/// `label_positions`: Aeneas does not join a conditional write inside it).
fn bind_pos(pos: &mut [usize], li: usize, k: usize) {
    if li < pos.len() {
        pos[li] = k;
    }
}

/// The position of each label of `ops` (`num_labels` slots).
fn label_positions(ops: &[MachOp], num_labels: u32) -> Vec<usize> {
    let mut pos: Vec<usize> = Vec::with_capacity(num_labels as usize);
    pos.resize(num_labels as usize, usize::MAX);
    let mut k = 0;
    while k < ops.len() {
        bind_pos(&mut pos, label_of(&ops[k]), k);
        k += 1;
    }
    pos
}

impl Flow {
    pub fn new(ops: &[MachOp], num_labels: u32, tables: &[JumpTable]) -> Flow {
        let label_pos = label_positions(ops, num_labels);
        let mut dispatch_at: Vec<usize> = Vec::with_capacity(tables.len());
        let mut targets: Vec<Vec<u32>> = Vec::with_capacity(tables.len());
        let mut poisoned = false;
        let mut t = 0;
        while t < tables.len() {
            let d = tables[t].dispatch as usize;
            let at = if d < label_pos.len() && label_pos[d] != usize::MAX { label_pos[d] + 1 } else { usize::MAX };
            if at >= ops.len() || !matches!(ops[at], MachOp::TailJmpInd { .. }) {
                poisoned = true;
            }
            dispatch_at.push(at);
            targets.push(tables[t].targets.clone());
            t += 1;
        }
        Flow { label_pos, dispatch_at, targets, poisoned }
    }

    /// Tests only: `new` with as many label slots as the highest bound label needs (a
    /// `Label(u32::MAX)` stays unbound, i.e. live).
    #[cfg(test)]
    pub fn of_ops(ops: &[MachOp], tables: &[JumpTable]) -> Flow {
        let mut n: u32 = 0;
        for op in ops {
            if let MachOp::Label(l) = op {
                if *l != u32::MAX && *l >= n {
                    n = *l + 1;
                }
            }
        }
        Flow::new(ops, n, tables)
    }

    /// Nothing known yet: every query answers live.
    pub fn empty() -> Flow {
        Flow { label_pos: Vec::new(), dispatch_at: Vec::new(), targets: Vec::new(), poisoned: true }
    }
}

/// The table whose dispatch is the op at `k` (`usize::MAX`: none).
fn dispatch_table(flow: &Flow, k: usize) -> usize {
    let mut found = usize::MAX;
    let mut t = 0;
    while t < flow.dispatch_at.len() {
        if flow.dispatch_at[t] == k {
            found = t;
        }
        t += 1;
    }
    found
}

/// Queue label `l`'s position; `false` if it is not bound.
fn enqueue_label(flow: &Flow, l: u32, queue: &mut Vec<usize>) -> bool {
    let li = l as usize;
    if li < flow.label_pos.len() && flow.label_pos[li] != usize::MAX {
        queue.push(flow.label_pos[li]);
        true
    } else {
        false
    }
}

/// Queue every target of table `t`; `false` if one is not bound.
fn enqueue_table(flow: &Flow, t: usize, queue: &mut Vec<usize>) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < flow.targets[t].len() {
        if !enqueue_label(flow, flow.targets[t][j], queue) {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// `seen` contains `k`.
fn visited(seen: &[usize], k: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < seen.len() {
        if seen[j] == k {
            found = true;
        }
        j += 1;
    }
    found
}

/// How op `op` affects the Mach flags: 1 reads, 2 writes, 0 neither. `x86`: every ALU op and
/// nonzero shift writes them; AArch64: `adds` / `subs` (ALU Add / Sub) do, logical ops do not. A
/// call or stack-growth check clobbers them on both targets. Frame entry / exit counts as neither
/// (an x86 frame of pushes only, or an empty one, leaves them).
fn flags_effect(op: &MachOp, x86: bool) -> u8 {
    match op {
        MachOp::Jcc { .. } | MachOp::SetCC { .. } => 1,
        MachOp::CmpRR { .. } | MachOp::CmpRI { .. } | MachOp::FloatCmp { .. } | MachOp::MulOvf { .. } => 2,
        MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::CallInd { .. } | MachOp::GrowStack { .. } => 2,
        MachOp::AluRR { op, .. } | MachOp::AluRI { op, .. } => {
            if x86 {
                2
            } else {
                match op {
                    AluOp::Add | AluOp::Sub => 2,
                    _ => 0,
                }
            }
        }
        MachOp::Shift { amt, .. } => {
            if x86 && (*amt & 63) != 0 {
                2
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// `op` may read register `r` (conservative: unknown ops read every register).
fn reads_reg(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::Label(_)
        | MachOp::Jmp { .. }
        | MachOp::Jcc { .. }
        | MachOp::MovRI { .. }
        | MachOp::LeaSym { .. }
        | MachOp::PrimDesc { .. }
        | MachOp::SetCC { .. }
        | MachOp::FrameExit { .. }
        | MachOp::Trap
        | MachOp::CallFunc { .. }
        | MachOp::CallRt { .. }
        | MachOp::GrowStack { .. }
        | MachOp::Ret
        | MachOp::TailJmpFunc { .. } => false,
        MachOp::MovRR { src, .. }
        | MachOp::FloatSqrt { src, .. }
        | MachOp::FloatNeg { src, .. }
        | MachOp::IntToFloat { src, .. }
        | MachOp::FloatToInt { src, .. } => *src == r,
        MachOp::Load { base, .. } | MachOp::Lea { base, .. } => *base == r,
        MachOp::Store { src, base, .. } => {
            if *src == r {
                true
            } else {
                *base == r
            }
        }
        MachOp::AluRR { dst, src, .. } | MachOp::MulOvf { dst, src } => {
            if *dst == r {
                true
            } else {
                *src == r
            }
        }
        MachOp::AluRI { dst, .. } | MachOp::Shift { dst, .. } | MachOp::Bswap { dst, .. } | MachOp::RorRI { dst, .. } => {
            *dst == r
        }
        MachOp::CmpRR { a, b } | MachOp::FloatCmp { a, b } => {
            if *a == r {
                true
            } else {
                *b == r
            }
        }
        MachOp::CmpRI { a, .. } => *a == r,
        MachOp::LoadIdx { base, index, .. } => {
            if *base == r {
                true
            } else {
                *index == r
            }
        }
        MachOp::FloatBin { lhs, rhs, .. } => {
            if *lhs == r {
                true
            } else {
                *rhs == r
            }
        }
        MachOp::CallInd { reg, .. } => *reg == r,
        // A jump-table dispatch reads registers its operand does not name: a dense table its index
        // in `s0` (the operand `s1` is the table base it overwrites), a search table its key in
        // `s1`. An indirect tail call reads its target. Either way: every register.
        _ => true,
    }
}

/// `op` writes register `r` without reading it: a plain definition, or a call (the scratch
/// registers are caller-saved and every call clobbers them).
fn writes_reg(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::MovRI { dst, .. } | MachOp::PrimDesc { dst, .. } | MachOp::SetCC { dst, .. } | MachOp::LeaSym { dst, .. } => {
            *dst == r
        }
        MachOp::MovRR { dst, .. } | MachOp::Load { dst, .. } | MachOp::Lea { dst, .. } => *dst == r,
        MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::GrowStack { .. } => true,
        MachOp::CallInd { reg, .. } => *reg != r,
        _ => false,
    }
}

/// One op of the search at `k` (`reg`: the register queried; `u8::MAX`: the flags). Returns the
/// next position on the path, `END` or `LIVE`; queues branch targets.
fn visit(ops: &[MachOp], flow: &Flow, x86: bool, reg: u8, k: usize, queue: &mut Vec<usize>) -> usize {
    let op = &ops[k];
    let is_flags = reg == u8::MAX;
    if is_flags {
        let fx = flags_effect(op, x86);
        if fx == 1 {
            return LIVE;
        }
        if fx == 2 {
            return END;
        }
    } else {
        if reads_reg(op, reg) {
            return LIVE;
        }
        if writes_reg(op, reg) {
            return END;
        }
    }
    match op {
        MachOp::Ret | MachOp::Trap | MachOp::TailJmpFunc { .. } => END,
        MachOp::TailJmpInd { .. } => {
            // Not a dispatch of a table (`Flow::new` found every dispatch, or poisoned the
            // flow): an indirect tail call, which leaves the function.
            let t = dispatch_table(flow, k);
            if t == usize::MAX || enqueue_table(flow, t, queue) {
                END
            } else {
                LIVE
            }
        }
        MachOp::Jmp { label } => {
            if enqueue_label(flow, *label, queue) {
                END
            } else {
                LIVE
            }
        }
        MachOp::Jcc { label, .. } => {
            if enqueue_label(flow, *label, queue) {
                k + 1
            } else {
                LIVE
            }
        }
        _ => k + 1,
    }
}

/// The search from the queued positions: `true` if every path ends with the value dead. A path
/// that runs past the last op is live.
fn search(ops: &[MachOp], flow: &Flow, x86: bool, reg: u8, queue: &mut Vec<usize>) -> bool {
    let mut seen: Vec<usize> = Vec::new();
    let mut qi = 0;
    let mut k = END;
    let mut live = flow.poisoned;
    while !live && (k != END || qi < queue.len()) {
        if k == END {
            k = queue[qi];
            qi += 1;
        }
        if k >= ops.len() {
            live = true;
        } else if visited(&seen, k) {
            k = END;
        } else if seen.len() >= BUDGET {
            live = true;
        } else {
            seen.push(k);
            let next = visit(ops, flow, x86, reg, k, queue);
            if next == LIVE {
                live = true;
            } else {
                k = next;
            }
        }
    }
    !live
}

/// Queue the successors of op `k` (a `Jcc`: fall-through and target; otherwise fall-through).
fn successors(ops: &[MachOp], flow: &Flow, k: usize, queue: &mut Vec<usize>) -> bool {
    match &ops[k] {
        MachOp::Jcc { label, .. } => {
            queue.push(k + 1);
            enqueue_label(flow, *label, queue)
        }
        _ => {
            queue.push(k + 1);
            true
        }
    }
}

/// The flags are dead after op `k` (its successors) on every path.
pub(in crate::encode) fn flags_dead_after(ops: &[MachOp], flow: &Flow, x86: bool, k: usize) -> bool {
    let mut queue: Vec<usize> = Vec::new();
    if k >= ops.len() || !successors(ops, flow, k, &mut queue) {
        return false;
    }
    search(ops, flow, x86, u8::MAX, &mut queue)
}

/// The flags are dead from position `k` on every path.
pub(in crate::encode) fn flags_dead_from(ops: &[MachOp], flow: &Flow, x86: bool, k: usize) -> bool {
    let mut queue: Vec<usize> = Vec::new();
    queue.push(k);
    search(ops, flow, x86, u8::MAX, &mut queue)
}

/// `reg` is a scratch register (`s0` / `s1`) of the target (`x86`: x86-64, else AArch64): the
/// only registers whose write a fusion may drop.
fn is_scratch(x86: bool, reg: u8) -> bool {
    if x86 {
        reg == X86_REGS.s0 || reg == X86_REGS.s1
    } else {
        reg == A64_REGS.s0 || reg == A64_REGS.s1
    }
}

/// Register `reg`, a scratch register of the target, is dead from position `k` on every path.
pub(in crate::encode) fn reg_dead_from(ops: &[MachOp], flow: &Flow, x86: bool, reg: u8, k: usize) -> bool {
    let mut queue: Vec<usize> = Vec::new();
    if !is_scratch(x86, reg) {
        return false;
    }
    queue.push(k);
    search(ops, flow, x86, reg, &mut queue)
}

/// Register `reg`, a scratch register of the target, is dead after op `k` (its successors) on
/// every path.
pub(in crate::encode) fn reg_dead_after(ops: &[MachOp], flow: &Flow, x86: bool, reg: u8, k: usize) -> bool {
    let mut queue: Vec<usize> = Vec::new();
    if !is_scratch(x86, reg) || k >= ops.len() || !successors(ops, flow, k, &mut queue) {
        return false;
    }
    search(ops, flow, x86, reg, &mut queue)
}
