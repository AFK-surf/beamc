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
//! read it, is "live". What an op does to a register comes from the Mach register table
//! [`crate::mach::reg_effect`], shared with the peephole's liveness checks. A register query is
//! only answered for the target's scratch registers
//! (`s0` / `s1`); any other register is live.
//!
//! Written in the Aeneas subset and extracted with the `verify` slice: `verify_encoded` calls
//! `flags_dead_after` / `reg_dead_after` itself on every AArch64 fused pair
//! (`verify::a64::pair_dead_ok`).

use alloc::vec::Vec;

use crate::mach::{reg_effect, AluOp, JumpTable, MachOp, RegEffect, A64_REGS, X86_REGS};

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

/// [`reg_effect`] with the x86-64 scratch registers.
fn reg_effect_x86(op: &MachOp, reg: u8) -> RegEffect {
    reg_effect(op, reg, X86_REGS.s0, X86_REGS.s1)
}

/// [`reg_effect`] with the AArch64 scratch registers.
fn reg_effect_a64(op: &MachOp, reg: u8) -> RegEffect {
    reg_effect(op, reg, A64_REGS.s0, A64_REGS.s1)
}

/// What `op` does to scratch register `reg` of the target (`x86`: x86-64, else AArch64), from the
/// Mach register table ([`crate::mach::reg_effect`], shared with the peephole's liveness checks):
/// `LIVE` if it may read it, `END` if it overwrites it unread, otherwise `k + 1` (the caller then
/// follows control flow).
fn reg_step(op: &MachOp, x86: bool, reg: u8, k: usize) -> usize {
    // Each target's constants are read in a function of its own: Aeneas cannot translate an
    // `if` whose branches read fields of `X86_REGS` / `A64_REGS` into one value (`Unreachable`).
    let e = if x86 { reg_effect_x86(op, reg) } else { reg_effect_a64(op, reg) };
    match e {
        RegEffect::Read | RegEffect::Opaque => LIVE,
        RegEffect::Write => END,
        RegEffect::Pass => k + 1,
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
        let fx = reg_step(op, x86, reg, k);
        if fx != k + 1 {
            return fx;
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
