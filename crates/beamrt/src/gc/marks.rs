//! Sparse return safepoints. A mark belongs to a caller's SP (CFA),
//! so replacing the callee by a tail call cannot invalidate it. Both normal
//! and exceptional exits use the same slot: CFA - 8 on native stacks,
//! or the continuation index in a Wasm frame header.

#[cfg(target_arch = "wasm32")]
mod wasm;
#[cfg(target_arch = "wasm32")]
pub(crate) use wasm::on_resume;

#[cfg(not(target_arch = "wasm32"))]
use super::{frame_in_bounds, stack_map_for, with_code};
#[cfg(not(target_arch = "wasm32"))]
use crate::asm_ctx::beamrt_return_mark;
use crate::process::{Process, ProcessCtx, Y_YIELD};
use crate::work::reds_for_ns;

// Space marks by at least two thousand minimum-size caller frames. Leave
// headroom for a slice of ordinary growth before requiring a bounded walk.
const M: usize = 32 * 1024;
const D: usize = 256 * 1024;
const K: usize = 128;
const MIN_FRAME: usize = if cfg!(target_arch = "wasm32") { 8 } else { 16 };
// Worst cold unwind in the calibration runs was 47.47 ns per 32-byte
// list-building frame, rounded up per minimum (16-byte) frame.
const RETURN_NS: u64 = 24;
const LOOKUP_NS: u64 = 32;

#[derive(Clone, Copy)]
struct Mark {
    cfa: usize,
    pc: usize,
}

#[repr(C)]
#[derive(Default)]
pub(crate) struct Marks {
    // At offset zero for the assembly stub. Excess results already occupy
    // X registers. Only Wasm has root descriptors for suspended results.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) results: [u64; 8],
    #[cfg(target_arch = "wasm32")]
    pub(crate) results: Vec<u64>,
    #[cfg(target_arch = "wasm32")]
    pub(crate) pending: Option<&'static beamc_wasm_abi::ReturnDesc>,
    stack: Vec<Mark>,
    unwind_from: usize,
}

impl Marks {
    pub(crate) fn allocated_bytes(&self) -> usize {
        let bytes = size_of::<Self>() + self.stack.capacity() * size_of::<Mark>();
        #[cfg(target_arch = "wasm32")]
        let bytes = bytes + self.results.capacity() * size_of::<u64>();
        bytes
    }

    // Charge only net upward movement. Any return hidden by intervening
    // growth is paired with a charged call. Never prepay unreturned frames.
    fn settle(&mut self, pos: usize) -> i64 {
        let previous = std::mem::replace(&mut self.unwind_from, pos);
        if previous == 0 || previous >= pos {
            return 0;
        }
        let frames = (pos - previous).div_ceil(MIN_FRAME);
        reds_for_ns(frames as u64 * RETURN_NS)
    }
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn caller_sp(sp: usize, size: usize) -> usize {
    sp + size + if cfg!(target_arch = "x86_64") { 8 } else { 0 }
}

#[cfg(not(target_arch = "wasm32"))]
fn stub() -> usize {
    beamrt_return_mark as *const () as usize
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn original_pc(p: &Process, cfa: usize, pc: usize) -> usize {
    if pc != stub() {
        return pc;
    }
    let stack = &p.return_marks.as_ref().expect("unregistered return mark").stack;
    let i = stack.binary_search_by_key(&std::cmp::Reverse(cfa), |m| std::cmp::Reverse(m.cfa))
        .expect("return mark CFA");
    stack[i].pc
}

#[inline]
fn boundary(p: &Process) -> usize {
    #[cfg(target_arch = "wasm32")]
    let end = usize::MAX;
    #[cfg(not(target_arch = "wasm32"))]
    let end = p.stack_hi();
    p.return_marks.as_ref().and_then(|m| m.stack.last()).map_or(end, |m| m.cfa)
}

fn account(p: &mut Process, sp: usize) {
    if let Some(marks) = &mut p.return_marks {
        // The scheduler uses the remaining credit as its starting budget.
        // Attribute work since the previous mark here, exactly once.
        let charge = marks.settle(sp);
        p.reductions = p.reductions.saturating_add(charge as u64);
        p.ctx.reds_left.set(p.ctx.reds_left.get().saturating_sub(charge));
    }
}

fn register(p: &mut Process, mark: Mark, pos: usize) {
    assert!(mark.cfa < boundary(p));
    let marks = p.return_marks.get_or_insert_with(Box::default);
    if marks.unwind_from == 0 {
        marks.unwind_from = pos;
    }
    marks.stack.push(mark);
}

#[cfg(not(target_arch = "wasm32"))]
fn install(p: &mut Process, mark: Mark) {
    assert_ne!(mark.pc, stub());
    register(p, mark, p.ctx.saved_sp());
    // SAFETY: frame_in_bounds checked the entire frame, and the process
    // is exclusively owned by this scheduler, with its stack suspended.
    unsafe { *((mark.cfa - 8) as *mut usize) = stub() };
}

#[inline(always)]
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn on_resume(p: &mut Process) {
    // Zero means no stack anchor yet. A live mark is at least M bytes
    // below the stack bottom. Keep the last settlement point through
    // shallow turns, charging any net return on the next deep resume.
    let sp = p.ctx.saved_sp();
    // MIN_STACK_LO exceeds M on every native target.
    if sp.wrapping_sub(1) >= p.stack_hi() - M {
        return;
    }
    resume_deep(p, sp);
}

#[cold]
#[inline(never)]
#[cfg(not(target_arch = "wasm32"))]
fn resume_deep(p: &mut Process, sp: usize) {
    // Certified RET does not admit a suspension, and RtWritable compares
    // physical stack words. The descriptor fixes this before any process runs.
    if p.ctx.reds_left.get() <= 0 || crate::certified::enabled() {
        return;
    }
    account(p, sp);
    if boundary(p).saturating_sub(sp) >= M {
        mark_top(p, sp, M);
    }
    #[cfg(test)]
    check(p);
}

#[cold]
#[cfg(not(target_arch = "wasm32"))]
fn mark_top(p: &mut Process, sp: usize, min: usize) {
    with_code(|generation, mods| {
        let Some(frame) = stack_map_for(generation, mods, p.ctx.saved_pc()) else {
            // A Rust entry or a process which hasn't entered compiled code.
            let compiled = super::module_index(mods, p.ctx.saved_pc()).is_some();
            #[cfg(test)]
            if compiled {
                MISSED.with(|n| n.set(n.get() + 1));
            }
            debug_assert!(!compiled, "compiled suspend PC without StackMap");
            return;
        };
        if !frame_in_bounds(sp, frame.frame_size(), p.stack_lo(), p.stack_hi()) {
            return;
        }
        let cfa = caller_sp(sp, frame.frame_size());
        if boundary(p).saturating_sub(cfa) < min {
            return;
        }
        let pc = unsafe { *((cfa - 8) as *const usize) };
        if stack_map_for(generation, mods, pc).is_some() {
            install(p, Mark { cfa, pc });
        }
    });
}

#[cfg(all(test, not(target_arch = "wasm32")))]
thread_local! { static MISSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

/// A helper can repeatedly suspend on a short-lived frame above a growing
/// stack. Never discard its mark across a large gap: advance towards the
/// caller by at most K frames, stopping at the next short gap or Rust entry.
#[cfg(not(target_arch = "wasm32"))]
fn advance<const LIMIT: usize, const STEPS: usize>(p: &mut Process, mark: Mark, end: usize) -> usize {
    if end - mark.cfa <= LIMIT {
        return 0;
    }
    with_code(|generation, mods| {
        let mut cursor = mark;
        for walked in 1..=STEPS {
            let frame = stack_map_for(generation, mods, cursor.pc).expect("marked caller");
            assert!(frame_in_bounds(cursor.cfa, frame.frame_size(), p.stack_lo(), p.stack_hi()));
            let cfa = caller_sp(cursor.cfa, frame.frame_size());
            assert!(cfa <= end);
            if end - cfa <= LIMIT {
                return walked;
            }
            let pc = unsafe { *((cfa - 8) as *const usize) };
            if stack_map_for(generation, mods, pc).is_none() {
                return walked;
            }
            cursor = Mark { cfa, pc };
        }
        install(p, cursor);
        STEPS
    })
}

/// Called on the scheduler stack with all live registers already saved.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) unsafe extern "C" fn hit(ctx: *mut ProcessCtx) -> bool {
    let p = unsafe { crate::process::from_ctx(ctx) };
    settle_return::<D, K>(p)
}

#[cfg(not(target_arch = "wasm32"))]
fn settle_return<const LIMIT: usize, const STEPS: usize>(p: &mut Process) -> bool {
    let marks = p.return_marks.as_mut().unwrap();
    let mark = marks.stack.pop().expect("return mark");
    p.ctx.reds_left.set(p.ctx.reds_left.get().saturating_sub(marks.settle(mark.cfa)));
    assert_eq!(mark.cfa, p.ctx.saved_sp());
    p.ctx.set_saved_pc(mark.pc);
    let lookups = advance::<LIMIT, STEPS>(p, mark, boundary(p));
    p.ctx.reds_left.set(p.ctx.reds_left.get().saturating_sub(reds_for_ns(lookups as u64 * LOOKUP_NS)));
    #[cfg(test)]
    check(p);
    if p.ctx.reds_left.get() > 0 {
        return false;
    }
    // The caller's map describes a call, not the unconsumed ABI results.
    // Nonzero resume_fn makes collect_at_suspend defer all moving GC.
    p.set_resume_fn(crate::asm_ctx::resume_return as *const () as usize);
    p.yield_reason = Y_YIELD;
    true
}

// Check both physical slots and the logical chain. Include the bounded
// K-frame walk when it ends at a short unmarked suffix of length <= D.
#[cfg(all(test, not(target_arch = "wasm32")))]
fn check(p: &Process) {
    let Some(marks) = &p.return_marks else { return };
    let mut previous = p.stack_hi();
    for m in &marks.stack {
        assert!(m.cfa < previous && m.cfa > p.stack_lo());
        assert_eq!(unsafe { *((m.cfa - 8) as *const usize) }, stub());
        assert_eq!(original_pc(p, m.cfa, stub()), m.pc);
        previous = m.cfa;
    }
    let limit = D / MIN_FRAME + K + beamc_core::abi::CONTEXT_REDS as usize + 1;
    let mut count = 0;
    let mut sp = p.ctx.saved_sp();
    let mut it = marks.stack.iter().rev().peekable();
    super::walk_frame_views(p, |frame, pos, _| {
        count += 1;
        let cfa = caller_sp(pos, frame.frame_size());
        assert!(count <= limit);
        assert!(cfa - sp <= limit * (u16::MAX as usize + 8));
        if it.peek().is_some_and(|m| m.cfa == cfa) {
            it.next();
            count = 0;
            sp = cfa;
        }
    });
    assert!(it.next().is_none());
}

#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) mod tests {
    use super::*;
    use crate::asm_ctx::{beamrt_ctx_switch_in, init_stack};
    use crate::gc::{capture_trace, collect_at_suspend, register_code_module, CodeModule};
    use crate::heap;
    use crate::process::Y_EXIT;
    use crate::scheduler::{fetch_signals, send_exit, TestProcGuard};
    use crate::term::Eterm;
    use beamc_core::abi::{self, StackMapEntry};

    // Two real frames. The inner one yields, then tail-jumps to a leaf
    // returning a heap pointer, raw float bits and several integers.
    #[unsafe(naked)]
    unsafe extern "C" fn entry() {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!(
            "sub rsp, 8", "call 2f",
            "mov [r15 + {x} + 8], rdx", "mov [r15 + {x} + 16], rcx",
            "mov [r15 + {x} + 24], rsi", "mov [r15 + {x} + 32], rdi",
            "mov [r15 + {x} + 40], r8",
            "add rsp, 8", "ret",
            "2:", "sub rsp, 8", "call {yield_fn}", "add rsp, 8", "jmp 3f",
            "3:", "mov rax, [r15 + {x}]", "mov rdx, 0x4004000000000000",
            "mov ecx, 3", "mov esi, 4", "mov edi, 5", "mov r8d, 6", "ret",
            x = const abi::CTX_OFF_X_REGS,
            yield_fn = sym crate::exports::beamrt_yield,
        );
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!(
            "sub sp, sp, #16", "str x30, [sp, #8]", "bl 2f",
            "add x9, x28, #{x}",
            "stp x1, x2, [x9, #8]", "stp x3, x4, [x9, #24]",
            "stp x5, x6, [x9, #40]", "str x7, [x9, #56]",
            "ldr x30, [sp, #8]", "add sp, sp, #16", "ret",
            "2:", "sub sp, sp, #16", "str x30, [sp, #8]", "bl {yield_fn}",
            "ldr x30, [sp, #8]", "add sp, sp, #16", "b 3f",
            "3:", "ldr x0, [x28, #{x}]", "mov x1, #0x4004000000000000",
            "mov x2, #3", "mov x3, #4", "mov x4, #5", "mov x5, #6",
            "mov x6, #7", "mov x7, #8", "ret",
            x = const abi::CTX_OFF_X_REGS,
            yield_fn = sym crate::exports::beamrt_yield,
        );
    }

    fn register_frame(pc: usize) {
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: pc,
            len: 1,
            stack_maps: vec![StackMapEntry {
                pc_offset: 0,
                frame_size: if cfg!(target_arch = "x86_64") { 8 } else { 16 },
                roots: vec![],
            }],
            pcln: vec![],
        });
    }

    pub(crate) fn certified_chain() {
        const PC: usize = 0x7d00_0030_0000;
        register_frame(PC);
        let caller = TestProcGuard::register(997_856);
        let p = unsafe { caller.cell.proc_mut() };
        let top = p.stack_hi() - 48 * 1024;
        assert!(top >= p.stack_lo());
        crate::exports::lower_stack_limit(p, top);
        p.ctx.set_saved_pc(PC);
        p.ctx.reds_left.set(7);
        for sp in (top..p.stack_hi()).step_by(16) {
            unsafe { *((sp + 8) as *mut usize) = PC };
        }
        for sp in (top..p.stack_hi()).step_by(16) {
            p.ctx.set_saved_sp(sp);
            on_resume(p);
            assert!(p.return_marks.is_none());
            assert_eq!(p.ctx.reds_left.get(), 7);
            assert_eq!(unsafe { *((sp + 8) as *const usize) }, PC);
        }
        p.ctx.set_saved_sp(0);
    }

    #[test]
    fn marked_tail_return_preserves_abi_exception_and_exit() {
        let caller = TestProcGuard::register(997_853);
        let peer = TestProcGuard::register(997_854);
        let p = unsafe { caller.cell.proc_mut() };
        p.trap_exit = true;
        p.started = true;
        // Direct beamrt_yield preserves the pinned reduction register.
        p.ctx.reds_left.set(0);
        let result = heap::make_tuple(p, &[Eterm::small(1)]);
        p.ctx.x_regs[0] = result.0;
        let reason = heap::make_tuple(p, &[Eterm::small(42)]);
        let trace = heap::make_cons(p, reason, Eterm::NIL);
        p.ctx.exc_class = abi::EXC_ERROR;
        p.ctx.exc_reason = reason.0;
        p.ctx.exc_trace = trace.0;
        let sp = unsafe { init_stack(p.stack.as_ref().unwrap(), &mut p.ctx, entry as *const () as usize) };
        p.set_switch_sp(sp);
        unsafe { beamrt_ctx_switch_in(&mut p.ctx) };
        assert_eq!(p.yield_reason, Y_YIELD);
        let sp = p.ctx.saved_sp();
        let pc = unsafe { *((sp + 8) as *const usize) };
        register_frame(p.ctx.saved_pc());
        register_frame(pc);
        let before = capture_trace(p, 8);
        assert_eq!(before[1], pc);
        MISSED.with(|n| n.set(0));
        mark_top(p, sp, 1);
        mark_top(p, sp, 1);
        assert_eq!(p.return_marks.as_ref().unwrap().stack.len(), 1);
        assert_eq!(capture_trace(p, 8), before);
        unsafe { beamrt_ctx_switch_in(&mut p.ctx) };
        assert_eq!(p.yield_reason, Y_YIELD);
        assert_eq!(p.ctx.saved_pc(), pc);
        assert_eq!(p.ctx.saved_sp(), sp + 16);
        assert_ne!(p.resume_fn(), 0);
        assert!(p.ctx.reds_left.get() < 0);
        send_exit(peer.pid(), caller.pid(), Eterm::BADARG, false);
        assert!(!collect_at_suspend(p, true));
        assert!(p.gc_wanted());
        fetch_signals(p);
        assert_eq!(p.mbox.peek().unwrap().tuple_elems(), &[crate::atom!("EXIT"), peer.pid(), Eterm::BADARG]);
        p.ctx.reds_left.set(1);
        mark_top(p, sp + 16, 1);
        MISSED.with(|n| assert_eq!(n.get(), 0));
        unsafe { beamrt_ctx_switch_in(&mut p.ctx) };
        assert_eq!(p.yield_reason, Y_EXIT);
        assert_eq!(p.resume_fn(), 0);
        assert_eq!(p.ret_val, result.0);
        assert_eq!(p.ctx.x_regs[1], 2.5_f64.to_bits());
        let count = if cfg!(target_arch = "x86_64") { 6 } else { 8 };
        for (i, &word) in p.ctx.x_regs[..count].iter().enumerate().skip(2) {
            assert_eq!(word, i as u64 + 1);
        }
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(Eterm(p.ctx.exc_reason).tuple_elems(), &[Eterm::small(42)]);
        assert_eq!(Eterm(p.ctx.exc_trace).head().0, p.ctx.exc_reason);
    }

    // Model a(N) -> b(), 1 + a(N-1), where b yields immediately
    // before returning (or tail-calls a leaf). Just marking b at each
    // dispatch would leave the entire stack unmarked at the base case.
    fn growing_chain<const STEPS: usize>(tail: bool) {
        let caller = TestProcGuard::register(997_855);
        let p = unsafe { caller.cell.proc_mut() };
        const PC: usize = 0x7d00_0020_0000;
        register_frame(PC);
        p.ctx.set_saved_pc(PC);
        let mut sp = p.stack_hi() - 16;
        unsafe { *((sp + 8) as *mut usize) = 0 };
        for _ in 0..80 {
            sp -= 16;
            unsafe { *((sp + 8) as *mut usize) = PC };
            // Dispatch at b's suspension.
            let b = sp - 16;
            p.ctx.set_saved_sp(b);
            unsafe { *((b + 8) as *mut usize) = PC };
            mark_top(p, b, 1);
            let trace = capture_trace(p, 128);
            if tail {
                // Reuse the same CFA for a larger callee.
                p.ctx.set_saved_sp(b - 16);
                assert_eq!(unsafe { *((sp - 8) as *const usize) }, stub());
            }
            p.ctx.set_saved_sp(sp);
            let mark = p.return_marks.as_mut().unwrap().stack.pop().unwrap();
            assert_eq!(mark.cfa, sp);
            advance::<17, STEPS>(p, mark, boundary(p));
            assert_eq!(capture_trace(p, 128), trace[1..]);
            check(p);
            let mut cfa = p.stack_hi();
            for m in &p.return_marks.as_ref().unwrap().stack {
                assert!(cfa - m.cfa <= (STEPS + 2) * 16);
                cfa = m.cfa;
            }
            assert!(cfa - sp <= (STEPS + 2) * 16);
        }
    }

    #[test]
    fn repeated_helper_yields_cannot_consume_all_marks() {
        for tail in [false, true] {
            growing_chain::<1>(tail);
            growing_chain::<2>(tail);
        }
    }

    #[test]
    fn repeated_helper_returns_charge_only_net_progress() {
        for depth in [32_784, 262_144, 1_048_576] {
            let pos = 2_097_152 - depth;
            let mut marks = Marks::default();
            let mut total = 0;
            for _ in 0..10_000 {
                total += marks.settle(pos - 16);
                total += marks.settle(pos);
            }
            assert_eq!(total, 10_000 * reds_for_ns(RETURN_NS));
        }
    }

    #[test]
    fn resuming_between_thresholds_does_not_prepay_the_gap() {
        let caller = TestProcGuard::register(997_856);
        let p = unsafe { caller.cell.proc_mut() };
        const PC: usize = 0x7d00_0030_0000;
        register_frame(PC);
        p.ctx.set_saved_pc(PC);
        let mut sp = p.stack_hi() - 48 * 1024;
        for slot in (sp + 8..p.stack_hi()).step_by(16) {
            unsafe { *(slot as *mut usize) = if slot == p.stack_hi() - 8 { 0 } else { PC } };
        }
        p.ctx.set_saved_sp(sp);
        // A refill to zero still owes a turn. Neither settlement nor a
        // new mark may occur until the first positive refill.
        let quantum = beamc_core::abi::CONTEXT_REDS;
        p.ctx.reds_left.set(-2 * quantum);
        for left in [-quantum, 0] {
            assert_eq!(crate::scheduler::refill_reductions(p, quantum), left);
            assert!(p.return_marks.is_none());
        }
        p.ctx.reds_left.set(1);
        on_resume(p);
        sp += 16;
        p.ctx.set_saved_sp(sp);
        assert!(settle_return::<{ 256 * 1024 }, 128>(p));
        p.ctx.reds_left.set(32);
        on_resume(p);
        assert_eq!(p.ctx.reds_left.get(), 32);
        sp += 16;
        p.ctx.set_saved_sp(sp);
        assert!(!settle_return::<{ 256 * 1024 }, 128>(p));
        assert_eq!(p.ctx.reds_left.get(), 31);
        assert!(p.return_marks.as_ref().unwrap().stack.is_empty());
    }
}
