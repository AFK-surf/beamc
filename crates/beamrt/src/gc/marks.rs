//! Sparse native return safepoints. A mark belongs to a caller's SP (CFA),
//! so replacing the callee by a tail call cannot invalidate it. Both normal
//! and exceptional exits use the same ABI return slot, at CFA - 8.

use super::{frame_in_bounds, stack_map_for, with_code};
use crate::asm_ctx::beamrt_return_mark;
use crate::process::{Process, ProcessCtx, Y_YIELD};
use crate::work::reds_for_ns;

// Space marks by at least two thousand minimum-size caller frames. Leave
// headroom for a slice of ordinary growth before requiring a bounded walk.
const M: usize = 32 * 1024;
const D: usize = 256 * 1024;
const K: usize = 128;
const MIN_FRAME: usize = 16;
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
    // X registers. None of these words are roots until the result moves.
    pub(crate) results: [u64; 8],
    stack: Vec<Mark>,
    unwind_from: usize,
}

impl Marks {
    pub(crate) fn allocated_bytes(&self) -> usize {
        size_of::<Self>() + self.stack.capacity() * size_of::<Mark>()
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
pub(super) fn caller_sp(sp: usize, size: usize) -> usize {
    sp + size + if cfg!(target_arch = "x86_64") { 8 } else { 0 }
}

fn stub() -> usize {
    beamrt_return_mark as *const () as usize
}

#[inline]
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
    p.return_marks.as_ref().and_then(|m| m.stack.last()).map_or(p.stack_hi(), |m| m.cfa)
}

fn install(p: &mut Process, mark: Mark) {
    assert!(mark.cfa < boundary(p) && mark.pc != stub());
    let marks = p.return_marks.get_or_insert_with(Box::default);
    if marks.unwind_from == 0 {
        marks.unwind_from = p.ctx.saved_sp();
    }
    marks.stack.push(mark);
    // SAFETY: frame_in_bounds checked the entire frame, and the process
    // is exclusively owned by this scheduler, with its stack suspended.
    unsafe { *((mark.cfa - 8) as *mut usize) = stub() };
}

#[inline(always)]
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
fn resume_deep(p: &mut Process, sp: usize) {
    // Certified RET does not admit a suspension, and RtWritable compares
    // physical stack words. The descriptor fixes this before any process runs.
    if p.ctx.reds_left <= 0 || crate::certified::enabled() {
        return;
    }
    if let Some(marks) = &mut p.return_marks {
        // The scheduler uses the remaining credit as its starting budget.
        // Attribute work since the previous mark here, exactly once.
        let charge = marks.settle(sp);
        p.reductions = p.reductions.saturating_add(charge as u64);
        p.ctx.reds_left -= charge;
    }
    if boundary(p).saturating_sub(sp) >= M {
        mark_top(p, sp, M);
    }
    #[cfg(test)]
    check(p);
}

#[cold]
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

#[cfg(test)]
thread_local! { static MISSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

/// A helper can repeatedly suspend on a short-lived frame above a growing
/// stack. Never discard its mark across a large gap: advance towards the
/// caller by at most K frames, stopping at the next short gap or Rust entry.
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
pub(crate) unsafe extern "C" fn hit(ctx: *mut ProcessCtx) -> bool {
    let p = unsafe { crate::process::from_ctx(ctx) };
    settle_return::<D, K>(p)
}

fn settle_return<const LIMIT: usize, const STEPS: usize>(p: &mut Process) -> bool {
    let marks = p.return_marks.as_mut().unwrap();
    let mark = marks.stack.pop().expect("return mark");
    p.ctx.reds_left -= marks.settle(mark.cfa);
    assert_eq!(mark.cfa, p.ctx.saved_sp());
    p.ctx.set_saved_pc(mark.pc);
    let lookups = advance::<LIMIT, STEPS>(p, mark, boundary(p));
    p.ctx.reds_left -= reds_for_ns(lookups as u64 * LOOKUP_NS);
    #[cfg(test)]
    check(p);
    if p.ctx.reds_left > 0 {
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
#[cfg(test)]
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

#[cfg(test)]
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

    // Descend twice by more than M. Each direct yield installs a mark on
    // resume. Exhaust the pinned budget before the innermost RET so that
    // its result and the outer mark must both survive the handoff.
    #[unsafe(naked)]
    unsafe extern "C" fn chain() {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!(
            "mov ecx, 4608",
            "2:", "sub rsp, 8",
            "cmp ecx, 2304", "je 3f", "test ecx, ecx", "jnz 4f",
            "3:", "mov [rsp], rcx", "mov rdi, r15", "call {yield_fn}",
            "mov rcx, [rsp]", "test ecx, ecx", "jnz 4f",
            "xor r14d, r14d", "xor eax, eax", "jmp 5f",
            "4:", "dec ecx", "call 2b", "inc rax",
            "5:", "add rsp, 8", "ret",
            yield_fn = sym crate::exports::beamrt_yield,
        );
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!(
            "mov x9, #4608",
            "2:", "stp x9, x30, [sp, #-16]!",
            "cmp x9, #2304", "b.eq 3f", "cbnz x9, 4f",
            "3:", "mov x0, x28", "bl {yield_fn}", "ldr x9, [sp]", "cbnz x9, 4f",
            "mov x27, #0", "mov x0, #0", "b 5f",
            "4:", "sub x9, x9, #1", "bl 2b", "add x0, x0, #1",
            "5:", "ldp x9, x30, [sp], #16", "ret",
            yield_fn = sym crate::exports::beamrt_yield,
        );
    }

    static GATE: std::sync::LazyLock<std::sync::Barrier> =
        std::sync::LazyLock::new(|| std::sync::Barrier::new(2));
    static FIRST: std::sync::OnceLock<std::thread::ThreadId> = std::sync::OnceLock::new();

    pub(crate) fn switched_out(p: &Process) {
        if !matches!(p.entry, crate::process::Entry::Compiled(pc) if pc == chain as *const () as usize) {
            return;
        }
        let here = std::thread::current().id();
        if p.yield_reason == Y_EXIT {
            assert_ne!(FIRST.get(), Some(&here));
            assert!(p.return_marks.as_ref().unwrap().stack.is_empty());
        } else if p.resume_fn() != 0 {
            assert_eq!(p.resume_fn(), crate::asm_ctx::resume_return as *const () as usize);
            assert_eq!(p.return_marks.as_ref().unwrap().stack.len(), 1);
            FIRST.set(here).unwrap();
            GATE.wait();
            GATE.wait();
        } else if p.return_marks.is_none() {
            register_frame(p.ctx.saved_pc());
            register_frame(unsafe { *((p.ctx.saved_sp() + 8) as *const usize) });
        }
    }

    pub(crate) fn handoff() {
        use crate::scheduler::*;
        start(Config { schedulers: 1, spin_ns: 0, ..Default::default() });
        let (cell, _) = make_process(crate::process::Entry::Compiled(chain as *const () as usize),
            &SpawnOpts::default(), None);
        let p = unsafe { cell.proc_mut() };
        let limit = p.stack_hi() - 96 * 1024;
        assert!(limit >= p.stack_lo());
        crate::exports::lower_stack_limit(p, limit);
        let exit = wait_exit_channel(p.pid()).unwrap();
        enqueue(cell.clone());
        GATE.wait();
        assert_eq!(spawn_and_wait(|_| {}, SpawnOpts::default()).term, Eterm::NORMAL);
        GATE.wait();
        assert_eq!(exit.recv().unwrap().term, Eterm::NORMAL);
        // Finalization has released both the stack and the save area.
        let p = unsafe { cell.proc_mut() };
        assert_eq!(p.ret_val, 4608);
        assert!(p.return_marks.is_none());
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
        p.ctx.reds_left = 7;
        for sp in (top..p.stack_hi()).step_by(16) {
            unsafe { *((sp + 8) as *mut usize) = PC };
        }
        for sp in (top..p.stack_hi()).step_by(16) {
            p.ctx.set_saved_sp(sp);
            on_resume(p);
            assert!(p.return_marks.is_none());
            assert_eq!(p.ctx.reds_left, 7);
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
        p.ctx.reds_left = 0;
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
        assert!(p.ctx.reds_left < 0);
        send_exit(peer.pid(), caller.pid(), Eterm::BADARG, false);
        assert!(!collect_at_suspend(p, true));
        assert!(p.gc_wanted());
        fetch_signals(p);
        assert_eq!(p.mbox.peek().unwrap().tuple_elems(), &[crate::atom!("EXIT"), peer.pid(), Eterm::BADARG]);
        p.ctx.reds_left = 1;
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
        p.ctx.reds_left = 1;
        on_resume(p);
        sp += 16;
        p.ctx.set_saved_sp(sp);
        assert!(settle_return::<{ 256 * 1024 }, 128>(p));
        p.ctx.reds_left = 32;
        on_resume(p);
        assert_eq!(p.ctx.reds_left, 32);
        sp += 16;
        p.ctx.set_saved_sp(sp);
        assert!(!settle_return::<{ 256 * 1024 }, 128>(p));
        assert_eq!(p.ctx.reds_left, 31);
        assert!(p.return_marks.as_ref().unwrap().stack.is_empty());
    }
}
