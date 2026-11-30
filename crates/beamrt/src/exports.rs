//! C-ABI runtime helpers called by compiled BEAM code (`beamc_core::abi::SYM_*` plus a few
//! companions), the export table used by `apply`, the spawn BIFs and `beamrt_entry_main`.
//!
//! Conventions (see `asm_ctx` for the register/stack contract):
//! * First argument is always the `ProcessCtx*`; every helper runs its Rust body on the
//!   scheduler OS stack.
//! * A helper that fails returns `THE_NON_VALUE` with `ctx.exc_class`/`ctx.exc_reason`
//!   set; compiled code then calls `beamrt_raise(ctx, 0, 0)` to unwind (class 0 = rethrow
//!   the pending exception).
//! * Boxed function ABI (exports, closures, spawn entries):
//!   `extern "C" fn(*mut ProcessCtx) -> u64` with arguments in `x_regs[0..arity]`
//!   (closures: free variables follow in `x_regs[arity..]`).
//! * Catch frames: `ctx.catch_sp` points at `[handler_pc, previous_catch_sp, handler_sp]`.

use crate::asm_ctx::BLOCK;
use crate::bif::{self, Exc};
use crate::binary::{BsMatchState, BsSegment};
use crate::heap::{self, OwnedTerm};
use crate::process::{from_ctx, Process, ProcessCtx, Y_YIELD};
use crate::scheduler::{self, SpawnOpts};
use crate::term::{Eterm, FunEntry};
use crate::{atom, gc, map, record};
use beamc_core::abi;
use std::collections::HashMap;
use std::sync::RwLock;

const NON_VALUE: u64 = abi::TERM_THE_NON_VALUE;

#[inline]
fn fail(p: &mut Process, e: Exc) -> u64 {
    p.ctx.exc_class = e.class;
    p.ctx.exc_reason = e.reason.0;
    p.ctx.exc_trace = Eterm::NIL.0;
    NON_VALUE
}

#[inline]
fn ret(p: &mut Process, r: Result<Eterm, Exc>) -> u64 {
    match r {
        Ok(t) => t.0,
        Err(e) => fail(p, e),
    }
}

// ------------------------------------------------------------------------------------------
// Export table
// ------------------------------------------------------------------------------------------

type ExportTable = HashMap<(u32, u32, u32), usize>;
static EXPORTS: RwLock<Option<ExportTable>> = RwLock::new(None);

/// Registers a compiled export (boxed entry point) for `apply`/`spawn`.
pub fn register_export(m: Eterm, f: Eterm, arity: u32, code: usize) {
    EXPORTS
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .get_or_insert_with(HashMap::new)
        .insert((m.atom_id(), f.atom_id(), arity), code);
}

pub fn lookup_export(m: Eterm, f: Eterm, arity: u32) -> Option<usize> {
    if !m.is_atom() || !f.is_atom() {
        return None;
    }
    EXPORTS
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()?
        .get(&(m.atom_id(), f.atom_id(), arity))
        .copied()
}

#[no_mangle]
pub extern "C" fn beamrt_register_export(m: u64, f: u64, arity: u32, code: usize) {
    register_export(Eterm(m), Eterm(f), arity, code);
}

/// Registers the program's atom table (`names[i]` gets id `first_id + i`). Returns 0 on success.
///
/// # Safety
/// `names` must point to `n` NUL-terminated strings.
#[no_mangle]
pub unsafe extern "C" fn beamrt_register_atoms(
    names: *const *const core::ffi::c_char,
    n: usize,
    first_id: u32,
) -> i32 {
    let v: Vec<String> = (0..n)
        .map(|i| {
            core::ffi::CStr::from_ptr(*names.add(i))
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    let r: Vec<&str> = v.iter().map(|s| s.as_str()).collect();
    match atom::register_program_atoms(first_id, &r) {
        Ok(()) => 0,
        Err(_) => -1,
    }
}

/// BIF table index for `{M, F, Arity}` or -1.
#[no_mangle]
pub extern "C" fn beamrt_bif_lookup(m: u64, f: u64, arity: u32) -> i64 {
    bif::lookup(Eterm(m), Eterm(f), arity as usize)
        .map(|i| i as i64)
        .unwrap_or(-1)
}

// ------------------------------------------------------------------------------------------
// Scheduling: yield, GC, stack, exceptions
// ------------------------------------------------------------------------------------------

/// `beamrt_yield(ctx)`: ends the time slice (reductions exhausted). Compiled code reloads
/// `reds_left`/`heap_top` from `ctx` afterwards.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_yield(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        "mov rax, [rsp]",
        "mov [rdi + {spc}], rax",
        "lea rax, [rsp + 8]",
        "mov [rdi + {ssp}], rax",
        "mov qword ptr [rdi + {reason}], {y}",
        "jmp {out}",
        spc = const abi::CTX_OFF_SAVED_PC,
        ssp = const abi::CTX_OFF_SAVED_SP,
        reason = const crate::process::OFF_YIELD_REASON,
        y = const Y_YIELD,
        out = sym crate::asm_ctx::beamrt_ctx_switch_out,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_yield(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        "str x30, [x0, #{spc}]",
        "mov x9, sp",
        "str x9, [x0, #{ssp}]",
        "mov x9, #{y}",
        "str x9, [x0, #{reason}]",
        "b {out}",
        spc = const abi::CTX_OFF_SAVED_PC,
        ssp = const abi::CTX_OFF_SAVED_SP,
        reason = const crate::process::OFF_YIELD_REASON,
        y = const Y_YIELD,
        out = sym crate::asm_ctx::beamrt_ctx_switch_out,
    )
}

extern "C" fn gc_alloc_impl(ctx: *mut ProcessCtx, need: u64, live: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let need = need as usize;
    p.live_x = (live as usize).min(abi::CTX_X_REG_COUNT);
    if p.heap_free() < need || p.gc_wanted() || p.heap.minor_since_major >= p.heap.fullsweep_after {
        gc::collect(p, need, false);
    }
    p.live_x = abi::CTX_X_REG_COUNT;
    let top = p.ctx.heap_top;
    p.ctx.heap_top = unsafe { top.add(need) };
    top as u64
}
crate::gc_thunk!(
    /// `beamrt_gc_alloc(ctx, need_words, live_x) -> *mut u64`: runs a GC if needed and
    /// returns `need_words` of young heap (bumping `ctx.heap_top`). Roots: `x_regs[0..live_x]`
    /// and the stack maps from the call site.
    beamrt_gc_alloc => gc_alloc_impl; (ctx: *mut ProcessCtx, need: u64, live: u64)
);

/// Hard per-process stack ceiling kept below the reservation top.
const STACK_GUARD: usize = 16 * 1024;

extern "C" fn grow_stack_impl(ctx: *mut ProcessCtx, need: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let limit = p.ctx.stack_limit as usize;
    let used = (p.stack_hi & !15) - limit;
    let grow = (need as usize).max(used).next_multiple_of(16);
    let new_limit = limit.saturating_sub(grow);
    if new_limit < p.stack_lo + STACK_GUARD {
        fail(p, Exc::system_limit());
        return 0;
    }
    p.ctx.stack_limit = new_limit as *mut u64;
    new_limit as u64
}
crate::os_thunk!(
    /// `beamrt_grow_stack(ctx, need_bytes) -> new stack_limit` (O(1): the reservation is
    /// committed lazily). Returns 0 with `system_limit` pending when the reservation is exhausted.
    beamrt_grow_stack => grow_stack_impl; (ctx: *mut ProcessCtx, need: u64)
);

/// Records the exception and returns the catch frame to unwind to; never returns when the
/// exception is uncaught (the process exits).
extern "C" fn raise_impl(ctx: *mut ProcessCtx, class: u64, reason: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    if class != abi::EXC_NONE {
        p.ctx.exc_class = class;
        p.ctx.exc_reason = reason;
    }
    p.raw_trace = gc::capture_trace(p);
    p.ctx.exc_trace = Eterm::NIL.0;
    if !p.ctx.catch_sp.is_null() {
        return p.ctx.catch_sp as u64;
    }
    // Uncaught: build the exit reason and terminate. `die_now` leaves this frame without
    // unwinding it, so no heap-owning local may still be alive when it is called.
    let r = Eterm(p.ctx.exc_reason);
    let pcs = std::mem::take(&mut p.raw_trace);
    let exit = match p.ctx.exc_class {
        abi::EXC_EXIT => OwnedTerm::copy_of(r),
        abi::EXC_THROW => OwnedTerm::build(|f| {
            let v = heap::copy_term(r, f);
            let st = gc::build_stacktrace(f, &pcs);
            let nc = heap::make_tuple(f, &[crate::atom!("nocatch"), v]);
            heap::make_tuple(f, &[nc, st])
        }),
        _ => OwnedTerm::build(|f| {
            let v = heap::copy_term(r, f);
            let st = gc::build_stacktrace(f, &pcs);
            heap::make_tuple(f, &[v, st])
        }),
    };
    p.raw_trace = pcs;
    p.pending_exit = Some(exit);
    scheduler::die_now(p)
}

#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
/// `beamrt_raise(ctx, class, reason) -> !` (class 0 rethrows the pending exception).
/// Unwinds to the innermost catch frame `[handler_pc, prev_catch_sp, handler_sp]`.
pub unsafe extern "C" fn beamrt_raise(ctx: *mut ProcessCtx, class: u64, reason: u64) -> ! {
    core::arch::naked_asm!(
        "mov rax, [rsp]",
        "mov [rdi + {spc}], rax",
        "lea rax, [rsp + 8]",
        "mov [rdi + {ssp}], rax",
        "mov rbx, rdi",
        "mov rax, [rdi + {lo}]",
        "cmp rsp, rax",
        "jb 2f",
        "mov rax, [rdi + {hi}]",
        "cmp rsp, rax",
        "jae 2f",
        "mov rax, [rdi + {os_sp}]",
        "test rax, rax",
        "jz 2f",
        "mov rsp, rax",
        "2:",
        "and rsp, -16",
        "call {imp}",
        "mov rcx, [rax + 8]",
        "mov [rbx + {catch}], rcx",
        "mov rsp, [rax + 16]",
        "jmp qword ptr [rax]",
        spc = const abi::CTX_OFF_SAVED_PC,
        ssp = const abi::CTX_OFF_SAVED_SP,
        lo = const crate::process::OFF_STACK_LO,
        hi = const crate::process::OFF_STACK_HI,
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        catch = const abi::CTX_OFF_CATCH_SP,
        imp = sym raise_impl,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
/// `beamrt_raise(ctx, class, reason) -> !` (class 0 rethrows the pending exception).
/// Unwinds to the innermost catch frame `[handler_pc, prev_catch_sp, handler_sp]`.
pub unsafe extern "C" fn beamrt_raise(ctx: *mut ProcessCtx, class: u64, reason: u64) -> ! {
    core::arch::naked_asm!(
        "str x30, [x0, #{spc}]",
        "mov x9, sp",
        "str x9, [x0, #{ssp}]",
        "mov x19, x0",
        "ldr x9, [x0, #{lo}]",
        "mov x10, sp",
        "cmp x10, x9",
        "b.lo 2f",
        "ldr x9, [x0, #{hi}]",
        "cmp x10, x9",
        "b.hs 2f",
        "ldr x9, [x0, #{os_sp}]",
        "cbz x9, 2f",
        "and x9, x9, #0xfffffffffffffff0",
        "mov sp, x9",
        "2:",
        "mov x9, sp",
        "and x9, x9, #0xfffffffffffffff0",
        "mov sp, x9",
        "bl {imp}",
        "ldr x9, [x0, #8]",
        "str x9, [x19, #{catch}]",
        "ldr x9, [x0, #16]",
        "mov sp, x9",
        "ldr x9, [x0]",
        "br x9",
        spc = const abi::CTX_OFF_SAVED_PC,
        ssp = const abi::CTX_OFF_SAVED_SP,
        lo = const crate::process::OFF_STACK_LO,
        hi = const crate::process::OFF_STACK_HI,
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        catch = const abi::CTX_OFF_CATCH_SP,
        imp = sym raise_impl,
    )
}

extern "C" fn build_stacktrace_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    if Eterm(p.ctx.exc_trace).is_nil() && !p.raw_trace.is_empty() {
        let pcs = p.raw_trace.clone();
        let t = gc::build_stacktrace(p, &pcs);
        p.ctx.exc_trace = t.0;
    }
    p.ctx.exc_trace
}
crate::os_thunk!(
    /// Materializes the lazy stacktrace of the last exception (unfolding inlined frames).
    beamrt_build_stacktrace => build_stacktrace_impl; (ctx: *mut ProcessCtx)
);

// ------------------------------------------------------------------------------------------
// Arithmetic / comparison
// ------------------------------------------------------------------------------------------

macro_rules! arith_helper {
    ($sym:ident, $imp:ident, $f:path, $doc:literal) => {
        extern "C" fn $imp(ctx: *mut ProcessCtx, a: u64, b: u64) -> u64 {
            let p = unsafe { from_ctx(ctx) };
            let r = $f(p, Eterm(a), Eterm(b));
            ret(p, r)
        }
        crate::os_thunk!(#[doc = $doc] $sym => $imp; (ctx: *mut ProcessCtx, a: u64, b: u64));
    };
}
arith_helper!(
    beamrt_bif_add,
    add_impl,
    bif::add,
    "`A + B` (slow path: bignums, floats, overflow)."
);
arith_helper!(beamrt_bif_sub, sub_impl, bif::sub, "`A - B`.");
arith_helper!(beamrt_bif_mul, mul_impl, bif::mul, "`A * B`.");
arith_helper!(beamrt_bif_int_div, div_impl, bif::int_div, "`A div B`.");
arith_helper!(beamrt_bif_rem, rem_impl, bif::rem, "`A rem B`.");
arith_helper!(beamrt_bif_fdiv, fdiv_impl, bif::fdiv, "`A / B`.");

extern "C" fn cmp_impl(_ctx: *mut ProcessCtx, a: u64, b: u64) -> u64 {
    match crate::term::cmp(Eterm(a), Eterm(b)) {
        std::cmp::Ordering::Less => -1i64 as u64,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}
crate::os_thunk!(
    /// Total term order (`==` semantics for numbers): returns -1, 0 or 1.
    beamrt_bif_cmp => cmp_impl; (ctx: *mut ProcessCtx, a: u64, b: u64)
);

extern "C" fn eq_exact_impl(_ctx: *mut ProcessCtx, a: u64, b: u64) -> u64 {
    crate::term::eq_exact(Eterm(a), Eterm(b)) as u64
}
crate::os_thunk!(
    /// `A =:= B` for boxed terms: returns 1 or 0.
    beamrt_bif_eq_exact => eq_exact_impl; (ctx: *mut ProcessCtx, a: u64, b: u64)
);

// ------------------------------------------------------------------------------------------
// Generic BIF calls (with traps)
// ------------------------------------------------------------------------------------------

extern "C" fn call_bif_impl(ctx: *mut ProcessCtx, idx: u64, args: *const u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let n = bif::BIFS
        .get(idx as usize)
        .map(|b| b.arity as usize)
        .unwrap_or(0);
    let argv: Vec<Eterm> = (0..n).map(|i| Eterm(unsafe { *args.add(i) })).collect();
    match bif::call(p, idx as usize, &argv) {
        Ok(t) => t.0,
        Err(e) if e.is_trap() => {
            p.yield_reason = Y_YIELD;
            BLOCK
        }
        Err(e) => fail(p, e),
    }
}
crate::blocking_thunk!(
    /// `beamrt_call_bif(ctx, bif_index, args) -> result`; long BIFs trap (the process yields
    /// and the BIF continues in the next time slice).
    beamrt_call_bif => call_bif_impl; (ctx: *mut ProcessCtx, idx: u64, args: *const u64)
);

extern "C" fn bif_xregs_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let (idx, n) = p.pending_bif;
    let argv: Vec<Eterm> = (0..n).map(|i| p.x(i)).collect();
    match bif::call(p, idx, &argv) {
        Ok(t) => t.0,
        Err(e) if e.is_trap() => {
            p.yield_reason = Y_YIELD;
            BLOCK
        }
        Err(e) => fail(p, e),
    }
}
crate::blocking_thunk!(
    /// Boxed-ABI trampoline for BIFs reached through `apply` (arguments in x registers).
    beamrt_bif_xregs => bif_xregs_impl; (ctx: *mut ProcessCtx)
);

// ------------------------------------------------------------------------------------------
// apply / funs
// ------------------------------------------------------------------------------------------

fn undef(p: &mut Process, m: Eterm, f: Eterm, arity: usize) -> u64 {
    let _ = (m, f, arity);
    fail(p, Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)));
    0
}

/// Resolves `{M, F, Arity}` to a boxed entry point (0 + pending exception on failure).
extern "C" fn resolve_mfa_impl(ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let (m, f) = (Eterm(m), Eterm(f));
    if let Some(code) = lookup_export(m, f, arity as u32) {
        return code as u64;
    }
    if let Some(idx) = bif::lookup(m, f, arity as usize) {
        p.pending_bif = (idx, arity as usize);
        return beamrt_bif_xregs as *const () as u64;
    }
    if m == atom::atom("erlang") && f == atom::atom("apply") && (arity == 2 || arity == 3) {
        // apply/2,3 through apply: unpack and resolve recursively.
        let (tm, tf, targs) = if arity == 3 {
            (p.x(0), p.x(1), p.x(2))
        } else {
            (Eterm::NIL, p.x(0), p.x(1))
        };
        let Some(n) = targs
            .proper_list_len()
            .filter(|n| *n <= abi::CTX_X_REG_COUNT)
        else {
            fail(p, Exc::badarg());
            return 0;
        };
        for (i, a) in targs.list_iter().enumerate() {
            p.set_x(i, a);
        }
        if arity == 3 {
            return resolve_mfa_impl(ctx, tm.0, tf.0, n as u64);
        }
        return resolve_fun_impl(ctx, tf.0, n as u64);
    }
    undef(p, m, f, arity as usize)
}
crate::os_thunk!(
    /// Resolves `{M, F, A}` to a boxed entry (0 on `undef`).
    beamrt_resolve_mfa => resolve_mfa_impl; (ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64)
);

/// Resolves a fun applied to `arity` args (in `x_regs`) to a boxed entry; loads free vars.
extern "C" fn resolve_fun_impl(ctx: *mut ProcessCtx, fun: u64, arity: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let fun = Eterm(fun);
    if !fun.is_fun() {
        let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADFUN), fun]);
        fail(p, Exc::error(r));
        return 0;
    }
    if fun.subtag() == abi::HDR_EXPORT {
        let a = fun.word_term(2).small_value() as u64;
        if a != arity {
            return badarity(p, fun, arity);
        }
        return resolve_mfa_impl(ctx, fun.word(0), fun.word(1), arity);
    }
    let fe = unsafe { &*(fun.word(0) as *const FunEntry) };
    if fe.arity as u64 != arity {
        return badarity(p, fun, arity);
    }
    let nfree = fun.arity() - 1;
    if arity as usize + nfree > abi::CTX_X_REG_COUNT {
        fail(p, Exc::system_limit());
        return 0;
    }
    for i in 0..nfree {
        p.ctx.x_regs[arity as usize + i] = fun.word(1 + i);
    }
    fe.code as u64
}
fn badarity(p: &mut Process, fun: Eterm, arity: u64) -> u64 {
    let args: Vec<Eterm> = (0..arity as usize).map(|i| p.x(i)).collect();
    let l = heap::make_list(p, &args);
    let inner = heap::make_tuple(p, &[fun, l]);
    let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADARITY), inner]);
    fail(p, Exc::error(r));
    0
}
crate::os_thunk!(
    /// Resolves a fun call to a boxed entry (0 on `badfun`/`badarity`), loading free variables.
    beamrt_resolve_fun => resolve_fun_impl; (ctx: *mut ProcessCtx, fun: u64, arity: u64)
);

/// Generates `beamrt_apply_*`: resolve on the OS stack, then call the target on the
/// process stack and return its result (THE_NON_VALUE + pending exception on failure).
macro_rules! apply_helper {
    ($(#[$m:meta])* $name:ident => $resolve:ident; ($($arg:ident : $ty:ty),*)) => {
        $(#[$m])*
        #[cfg(target_arch = "x86_64")]
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name($($arg: $ty),*) -> u64 {
            core::arch::naked_asm!(
                "push rbx",
                "mov rbx, rdi",
                "call {resolve}",
                "test rax, rax",
                "jz 2f",
                "mov rdi, rbx",
                "pop rbx",
                "jmp rax",
                "2:",
                "mov rax, {nv}",
                "pop rbx",
                "ret",
                resolve = sym $resolve,
                nv = const abi::TERM_THE_NON_VALUE,
            )
        }
        $(#[$m])*
        #[cfg(target_arch = "aarch64")]
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name($($arg: $ty),*) -> u64 {
            core::arch::naked_asm!(
                "stp x19, x30, [sp, #-16]!",
                "mov x19, x0",
                "bl {resolve}",
                "cbz x0, 2f",
                "mov x9, x0",
                "mov x0, x19",
                "ldp x19, x30, [sp], #16",
                "br x9",
                "2:",
                "mov x0, #{nv}",
                "ldp x19, x30, [sp], #16",
                "ret",
                resolve = sym $resolve,
                nv = const abi::TERM_THE_NON_VALUE,
            )
        }
    };
}

apply_helper!(
    /// `beamrt_apply_mfa(ctx, M, F, Arity)`: calls `M:F/Arity` (arguments in `x_regs`) and
    /// returns its result. Tail-jumps into the target on the process stack.
    beamrt_apply_mfa => beamrt_resolve_mfa; (ctx: *mut ProcessCtx, m: u64, f: u64, arity: u64)
);
apply_helper!(
    /// `beamrt_apply_fun(ctx, Fun, Arity)`: calls a closure or external fun.
    beamrt_apply_fun => beamrt_resolve_fun; (ctx: *mut ProcessCtx, fun: u64, arity: u64)
);

extern "C" fn make_fun_impl(ctx: *mut ProcessCtx, entry: *const FunEntry, free: *const u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let n = unsafe { (*entry).num_free } as usize;
    let fv: Vec<Eterm> = (0..n).map(|i| Eterm(unsafe { *free.add(i) })).collect();
    heap::make_fun(p, entry, &fv).0
}
crate::os_thunk!(
    /// `beamrt_make_fun(ctx, entry, free_vars) -> Fun` (`entry.num_free` words read from `free_vars`).
    beamrt_make_fun => make_fun_impl; (ctx: *mut ProcessCtx, entry: *const FunEntry, free: *const u64)
);

// ------------------------------------------------------------------------------------------
// Messaging
// ------------------------------------------------------------------------------------------

extern "C" fn send_impl(ctx: *mut ProcessCtx, dest: u64, msg: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    p.ctx.reds_left -= 1;
    match scheduler::send(Some(p), Eterm(dest), Eterm(msg), false) {
        Ok(()) => msg,
        Err(_) => fail(p, Exc::badarg()),
    }
}
crate::os_thunk!(
    /// `Dest ! Msg` -> `Msg` (or THE_NON_VALUE with `badarg`).
    beamrt_send => send_impl; (ctx: *mut ProcessCtx, dest: u64, msg: u64)
);

extern "C" fn recv_peek_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    // Priority messages are visible immediately; ordinary ones when the scan reaches the end.
    if p.shared()
        .prio_hint
        .load(std::sync::atomic::Ordering::Relaxed)
        != 0
    {
        scheduler::fetch_signals(p);
    }
    if let Some(m) = p.mbox.peek() {
        return m.0;
    }
    scheduler::fetch_signals(p);
    if p.pending_exit.is_some() {
        scheduler::die_now(p);
    }
    p.mbox.peek().map(|t| t.0).unwrap_or(NON_VALUE)
}
crate::os_thunk!(
    /// `loop_rec`: next unexamined message (priority sub-queue first) or THE_NON_VALUE.
    beamrt_recv_peek => recv_peek_impl; (ctx: *mut ProcessCtx)
);

extern "C" fn recv_next_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    p.mbox.advance();
    0
}
crate::os_thunk!(
    /// `loop_rec_end`: marks the peeked message as examined.
    beamrt_recv_next => recv_next_impl; (ctx: *mut ProcessCtx)
);

extern "C" fn recv_remove_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    scheduler::recv_remove(p).0
}
crate::os_thunk!(
    /// `remove_message`: consumes the peeked message, returns it, resets the scan.
    beamrt_recv_remove => recv_remove_impl; (ctx: *mut ProcessCtx)
);

extern "C" fn recv_wait_impl(ctx: *mut ProcessCtx, timeout_ms: i64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    scheduler::recv_wait_body(p, timeout_ms)
}
crate::blocking_thunk!(
    /// `wait`/`wait_timeout`: suspends until a new message (returns 1) or until the receive's
    /// timeout (`timeout_ms`, -1 = infinity) expires (returns 0, scan reset).
    beamrt_recv_wait => recv_wait_impl; (ctx: *mut ProcessCtx, timeout_ms: i64)
);

extern "C" fn marker_reserve_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    scheduler::fetch_signals(p);
    Eterm::small(p.mbox.marker_reserve() as i64).0
}
crate::os_thunk!(
    /// `recv_marker_reserve` -> marker (small integer).
    beamrt_recv_marker_reserve => marker_reserve_impl; (ctx: *mut ProcessCtx)
);
extern "C" fn marker_bind_impl(ctx: *mut ProcessCtx, marker: u64, r: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let r = Eterm(r);
    if r.is_local_ref() {
        p.mbox
            .marker_bind(Eterm(marker).small_value() as u64, r.word(0));
    }
    0
}
crate::os_thunk!(
    /// `recv_marker_bind(Marker, Ref)`.
    beamrt_recv_marker_bind => marker_bind_impl; (ctx: *mut ProcessCtx, marker: u64, r: u64)
);
extern "C" fn marker_use_impl(ctx: *mut ProcessCtx, r: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let r = Eterm(r);
    (r.is_local_ref() && p.mbox.marker_use(r.word(0))) as u64
}
crate::os_thunk!(
    /// `recv_marker_use(Ref)`: start the scan after the marker (O(1)).
    beamrt_recv_marker_use => marker_use_impl; (ctx: *mut ProcessCtx, r: u64)
);
extern "C" fn marker_clear_impl(ctx: *mut ProcessCtx, r: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let r = Eterm(r);
    if r.is_local_ref() {
        p.mbox.marker_clear(r.word(0));
    }
    0
}
crate::os_thunk!(
    /// `recv_marker_clear(Ref)`.
    beamrt_recv_marker_clear => marker_clear_impl; (ctx: *mut ProcessCtx, r: u64)
);

// ------------------------------------------------------------------------------------------
// Maps, records, binaries
// ------------------------------------------------------------------------------------------

extern "C" fn map_get_impl(ctx: *mut ProcessCtx, m: u64, k: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let m = Eterm(m);
    if !m.is_map() {
        let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADMAP), m]);
        return fail(p, Exc::error(r));
    }
    p.ctx.exc_class = abi::EXC_NONE;
    map::get(m, Eterm(k)).map(|v| v.0).unwrap_or(NON_VALUE)
}
crate::os_thunk!(
    /// `#{K := V}` lookup: value, or THE_NON_VALUE with `exc_class == 0` when the key is
    /// missing (match failure) / `{badmap, M}` pending when `M` is not a map.
    beamrt_map_get => map_get_impl; (ctx: *mut ProcessCtx, m: u64, k: u64)
);

extern "C" fn map_put_impl(ctx: *mut ProcessCtx, m: u64, k: u64, v: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let m = Eterm(m);
    if !m.is_map() {
        let r = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADMAP), m]);
        return fail(p, Exc::error(r));
    }
    map::put(p, m, Eterm(k), Eterm(v)).0
}
crate::os_thunk!(
    /// `M#{K => V}`.
    beamrt_map_put => map_put_impl; (ctx: *mut ProcessCtx, m: u64, k: u64, v: u64)
);

extern "C" fn record_get_impl(ctx: *mut ProcessCtx, r: u64, field: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let res = bif::call(
        p,
        bif::lookup(atom::atom("records"), atom::atom("get"), 2).unwrap_or(0),
        &[Eterm(field), Eterm(r)],
    );
    ret(p, res)
}
crate::os_thunk!(
    /// `Rec#Name.Field` for native records.
    beamrt_record_get => record_get_impl; (ctx: *mut ProcessCtx, r: u64, field: u64)
);

extern "C" fn record_put_impl(ctx: *mut ProcessCtx, r: u64, field: u64, v: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let rec = Eterm(r);
    match record::update(p, rec, &[(Eterm(field), Eterm(v))]) {
        Ok(t) => t.0,
        Err(record::RecordError::BadRecord) => {
            let e = heap::make_tuple(p, &[Eterm::from_atom(abi::ATOM_BADRECORD), rec]);
            fail(p, Exc::error(e))
        }
        Err(record::RecordError::BadField(f)) => {
            let e = heap::make_tuple(p, &[atom::atom("badfield"), f]);
            fail(p, Exc::error(e))
        }
    }
}
crate::os_thunk!(
    /// `Rec#Name{Field = V}` for native records (copy with one field replaced).
    beamrt_record_put => record_put_impl; (ctx: *mut ProcessCtx, r: u64, field: u64, v: u64)
);

extern "C" fn record_make_impl(ctx: *mut ProcessCtx, desc_id: u64, values: *const u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let Some(d) = record::desc(desc_id as u32) else {
        return fail(p, Exc::badarg());
    };
    let vals: Vec<Eterm> = (0..d.fields.len())
        .map(|i| Eterm(unsafe { *values.add(i) }))
        .collect();
    record::make(p, d, &vals).0
}
crate::os_thunk!(
    /// `#Name{...}` construction from a registered `RecordDesc` id (values in definition order).
    beamrt_record_make => record_make_impl; (ctx: *mut ProcessCtx, desc_id: u64, values: *const u64)
);

extern "C" fn bs_create_impl(ctx: *mut ProcessCtx, segs: *const BsSegment, n: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let s = unsafe { core::slice::from_raw_parts(segs, n as usize) };
    match crate::binary::bs_create(p, s) {
        Ok(t) => t.0,
        Err(_) => fail(p, Exc::badarg()),
    }
}
crate::os_thunk!(
    /// `bs_create_bin` from an array of segments.
    beamrt_bs_create => bs_create_impl; (ctx: *mut ProcessCtx, segs: *const BsSegment, n: u64)
);

extern "C" fn bs_start_match_impl(_ctx: *mut ProcessCtx, ms: *mut BsMatchState, bin: u64) -> u64 {
    match BsMatchState::start(Eterm(bin)) {
        Some(s) => {
            unsafe { *ms = s };
            Eterm::TRUE.0
        }
        None => Eterm::FALSE.0,
    }
}
crate::os_thunk!(
    /// `bs_start_match`: initializes a match state (`true`) or fails (`false`).
    beamrt_bs_start_match => bs_start_match_impl; (ctx: *mut ProcessCtx, ms: *mut BsMatchState, bin: u64)
);

extern "C" fn bs_match_impl(
    ctx: *mut ProcessCtx,
    ms: *mut BsMatchState,
    op: u32,
    size: u64,
    flags: u32,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let st = unsafe { &mut *ms };
    crate::binary::bs_match(p, st, op, size, flags)
        .map(|t| t.0)
        .unwrap_or(NON_VALUE)
}
crate::os_thunk!(
    /// `bs_match` step (`BSM_*` op) -> extracted term or THE_NON_VALUE on match failure.
    beamrt_bs_match => bs_match_impl; (ctx: *mut ProcessCtx, ms: *mut BsMatchState, op: u32, size: u64, flags: u32)
);

// ------------------------------------------------------------------------------------------
// Spawn BIFs and the program entry point
// ------------------------------------------------------------------------------------------

/// Entry of processes spawned through `spawn(Fun)` / `spawn(M, F, Args)`: `x0` holds the
/// fun or `{M, F, Args}`.
extern "C" fn apply_entry(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let what = p.x(0);
    unsafe {
        if what.is_fun() {
            beamrt_apply_fun(ctx, what.0, 0)
        } else {
            let e = what.tuple_elems();
            let (m, f, args) = (e[0], e[1], e[2]);
            let n = args
                .proper_list_len()
                .unwrap_or(0)
                .min(abi::CTX_X_REG_COUNT);
            for (i, a) in args.list_iter().enumerate().take(n) {
                p.set_x(i, a);
            }
            beamrt_apply_mfa(ctx, m.0, f.0, n as u64)
        }
    }
}

fn spawn_common(p: &mut Process, a: &[Eterm], opts: SpawnOpts) -> Result<scheduler::Spawned, Exc> {
    let what = if a.len() == 1 {
        if fun_arity_of(a[0]) != Some(0) {
            return Err(Exc::badarg());
        }
        a[0]
    } else {
        if !a[0].is_atom() || !a[1].is_atom() || a[2].proper_list_len().is_none() {
            return Err(Exc::badarg());
        }
        heap::make_tuple(p, &[a[0], a[1], a[2]])
    };
    Ok(scheduler::spawn_compiled(
        apply_entry as *const () as usize,
        &[what],
        opts,
        Some(p),
    ))
}

fn fun_arity_of(f: Eterm) -> Option<u32> {
    if !f.is_fun() {
        return None;
    }
    if f.subtag() == abi::HDR_EXPORT {
        return Some(f.word_term(2).small_value() as u32);
    }
    Some(unsafe { (*(f.word(0) as *const FunEntry)).arity })
}

pub fn b_spawn(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    Ok(spawn_common(p, a, SpawnOpts::default())?.pid)
}
pub fn b_spawn_link(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    Ok(spawn_common(
        p,
        a,
        SpawnOpts {
            link: true,
            ..Default::default()
        },
    )?
    .pid)
}
pub fn b_spawn_monitor(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    let s = spawn_common(
        p,
        a,
        SpawnOpts {
            monitor: true,
            ..Default::default()
        },
    )?;
    Ok(heap::make_tuple(
        p,
        &[s.pid, s.monitor.unwrap_or(Eterm::NIL)],
    ))
}
pub fn b_spawn_opt(p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    let (head, opts_t) = a.split_at(a.len() - 1);
    let mut o = SpawnOpts::default();
    for opt in opts_t[0].list_iter() {
        if opt == atom::atom("link") {
            o.link = true;
        } else if opt == atom::atom("monitor") {
            o.monitor = true;
        } else if opt.is_tuple() && opt.tuple_elems().len() == 2 {
            let (k, v) = (opt.tuple_elems()[0], opt.tuple_elems()[1]);
            if k == atom::atom("priority") {
                o.priority = crate::process::Priority::from_atom(v).ok_or_else(Exc::badarg)?;
            } else if k == atom::atom("min_heap_size") {
                o.min_heap = v.as_small().ok_or_else(Exc::badarg)?.max(0) as usize;
            } else if k == atom::atom("fullsweep_after") {
                o.fullsweep_after = Some(v.as_small().ok_or_else(Exc::badarg)?.max(0) as u32);
            }
        }
    }
    let monitor = o.monitor;
    let s = spawn_common(p, head, o)?;
    if monitor {
        Ok(heap::make_tuple(
            p,
            &[s.pid, s.monitor.unwrap_or(Eterm::NIL)],
        ))
    } else {
        Ok(s.pid)
    }
}
pub fn b_function_exported(_p: &mut Process, a: &[Eterm]) -> Result<Eterm, Exc> {
    let n = a[2].as_small().ok_or_else(Exc::badarg)?;
    Ok(Eterm::from_bool(
        lookup_export(a[0], a[1], n as u32).is_some()
            || bif::lookup(a[0], a[1], n as usize).is_some(),
    ))
}

/// Program entry: starts the runtime, runs `entry` (boxed ABI) in the first process with
/// `x0 = [Arg]` (charlists), waits for it and returns the exit status (0 = `normal`).
///
/// # Safety
/// `argv` must hold `argc` C strings; `entry` must be a boxed-ABI function.
#[no_mangle]
pub unsafe extern "C" fn beamrt_entry_main(
    argc: i32,
    argv: *const *const core::ffi::c_char,
    entry: extern "C" fn(*mut ProcessCtx) -> u64,
) -> i32 {
    scheduler::runtime();
    let args: Vec<String> = (1..argc.max(0) as usize)
        .map(|i| {
            core::ffi::CStr::from_ptr(*argv.add(i))
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    let argl = OwnedTerm::build(|f| {
        let items: Vec<Eterm> = args.iter().map(|s| heap::make_charlist(f, s)).collect();
        heap::make_list(f, &items)
    });
    let reason =
        scheduler::spawn_compiled_and_wait(entry as usize, &[argl.term], SpawnOpts::default());
    if reason.term == Eterm::NORMAL {
        0
    } else {
        eprintln!("beamrt: init process exited: {}", reason.term);
        1
    }
}
