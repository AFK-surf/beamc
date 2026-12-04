//! Runtime MFA resolution from a compiled OS-stack thunk.
//!
//! The ordinary resolver gives an installed NIF precedence using the module
//! bitmap, then consults the single BIF registry. Most calls return without
//! writing resume state. A blocking result records precisely the arguments of
//! the call that produced it, so the same resolver resumes its trap or NIF.

use crate::asm_ctx::{beamrt_t2_suspend, BLOCK};
use crate::exports::{resolve_mfa_impl, run_bif_xregs};
use crate::process::{from_ctx, ProcessCtx};

pub(crate) extern "C" fn apply_mfa(ctx: *mut ProcessCtx, module: u64, name: u64, arity: u64) -> u64 {
    let entry = resolve_mfa_impl(ctx, module, name, arity);
    if entry == BLOCK {
        suspend(ctx, [module, name, arity]);
    }
    entry
}

// The compiled thunk has checked the cache generation, key, NIF bitmap and
// call-safepoint guards before passing the registry index.
pub(crate) extern "C" fn apply_cached_bif(
    ctx: *mut ProcessCtx,
    module: u64,
    name: u64,
    arity: u64,
    index: usize,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    if p.gc_wanted() {
        return apply_mfa(ctx, module, name, arity);
    }
    let entry = run_bif_xregs(p, index, arity as usize);
    if entry == BLOCK {
        suspend(ctx, [module, name, arity]);
    }
    entry
}

#[cold]
fn suspend(ctx: *mut ProcessCtx, args: [u64; 3]) -> ! {
    // The compiled thunk has recorded this call's stack-walk anchor.
    unsafe {
        let p = from_ctx(ctx);
        p.resume_fn = apply_mfa as *const () as usize;
        p.resume_args = args;
        beamrt_t2_suspend(ctx)
    }
}

const _: () =
    assert!(crate::atom::MAX_ATOMS == beamc_core::abi_names::direct_bif::MODULE_LIMIT as usize);

/// The compiled thunk has synchronized the heap and reductions and saved the
/// return PC. A regular call holds its only copies of the arguments on the OS
/// stack, so only BIFs that cannot collect synchronously may use this entry.
pub(crate) extern "C" fn call_direct(
    ctx: *mut ProcessCtx,
    key: u32,
    arg0: u64,
    arg1: u64,
    arg2: u64,
) -> u64 {
    use crate::term::Eterm;

    let (module, id) = beamc_core::abi_names::direct_bif::split_key(key);
    let entry = &crate::bif::DIRECT_BIFS[id];
    let args = [Eterm(arg0), Eterm(arg1), Eterm(arg2)];
    let args = &args[..usize::from(entry.arity)];
    let p = unsafe { from_ctx(ctx) };
    if crate::nif::module_may_override(module) || p.gc_wanted() {
        return static_bif_slow(ctx, module, entry, args, false);
    }
    match crate::bif::call_entry(p, entry, args) {
        Ok(value) => value.0,
        Err(error) => {
            let result = crate::exports::bif_failure(p, error);
            if result == BLOCK {
                static_bif_slow(ctx, module, entry, args, true)
            } else {
                result
            }
        }
    }
}

#[cold]
fn static_bif_slow(
    ctx: *mut ProcessCtx,
    module: u32,
    entry: &crate::bif::BifEntry,
    args: &[crate::term::Eterm],
    trapped: bool,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    for (i, arg) in args.iter().enumerate() {
        p.set_x(i, *arg);
    }
    let module = crate::term::Eterm::from_atom(module).0;
    let name = crate::atom::atom(entry.name).0;
    let arity = u64::from(entry.arity);
    if trapped {
        suspend_direct(ctx, [module, name, arity]);
    }
    resolve_static_bif(ctx, module, name, arity)
}

extern "C" fn resolve_static_bif(ctx: *mut ProcessCtx, module: u64, name: u64, arity: u64) -> u64 {
    let result = resolve_mfa_impl(ctx, module, name, arity);
    match result {
        0 => beamc_core::abi::TERM_THE_NON_VALUE,
        BLOCK => suspend_direct(ctx, [module, name, arity]),
        entry => {
            // The direct registry excludes calls that can resolve to a BEAM
            // export. Each BIF or NIF completes through the same x-entry.
            assert_eq!(entry, crate::exports::xret_addr() as u64);
            unsafe { from_ctx(ctx).x(0).0 }
        }
    }
}

#[cold]
fn suspend_direct(ctx: *mut ProcessCtx, args: [u64; 3]) -> ! {
    unsafe {
        let p = from_ctx(ctx);
        p.resume_fn = resolve_static_bif as *const () as usize;
        p.resume_args = args;
        beamrt_t2_suspend(ctx)
    }
}
