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
