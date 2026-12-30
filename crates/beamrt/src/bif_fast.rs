//! Runtime MFA resolution from a compiled OS-stack thunk.
//!
//! The ordinary resolver gives an installed NIF precedence using the module
//! bitmap, then consults the single BIF registry. Most calls return without
//! writing resume state. A blocking result records precisely the arguments of
//! the call that produced it, so the same resolver resumes its trap or NIF.

use crate::asm_ctx::BLOCK;
#[cfg(not(target_arch = "wasm32"))]
use crate::asm_ctx::beamrt_t2_suspend;
use crate::exports::resolve_mfa_impl;
#[cfg(not(target_arch = "wasm32"))]
use crate::exports::{resolve_mfa_by_name, run_bif_xregs};
use crate::process::{from_ctx, ProcessCtx};

#[cfg(not(target_arch = "wasm32"))]
pub(crate) extern "C" fn apply_mfa(ctx: *mut ProcessCtx, module: u64, name: u64, arity: u64) -> u64 {
    let entry = resolve_mfa_impl(ctx, module, name, arity);
    if entry == BLOCK {
        suspend(ctx, [module, name, arity]);
    }
    entry
}

/// [`apply_mfa`] for compiled code's dynamic `M:F(Args)` (`exports::resolve_mfa_by_name`). A call that
/// blocks runs a builtin admitted by name or a NIF, so it resumes in [`apply_mfa`] like any other.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) extern "C" fn apply_mfa_by_name(ctx: *mut ProcessCtx, module: u64, name: u64, arity: u64) -> u64 {
    let entry = resolve_mfa_by_name(ctx, module, name, arity);
    if entry == BLOCK {
        suspend(ctx, [module, name, arity]);
    }
    entry
}

// The compiled thunk has checked the cache generation, key, NIF bitmap and
// call-safepoint guards before passing the registry index.
#[cfg(not(target_arch = "wasm32"))]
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

// The compiled thunk has checked the cache generation, key, and call-safepoint
// guards before passing the permanent `&'static NifExport` pointer.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) extern "C" fn apply_cached_nif(
    ctx: *mut ProcessCtx,
    module: u64,
    name: u64,
    arity: u64,
    nif_ptr: usize,
) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    if p.gc_wanted() {
        return apply_mfa(ctx, module, name, arity);
    }
    // SAFETY: `fast_mfa::Cache::insert_nif` only records permanent `&'static NifExport`
    // pointers after `on_load::is_available(module)` is true.
    let nif = unsafe { &*(nif_ptr as *const crate::nif::NifExport) };
    let entry = crate::nif_bridge::call_nif_xregs_ref(p, nif, arity as usize);
    if entry == BLOCK {
        suspend(ctx, [module, name, arity]);
    }
    entry
}

#[cold]
#[cfg(not(target_arch = "wasm32"))]
fn suspend(ctx: *mut ProcessCtx, args: [u64; 3]) -> ! {
    // The compiled thunk has recorded this call's stack-walk anchor.
    unsafe {
        let p = from_ctx(ctx);
        p.set_resume_fn(apply_mfa as *const () as usize);
        p.resume_args = args;
        beamrt_t2_suspend(ctx)
    }
}

const _: () =
    assert!(crate::atom::MAX_ATOMS == beamc_core::abi_names::direct_bif::MODULE_LIMIT as usize);

/// Process-stack zero-allocation leaf fast path for direct BIFs (`not/1`, `get/1`,
/// `put/2`, `erase/1`, and arity-1 pure type/size/head/tail BIFs).
///
/// Called from `beamrt_call_bif_direct` only after `!gc_wanted` and
/// `!nif_override(module)` have been verified. Returns a valid tagged term
/// (always non-zero), or `0` (`TERM_THE_NON_VALUE`) to bail to
/// `call_direct_on_os` for exceptions, table growth/shrink, tracing, or non-leaf cases.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) extern "C" fn fast_leaf_direct(
    ctx: *mut ProcessCtx,
    id: u32,
    arg0: u64,
    arg1: u64,
) -> u64 {
    use crate::term::Eterm;
    let a = Eterm(arg0);
    match id {
        30 => {
            if a == Eterm::TRUE {
                Eterm::FALSE.0
            } else if a == Eterm::FALSE {
                Eterm::TRUE.0
            } else {
                0
            }
        }
        41 => {
            if !a.is_word_only_immed()
                || crate::trace::calls::active()
                || crate::certified::enabled()
            {
                return 0;
            }
            let p = unsafe { from_ctx(ctx) };
            if p.call_history.is_some() {
                return 0;
            }
            p.dict.get(a).unwrap_or(Eterm::UNDEFINED).0
        }
        42 => {
            if !a.is_word_only_immed()
                || crate::trace::calls::active()
                || crate::certified::enabled()
            {
                return 0;
            }
            let p = unsafe { from_ctx(ctx) };
            if p.call_history.is_some() {
                return 0;
            }
            p.dict.put_in_place(a, Eterm(arg1)).map_or(0, |v| v.0)
        }
        44 => {
            if !a.is_word_only_immed()
                || crate::trace::calls::active()
                || crate::certified::enabled()
            {
                return 0;
            }
            let p = unsafe { from_ctx(ctx) };
            if p.call_history.is_some() {
                return 0;
            }
            p.dict.erase_in_place(a).map_or(0, |v| v.0)
        }
        157 => {
            if a.is_bitstring() {
                Eterm::small(crate::binary::byte_size(a) as i64).0
            } else {
                0
            }
        }
        159 => {
            if a.is_tuple() {
                Eterm::small(a.arity() as i64).0
            } else {
                0
            }
        }
        160 => {
            if a.is_map() {
                Eterm::small(crate::map::size(a) as i64).0
            } else {
                0
            }
        }
        162 => {
            if a.is_cons() {
                a.tail().0
            } else {
                0
            }
        }
        165 => Eterm::from_bool(a.is_atom()).0,
        166 => Eterm::from_bool(a.is_binary()).0,
        168 => Eterm::from_bool(a.is_boolean()).0,
        172 => Eterm::from_bool(a.is_integer()).0,
        174 => Eterm::from_bool(a.is_list()).0,
        175 => Eterm::from_bool(a.is_map()).0,
        176 => Eterm::from_bool(a.is_number()).0,
        177 => Eterm::from_bool(a.is_pid()).0,
        179 => Eterm::from_bool(a.is_ref()).0,
        180 => Eterm::from_bool(a.is_tuple()).0,
        _ => 0,
    }
}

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
    let (module, id) = beamc_core::abi_names::direct_bif::split_key(key);
    let slot = &crate::bif::DIRECT_BIFS[id];
    if slot.family {
        // Resolved through the BIF index, gated there in a certified image.
        return call_family_direct(ctx, module, id, slot, [arg0, arg1, arg2]);
    }
    if crate::certified::enabled() {
        let args = [arg0, arg1, arg2].map(crate::term::Eterm);
        gate_direct(slot, unsafe { from_ctx(ctx) }.pid(), &args[..usize::from(slot.arity)]);
    }
    dispatch_direct(ctx, module, slot, [arg0, arg1, arg2])
}

/// A core direct-call slot runs its own entry, not the index's: in a certified image it is
/// checked here, by its MFA and arguments against the admitted list (R-RT-BIF-GATE,
/// `certified::admitted_call`).
#[cold]
#[inline(never)]
pub(crate) fn gate_direct(slot: &crate::bif::BifEntry, caller: crate::term::Eterm, args: &[crate::term::Eterm]) {
    if !crate::certified::admitted_call(slot.module, slot.name, caller, args) {
        crate::fatal::gated("builtin", slot.module, slot.name, Some(slot.arity.into()));
    }
}

/// A family slot resolves through the registry (`ets:*`, `binary:*`, `port_control/3`, etc.).
/// Keeping this out-of-line lets core slots hold their entry in a register, while keeping it
/// hot avoids cold-section jumps on high-frequency ETS and binary BIFs.
#[inline(never)]
fn call_family_direct(
    ctx: *mut ProcessCtx,
    module: u32,
    id: usize,
    slot: &'static crate::bif::BifEntry,
    args: [u64; 3],
) -> u64 {
    dispatch_direct(
        ctx,
        module,
        crate::bif::resolve_family_direct(id, slot),
        args,
    )
}

#[inline(always)]
fn dispatch_direct(
    ctx: *mut ProcessCtx,
    module: u32,
    entry: &'static crate::bif::BifEntry,
    args: [u64; 3],
) -> u64 {
    let args = args.map(crate::term::Eterm);
    let args = &args[..usize::from(entry.arity)];
    let p = unsafe { from_ctx(ctx) };
    // While calls are traced, the resolver sees each direct BIF call.
    if crate::nif::module_may_override(p.nif_modules(), module) || p.gc_wanted() || crate::trace::calls::active() {
        return static_bif_slow(ctx, module, entry, args, false);
    }
    #[cfg(target_arch = "wasm32")]
    if crate::wasm::schedule::preempt(p) {
        // Resumes in `resolve_static_bif`, which makes the call.
        return static_bif_slow(ctx, module, entry, args, true);
    }
    match crate::bif::call_entry(p, entry, args) {
        Ok(value) => value.0,
        Err(error) => {
            let result = crate::exports::bif_failure_with(p, error, entry, args);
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
        return suspend_direct(ctx, [module, name, arity]);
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
fn suspend_direct(ctx: *mut ProcessCtx, args: [u64; 3]) -> u64 {
    #[cfg(not(target_arch = "wasm32"))]
    unsafe {
        let p = from_ctx(ctx);
        p.set_resume_fn(resolve_static_bif as *const () as usize);
        p.resume_args = args;
        beamrt_t2_suspend(ctx)
    }
    #[cfg(target_arch = "wasm32")]
    {
        let helper = beamrt_call_bif_direct as *const () as usize;
        unsafe { crate::wasm::save_resume(ctx, resolve_static_bif, helper, args, false) };
        BLOCK
    }
}

#[cfg(target_arch = "wasm32")]
const LEAF_BIFS: [Option<beamc_wasm_abi::BifLeaf>; beamc_core::abi_names::direct_bif::MFAS.len()] = {
    use beamc_core::abi_names::direct_bif::MFAS;
    let mut leaves = [None; MFAS.len()];
    let mut i = 0;
    while i < MFAS.len() {
        let (module, function, arity) = MFAS[i];
        leaves[i] = beamc_wasm_abi::BifLeaf::from_mfa(module, function, arity);
        i += 1;
    }
    leaves
};

/// The caller has checked the NIF module bitmap. A miss must precede any
/// mutation. In particular, neither a budget-dependent length nor a query
/// about another process can use this unsynchronized entry.
#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn beamrt_wasm_bif_leaf(
    ctx: *mut ProcessCtx,
    key: u32,
    arg0: u64,
    arg1: u64,
    _arg2: u64,
) -> u64 {
    use crate::term::{self, Eterm};
    use beamc_wasm_abi::BifLeaf;

    let p = unsafe { from_ctx(ctx) };
    if p.gc_wanted() || crate::trace::calls::active() || p.call_history.is_some() {
        return 0;
    }
    let (_, id) = beamc_core::abi_names::direct_bif::split_key(key);
    let Some(Some(leaf)) = LEAF_BIFS.get(id) else {
        return 0;
    };
    let a = Eterm(arg0);
    let b = Eterm(arg1);
    match leaf {
        BifLeaf::Get => p.dict.get(a).unwrap_or(Eterm::UNDEFINED).0,
        BifLeaf::Put => p.dict.put(a, b).unwrap_or(Eterm::UNDEFINED).0,
        BifLeaf::Erase => p.dict.erase(a).unwrap_or(Eterm::UNDEFINED).0,
        BifLeaf::EqExact => term::equal_at_a_look(a, b, true).map_or(0, |equal| Eterm::from_bool(equal).0),
        BifLeaf::NeExact => term::equal_at_a_look(a, b, true).map_or(0, |equal| Eterm::from_bool(!equal).0),
        BifLeaf::Length => {
            let mut tail = a;
            // A list of ELEMS_PER_RED cells owes another reduction.
            for len in 0..crate::bif::ELEMS_PER_RED {
                if tail.is_nil() {
                    return Eterm::small(len as i64).0;
                }
                if !tail.is_cons() {
                    return 0;
                }
                tail = tail.tail();
            }
            0
        }
        BifLeaf::IsProcessAlive if a == p.pid() => Eterm::TRUE.0,
        BifLeaf::IsProcessAlive => 0,
        BifLeaf::IsAtom => Eterm::from_bool(a.is_atom()).0,
        BifLeaf::IsBinary => Eterm::from_bool(a.is_binary()).0,
        BifLeaf::IsBoolean => Eterm::from_bool(a.is_boolean()).0,
        BifLeaf::IsInteger => Eterm::from_bool(a.is_integer()).0,
        BifLeaf::IsList => Eterm::from_bool(a.is_list()).0,
        BifLeaf::IsMap => Eterm::from_bool(a.is_map()).0,
        BifLeaf::IsNumber => Eterm::from_bool(a.is_number()).0,
        BifLeaf::IsPid => Eterm::from_bool(a.is_pid()).0,
        BifLeaf::IsReference => Eterm::from_bool(a.is_ref()).0,
        BifLeaf::IsTuple => Eterm::from_bool(a.is_tuple()).0,
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn beamrt_call_bif_direct(
    ctx: *mut ProcessCtx,
    key: u32,
    arg0: u64,
    arg1: u64,
    arg2: u64,
) -> u64 {
    if cfg!(debug_assertions) || crate::wasm::stress_active() {
        return unsafe {
            crate::wasm::check_block(ctx, || call_direct(ctx, key, arg0, arg1, arg2))
        };
    }
    call_direct(ctx, key, arg0, arg1, arg2)
}
