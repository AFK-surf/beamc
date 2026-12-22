//! The BIF runtime gate of a certified image (R-RT-BIF-GATE).
//!
//! A certified executable (`beamc --certified --emit exe`) carries
//! `PROGRAM_DESC_FLAG_CERTIFIED` in its program descriptor. The driver's entry glue is its
//! only writer, and only under `--certified`; `program::link_bif_families` reads it at startup,
//! before any compiled code runs and before the BIF index is built, and calls [`enable`].
//!
//! In a certified image the runtime runs only the builtins and NIFs that
//! `beamc_core::mach_verify::linear::table::ADMITTED` admits: the same list the compiler's
//! certified checks use and that `f0_builtins_match_the_lean_spec` keeps equal, name by name,
//! to `f0Builtins` in `proofs/BeamcProofs/Spec/F0Builtins.lean`. The list and the
//! machine rows that model it grow together. At any other builtin or NIF the instance ends
//! (`fatal::gated`, exit 78) before it runs. The exits that hand control from the runtime to
//! code that is not compiled code are each gated:
//! - the BIF index (`bif::BifIndex::build`): every caller that reads it, static calls,
//!   dynamic `M:F(A)`, `apply` after it is unpacked, export funs, spawned MFAs, resumed calls
//!   and the fast-MFA cache;
//! - the direct-call slots of compiled code (`bif_fast::call_direct`);
//! - NIFs: only the libraries beamrt carries load, others (`dlopen`, static NIF bundles) end
//!   the instance, and each function of a loaded library outside the list is gated
//!   (`nif::install`);
//! - the on-load control calls `resolve_call` answers without the index;
//! - a program with an `on_load` hook ends at startup ([`gate_on_load_hooks`]), so every module
//!   is available and no call resolves by which hooks have run.
//!
//! An image without the flag is unaffected: nothing here runs.

use crate::term::Eterm;
use core::sync::atomic::{AtomicBool, Ordering};

pub(crate) static ENABLED: AtomicBool = AtomicBool::new(false);

/// Marks this instance as a certified image. Called once, at startup, before the BIF index
/// is built (a built index is rebuilt gated).
pub(crate) fn enable() {
    ENABLED.store(true, Ordering::Release);
    crate::bif::rebuild_index();
}

/// This instance is a certified image.
#[inline]
pub(crate) fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed)
}

/// `module:function/arity` is on the admitted list.
pub(crate) fn admitted(module: &str, function: &str, arity: usize) -> bool {
    beamc_core::mach_verify::linear::table::f0_builtin(module, function, arity)
}

/// `resolve_call` answers `erlang:call_on_load_function/1`, `has_prepared_code_on_load/1` and
/// `finish_after_on_load/2` itself, without the BIF index: in a certified image they end the
/// instance. They stay gated with `erlang:load_nif/2` admitted (N-CLOSED): a certified image has no
/// `on_load` hook (`gate_on_load_hooks`), so no certified run asks for them.
#[cold]
pub(crate) fn gate_on_load_control(m: Eterm, f: Eterm, arity: u64) {
    if m != crate::atom!("erlang") {
        return;
    }
    let control = (f == crate::atom!("call_on_load_function") && arity == 1)
        || (f == crate::atom!("has_prepared_code_on_load") && arity == 1)
        || (f == crate::atom!("finish_after_on_load") && arity == 2);
    if control {
        let name = crate::atom::name(f.atom_id()).unwrap_or("");
        crate::fatal::gated("on_load control", "erlang", name, Some(arity as u32));
    }
}

/// A certified image has no `on_load` hook: the instance ends at startup, before any compiled
/// code runs, if the program carries one. The compiler already refuses such a module
/// (`CERTIFIED-NO-ON-LOAD`); this makes "every module is available" a fact the runtime keeps
/// itself in a certified image, so the calls `resolve_call` resolves by that state (an
/// export of a module behind its hook goes to `error_handler`, `code:ensure_loaded/1` of one to
/// the Erlang `code` export) are never taken there, and the proofs need not model it.
pub(crate) fn gate_on_load_hooks(hooks: &[crate::program::OnLoad]) {
    let Some(hook) = hooks.first().filter(|_| enabled()) else {
        return;
    };
    let module = hook.module.and_then(crate::atom::name).unwrap_or("?");
    crate::fatal::gated("on_load hook of", module, "", None);
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use crate::atom;
    use crate::term::Eterm;

    /// Runs `test` in a child process of this test binary that is a certified instance
    /// (`enable`), where `child` ends it.
    fn in_child(test: &str, child: fn() -> !) -> std::process::Output {
        if std::env::var_os("BEAMRT_GATE_CHILD").is_some() {
            crate::bif::link_all_bif_families();
            super::enable();
            child();
        }
        let exe = std::env::current_exe().unwrap();
        std::process::Command::new(exe)
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env("BEAMRT_GATE_CHILD", "1")
            .output()
            .unwrap()
    }

    fn assert_gated(out: &std::process::Output, line: &str) {
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(crate::fatal::EXIT_GATED), "{stderr}");
        assert!(stderr.contains(&format!("beamrt: fail-stop: certified image: {line} is not admitted\n")), "{stderr}");
    }

    fn call_by_mfa(m: &str, f: &str, args: &[Eterm]) -> ! {
        let guard = crate::scheduler::TestProcGuard::register(990_901);
        let p = unsafe { guard.cell.proc_mut() };
        let idx = crate::bif::lookup(atom::atom(m), atom::atom(f), args.len()).expect("registered");
        let result = crate::bif::call(p, idx, args);
        panic!("{m}:{f}/{} returned {result:?}", args.len())
    }

    #[test]
    fn an_unadmitted_builtin_ends_a_certified_instance() {
        let out = in_child("certified::tests::an_unadmitted_builtin_ends_a_certified_instance", || {
            call_by_mfa("erlang", "list_to_atom", &[Eterm::NIL])
        });
        assert_gated(&out, "builtin erlang:list_to_atom/1");
    }

    /// `erlang:load_nif/2` is admitted (N-CLOSED): in a certified instance it binds the calling
    /// module's built-in library whatever the path (`load_certified` never reads it, probe
    /// clause 1), with one fixed result per module: `ok`, then `reload` (clause 2).
    #[test]
    fn load_nif_binds_by_module_in_a_certified_instance() {
        let out = in_child("certified::tests::load_nif_binds_by_module_in_a_certified_instance", || {
            for (module, path) in [("erl_tracer", "/nonexistent/some/other/library.so"), ("prim_tty", "")] {
                assert!(crate::nif::load_nif(module, path, Eterm::NIL.0).is_ok(), "{module}");
                let again = crate::nif::load_nif(module, "elsewhere", Eterm::NIL.0);
                assert!(matches!(again, Err(crate::nif::NifLoadError::Reload)), "{module}");
            }
            std::process::exit(0)
        });
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    }

    #[test]
    fn an_admitted_builtin_runs_in_a_certified_instance() {
        let out = in_child("certified::tests::an_admitted_builtin_runs_in_a_certified_instance", || {
            let guard = crate::scheduler::TestProcGuard::register(990_902);
            let p = unsafe { guard.cell.proc_mut() };
            let idx = crate::bif::lookup(atom::atom("erlang"), atom::atom("display"), 1).unwrap();
            let result = crate::bif::call(p, idx, &[Eterm::small(4242)]);
            assert_eq!(result, Ok(Eterm::TRUE));
            std::process::exit(0)
        });
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("4242\n"));
    }

    #[test]
    fn an_unadmitted_direct_slot_ends_a_certified_instance() {
        let out = in_child("certified::tests::an_unadmitted_direct_slot_ends_a_certified_instance", || {
            let slot = crate::bif::DIRECT_BIFS
                .iter()
                .find(|s| !s.family && (s.module, s.name, s.arity) == ("erlang", "element", 2))
                .expect("erlang:element/2 is a core direct slot");
            crate::bif_fast::gate_direct(slot);
            panic!("the slot ran")
        });
        assert_gated(&out, "builtin erlang:element/2");
    }

    #[test]
    fn a_nif_library_not_carried_by_beamrt_ends_a_certified_instance() {
        let out = in_child(
            "certified::tests::a_nif_library_not_carried_by_beamrt_ends_a_certified_instance",
            || {
                let result = crate::nif::load_nif("gate_probe_nif", "/nonexistent/gate_probe_nif", Eterm::NIL.0);
                panic!("loaded: {}", result.is_ok())
            },
        );
        assert_gated(&out, "NIF library for gate_probe_nif");
    }

    /// APPLY-NO-NIF (`R-RT-ApplyMfaPacked`): `resolve_call` looks up an installed NIF of the MFA
    /// before it unwraps `erlang:apply/2,3`, so the model's unwrap needs that no NIF is ever
    /// installed for `erlang`. In a certified instance `load_certified` carries no library for
    /// `erlang` (its only family, `load_nif`, has no `preloaded_nif`): loading one ends the instance.
    #[test]
    fn a_nif_library_for_erlang_ends_a_certified_instance() {
        let out = in_child("certified::tests::a_nif_library_for_erlang_ends_a_certified_instance", || {
            let result = crate::nif::load_nif("erlang", "/nonexistent/erlang", Eterm::NIL.0);
            panic!("loaded: {}", result.is_ok())
        });
        assert_gated(&out, "NIF library for erlang");
    }

    /// APPLY-NO-NIF: after the libraries a certified instance does carry are loaded, `erlang` has
    /// no NIF exports, so `lookup_export(erlang, apply, 2 | 3)` is `None` and `resolve_call`
    /// always unwraps `erlang:apply/2,3`.
    #[test]
    fn erlang_apply_has_no_nif_in_a_certified_instance() {
        let out = in_child("certified::tests::erlang_apply_has_no_nif_in_a_certified_instance", || {
            for (module, path) in [("erl_tracer", ""), ("prim_tty", "")] {
                crate::nif::load_nif(module, path, Eterm::NIL.0).expect("carried");
            }
            let m = atom::atom("erlang").atom_id();
            let f = atom::atom("apply").atom_id();
            assert!(!crate::nif::module_may_override(m));
            assert!(crate::nif::lookup_export(m, f, 2).is_none());
            assert!(crate::nif::lookup_export(m, f, 3).is_none());
            std::process::exit(0)
        });
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    }

    #[test]
    fn an_unadmitted_function_of_a_carried_library_ends_a_certified_instance() {
        let out = in_child(
            "certified::tests::an_unadmitted_function_of_a_carried_library_ends_a_certified_instance",
            || {
                crate::nif::load_nif("erl_tracer", "erl_tracer", Eterm::NIL.0).expect("erl_tracer is carried");
                let m = atom::atom("erl_tracer").atom_id();
                let f = atom::atom("enabled").atom_id();
                let nif = crate::nif::lookup_export(m, f, 3).expect("installed");
                crate::nif::check_gated(nif);
                panic!("the NIF ran")
            },
        );
        assert_gated(&out, "NIF erl_tracer:enabled/3");
    }

    #[test]
    fn on_load_control_calls_end_a_certified_instance() {
        let out = in_child("certified::tests::on_load_control_calls_end_a_certified_instance", || {
            let erlang = atom::atom("erlang");
            // Not a control call: no effect.
            super::gate_on_load_control(erlang, atom::atom("display"), 1);
            super::gate_on_load_control(erlang, atom::atom("finish_after_on_load"), 2);
            panic!("returned")
        });
        assert_gated(&out, "on_load control erlang:finish_after_on_load/2");
    }

    #[test]
    fn a_certified_image_with_an_on_load_hook_ends_at_startup() {
        let out = in_child("certified::tests::a_certified_image_with_an_on_load_hook_ends_at_startup", || {
            // No hook: no effect.
            super::gate_on_load_hooks(&[]);
            let hook = crate::program::OnLoad {
                module: Some(atom::atom("zlib").atom_id()),
                entry: 0,
                digest: None,
            };
            super::gate_on_load_hooks(&[hook]);
            panic!("returned")
        });
        assert_gated(&out, "on_load hook of zlib");
    }

    #[test]
    fn the_admitted_list_is_f0_builtins() {
        for e in beamc_core::mach_verify::linear::table::ADMITTED {
            assert!(super::admitted(e.module, e.function, e.arity));
        }
        assert!(super::admitted("erlang", "load_nif", 2));
        // Admitted only with RC's per-argument gate (row family §4/§6).
        assert!(!super::admitted("erlang", "finish_loading", 1));
        assert!(!super::admitted("erlang", "system_flag", 2));
        assert!(!super::admitted("erlang", "apply", 3));
        assert!(!super::enabled(), "an instance without the descriptor flag is not certified");
    }
}
