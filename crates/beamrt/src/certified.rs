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
//!   and the fast-MFA cache. Compiled code's dynamic `M:F(A)` (`beamrt_apply_mfa_thunk`) runs only a
//!   builtin admitted by name: at one that only an argument row admits, the instance ends whatever
//!   the arguments, and so it does at a builtin (or `erlang:apply/2,3`) whose module or function is
//!   an atom outside the linked atom table (`bif::gate_by_name`, [`gate_unlinked_apply`]);
//! - the direct-call slots of compiled code (`bif_fast::call_direct`);
//! - NIFs: only the libraries beamrt carries load, others (`dlopen`, static NIF bundles) end
//!   the instance, and each function of a loaded library outside the list is gated
//!   (`nif::install`);
//! - the on-load control calls `resolve_call` answers without the index;
//! - a program with an `on_load` hook ends at startup ([`gate_on_load_hooks`]), so every module
//!   is available and no call resolves by which hooks have run.
//!
//! The runtime also builds no local fun that is not one of the program's ([`gate_local_fun`]):
//! where it would describe one without a row in the image's table of local funs, the instance ends.
//!
//! A builtin may also be admitted for some arguments only ([`ARG_ADMITTED`]: a row of argument
//! patterns, evaluated by [`admitted_call`] at every gated BIF exit): such a call runs when its
//! arguments match the row, and ends the instance like any other call outside the list when they
//! do not (the same `fatal::gated` line and exit status).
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

pub(crate) use beamc_core::mach_verify::linear::table::{ArgAdmitted, ArgPat, ARG_ADMITTED};

/// The arguments `args` of a call by process `caller` match argument row `r` (its arity and
/// each constrained position).
pub(crate) fn row_admits(r: &ArgAdmitted, caller: Eterm, args: &[Eterm]) -> bool {
    args.len() == r.arity && r.pats.iter().zip(args).all(|(pat, &arg)| arg_matches(*pat, caller, arg))
}

fn arg_matches(pat: ArgPat, caller: Eterm, arg: Eterm) -> bool {
    match pat {
        ArgPat::Any => true,
        ArgPat::Nil => arg.is_nil(),
        ArgPat::Atom(name) => is_atom_named(arg, name),
        ArgPat::SelfPid => arg == caller,
        ArgPat::Pair(name) => arg.is_tuple() && matches!(arg.tuple_elems(), [tag, _] if is_atom_named(*tag, name)),
    }
}

fn is_atom_named(t: Eterm, name: &str) -> bool {
    t.is_atom() && crate::atom::name(t.atom_id()) == Some(name)
}

/// The argument rows of `module:function/arity`, in table order (a builtin may have several).
pub(crate) fn arg_rows<'a>(module: &'a str, function: &'a str, arity: usize) -> impl Iterator<Item = &'static ArgAdmitted> + 'a {
    let mut next = 0;
    core::iter::from_fn(move || {
        let i = beamc_core::mach_verify::linear::table::arg_row_from(module, function, arity, next)?;
        next = i + 1;
        Some(&ARG_ADMITTED[i])
    })
}

/// An argument row of `module:function/arity` admits these arguments of a call by `caller`.
pub(crate) fn arg_admitted(module: &str, function: &str, caller: Eterm, args: &[Eterm]) -> bool {
    arg_rows(module, function, args.len()).any(|r| row_admits(r, caller, args))
}

/// The call `module:function(args)` by process `caller` runs in a certified image: its name is
/// admitted, or an argument row admits these arguments. The one test of every gated BIF exit
/// (the index's gated entries, the core direct-call slots).
pub(crate) fn admitted_call(module: &str, function: &str, caller: Eterm, args: &[Eterm]) -> bool {
    admitted(module, function, args.len()) || arg_admitted(module, function, caller, args)
}

/// `resolve_call` unwraps `erlang:apply/2,3` itself, without the BIF index: compiled code's dynamic call of
/// it ends a certified instance when `m` or `f` is outside the linked atom table, as `bif::gate_by_name`.
pub(crate) fn gate_unlinked_apply(m: Eterm, f: Eterm, arity: u64) {
    if enabled() && !(crate::atom::is_linked(m.atom_id()) && crate::atom::is_linked(f.atom_id())) {
        crate::fatal::gated("builtin", "erlang", "apply", Some(arity as u32));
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

/// The runtime is about to describe a local fun that the program does not have: `beamrt_make_fun`
/// at an x-entry and number of free variables without a row in the image's table of local funs
/// (`exports::intern_fun_entry`), or the decoder of the external term format on a fun that no fun
/// of this program was written out as (`program::resolve_fun_entry`). A certified instance ends
/// here, before there is a fun: every local fun in it is one of its program's (META-LOAD,
/// `ValidEntryValue.localFun`). An image without the flag goes on.
#[cold]
pub(crate) fn gate_local_fun(module: Eterm, name: Eterm, arity: u32) {
    if enabled() {
        let text = |t: Eterm| if t.is_atom() { crate::atom::name(t.atom_id()).unwrap_or("?") } else { "?" };
        crate::fatal::gated("local fun", text(module), text(name), Some(arity));
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use crate::atom;
    use crate::term::Eterm;
    use beamc_core::abi_names::tables::LocalFunEntry;

    /// Runs `test` in a child process of this test binary that is a certified instance
    /// (`enable`), where `child` ends it.
    fn in_child(test: &str, child: fn() -> !) -> std::process::Output {
        in_child_of(test, &["erlang", "display", "finish_loading", "apply"], child)
    }

    /// [`in_child`], where the program's atom table is the well-known atoms and `linked`.
    fn in_child_of(test: &str, linked: &[&str], child: fn() -> !) -> std::process::Output {
        if std::env::var_os("BEAMRT_GATE_CHILD").is_some() {
            for name in linked {
                atom::atom(name);
            }
            atom::link_known();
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
        call_by_mfa_on(p, m, f, args)
    }

    fn call_by_mfa_on(p: &mut crate::process::Process, m: &str, f: &str, args: &[Eterm]) -> ! {
        let idx = crate::bif::lookup(atom::atom(m), atom::atom(f), args.len()).expect("registered");
        let result = crate::bif::call(p, idx, args);
        panic!("{m}:{f}/{} returned {result:?}", args.len())
    }

    #[test]
    fn an_unadmitted_builtin_ends_a_certified_instance() {
        let out = in_child("certified::tests::an_unadmitted_builtin_ends_a_certified_instance", || {
            call_by_mfa("erlang", "exit", &[Eterm::from_pid(1), Eterm::OK])
        });
        assert_gated(&out, "builtin erlang:exit/2");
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
    fn deep_returns_keep_the_certified_physical_stack() {
        let out = in_child("certified::tests::deep_returns_keep_the_certified_physical_stack", || {
            crate::gc::marks::tests::certified_chain();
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
    fn certified_puts_finish_concurrently_without_suspending() {
        let test = "certified::tests::certified_puts_finish_concurrently_without_suspending";
        let out = in_child_of(test, &["persistent_term", "put"], || {
            let scope = crate::scope::current();
            let idx = crate::bif::lookup(atom::atom("persistent_term"), atom::atom("put"), 2).unwrap();
            let barrier = std::sync::Barrier::new(2);
            std::thread::scope(|threads| {
                for lane in 0..2 {
                    let start = &barrier;
                    threads.spawn(move || {
                        let _entered = crate::scope::enter(scope);
                        let guard = crate::scheduler::TestProcGuard::register(990_940 + lane);
                        // SAFETY: only this thread runs this registered process.
                        let p = unsafe { guard.cell.proc_mut() };
                        start.wait();
                        for i in 0..128 {
                            let key = Eterm::small((2 * i + lane) as i64);
                            p.ctx.reds_left = 0;
                            assert_eq!(crate::bif::call(p, idx, &[key, key]), Ok(Eterm::OK));
                            assert!(p.trap.is_none());
                        }
                    });
                }
            });
            for i in 0..256 {
                let key = Eterm::small(i);
                assert_eq!(crate::ets::pterm::get(key.0).unwrap().term(), key.0);
            }
            std::process::exit(0)
        });
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    }

    /// Every argument row names a registered BIF that the admitted list does not hold by name
    /// (a name-level row would admit every argument); no two rows are the same.
    #[test]
    fn argument_rows_are_registered_bifs_not_admitted_by_name() {
        for (i, r) in super::ARG_ADMITTED.iter().enumerate() {
            assert!(!super::admitted(r.module, r.function, r.arity), "{}:{}", r.module, r.function);
            assert!(
                crate::bif::lookup(atom::atom(r.module), atom::atom(r.function), r.arity).is_some(),
                "{}:{}/{} is not a registered BIF",
                r.module,
                r.function,
                r.arity
            );
            for o in &super::ARG_ADMITTED[i + 1..] {
                assert!(o != r, "{}:{} twice", r.module, r.function);
            }
        }
    }

    /// The argument patterns: `Nil` is `[]` only, `Atom` that atom only, `SelfPid` the caller's
    /// own pid only, `Pair` a 2-tuple tagged with that atom only, `Any` anything; the arity is
    /// the row's; a builtin with several rows admits what one of them admits.
    #[test]
    fn argument_rows_match_their_patterns() {
        let me = Eterm::from_pid(7);
        let other = Eterm::from_pid(8);
        let a = atom::atom;
        let adm = |m: &str, f: &str, args: &[Eterm]| super::admitted_call(m, f, me, args);
        assert!(adm("erlang", "finish_loading", &[Eterm::NIL]));
        assert!(!adm("erlang", "finish_loading", &[Eterm::small(0)]));
        assert!(!adm("erlang", "finish_loading", &[a("ok")]));
        // Not admitted (SYSTEM-LOGGER-F2): the receiver gets the runtime's error reports.
        assert!(!adm("erlang", "system_flag", &[a("system_logger"), a("logger")]));
        assert!(!adm("erlang", "system_flag", &[a("system_logger"), me]));
        assert!(!adm("erlang", "system_flag", &[a("schedulers_online"), Eterm::small(1)]));
        assert!(!adm("erlang", "system_flag", &[Eterm::NIL, a("logger")]));
        assert!(adm("erlang", "process_flag", &[a("trap_exit"), a("true")]));
        assert!(!adm("erlang", "process_flag", &[a("trap_exit"), a("false")]));
        assert!(!adm("erlang", "process_flag", &[a("priority"), a("low")]));
        // `process_info/2` and `scheduler_wall_time/1` enter with their owners' rows.
        assert!(!adm("erlang", "process_info", &[other, a("registered_name")]));
        assert!(!adm("erlang", "process_info", &[other, a("group_leader")]));
        assert!(!adm("erlang", "process_info", &[me, a("registered_name")]));
        assert!(!adm("erts_internal", "scheduler_wall_time", &[a("false")]));
        assert!(!adm("erlang", "process_info", &[me, a("current_stacktrace")]));
        // `SelfPid` (no row uses it yet): the caller's own pid only.
        assert!(super::arg_matches(super::ArgPat::SelfPid, me, me));
        assert!(!super::arg_matches(super::ArgPat::SelfPid, me, other));
        assert!(!adm("erlang", "process_info", &[me, a("messages")]));
        let mut p = crate::process::Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let pair = crate::heap::make_tuple(&mut p, &[a("monitor_nodes"), Eterm::NIL]);
        let wrong = crate::heap::make_tuple(&mut p, &[a("trap_exit"), Eterm::NIL]);
        assert!(adm("erlang", "process_flag", &[pair, a("true")]));
        assert!(!adm("erlang", "process_flag", &[pair, a("false")]));
        assert!(!adm("erlang", "process_flag", &[wrong, a("true")]));
        // Not admitted (PORT-FAMILY-F2, lead 12-17 14:27): the forwarded signals are arrivals.
        assert!(!adm("os", "set_signal", &[a("sigcont"), a("handle")]));
        assert!(!adm("os", "set_signal", &[a("sigwinch"), a("handle")]));
        assert!(!adm("os", "set_signal", &[a("sigint"), a("handle")]));
        assert!(!adm("os", "set_signal", &[a("sigcont"), a("ignore")]));
        assert!(adm("erlang", "display", &[Eterm::small(1)]));
        assert!(!adm("erlang", "exit", &[Eterm::from_pid(1), Eterm::OK]));
        for r in super::ARG_ADMITTED.iter() {
            assert!(!super::row_admits(r, me, &[]), "{}:{} with no arguments", r.module, r.function);
        }
    }

    /// `erlang:finish_loading([])` runs in a certified instance (`ok`, nothing to finish).
    #[test]
    fn finish_loading_of_nothing_runs_in_a_certified_instance() {
        let out = in_child("certified::tests::finish_loading_of_nothing_runs_in_a_certified_instance", || {
            let guard = crate::scheduler::TestProcGuard::register(990_903);
            let p = unsafe { guard.cell.proc_mut() };
            let idx = crate::bif::lookup(atom::atom("erlang"), atom::atom("finish_loading"), 1).unwrap();
            assert_eq!(crate::bif::call(p, idx, &[Eterm::NIL]), Ok(Eterm::OK));
            std::process::exit(0)
        });
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    }

    /// `erlang:finish_loading/1` of anything but `[]` ends a certified instance, as before.
    #[test]
    fn finish_loading_of_a_module_ends_a_certified_instance() {
        let out = in_child("certified::tests::finish_loading_of_a_module_ends_a_certified_instance", || {
            let guard = crate::scheduler::TestProcGuard::register(990_904);
            let p = unsafe { guard.cell.proc_mut() };
            let one = crate::heap::make_list(p, &[atom::atom("lists")]);
            call_by_mfa_on(p, "erlang", "finish_loading", &[one])
        });
        assert_gated(&out, "builtin erlang:finish_loading/1");
    }

    /// Calls `erlang:F(Args)` from a compiled process through `beamrt_apply_mfa_packed_thunk` (`packed`) or
    /// `beamrt_apply_mfa_thunk`, and answers `x0`.
    fn call_from_compiled_code(p: &mut crate::process::Process, packed: bool, f: &str, args: &[Eterm]) -> Eterm {
        for (i, arg) in args.iter().enumerate() {
            p.set_x(i, *arg);
        }
        let (m, f, arity) = (atom::atom("erlang"), atom::atom(f), args.len() as u64);
        let entry = if packed {
            let key = u64::from(m.atom_id()) | u64::from(f.atom_id()) << 16 | arity << 32;
            crate::rt_calls::call(p, crate::asm_ctx::beamrt_apply_mfa_packed_thunk as *const (), [key])
        } else {
            crate::rt_calls::call(p, crate::asm_ctx::beamrt_apply_mfa_thunk as *const (), [m.0, f.0, arity])
        };
        assert_eq!(entry, crate::exports::xret_addr() as u64);
        p.x(0)
    }

    /// Compiled code's dynamic `M:F(Args)` runs a builtin admitted by name and ends a certified instance at one
    /// that only an argument row admits, though its packed call runs it (twice: the second
    /// call finds what the first one left in the fast MFA cache).
    #[test]
    fn a_dynamic_call_takes_no_argument_row() {
        let out = in_child("certified::tests::a_dynamic_call_takes_no_argument_row", || {
            crate::exports::fast_mfa::enable();
            crate::rt_calls::exit_reason_of(|p| {
                for _ in 0..2 {
                    assert_eq!(call_from_compiled_code(p, true, "finish_loading", &[Eterm::NIL]), Eterm::OK);
                    assert_eq!(call_from_compiled_code(p, false, "display", &[Eterm::small(4343)]), Eterm::TRUE);
                }
                call_from_compiled_code(p, false, "finish_loading", &[Eterm::NIL]);
            });
            panic!("the builtin ran")
        });
        assert_gated(&out, "builtin erlang:finish_loading/1");
        assert_eq!(String::from_utf8_lossy(&out.stdout).matches("4343\n").count(), 2);
    }

    /// So does a call of an export fun, after the packed call as before it.
    #[test]
    fn a_call_of_an_export_fun_takes_no_argument_row() {
        let out = in_child("certified::tests::a_call_of_an_export_fun_takes_no_argument_row", || {
            crate::exports::fast_mfa::enable();
            crate::rt_calls::exit_reason_of(|p| {
                let mut call = |f: &str, arg: Eterm| {
                    let export = crate::heap::make_export(p, atom::atom("erlang"), atom::atom(f), 1);
                    p.set_x(0, arg);
                    let entry = crate::rt_calls::call(p, crate::asm_ctx::beamrt_apply_fun_thunk as *const (), [export.0, 1]);
                    assert_eq!(entry, crate::exports::xret_addr() as u64);
                    p.x(0)
                };
                for _ in 0..2 {
                    assert_eq!(call("display", Eterm::small(4343)), Eterm::TRUE);
                }
                call("finish_loading", Eterm::NIL);
            });
            panic!("the builtin ran")
        });
        assert_gated(&out, "builtin erlang:finish_loading/1");
        assert_eq!(String::from_utf8_lossy(&out.stdout).matches("4343\n").count(), 2);
    }

    /// The same through `erlang:apply/3`, which the resolver unwraps: the rule holds for the target.
    #[test]
    fn a_dynamic_call_of_apply_takes_no_argument_row() {
        let out = in_child("certified::tests::a_dynamic_call_of_apply_takes_no_argument_row", || {
            crate::rt_calls::exit_reason_of(|p| {
                let args = |p: &mut _| {
                    let list = crate::heap::make_list(p, &[Eterm::NIL]);
                    [atom::atom("erlang"), atom::atom("finish_loading"), list]
                };
                let packed = args(p);
                assert_eq!(call_from_compiled_code(p, true, "apply", &packed), Eterm::OK);
                println!("the packed call ran");
                let dynamic = args(p);
                call_from_compiled_code(p, false, "apply", &dynamic);
            });
            panic!("the builtin ran")
        });
        assert_gated(&out, "builtin erlang:finish_loading/1");
        assert!(String::from_utf8_lossy(&out.stdout).contains("the packed call ran\n"));
    }

    /// The name of an admitted builtin that the linked atom table lacks (a module attribute can hold one) ends a
    /// certified instance as the target of a dynamic call; a linked name runs, and an unlinked one of no builtin
    /// is `undef`.
    #[test]
    fn a_dynamic_call_of_a_builtin_by_an_unlinked_atom_ends_a_certified_instance() {
        let test = "certified::tests::a_dynamic_call_of_a_builtin_by_an_unlinked_atom_ends_a_certified_instance";
        let out = in_child_of(test, &["erlang", "display"], || {
            crate::exports::fast_mfa::enable();
            crate::rt_calls::exit_reason_of(|p| {
                assert!(super::admitted("erlang", "whereis", 1));
                assert_eq!(call_from_compiled_code(p, false, "display", &[Eterm::small(4343)]), Eterm::TRUE);
                let (m, f) = (atom::atom("erlang"), atom::atom("no_such_function"));
                let entry = crate::rt_calls::call(p, crate::asm_ctx::beamrt_apply_mfa_thunk as *const (), [m.0, f.0, 1]);
                assert_eq!((entry, Eterm(p.ctx.exc_reason)), (0, Eterm::from_atom(beamc_core::abi::ATOM_UNDEF)));
                println!("undef");
                call_from_compiled_code(p, false, "whereis", &[Eterm::OK]);
            });
            panic!("the builtin ran")
        });
        assert_gated(&out, "builtin erlang:whereis/1");
        assert!(String::from_utf8_lossy(&out.stdout).contains("4343\nundef\n"));
    }

    /// The targets `erlang:apply/3` unwraps to: arguments an argument row admits do not admit
    /// `erlang:process_flag/2` there.
    #[test]
    fn a_dynamic_call_of_apply_takes_no_admitted_arguments() {
        let out = in_child_of(
            "certified::tests::a_dynamic_call_of_apply_takes_no_admitted_arguments",
            &["erlang", "apply", "process_flag", "trap_exit"],
            || {
                crate::rt_calls::exit_reason_of(|p| {
                    let given = [atom::atom("trap_exit"), Eterm::TRUE];
                    assert!(super::arg_admitted(
                        "erlang",
                        "process_flag",
                        p.pid(),
                        &given
                    ));
                    let list = crate::heap::make_list(p, &given);
                    call_from_compiled_code(
                        p,
                        false,
                        "apply",
                        &[atom::atom("erlang"), atom::atom("process_flag"), list],
                    );
                });
                panic!("the builtin ran")
            },
        );
        assert_gated(&out, "builtin erlang:process_flag/2");
    }

    /// And a builtin's name the linked atom table lacks ends the instance as such a target; one of no builtin is `undef`.
    #[test]
    fn a_dynamic_call_of_apply_of_an_unlinked_atom() {
        let out = in_child_of(
            "certified::tests::a_dynamic_call_of_apply_of_an_unlinked_atom",
            &["erlang", "apply"],
            || {
                crate::rt_calls::exit_reason_of(|p| {
                    assert!(super::admitted("erlang", "whereis", 1));
                    let list = crate::heap::make_list(p, &[Eterm::OK]);
                    let (m, apply) = (atom::atom("erlang"), atom::atom("apply"));
                    for (i, arg) in [m, atom::atom("no_such_function"), list]
                        .into_iter()
                        .enumerate()
                    {
                        p.set_x(i, arg);
                    }
                    let entry = crate::rt_calls::call(
                        p,
                        crate::asm_ctx::beamrt_apply_mfa_thunk as *const (),
                        [m.0, apply.0, 3],
                    );
                    assert_eq!(
                        (entry, Eterm(p.ctx.exc_reason)),
                        (0, Eterm::from_atom(beamc_core::abi::ATOM_UNDEF))
                    );
                    println!("undef");
                    let list = crate::heap::make_list(p, &[Eterm::OK]);
                    call_from_compiled_code(p, false, "apply", &[m, atom::atom("whereis"), list]);
                });
                panic!("the builtin ran")
            },
        );
        assert_gated(&out, "builtin erlang:whereis/1");
        assert!(String::from_utf8_lossy(&out.stdout).contains("undef\n"));
    }

    /// The same for `erlang:apply/3`, which is not in the BIF index.
    #[test]
    fn a_dynamic_call_of_apply_by_an_unlinked_atom_ends_a_certified_instance() {
        let test = "certified::tests::a_dynamic_call_of_apply_by_an_unlinked_atom_ends_a_certified_instance";
        let out = in_child_of(test, &["erlang", "display"], || {
            crate::rt_calls::exit_reason_of(|p| {
                let list = crate::heap::make_list(p, &[Eterm::NIL]);
                call_from_compiled_code(p, false, "apply", &[atom::atom("erlang"), atom::atom("display"), list]);
            });
            panic!("the call ran")
        });
        assert_gated(&out, "builtin erlang:apply/3");
    }

    /// `erlang:system_flag(system_logger, Pid)` ends a certified instance (SYSTEM-LOGGER-F2: the
    /// receiver would get the runtime's error reports, an arrival outside F0).
    #[test]
    fn system_flag_system_logger_ends_a_certified_instance() {
        let out = in_child("certified::tests::system_flag_system_logger_ends_a_certified_instance", || {
            let guard = crate::scheduler::TestProcGuard::register(990_905);
            let p = unsafe { guard.cell.proc_mut() };
            let pid = p.pid();
            call_by_mfa_on(p, "erlang", "system_flag", &[atom::atom("system_logger"), pid])
        });
        assert_gated(&out, "builtin erlang:system_flag/2");
    }

    /// `erlang:system_flag/2` of another flag ends a certified instance, as before.
    #[test]
    fn system_flag_other_flags_end_a_certified_instance() {
        let out = in_child("certified::tests::system_flag_other_flags_end_a_certified_instance", || {
            call_by_mfa("erlang", "system_flag", &[atom::atom("schedulers_online"), Eterm::small(1)])
        });
        assert_gated(&out, "builtin erlang:system_flag/2");
    }

    #[test]
    fn an_unadmitted_direct_slot_ends_a_certified_instance() {
        let out = in_child("certified::tests::an_unadmitted_direct_slot_ends_a_certified_instance", || {
            let slot = crate::bif::DIRECT_BIFS
                .iter()
                .find(|s| !s.family && (s.module, s.name, s.arity) == ("erlang", "exit", 2))
                .expect("erlang:exit/2 is a core direct slot");
            crate::bif_fast::gate_direct(slot, Eterm::from_pid(1), &[Eterm::from_pid(1), Eterm::OK]);
            panic!("the slot ran")
        });
        assert_gated(&out, "builtin erlang:exit/2");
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
            assert!(!crate::nif::module_may_override(&crate::nif::NIF_MODULES, m));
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
            let (m, f) = (atom::atom("erlang"), atom::atom("finish_after_on_load"));
            crate::bif::gate_by_name(crate::bif::lookup(m, f, 2).unwrap(), m, f);
            panic!("returned")
        });
        assert_gated(&out, "builtin erlang:finish_after_on_load/2");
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

    const XENTRY: u32 = 0x4560;

    /// A program `gate_funs` with one local fun, at `XENTRY`, with one free variable.
    fn install_a_local_fun() {
        let atom_id = |name| atom::atom(name).atom_id();
        let row = LocalFunEntry {
            xentry: XENTRY,
            num_free: 1,
            mod_atom: atom_id("gate_funs"),
            fun_atom: atom_id("-main/0-fun-0-"),
            old_index: 3,
            new_index: 3,
            old_uniq: 77,
        };
        crate::program::install_module_with_funs(row.mod_atom, Vec::leak(vec![row]));
    }

    /// `beamrt_make_fun`'s body, on a process whose `x0` is 5.
    fn make_fun(xentry: u32, arity: u64, nfree: u64) -> Eterm {
        let guard = crate::scheduler::TestProcGuard::register(990_903);
        let p = unsafe { guard.cell.proc_mut() };
        p.set_x(0, Eterm::small(5));
        Eterm(crate::exports::make_fun_impl(&mut p.ctx, xentry.into(), arity, nfree))
    }

    #[test]
    fn make_fun_without_a_row_ends_a_certified_instance() {
        let out = in_child("certified::tests::make_fun_without_a_row_ends_a_certified_instance", || {
            install_a_local_fun();
            make_fun(XENTRY + 8, 2, 1);
            panic!("made")
        });
        assert_gated(&out, "local fun undefined:-fun-/2");
    }

    /// The row has to be the one for the number of free variables, too.
    #[test]
    fn make_fun_with_another_capture_count_ends_a_certified_instance() {
        let out = in_child(
            "certified::tests::make_fun_with_another_capture_count_ends_a_certified_instance",
            || {
                install_a_local_fun();
                make_fun(XENTRY, 2, 0);
                panic!("made")
            },
        );
        assert_gated(&out, "local fun undefined:-fun-/2");
    }

    /// A fun of the program is made with its row's identity, and read back from the external
    /// format as itself.
    #[test]
    fn a_fun_of_the_program_is_made_and_decoded_in_a_certified_instance() {
        let out = in_child(
            "certified::tests::a_fun_of_the_program_is_made_and_decoded_in_a_certified_instance",
            || {
                install_a_local_fun();
                let guard = crate::scheduler::TestProcGuard::register(990_904);
                let p = unsafe { guard.cell.proc_mut() };
                p.set_x(0, Eterm::small(5));
                let fun = Eterm(crate::exports::make_fun_impl(&mut p.ctx, XENTRY.into(), 2, 1));
                let entry = |fun: Eterm| unsafe { &*(fun.word(0) as *const crate::term::FunEntry) };
                let fe = entry(fun);
                assert_eq!((fe.code(), fe.arity, fe.num_free, fe.index, fe.uniq), (XENTRY as usize, 2, 1, 3, 77));
                assert_eq!((Eterm(fe.module), Eterm(fe.name)), (atom::atom("gate_funs"), atom::atom("-main/0-fun-0-")));
                let bytes = crate::dist::etf::encode(fun.0).expect("encoded");
                let mut heap = crate::nif::heap::Heap::new();
                let back = Eterm(crate::dist::etf::decode(&bytes, &mut heap).expect("decoded"));
                assert!(std::ptr::eq(entry(back), fe));
                std::process::exit(0)
            },
        );
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    }

    /// `131, NEW_FUN_EXT`: the program's fun as it is written out, but for the code address in the
    /// 16-byte fingerprint (`XENTRY + 8`), as another program would have written its own.
    const FOREIGN_FUN: &[u8] = &[
        131, 112, 0, 0, 0, 74, 2, 0, 0, 0, 77, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0x45, 0x68, 0, 0, 0, 3, 0, 0, 0, 1, //
        119, 9, b'g', b'a', b't', b'e', b'_', b'f', b'u', b'n', b's', 97, 3, 97, 77, //
        88, 119, 13, b'n', b'o', b'n', b'o', b'd', b'e', b'@', b'n', b'o', b'h', b'o', b's', b't', 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 97, 5,
    ];

    #[test]
    fn decoding_a_fun_of_another_program_ends_a_certified_instance() {
        let out = in_child(
            "certified::tests::decoding_a_fun_of_another_program_ends_a_certified_instance",
            || {
                install_a_local_fun();
                let own = crate::dist::etf::encode(make_fun(XENTRY, 2, 1).0).expect("encoded");
                assert_eq!(own.iter().zip(FOREIGN_FUN).filter(|(a, b)| a != b).count(), 1);
                let result = crate::dist::etf::decode(FOREIGN_FUN, &mut crate::nif::heap::Heap::new());
                panic!("decoded: {result:?}")
            },
        );
        assert_gated(&out, "local fun gate_funs:-remote_fun-/2");
    }

    /// Without the flag neither place ends the instance: the same bytes decode to a fun without code.
    #[test]
    fn an_uncertified_instance_decodes_a_fun_of_another_program() {
        let mut heap = crate::nif::heap::Heap::new();
        let fun = Eterm(crate::dist::etf::decode(FOREIGN_FUN, &mut heap).expect("decoded"));
        let fe = crate::term::fun_view(fun).0.entry();
        assert_eq!((fe.code(), fe.arity, fe.num_free), (0, 2, 1));
    }

    #[test]
    fn the_admitted_list_is_f0_builtins() {
        for e in beamc_core::mach_verify::linear::table::ADMITTED {
            assert!(super::admitted(e.module, e.function, e.arity));
        }
        assert!(super::admitted("erlang", "load_nif", 2));
        // Admitted only for some arguments (`ARG_ADMITTED`, row family §4/§6), not by name.
        assert!(!super::admitted("erlang", "finish_loading", 1));
        assert!(!super::admitted("erlang", "system_flag", 2));
        assert!(super::arg_rows("erlang", "finish_loading", 1).next().is_some());
        assert!(super::arg_rows("erlang", "system_flag", 2).next().is_none());
        assert!(super::arg_rows("erlang", "system_flag", 1).next().is_none());
        assert!(!super::admitted("erlang", "apply", 3));
        assert!(!super::enabled(), "an instance without the descriptor flag is not certified");
    }
}
