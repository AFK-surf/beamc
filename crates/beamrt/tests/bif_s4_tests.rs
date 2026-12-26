//! Debug, trace and closed-world contracts through the public runtime BIF registry.

mod common;

#[path = "../../beamc-driver/tests/common/otp29.rs"]
mod otp29;

use beamrt::atom::atom;
use beamrt::bif::{BifResult, Exc};
use beamrt::heap::TermAlloc;
use beamrt::term::{self, Eterm as E};
use beamrt::{Proc, SpawnOpts};
use common::{checked, spawn_and_wait};
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::time::Duration;

static TRACE_GLOBALS: Mutex<()> = Mutex::new(());

fn run(test: impl FnOnce(&mut Proc) + Send + 'static) {
    beamrt::bif::link_all_bif_families();
    let exit = spawn_and_wait(test, SpawnOpts::default());
    assert_eq!(
        exit.term,
        E::NORMAL,
        "test process exited with {}",
        exit.term
    );
}

fn bif(p: &mut Proc, module: &str, function: &str, args: &[E]) -> E {
    p.call_bif(module, function, args)
        .unwrap_or_else(|err| panic!("{module}:{function}/{} raised {}", args.len(), err.reason))
}

fn debug(p: &mut Proc, function: &str, args: &[E]) -> E {
    bif(p, "erts_debug", function, args)
}

fn erlang(p: &mut Proc, function: &str, args: &[E]) -> E {
    bif(p, "erlang", function, args)
}

fn result(p: &mut Proc, call: BifResult) -> E {
    match call {
        Ok(value) => value,
        Err(Exc { class, reason }) => {
            let class = Exc { class, reason }.class_atom();
            p.tuple(&[class, reason])
        }
    }
}

fn recv(p: &mut Proc) -> E {
    p.receive_any(Some(Duration::from_secs(5)))
        .expect("expected a BIF notification")
}

#[test]
fn copies_a_heap_dag_with_its_sharing_and_offheap_payload() {
    run(|p| {
        let blob = p.binary(&[0x29; 80]);
        let pair = p.tuple(&[atom("leaf"), blob]);
        let shared = p.cons(pair, E::NIL);
        let original = p.tuple(&[shared, shared]);
        let flat = debug(p, "flat_size", &[original]).small_value();
        let unique = debug(p, "size_shared", &[original]).small_value();
        assert_eq!(flat, 19);
        assert_eq!(unique, 11);

        let copy = debug(p, "copy_shared", &[original, E::FALSE]);
        assert!(term::eq_exact(original, copy));
        assert_eq!(debug(p, "same", &[original, copy]), E::FALSE);
        let [left, right] = copy.tuple_elems() else {
            panic!("expected copied tuple")
        };
        assert_eq!(debug(p, "same", &[*left, *right]), E::TRUE);
        assert_eq!(debug(p, "same", &[*left, shared]), E::FALSE);

        let root = p.push_root(copy);
        p.gc(true);
        let copy = p.root(root);
        let [left, right] = copy.tuple_elems() else {
            panic!("expected copied tuple")
        };
        assert_eq!(debug(p, "same", &[*left, *right]), E::TRUE);
        assert_eq!(
            beamrt::binary::to_bytes(left.head().tuple_elems()[1]),
            vec![0x29; 80]
        );
    });
}

#[test]
fn unaligned_sub_binaries_keep_bytes_tail_bits_and_offsets() {
    run(|p| {
        let text = p.binary(b"-9223372036854775808");
        let raw = p.binary(&[0xA0]);
        let partial = beamrt::heap::make_sub_binary(p.process(), raw, 0, 3);
        for offset in 1..=7 {
            for src in [text, partial] {
                let shifted = debug(p, "unaligned_bitstring", &[src, E::small(offset)]);
                assert!(term::eq_exact(shifted, src));
                assert_eq!(shifted.subtag(), beamc_core::abi::HDR_SUB_BIN);
                assert_eq!(beamrt::binary::parts(shifted).1, offset as u64);
            }
            let shifted = debug(p, "unaligned_bitstring", &[text, E::small(offset)]);
            assert_eq!(
                erlang(p, "binary_to_integer", &[shifted]).to_string(),
                "-9223372036854775808"
            );
        }
        for offset in [-1, 0, 8, 256] {
            assert_eq!(
                p.call_bif(
                    "erts_debug",
                    "unaligned_bitstring",
                    &[text, E::small(offset)]
                ),
                Err(Exc::badarg())
            );
        }
    });
}

#[test]
fn debug_decodes_cache_refs_and_reports_the_real_hamt() {
    run(|p| {
        let cache = p.tuple(&[atom("cached")]);
        let etf = p.binary(&[131, 104, 2, 82, 0, 97, 42, 0]);
        let decoded = debug(p, "dist_ext_to_term", &[cache, etf]);
        assert_eq!(decoded.to_string(), "{cached,42}");
        let malformed = p.binary(&[131, 82, 1]);
        assert_eq!(
            p.call_bif("erts_debug", "dist_ext_to_term", &[cache, malformed]),
            Err(Exc::badarg())
        );
        let pairs: Vec<_> = (1..=100).map(|n| (E::small(n), E::small(-n))).collect();
        let map = beamrt::map::from_pairs(p.process(), &pairs);
        let info = debug(p, "map_info", &[map]);
        let items: Vec<_> = info.list_iter().collect();
        assert_eq!(items[0].tuple_elems()[0], atom("depth"));
        assert!(items[0].tuple_elems()[1].small_value() > 1);
        let [leafs, count, histogram] = items[4].tuple_elems() else {
            panic!("missing leaf histogram")
        };
        assert_eq!(*leafs, atom("leafs"));
        assert_eq!(*count, E::small(100));
        assert_eq!(
            histogram
                .tuple_elems()
                .iter()
                .map(|n| n.small_value())
                .sum::<i64>(),
            100
        );
        let flat = beamrt::map::from_pairs(p.process(), &pairs[..1]);
        assert_eq!(
            p.call_bif("erts_debug", "map_info", &[flat]),
            Err(Exc::badarg())
        );
    });
}

#[test]
fn map_info_rejects_malformed_hamt_nodes() {
    run(|p| {
        let node = |p: &mut Proc, payload: &[E]| {
            let words = p.process().alloc_words(1 + payload.len());
            // Give the diagnostic a real boxed allocation with an invalid
            // HAMT shape. Every word it can read is initialized.
            unsafe {
                *words = term::header(beamc_core::abi::HDR_MAP, payload.len());
                for (index, field) in payload.iter().enumerate() {
                    *words.add(1 + index) = field.raw();
                }
            }
            E::make_boxed(words)
        };
        let missing_meta = node(p, &[]);
        let missing_root_size = node(p, &[E::small(2)]);
        let empty_bitmap = node(p, &[E::small(2), E::small(0)]);
        let mut fields = vec![E::small(2), E::small(33)];
        fields.extend([E::NIL; 33]);
        let oversized_bitmap = node(p, &fields);
        // Collision metadata with a zero pair count.
        let empty_collision = node(p, &[E::small(3)]);
        let unexpected_child = node(p, &[E::small(6), E::small(1), E::TRUE]);
        let mut child = p.cons(E::small(1), E::small(2));
        for _ in 0..18 {
            child = node(p, &[E::small(5), child]);
        }
        let too_deep = node(p, &[E::small(6), E::small(1), child]);
        for malformed in [
            missing_meta,
            missing_root_size,
            empty_bitmap,
            oversized_bitmap,
            empty_collision,
            unexpected_child,
            too_deep,
        ] {
            assert_eq!(
                p.call_bif("erts_debug", "map_info", &[malformed]),
                Err(Exc::badarg())
            );
        }
    });
}

#[test]
fn dirty_debug_bifs_enter_the_matching_runtime_pool() {
    run(|p| {
        let query = [atom("scheduler"), atom("type")];
        assert_eq!(
            debug(p, "dirty", &[atom("normal"), query[0], query[1]]),
            atom("normal")
        );
        let runtime = beamrt::runtime();
        let cpu_steps = runtime
            .dirty_cpu
            .executed
            .load(std::sync::atomic::Ordering::Relaxed);
        let io_steps = runtime
            .dirty_io
            .executed
            .load(std::sync::atomic::Ordering::Relaxed);
        assert_eq!(debug(p, "dirty_cpu", &query), atom("dirty_cpu"));
        assert_eq!(debug(p, "dirty_io", &query), atom("dirty_io"));
        assert!(
            runtime
                .dirty_cpu
                .executed
                .load(std::sync::atomic::Ordering::Relaxed)
                > cpu_steps
        );
        assert!(
            runtime
                .dirty_io
                .executed
                .load(std::sync::atomic::Ordering::Relaxed)
                > io_steps
        );
        let pid = p.pid();
        assert_eq!(debug(p, "dirty_io", &[atom("send"), pid]), E::OK);
        assert_eq!(recv(p).tuple_elems(), &[E::OK, pid]);
        assert_eq!(
            p.call_bif(
                "erts_debug",
                "dirty_cpu",
                &[atom("error"), atom("badarith")]
            ),
            Err(Exc::badarith())
        );
    });
}

#[test]
fn sequential_trace_print_reaches_the_tracer_and_sessions_follow_resource_lifetime() {
    let _guard = TRACE_GLOBALS.lock().unwrap_or_else(|err| err.into_inner());
    run(|p| {
        let pid = p.pid();
        let tracer = p.spawn(checked(pid, move |q| {
            let event = recv(q);
            q.send(pid, event);
        }));
        assert_eq!(
            erlang(p, "system_flag", &[atom("sequential_tracer"), tracer]),
            E::FALSE
        );
        assert_eq!(erlang(p, "seq_trace", &[atom("print"), E::TRUE]), E::FALSE);
        let label = p.tuple(&[atom("label"), E::small(10)]);
        assert_eq!(erlang(p, "seq_trace", &[atom("label"), label]), E::small(0));
        p.gc(true);

        assert_eq!(
            erlang(p, "seq_trace_print", &[atom("wrong"), atom("msg")]),
            E::FALSE
        );
        assert_eq!(erlang(p, "seq_trace_print", &[atom("msg")]), E::TRUE);
        let event = recv(p);
        let [kind, label, details] = event.tuple_elems() else {
            panic!("invalid sequential trace event")
        };
        assert_eq!(*kind, atom("seq_trace"));
        assert_eq!(label.tuple_elems(), &[atom("label"), E::small(10)]);
        let [operation, serial, sender, receiver, message] = details.tuple_elems() else {
            panic!("invalid print event")
        };
        assert_eq!(*operation, atom("print"));
        assert_eq!(serial.tuple_elems(), &[E::small(0), E::small(1)]);
        assert_eq!((*sender, *receiver, *message), (pid, E::NIL, atom("msg")));
        erlang(p, "system_flag", &[atom("sequential_tracer"), E::FALSE]);
        erlang(p, "system_flag", &[atom("reset_seq_trace"), E::TRUE]);

        let session = bif(
            p,
            "erts_internal",
            "trace_session_create",
            &[atom("test"), pid, E::NIL],
        );
        let root = p.push_root(session);
        p.gc(true);
        let session = p.root(root);
        let weak = session.tuple_elems()[1];
        let other = bif(
            p,
            "erts_internal",
            "trace_session_create",
            &[atom("other"), E::UNDEFINED, E::NIL],
        );
        let sessions = bif(
            p,
            "erts_internal",
            "trace_info",
            &[atom("any"), atom("any"), atom("session")],
        );
        let names: Vec<_> = sessions.tuple_elems()[1]
            .list_iter()
            .map(|session| session.tuple_elems()[0])
            .collect();
        assert_eq!(names, [atom("test"), atom("other"), atom("legacy")]);
        assert_eq!(
            bif(p, "erts_internal", "trace_session_destroy", &[other]),
            E::TRUE
        );
        assert_eq!(
            bif(
                p,
                "erts_internal",
                "trace_info",
                &[weak, pid, atom("flags")]
            )
            .to_string(),
            "{flags,[]}"
        );
        assert_eq!(
            bif(p, "erts_internal", "trace_session_destroy", &[session]),
            E::TRUE
        );
        assert_eq!(
            bif(p, "erts_internal", "trace_session_destroy", &[session]),
            E::FALSE
        );
        assert_eq!(
            p.call_bif("erts_internal", "trace_info", &[weak, pid, atom("flags")]),
            Err(Exc::badarg())
        );
        p.pop_root();

        let session = bif(
            p,
            "erts_internal",
            "trace_session_create",
            &[atom("auto"), pid, E::NIL],
        );
        p.push_root(session.tuple_elems()[1]);
        p.gc(true);
        let weak = p.pop_root().unwrap();
        assert_eq!(
            p.call_bif("erts_internal", "trace_info", &[weak, pid, atom("flags")]),
            Err(Exc::badarg())
        );
    });
}

#[test]
fn delivered_notification_and_driver_monitor_use_the_returned_reference() {
    run(|p| {
        let pid = p.pid();
        let reference = erlang(p, "trace_delivered", &[pid]);
        let message = recv(p);
        let expected = p.tuple(&[atom("trace_delivered"), pid, reference]);
        assert!(term::eq_exact(message, expected));

        let driver = atom("s4_missing_driver");
        let target = p.tuple(&[driver, atom("loaded")]);
        let reference = bif(p, "erl_ddll", "monitor", &[atom("driver"), target]);
        let message = recv(p);
        let expected = p.tuple(&[
            atom("DOWN"),
            reference,
            atom("driver"),
            driver,
            atom("unloaded"),
        ]);
        assert!(term::eq_exact(message, expected));
        assert_eq!(bif(p, "erl_ddll", "demonitor", &[reference]), E::TRUE);
        assert_eq!(
            bif(p, "erl_ddll", "loaded_drivers", &[]).to_string(),
            "{ok,[]}"
        );
        assert_eq!(
            bif(p, "erl_ddll", "try_load", &[atom("."), driver, E::NIL]).to_string(),
            "{error,no_ddll_available}"
        );
        assert_eq!(
            bif(p, "erl_ddll", "try_unload", &[driver, E::NIL]).to_string(),
            "{error,not_loaded}"
        );
    });
}

fn otp_eval(code: &str) -> Option<String> {
    let explicit = std::env::var_os("BEAMC_OTP_ERL");
    let shelf = std::env::var_os("HOME")
        .map(|home| PathBuf::from(home).join(".cache/shelf/otp-29.1.2/bin/erl"));
    let erl = explicit
        .as_ref()
        .map(PathBuf::from)
        .or_else(|| shelf.filter(|path| path.is_file()))
        .unwrap_or_else(|| "erl".into());
    let script = format!(
        r#"
        VersionFile = filename:join([code:root_dir(), "releases", erlang:system_info(otp_release), "OTP_VERSION"]),
        case file:read_file(VersionFile) of
            {{ok, <<"29.1.2", _/binary>>}} -> ok;
            Other -> io:format("OTP version file: ~w~n", [Other]), halt(77)
        end,
        {code}
    "#
    );
    let output = Command::new(&erl)
        .args(["+S", "2", "-noshell", "-eval", &script])
        .output();
    let output = match output {
        Ok(output) if output.status.code() != Some(77) || explicit.is_some() => output,
        Ok(_) => {
            otp29::missing("erl of OTP 29.1.2");
            return None;
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound && explicit.is_none() => {
            otp29::missing("erl of OTP 29.1.2");
            return None;
        }
        Err(error) => panic!("failed to run {}: {error}", erl.display()),
    };
    assert!(
        output.status.success(),
        "{}: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let output = String::from_utf8(output.stdout).unwrap();
    Some(
        output
            .lines()
            .find_map(|line| line.strip_prefix("S4="))
            .expect("missing OTP result")
            .to_owned(),
    )
}

#[test]
fn matches_otp_29_1_2_on_supported_paths() {
    let _guard = TRACE_GLOBALS.lock().unwrap_or_else(|err| err.into_inner());
    let expected = otp_eval(
        r#"
        Check = fun(F) -> try F() catch C:R -> {C,R} end end,
        N = erlang:phash2(self()),
        U = {leaf,N},
        T = {U,U,9},
        C = erts_debug:copy_shared(T,false),
        Disabled = Check(fun() -> erts_debug:get_internal_state(available_internal_state) end),
        Prev = erts_debug:set_internal_state(available_internal_state,true),
        Enabled = erts_debug:get_internal_state(available_internal_state),
        Re = Check(fun() -> erts_debug:set_internal_state(s4_nonexistent,0) end),
        Status = erts_debug:get_internal_state({process_status,self()}),
        Restore = erts_debug:set_internal_state(available_internal_state,false),
        Seq0 = erlang:seq_trace_info(serial),
        Old = erlang:seq_trace(serial,{3,9}),
        P = erlang:seq_trace_print(msg),
        Seq1 = erlang:seq_trace_info(serial),
        D = erlang:trace_delivered(self()),
        Delivered = receive {trace_delivered,This,D} when This =:= self() -> true after 5000 -> false end,
        {ok, Drivers} = erl_ddll:loaded_drivers(),
        % beamrt implements OTP's no-DTrace behavior. DTrace-enabled reference
        % builds such as Homebrew OTP use a different tag data contract.
        Tags = case erlang:system_info(dynamic_trace) of
            none ->
                [erlang:dt_get_tag(),erlang:dt_get_tag_data(),erlang:dt_put_tag(x),
                 erlang:dt_spread_tag(false),erlang:dt_restore_tag(true),
                 erlang:dt_append_vm_tag_data([tag]),erlang:dt_prepend_vm_tag_data([tag])];
            _ -> [undefined,undefined,undefined,true,true,[tag],[tag]]
        end,
        io:format("S4=~w\n",[[
          erts_debug:flat_size(T),erts_debug:size_shared(T),erts_debug:same(T,C),
          erts_debug:same(element(1,C),element(2,C)),
          binary_to_integer(erts_debug:unaligned_bitstring(<<"-71">>,5)),
          erts_debug:dist_ext_to_term({cached},<<131,82,0>>),
          Disabled,Prev,Enabled,Re,Status,Restore,Seq0,Old,P,Seq1,Delivered
        ] ++ Tags ++ [
          erts_debug:dirty(normal,scheduler,type),erts_debug:dirty_cpu(scheduler,type),
          erts_debug:dirty_io(scheduler,type),erts_debug:lcnt_clear(),
          is_list(Drivers),erl_ddll:try_unload(s4_missing_driver,[]),
          erl_debugger:supported(),Check(fun() -> erl_debugger:whereis() end),
          erlang:check_old_code(s4_missing_module),erlang:finish_loading([])
        ]]), halt().
    "#,
    );
    run(move |p| {
        let leaf = p.tuple(&[atom("leaf"), E::small(42)]);
        let original = p.tuple(&[leaf, leaf, E::small(9)]);
        let copy = debug(p, "copy_shared", &[original, E::FALSE]);
        let copy_parts = copy.tuple_elems();
        let raw = p.binary(b"-71");
        let shifted = debug(p, "unaligned_bitstring", &[raw, E::small(5)]);
        let cache = p.tuple(&[atom("cached")]);
        let ext = p.binary(&[131, 82, 0]);
        let key = atom("available_internal_state");
        let disabled = p.call_bif("erts_debug", "get_internal_state", &[key]);
        let disabled = result(p, disabled);
        let prev = debug(p, "set_internal_state", &[key, E::TRUE]);
        let enabled = debug(p, "get_internal_state", &[key]);
        let unsupported = p.call_bif(
            "erts_debug",
            "set_internal_state",
            &[atom("s4_nonexistent"), E::small(0)],
        );
        let unsupported = result(p, unsupported);
        let query = p.tuple(&[atom("process_status"), p.pid()]);
        let status = debug(p, "get_internal_state", &[query]);
        let restore = debug(p, "set_internal_state", &[key, E::FALSE]);
        let seq0 = erlang(p, "seq_trace_info", &[atom("serial")]);
        let serial = p.tuple(&[E::small(3), E::small(9)]);
        let old = erlang(p, "seq_trace", &[atom("serial"), serial]);
        let printed = erlang(p, "seq_trace_print", &[atom("msg")]);
        let seq1 = erlang(p, "seq_trace_info", &[atom("serial")]);
        let pid = p.pid();
        let reference = erlang(p, "trace_delivered", &[pid]);
        let notification = recv(p);
        let wanted = p.tuple(&[atom("trace_delivered"), pid, reference]);
        let delivered = E::from_bool(term::eq_exact(notification, wanted));
        let tag = p.list(&[atom("tag")]);
        let drivers = bif(p, "erl_ddll", "loaded_drivers", &[]);
        assert_eq!(drivers.tuple_elems()[0], E::OK);
        let debugger = p.call_bif("erl_debugger", "whereis", &[]);
        let debugger = result(p, debugger);
        let values = [
            debug(p, "flat_size", &[original]),
            debug(p, "size_shared", &[original]),
            debug(p, "same", &[original, copy]),
            debug(p, "same", &[copy_parts[0], copy_parts[1]]),
            erlang(p, "binary_to_integer", &[shifted]),
            debug(p, "dist_ext_to_term", &[cache, ext]),
            disabled,
            prev,
            enabled,
            unsupported,
            status,
            restore,
            seq0,
            old,
            printed,
            seq1,
            delivered,
            erlang(p, "dt_get_tag", &[]),
            erlang(p, "dt_get_tag_data", &[]),
            erlang(p, "dt_put_tag", &[atom("x")]),
            erlang(p, "dt_spread_tag", &[E::FALSE]),
            erlang(p, "dt_restore_tag", &[E::TRUE]),
            erlang(p, "dt_append_vm_tag_data", &[tag]),
            erlang(p, "dt_prepend_vm_tag_data", &[tag]),
            debug(
                p,
                "dirty",
                &[atom("normal"), atom("scheduler"), atom("type")],
            ),
            debug(p, "dirty_cpu", &[atom("scheduler"), atom("type")]),
            debug(p, "dirty_io", &[atom("scheduler"), atom("type")]),
            debug(p, "lcnt_clear", &[]),
            E::from_bool(drivers.tuple_elems()[1].proper_list_len().is_some()),
            bif(
                p,
                "erl_ddll",
                "try_unload",
                &[atom("s4_missing_driver"), E::NIL],
            ),
            bif(p, "erl_debugger", "supported", &[]),
            debugger,
            erlang(p, "check_old_code", &[atom("s4_missing_module")]),
            erlang(p, "finish_loading", &[E::NIL]),
        ];
        let actual = p.list(&values).to_string();
        let expected = expected.as_deref().unwrap_or(
            "[10,7,false,true,-71,cached,{error,undef},false,true,{error,badarg},running,true,[],{0,0},true,{serial,{3,10}},true,undefined,undefined,undefined,true,true,[tag],[tag],normal,dirty_cpu,dirty_io,error,true,{error,not_loaded},false,{error,undef},false,ok]",
        );
        assert_eq!(actual, expected);

        let source = p.binary(b"FOR1");
        let disabled = bif(
            p,
            "erts_internal",
            "prepare_loading",
            &[atom("module"), source],
        );
        assert_eq!(
            disabled.to_string(),
            "{error,dynamic_code_loading_disabled}"
        );
    });
}

#[test]
fn trace_requests_without_events_here_are_notsup() {
    let _guard = TRACE_GLOBALS.lock().unwrap_or_else(|err| err.into_inner());
    run(|p| {
        let notsup = p.tuple(&[atom("error"), atom("notsup")]);
        let pid = p.pid();
        let mfa = p.tuple(&[atom("lists"), atom("reverse"), E::small(1)]);
        let wild = p.tuple(&[atom("_"), atom("_"), atom("_")]);
        let return_trace = p.tuple(&[atom("return_trace")]);
        let body = p.list(&[return_trace]);
        let clause = p.tuple(&[atom("_"), E::NIL, body]);
        let spec = p.list(&[clause]);
        let global = p.list(&[atom("global")]);
        let local = p.list(&[atom("local")]);
        let running = p.list(&[atom("running")]);
        let all = p.list(&[atom("all")]);
        let procs = p.list(&[atom("procs")]);
        let cases: Vec<(&str, Vec<E>)> = vec![
            // Return events need a return frame in compiled code.
            ("trace_pattern", vec![mfa, spec, global]),
            ("trace_pattern", vec![mfa, E::TRUE, local]),
            ("trace_pattern", vec![wild, E::TRUE, global]),
            ("trace", vec![pid, E::TRUE, running]),
            ("trace", vec![pid, E::TRUE, all]),
            ("trace", vec![atom("ports"), E::TRUE, procs]),
        ];
        for (function, args) in cases {
            let call = p.call_bif("erts_internal", function, &args);
            let got = result(p, call);
            assert!(term::eq_exact(got, notsup), "{function}: {got}");
        }
        // A session never holds flags or patterns: clearing through one answers.
        let session = bif(p, "erts_internal", "trace_session_create", &[atom("clear_test"), pid, E::NIL]);
        let root = p.push_root(session);
        let session = p.root(root);
        let call = p.call_bif("erts_internal", "trace", &[session, pid, E::FALSE, procs]);
        assert_eq!(result(p, call), E::small(1));
        let session = p.root(root);
        let call = p.call_bif("erts_internal", "trace_pattern", &[session, mfa, E::FALSE, E::NIL]);
        assert_eq!(result(p, call), E::small(1));
        let session = p.root(root);
        let call = p.call_bif("erts_internal", "trace", &[session, pid, E::TRUE, procs]);
        let got = result(p, call);
        assert!(term::eq_exact(got, notsup), "session enable: {got}");
        // Clearing every pattern (`recon_trace:clear/0`) answers.
        let flags = p.list(&[atom("local"), atom("meta"), atom("call_count"), atom("call_time")]);
        let call = p.call_bif("erts_internal", "trace_pattern", &[wild, E::FALSE, flags]);
        assert!(result(p, call).is_small());
        // Clearing what is not set, or flags without events here, still answers.

        let call = p.call_bif("erts_internal", "trace_pattern", &[mfa, E::FALSE, local]);
        assert_eq!(result(p, call), E::small(1));
        let call = p.call_bif("erts_internal", "trace", &[pid, E::FALSE, all]);
        assert_eq!(result(p, call), E::small(1));
        let bad = p.list(&[atom("no_such_flag")]);
        let call = p.call_bif("erts_internal", "trace", &[pid, E::TRUE, bad]);
        let badarg = p.tuple(&[atom("error"), atom("badarg")]);
        let got = result(p, call);
        assert!(term::eq_exact(got, badarg), "{got}");
    });
}

/// `{Name, Current, LastMax, Max}` of `name` in a proplist.
fn quad_of(list: E, name: &str) -> (i64, i64) {
    let item = list
        .list_iter()
        .find(|t| t.is_tuple() && t.tuple_elems()[0] == atom(name))
        .unwrap_or_else(|| panic!("{name} missing in {list}"));
    let elems = item.tuple_elems();
    (elems[1].small_value(), elems[3].small_value())
}

fn prop(list: E, name: &str) -> E {
    list.list_iter()
        .find(|t| t.is_tuple() && t.tuple_elems()[0] == atom(name))
        .unwrap_or_else(|| panic!("{name} missing in {list}"))
        .tuple_elems()[1]
}

#[test]
fn allocator_info_reports_heap_blocks_and_their_carriers() {
    run(|p| {
        let item = p.tuple(&[atom("allocator"), atom("eheap_alloc")]);
        let info = erlang(p, "system_info", &[item]);
        let instance = info.head();
        assert_eq!(instance.tuple_elems()[0], atom("instance"));
        assert_eq!(instance.tuple_elems()[1], E::small(0));
        let mbcs = prop(instance.tuple_elems()[2], "mbcs");
        let stats = prop(mbcs, "blocks").head().tuple_elems()[1];
        let (count, max_count) = quad_of(stats, "count");
        let (size, max_size) = quad_of(stats, "size");
        let (carriers_size, _) = quad_of(mbcs, "carriers_size");
        // This process's heap is a live block inside a carrier.
        assert!(count >= 1 && size > 0, "{mbcs}");
        assert!(max_count >= count && max_size >= size);
        assert!(carriers_size >= size, "{mbcs}");

        for (alloc, expect_false) in [("test_alloc", true), ("binary_alloc", false), ("temp_alloc", false)] {
            let item = p.tuple(&[atom("allocator"), atom(alloc)]);
            let info = erlang(p, "system_info", &[item]);
            assert_eq!(info == E::FALSE, expect_false, "{alloc}: {info}");
        }
        let item = p.tuple(&[atom("allocator"), atom("mseg_alloc")]);
        let mseg = erlang(p, "system_info", &[item]);
        let kind = prop(mseg.head().tuple_elems()[2], "memkind");
        let status = prop(kind, "status");
        assert!(prop(status, "cache_hits").is_small());
        let item = p.tuple(&[atom("allocator"), atom("sys_alloc")]);
        assert!(erlang(p, "system_info", &[item]).is_list());
        let item = p.tuple(&[atom("allocator"), atom("no_such_alloc")]);
        let call = p.call_bif("erlang", "system_info", &[item]);
        assert_eq!(call, Err(Exc::badarg()));
    });
}
