//! End-to-end and adversarial soundness tests for function-level `--tree-shake` precision.
//!
//! 1. `hello_io_tree_shake_e2e_zero_link_extra`: compiles and runs a minimal `io:format("hello~n")`
//!    program against the full OTP `erts`/`kernel`/`stdlib` `.beam` set with `--tree-shake` and
//!    zero extra linker flags, verifying `zstd` is pruned and the executable prints `hello\n`.
//! 2. `hello_pure_tree_shake_e2e_minimal_modules`: verifies a pure `main() -> ok.` program prunes
//!    almost all of OTP and runs cleanly with zero extra linker flags.
//! 3. `adversarial_dynamic_dispatch_and_behaviours_not_pruned`: verifies with real `erlc`-compiled
//!    `.beam` modules that `apply/3`, `?MODULE` callbacks (`gen_server`), external behaviour
//!    callbacks, `supervisor` map child specs, escaping 2-tuples (`gen_event`), Elixir Protocol
//!    dispatch, embedded `.app` literals, arity-scoped `OP_APPLY`, static `spawn(M, F, Args)`, and
//!    discarded local 2-tuple tags all behave soundly and accurately.

mod common;

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_driver::link::{host_target, link_executable};
use beamc_driver::treeshake::{tree_shake_beams, TreeShakeConfig};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};
use common::TempDir;

fn libbeamrt() -> &'static Path {
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    LIB.get_or_init(|| {
        if let Some(p) = std::env::var_os("BEAMRT_LIB") {
            return PathBuf::from(p);
        }
        let exe = std::env::current_exe().unwrap();
        let mut cands: Vec<PathBuf> = Vec::new();
        let mut scan = |dir: &Path, prefix: &str| {
            if let Ok(rd) = std::fs::read_dir(dir) {
                for e in rd.flatten() {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.starts_with(prefix) && n.ends_with(".a") {
                        cands.push(e.path());
                    }
                }
            }
        };
        for dir in exe.ancestors() {
            if matches!(
                dir.file_name().and_then(|n| n.to_str()),
                Some("debug" | "release")
            ) {
                scan(dir, "libbeamrt");
                scan(&dir.join("deps"), "libbeamrt-");
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt")) {
                    for e in rd.flatten() {
                        scan(&e.path().join("out"), "libbeamrt-");
                    }
                }
                break;
            }
        }
        cands
            .into_iter()
            .max_by_key(|p| p.metadata().and_then(|m| m.modified()).ok())
            .expect("libbeamrt.a not found (beamrt is a dev-dependency; or set BEAMRT_LIB)")
    })
}

fn find_tool(env_var: &str, name: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join(name))
            .find(|p| p.is_file())
    })
}

fn otp_core_beams() -> Option<Vec<(String, Vec<u8>)>> {
    let erl = find_tool("BEAMC_ERL", "erl")?;
    let out = Command::new(erl)
        .args(["-noshell", "-eval", "io:format(\"~s\",[code:root_dir()]), halt()."])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let root = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    let lib_dir = root.join("lib");
    let mut paths = Vec::new();
    for entry in std::fs::read_dir(&lib_dir).ok()?.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with("erts-")
            || name.starts_with("kernel-")
            || name.starts_with("stdlib-")
        {
            let ebin = entry.path().join("ebin");
            if let Ok(rd) = std::fs::read_dir(&ebin) {
                for f in rd.flatten() {
                    let p = f.path();
                    if p.extension().and_then(|e| e.to_str()) == Some("beam") {
                        paths.push(p);
                    }
                }
            }
        }
    }
    paths.sort();
    let mut beams = Vec::with_capacity(paths.len());
    for p in paths {
        let stem = p.file_stem()?.to_string_lossy().into_owned();
        let bytes = std::fs::read(&p).ok()?;
        beams.push((stem, bytes));
    }
    Some(beams)
}

fn compile_erl_sources(dir: &Path, sources: &[(&str, &str)]) -> Option<Vec<(String, Vec<u8>)>> {
    let erlc = find_tool("BEAMC_ERLC", "erlc")?;
    let mut erl_paths = Vec::with_capacity(sources.len());
    for (mod_name, src) in sources {
        let erl_path = dir.join(format!("{mod_name}.erl"));
        std::fs::write(&erl_path, src).expect("write .erl fixture");
        erl_paths.push(erl_path);
    }
    let out = Command::new(erlc)
        .arg("-o")
        .arg(dir)
        .args(&erl_paths)
        .output()
        .expect("invoke erlc");
    assert!(
        out.status.success(),
        "erlc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let mut beams = Vec::with_capacity(sources.len());
    for (mod_name, _) in sources {
        let beam_path = dir.join(format!("{mod_name}.beam"));
        let bytes = std::fs::read(&beam_path).expect("read compiled .beam");
        beams.push(((*mod_name).to_owned(), bytes));
    }
    Some(beams)
}

#[test]
fn hello_io_tree_shake_e2e_zero_link_extra() {
    let Some(mut all_beams) = otp_core_beams() else {
        eprintln!("skipping hello_io_tree_shake_e2e_zero_link_extra: erl not found");
        return;
    };
    let dir = TempDir::new("treeshake-hello-io");
    let Some(user_beams) = compile_erl_sources(
        dir.path(),
        &[(
            "hello_io_ts",
            "-module(hello_io_ts).\n-export([main/0]).\nmain() -> io:format(\"hello~n\").\n",
        )],
    ) else {
        eprintln!("skipping hello_io_tree_shake_e2e_zero_link_extra: erlc not found");
        return;
    };

    let has_zstd_input = all_beams.iter().any(|(n, _)| n == "zstd");
    all_beams.extend(user_beams);
    let raw_slices: Vec<&[u8]> = all_beams.iter().map(|(_, b)| b.as_slice()).collect();

    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("hello_io_ts".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    if has_zstd_input {
        assert!(
            report.pruned_names.iter().any(|n| n == "zstd"),
            "zstd must be pruned from hello_io (kept {} of {})",
            report.kept_modules,
            report.total_modules
        );
    }
    assert!(
        report.kept_modules < 80,
        "expected hello_io to keep < 80 modules, got {} of {}",
        report.kept_modules,
        report.total_modules
    );

    let kept_slices: Vec<&[u8]> = report.kept_indices.iter().map(|&i| raw_slices[i]).collect();
    let target = host_target();
    let mut prog = compile_beams(&kept_slices, target, true).expect("compile_beams");
    let x = entry_xentry_symbol(&prog, "hello_io_ts", "main", 0).expect("entry symbol");
    append_entry_glue(&mut prog, &x, 0).expect("entry glue");
    let obj_bytes = write_object(&prog).expect("write_object");
    let obj = dir.join("hello_io_ts.o");
    std::fs::write(&obj, obj_bytes).unwrap();
    let exe = dir.join("hello_io_ts");
    // Link with ZERO extra linker flags (no -lzstd, etc.).
    link_executable(
        target,
        obj,
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .expect("link_executable with zero extra_link_args");

    let run = Command::new(&exe).output().expect("run hello_io_ts");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "hello_io_ts failed ({:?})\nstdout: {stdout}\nstderr: {stderr}",
        run.status
    );
    assert_eq!(stdout.replace("\r\n", "\n"), "hello\n");
}

#[test]
fn hello_pure_tree_shake_e2e_minimal_modules() {
    let Some(mut all_beams) = otp_core_beams() else {
        eprintln!("skipping hello_pure_tree_shake_e2e_minimal_modules: erl not found");
        return;
    };
    let dir = TempDir::new("treeshake-hello-pure");
    let Some(user_beams) = compile_erl_sources(
        dir.path(),
        &[(
            "hello_pure_ts",
            "-module(hello_pure_ts).\n-export([main/0]).\nmain() -> ok.\n",
        )],
    ) else {
        eprintln!("skipping hello_pure_tree_shake_e2e_minimal_modules: erlc not found");
        return;
    };

    all_beams.extend(user_beams);
    let raw_slices: Vec<&[u8]> = all_beams.iter().map(|(_, b)| b.as_slice()).collect();

    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("hello_pure_ts".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    assert!(
        report.kept_modules <= 10,
        "expected hello_pure to keep <= 10 modules, got {} of {}",
        report.kept_modules,
        report.total_modules
    );

    let kept_slices: Vec<&[u8]> = report.kept_indices.iter().map(|&i| raw_slices[i]).collect();
    let target = host_target();
    let mut prog = compile_beams(&kept_slices, target, true).expect("compile_beams");
    let x = entry_xentry_symbol(&prog, "hello_pure_ts", "main", 0).expect("entry symbol");
    append_entry_glue(&mut prog, &x, 0).expect("entry glue");
    let obj_bytes = write_object(&prog).expect("write_object");
    let obj = dir.join("hello_pure_ts.o");
    std::fs::write(&obj, obj_bytes).unwrap();
    let exe = dir.join("hello_pure_ts");
    link_executable(
        target,
        obj,
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .expect("link_executable");

    let run = Command::new(&exe).output().expect("run hello_pure_ts");
    assert!(
        run.status.success(),
        "hello_pure_ts failed ({:?})\nstderr: {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn adversarial_dynamic_dispatch_and_behaviours_not_pruned() {
    let dir = TempDir::new("treeshake-adversarial");
    let sources: &[(&str, &str)] = &[
        (
            "ts_entry",
            r#"-module(ts_entry).
-export([main/0]).
main() ->
    Mod = get_dyn_mod(),
    _ = apply(Mod, ping, []),
    _ = ts_gen_srv:start_self(),
    _ = ts_runner:run_cb(ts_ext_cb),
    _ = ts_sup:child_spec(),
    _ = ts_event:get_handler(42),
    _ = ts_proto:impl_for(123),
    _ = ts_app_lit:spec(),
    _ = ts_arity_caller:call_one(ping),
    _ = ts_spawn_caller:go(),
    _ = ts_tag_caller:go(1),
    ok.
get_dyn_mod() -> ts_dyn_apply_target.
"#,
        ),
        (
            "ts_dyn_apply_target",
            "-module(ts_dyn_apply_target).\n-export([ping/0]).\nping() -> pong.\n",
        ),
        (
            "ts_runner",
            "-module(ts_runner).\n-export([run_cb/1]).\nrun_cb(M) -> M:handle_call(req, from, st).\n",
        ),
        (
            "ts_gen_srv",
            r#"-module(ts_gen_srv).
-export([start_self/0, handle_call/3]).
start_self() -> ts_runner:run_cb(?MODULE).
handle_call(_, _, _) -> ts_gen_srv_dep:work().
"#,
        ),
        (
            "ts_gen_srv_dep",
            "-module(ts_gen_srv_dep).\n-export([work/0]).\nwork() -> ok.\n",
        ),
        (
            "ts_ext_cb",
            "-module(ts_ext_cb).\n-export([handle_call/3]).\nhandle_call(_, _, _) -> ts_ext_cb_dep:work().\n",
        ),
        (
            "ts_ext_cb_dep",
            "-module(ts_ext_cb_dep).\n-export([work/0]).\nwork() -> ok.\n",
        ),
        (
            "ts_sup",
            r#"-module(ts_sup).
-export([child_spec/0]).
child_spec() -> #{id => w, start => {ts_sup_worker, start_link, []}}.
"#,
        ),
        (
            "ts_sup_worker",
            "-module(ts_sup_worker).\n-export([start_link/0]).\nstart_link() -> ok.\n",
        ),
        (
            "ts_event",
            "-module(ts_event).\n-export([get_handler/1]).\nget_handler(Id) -> {ts_escaping_handler, Id}.\n",
        ),
        (
            "ts_escaping_handler",
            "-module(ts_escaping_handler).\n-export([init/1]).\ninit(X) -> {ok, X}.\n",
        ),
        (
            "ts_proto",
            "-module(ts_proto).\n-export([impl_for/1]).\nimpl_for(X) when is_integer(X) -> 'Elixir.TsProto.Integer';\nimpl_for(_) -> nil.\n",
        ),
        (
            "Elixir.TsProto.Integer",
            "-module('Elixir.TsProto.Integer').\n-export([to_string/1]).\nto_string(X) -> X.\n",
        ),
        (
            "ts_app_lit",
            r#"-module(ts_app_lit).
-export([spec/0]).
spec() -> {application, my_app, [{modules, [ts_dead_app_mod]}, {mod, {ts_live_app_mod, []}}]}.
"#,
        ),
        (
            "ts_live_app_mod",
            "-module(ts_live_app_mod).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_dead_app_mod",
            "-module(ts_dead_app_mod).\n-export([unused/0]).\nunused() -> ok.\n",
        ),
        (
            "ts_arity_caller",
            "-module(ts_arity_caller).\n-export([call_one/1]).\ncall_one(F) -> ts_arity_target:F(ok).\n",
        ),
        (
            "ts_arity_target",
            r#"-module(ts_arity_target).
-export([ping/1, unused/3]).
ping(X) -> ts_arity1_dep:ok(X).
unused(A, B, C) -> ts_arity3_dead:run(A, B, C).
"#,
        ),
        (
            "ts_arity1_dep",
            "-module(ts_arity1_dep).\n-export([ok/1]).\nok(X) -> X.\n",
        ),
        (
            "ts_arity3_dead",
            "-module(ts_arity3_dead).\n-export([run/3]).\nrun(A, B, C) -> {A, B, C}.\n",
        ),
        (
            "ts_spawn_caller",
            "-module(ts_spawn_caller).\n-export([go/0]).\ngo() -> spawn(ts_spawn_target, work, [1]).\n",
        ),
        (
            "ts_spawn_target",
            r#"-module(ts_spawn_target).
-export([work/1, other/0]).
work(X) -> ts_spawn_live_dep:ok(X).
other() -> ts_spawn_dead_dep:bad().
"#,
        ),
        (
            "ts_spawn_live_dep",
            "-module(ts_spawn_live_dep).\n-export([ok/1]).\nok(X) -> X.\n",
        ),
        (
            "ts_spawn_dead_dep",
            "-module(ts_spawn_dead_dep).\n-export([bad/0]).\nbad() -> ok.\n",
        ),
        (
            "ts_tag_caller",
            r#"-module(ts_tag_caller).
-export([go/1]).
go(X) ->
    case split_tag(X) of
        {_, V} -> V;
        {_, _, V} -> V
    end.
split_tag(0) -> {archive, a, 0};
split_tag(X) -> {ts_discarded_tag_mod, X}.
"#,
        ),
        (
            "ts_discarded_tag_mod",
            "-module(ts_discarded_tag_mod).\n-export([unused/0]).\nunused() -> ok.\n",
        ),
        (
            "ts_unrelated_dead",
            "-module(ts_unrelated_dead).\n-export([dead/0]).\ndead() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_dynamic_dispatch_and_behaviours_not_pruned: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();

    let must_keep = [
        "ts_entry",
        "ts_dyn_apply_target",
        "ts_runner",
        "ts_gen_srv",
        "ts_gen_srv_dep",
        "ts_ext_cb",
        "ts_ext_cb_dep",
        "ts_sup",
        "ts_sup_worker",
        "ts_event",
        "ts_escaping_handler",
        "ts_proto",
        "Elixir.TsProto.Integer",
        "ts_app_lit",
        "ts_live_app_mod",
        "ts_arity_caller",
        "ts_arity_target",
        "ts_arity1_dep",
        "ts_spawn_caller",
        "ts_spawn_target",
        "ts_spawn_live_dep",
        "ts_tag_caller",
    ];
    for m in must_keep {
        assert!(kept.contains(m), "soundness failure: {m} was falsely pruned! kept={kept:?}");
    }

    let must_prune = [
        "ts_unrelated_dead",
        "ts_dead_app_mod",
        "ts_arity3_dead",
        "ts_spawn_dead_dep",
        "ts_discarded_tag_mod",
    ];
    for m in must_prune {
        assert!(!kept.contains(m), "precision failure: {m} should have been pruned! kept={kept:?}");
    }
}

#[test]
fn adversarial_self_module_mfa_tuple_in_child_spec_not_pruned() {
    // Elixir `use GenServer` / OTP `child_spec/1` pattern:
    // `#{id => ?MODULE, start => {?MODULE, start_link, [Arg]}}` entered via a single MFA.
    let dir = TempDir::new("treeshake-self-mfa");
    let sources: &[(&str, &str)] = &[
        (
            "ts_self_entry",
            "-module(ts_self_entry).\n-export([main/0]).\nmain() -> ts_self_spec:child_spec(42).\n",
        ),
        (
            "ts_self_spec",
            r#"-module(ts_self_spec).
-export([child_spec/1, start_link/1]).
child_spec(Arg) -> #{id => ?MODULE, start => {?MODULE, start_link, [Arg]}}.
start_link(Arg) -> ts_self_spec_dep:boot(Arg).
"#,
        ),
        (
            "ts_self_spec_dep",
            "-module(ts_self_spec_dep).\n-export([boot/1]).\nboot(X) -> X.\n",
        ),
        (
            "ts_self_spec_dead",
            "-module(ts_self_spec_dead).\n-export([dead/0]).\ndead() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_self_module_mfa_tuple_in_child_spec_not_pruned: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_self_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept.contains("ts_self_spec_dep"),
        "soundness failure: ts_self_spec_dep (reached via {{?MODULE, start_link, [Arg]}}) was pruned! kept={kept:?}"
    );
    assert!(!kept.contains("ts_self_spec_dead"));
}

#[test]
fn adversarial_dynamic_map_key_dispatch_not_pruned() {
    // Non-literal map (OP_PUT_MAP_ASSOC with variable values) whose atom keys are dispatched
    // via `maps:keys/1` / `maps:fold/3`.
    let dir = TempDir::new("treeshake-map-key");
    let sources: &[(&str, &str)] = &[
        (
            "ts_map_entry",
            r#"-module(ts_map_entry).
-export([main/1]).
main(Val) ->
    M = #{ts_map_key_mod_a => Val, ts_map_key_mod_b => {opts, Val}},
    [Mod:run() || Mod <- maps:keys(M)].
"#,
        ),
        (
            "ts_map_key_mod_a",
            "-module(ts_map_key_mod_a).\n-export([run/0]).\nrun() -> a.\n",
        ),
        (
            "ts_map_key_mod_b",
            "-module(ts_map_key_mod_b).\n-export([run/0]).\nrun() -> b.\n",
        ),
        (
            "ts_map_key_dead",
            "-module(ts_map_key_dead).\n-export([run/0]).\nrun() -> dead.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_dynamic_map_key_dispatch_not_pruned: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_map_entry".to_owned(), "main".to_owned(), 1)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept.contains("ts_map_key_mod_a") && kept.contains("ts_map_key_mod_b"),
        "soundness failure: dynamic map key modules were pruned! kept={kept:?}"
    );
    assert!(!kept.contains("ts_map_key_dead"));
}

#[test]
fn adversarial_keep_app_roots_with_entry_retains_core_runtime_hooks() {
    let dir = TempDir::new("treeshake-roots-hooks");
    let sources: &[(&str, &str)] = &[
        (
            "ts_app_entry",
            "-module(ts_app_entry).\n-export([main/0]).\nmain() -> ok.\n",
        ),
        (
            "ts_app_root",
            "-module(ts_app_root).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "error_handler",
            "-module(error_handler).\n-export([undefined_function/3]).\nundefined_function(_, _, _) -> ok.\n",
        ),
        (
            "erts_internal",
            "-module(erts_internal).\n-export([dummy/0]).\ndummy() -> ok.\n",
        ),
        (
            "ts_unused_mod",
            "-module(ts_unused_mod).\n-export([dead/0]).\ndead() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_keep_app_roots_with_entry_retains_core_runtime_hooks: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            roots: vec!["ts_app_root".to_owned()],
            entry_mfas: vec![("ts_app_entry".to_owned(), "main".to_owned(), 0)],
            include_runtime_hooks: true,
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept.contains("error_handler") && kept.contains("erts_internal"),
        "soundness failure: CORE_RUNTIME_HOOKS dropped when roots + entry_mfas are both set! kept={kept:?}"
    );
    assert!(!kept.contains("ts_unused_mod"));
}

#[test]
fn adversarial_get_module_info_on_other_module_not_pruned() {
    let dir = TempDir::new("treeshake-mod-info");
    let sources: &[(&str, &str)] = &[
        (
            "ts_info_entry",
            "-module(ts_info_entry).\n-export([main/0]).\nmain() -> erlang:get_module_info(ts_info_target, attributes).\n",
        ),
        (
            "ts_info_target",
            "-module(ts_info_target).\n-export([tag/0]).\ntag() -> ok.\n",
        ),
        (
            "ts_info_dead",
            "-module(ts_info_dead).\n-export([dead/0]).\ndead() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_get_module_info_on_other_module_not_pruned: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_info_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept.contains("ts_info_target"),
        "soundness failure: ts_info_target queried via erlang:get_module_info/2 was pruned! kept={kept:?}"
    );
    assert!(!kept.contains("ts_info_dead"));
}

#[test]
fn adversarial_try_send_with_arg_call_not_pruned() {
    // Regression for R2 P1-A: a `try` block containing a call with arguments before sending
    // to an unregistered process name must NOT defer the call's argument atoms.
    let dir = TempDir::new("treeshake-try-send-call");
    let sources: &[(&str, &str)] = &[
        (
            "ts_try_entry",
            r#"-module(ts_try_entry).
-export([main/0]).
main() ->
    try
        _ = ts_try_starter:start(ts_try_worker, [], []),
        ts_unregistered_dbg_proc ! ok
    catch
        _:_ -> ok
    end,
    ok.
"#,
        ),
        (
            "ts_try_starter",
            "-module(ts_try_starter).\n-export([start/3]).\nstart(M, A, _Opts) -> apply(M, init, [A]).\n",
        ),
        (
            "ts_try_worker",
            "-module(ts_try_worker).\n-export([init/1]).\ninit(_) -> ok.\n",
        ),
        (
            "ts_try_dead",
            "-module(ts_try_dead).\n-export([dead/0]).\ndead() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_try_send_with_arg_call_not_pruned: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_try_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept.contains("ts_try_worker"),
        "soundness failure: ts_try_worker passed to call inside try..send was pruned! kept={kept:?}"
    );
    assert!(!kept.contains("ts_try_dead"));
}

#[test]
fn adversarial_yecc_throw_self_module_format_error_not_pruned() {
    // Regression for R2 P1-B: `yecc`-style parsers `throw({error, {Loc, ?MODULE, Msg}})`
    // and callers catch it and call `Mod:format_error(Msg)`.
    let dir = TempDir::new("treeshake-yecc-throw");
    let sources: &[(&str, &str)] = &[
        (
            "ts_yecc_entry",
            r#"-module(ts_yecc_entry).
-export([main/0]).
main() ->
    case catch ts_yecc_parser:parse(bad) of
        {error, {_Loc, Mod, Msg}} -> Mod:format_error(Msg);
        Ok -> Ok
    end.
"#,
        ),
        (
            "ts_yecc_parser",
            r#"-module(ts_yecc_parser).
-export([parse/1, format_error/1]).
parse(Msg) -> throw({error, {1, ?MODULE, Msg}}).
format_error(Msg) -> ts_yecc_fmt_dep:fmt(Msg).
"#,
        ),
        (
            "ts_yecc_fmt_dep",
            "-module(ts_yecc_fmt_dep).\n-export([fmt/1]).\nfmt(M) -> M.\n",
        ),
        (
            "ts_yecc_dead",
            "-module(ts_yecc_dead).\n-export([dead/0]).\ndead() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping adversarial_yecc_throw_self_module_format_error_not_pruned: erlc not found");
        return;
    };

    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_yecc_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept.contains("ts_yecc_fmt_dep"),
        "soundness failure: ts_yecc_fmt_dep (reached via throw({{error, {{1, ?MODULE, Msg}}}})) was pruned! kept={kept:?}"
    );
    assert!(!kept.contains("ts_yecc_dead"));
}

#[test]
fn bytecode_protocol_struct_unique_vs_shared_incoming_edges() {
    let dir = TempDir::new("treeshake-proto-edges");
    let sources: &[(&str, &str)] = &[
        (
            "ts_proto_entry",
            r#"-module(ts_proto_entry).
-export([main/1]).
main(X) ->
    {'Elixir.TsLiveStruct', 'Elixir.TsProtoCond':struct_impl_for(X)}.
"#,
        ),
        (
            "Elixir.TsProtoCond",
            r#"-module('Elixir.TsProtoCond').
-export(['__protocol__'/1, struct_impl_for/1]).
'__protocol__'(module) -> 'Elixir.TsProtoCond'.
struct_impl_for('Elixir.TsLiveStruct') -> 'Elixir.TsProtoCond.Live';
struct_impl_for('Elixir.TsDeadStruct') -> 'Elixir.TsProtoCond.Dead';
struct_impl_for('Elixir.TsSharedStruct') -> 'Elixir.TsProtoCond.Shared';
struct_impl_for(_) -> 'Elixir.TsProtoCond.Shared'.
"#,
        ),
        (
            "Elixir.TsLiveStruct",
            "-module('Elixir.TsLiveStruct').\n-export([ok/0]).\nok() -> ok.\n",
        ),
        (
            "Elixir.TsDeadStruct",
            "-module('Elixir.TsDeadStruct').\n-export([ok/0]).\nok() -> ok.\n",
        ),
        (
            "Elixir.TsSharedStruct",
            "-module('Elixir.TsSharedStruct').\n-export([ok/0]).\nok() -> ok.\n",
        ),
        (
            "Elixir.TsProtoCond.Live",
            "-module('Elixir.TsProtoCond.Live').\n-export([run/1]).\nrun(X) -> X.\n",
        ),
        (
            "Elixir.TsProtoCond.Dead",
            "-module('Elixir.TsProtoCond.Dead').\n-export([run/1]).\nrun(X) -> X.\n",
        ),
        (
            "Elixir.TsProtoCond.Shared",
            "-module('Elixir.TsProtoCond.Shared').\n-export([run/1]).\nrun(X) -> X.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping bytecode_protocol_struct_unique_vs_shared_incoming_edges: erlc not found");
        return;
    };
    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let report = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_proto_entry".to_owned(), "main".to_owned(), 1)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");

    let kept: HashSet<&str> = report
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(kept.contains("Elixir.TsProtoCond.Live"), "kept={kept:?}");
    assert!(
        kept.contains("Elixir.TsProtoCond.Shared"),
        "shared fail/default protocol impl must not be pruned! kept={kept:?}"
    );
    assert!(
        !kept.contains("Elixir.TsProtoCond.Dead"),
        "unreachable unique-edge protocol impl should be pruned! kept={kept:?}"
    );
}

#[test]
fn bytecode_trampoline_unique_vs_duplicate_and_escaping_storage_keys() {
    let dir = TempDir::new("treeshake-tramp-keys");
    let sources: &[(&str, &str)] = &[
        (
            "ts_tk_entry",
            r#"-module(ts_tk_entry).
-export([main/0]).
main() ->
    _ = ts_ets_wrap:lookup(ts_ets_readonly_tab_mod, k),
    _ = ts_pt_put_wrap:put(ts_pt_wrap_plugin_mod, 1),
    _ = ts_mon_wrap:mon(process, ts_mon_wrap_plugin_mod),
    _ = ets:new(ts_ets_named_mod, [named_table]),
    _ = erlang:put(ts_pdict_key_mod, 1),
    _ = application:set_env(my_app, ts_set_env_key_mod, 1),
    ok.
"#,
        ),
        (
            "ts_ets_wrap",
            "-module(ts_ets_wrap).\n-export([lookup/2]).\nlookup(T, K) -> ets:lookup(T, K).\n",
        ),
        (
            "ts_pt_put_wrap",
            "-module(ts_pt_put_wrap).\n-export([put/2]).\nput(K, V) -> persistent_term:put(K, V).\n",
        ),
        (
            "ts_mon_wrap",
            "-module(ts_mon_wrap).\n-export([mon/2]).\nmon(T, N) -> erlang:monitor(T, N).\n",
        ),
        (
            "ts_ets_readonly_tab_mod",
            "-module(ts_ets_readonly_tab_mod).\n-export([f/0]).\nf() -> ok.\n",
        ),
        (
            "ts_pt_wrap_plugin_mod",
            "-module(ts_pt_wrap_plugin_mod).\n-export([f/0]).\nf() -> ok.\n",
        ),
        (
            "ts_mon_wrap_plugin_mod",
            "-module(ts_mon_wrap_plugin_mod).\n-export([f/0]).\nf() -> ok.\n",
        ),
        (
            "ts_ets_named_mod",
            "-module(ts_ets_named_mod).\n-export([f/0]).\nf() -> ok.\n",
        ),
        (
            "ts_pdict_key_mod",
            "-module(ts_pdict_key_mod).\n-export([f/0]).\nf() -> ok.\n",
        ),
        (
            "ts_set_env_key_mod",
            "-module(ts_set_env_key_mod).\n-export([f/0]).\nf() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping bytecode_trampoline_unique_vs_duplicate_and_escaping_storage_keys: erlc not found");
        return;
    };

    // 1. Unique `ts_ets_wrap`: read-only lookup table name is pruned, while `ets:new` /
    //    `erlang:put` / `application:set_env` escaping keys are all soundly kept.
    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();
    let rep_unique = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_tk_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");
    let kept_u: HashSet<&str> = rep_unique
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(!kept_u.contains("ts_ets_readonly_tab_mod"), "kept={kept_u:?}");
    assert!(
        kept_u.contains("ts_pt_wrap_plugin_mod"),
        "persistent_term:put/2 wrapper must not skip key via trampoline! kept={kept_u:?}"
    );
    assert!(
        kept_u.contains("ts_mon_wrap_plugin_mod"),
        "erlang:monitor/2 wrapper must not skip target name via trampoline! kept={kept_u:?}"
    );
    assert!(kept_u.contains("ts_ets_named_mod"), "kept={kept_u:?}");
    assert!(kept_u.contains("ts_pdict_key_mod"), "kept={kept_u:?}");
    assert!(kept_u.contains("ts_set_env_key_mod"), "kept={kept_u:?}");

    // 2. Duplicate `ts_ets_wrap` input: trampoline must NOT be trusted, so `ts_ets_readonly_tab_mod` is kept.
    let mut dup_slices = raw_slices.clone();
    dup_slices.push(beams[1].1.as_slice());
    let rep_dup = tree_shake_beams(
        &dup_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_tk_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");
    let kept_d: HashSet<&str> = rep_dup
        .kept_indices
        .iter()
        .filter(|&&i| i < beams.len())
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept_d.contains("ts_ets_readonly_tab_mod"),
        "duplicate module input must disable trampoline skipping! kept={kept_d:?}"
    );
}

#[test]
fn bytecode_app_spec_empty_props_and_explicit_application_start() {
    let dir = TempDir::new("treeshake-app-start");
    let sources: &[(&str, &str)] = &[
        (
            "ts_as_entry",
            r#"-module(ts_as_entry).
-export([main/0]).
main() ->
    _ = ts_as_specs:all(),
    _ = application:start(started_app),
    _ = application:ensure_all_started(started3_app, temporary, serial),
    _ = application:ensure_all_started([started_list_app, started_list_app2]),
    unused_app.
"#,
        ),
        (
            "ts_as_specs",
            r#"-module(ts_as_specs).
-export([all/0]).
all() ->
    [
        {application, live_app, [{mod, {ts_as_live_cb, []}}]},
        {application, started_app, [{mod, {ts_as_started_cb, []}}]},
        {application, started3_app, [{mod, {ts_as_started3_cb, []}}]},
        {application, started_list_app, [{mod, {ts_as_started_list_cb, []}}]},
        {application, started_list_app2, [{mod, {ts_as_started_list_cb2, []}}]},
        {application, unused_app, [{mod, {ts_as_unused_cb, []}}]},
        {application, ts_as_empty_mod, []}
    ].
"#,
        ),
        (
            "ts_as_live_cb",
            "-module(ts_as_live_cb).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_as_started_cb",
            "-module(ts_as_started_cb).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_as_started3_cb",
            "-module(ts_as_started3_cb).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_as_started_list_cb",
            "-module(ts_as_started_list_cb).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_as_started_list_cb2",
            "-module(ts_as_started_list_cb2).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_as_unused_cb",
            "-module(ts_as_unused_cb).\n-export([start/2]).\nstart(_, _) -> ok.\n",
        ),
        (
            "ts_as_empty_mod",
            "-module(ts_as_empty_mod).\n-export([ok/0]).\nok() -> ok.\n",
        ),
    ];

    let Some(beams) = compile_erl_sources(dir.path(), sources) else {
        eprintln!("skipping bytecode_app_spec_empty_props_and_explicit_application_start: erlc not found");
        return;
    };
    let raw_slices: Vec<&[u8]> = beams.iter().map(|(_, b)| b.as_slice()).collect();

    // With `--keep-app live_app`: `live_app` and explicitly started `started_app` are kept;
    // data-only `unused_app` stays pruned.
    let rep_strict = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            keep_apps: vec!["live_app".to_owned()],
            entry_mfas: vec![("ts_as_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");
    let kept_s: HashSet<&str> = rep_strict
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(kept_s.contains("ts_as_live_cb"), "kept={kept_s:?}");
    assert!(
        kept_s.contains("ts_as_started_cb"),
        "explicit application:start(started_app) must activate started_app! kept={kept_s:?}"
    );
    assert!(
        kept_s.contains("ts_as_started3_cb"),
        "explicit application:ensure_all_started/3 must activate started3_app! kept={kept_s:?}"
    );
    assert!(
        kept_s.contains("ts_as_started_list_cb"),
        "explicit application:ensure_all_started([started_list_app, ...]) must activate started_list_app! kept={kept_s:?}"
    );
    assert!(
        kept_s.contains("ts_as_started_list_cb2"),
        "explicit application:ensure_all_started([..., started_list_app2]) must activate started_list_app2! kept={kept_s:?}"
    );
    assert!(!kept_s.contains("ts_as_unused_cb"), "kept={kept_s:?}");

    // Without `--keep-app`: empty-props `{application, ts_as_empty_mod, []}` must preserve `ts_as_empty_mod`.
    let rep_open = tree_shake_beams(
        &raw_slices,
        &TreeShakeConfig {
            entry_mfas: vec![("ts_as_entry".to_owned(), "main".to_owned(), 0)],
            ..Default::default()
        },
    )
    .expect("tree_shake_beams");
    let kept_o: HashSet<&str> = rep_open
        .kept_indices
        .iter()
        .map(|&i| beams[i].0.as_str())
        .collect();
    assert!(
        kept_o.contains("ts_as_empty_mod"),
        "empty-props app spec must preserve AppName when keep_apps is empty! kept={kept_o:?}"
    );
}
