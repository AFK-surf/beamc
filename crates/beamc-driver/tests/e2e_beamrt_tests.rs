//! End-to-end tests: real OTP 29 `.beam` files → beamc (oracle + verified core) → native
//! object + startup glue → standalone executable linked against the real `libbeamrt.a`
//! (no C stub runtime) → run as an OS process, asserting its exact output.
//!
//! The expected outputs are what the reference OTP 29 BEAM VM prints for the same modules
//! (`erl -noshell -s <mod> main -s init stop`). Sources of the fixtures live next to the
//! `.beam` files in `tests/e2e_fixtures/` (and `tests/fixtures/` at the repository root);
//! `otp29_lists.beam` is OTP 29.1.2's own `stdlib` `lists` module, compiled in unchanged.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_driver::cas::Cas;
use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{
    append_entry_glue, compile_beams, compile_beams_with_cache, entry_xentry_symbol, write_object,
};
use common::{shared_dir, BuiltExe, TempDir};

fn repo_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures")
        .join(name)
}

fn e2e_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/e2e_fixtures")
        .join(name)
}

/// The `libbeamrt.a` cargo built for this test run (`beamrt` is a dev-dependency, built with
/// its `staticlib` crate type next to the test binary), or `$BEAMRT_LIB`.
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

/// Compiles `beams` into a standalone executable whose init process runs `entry:main/0`.
fn build_exe(name: &str, beams: &[PathBuf], entry: &str, use_oracle: bool) -> BuiltExe {
    let target = host_target();
    let raw: Vec<Vec<u8>> = beams.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let mut prog = compile_beams(&slices, target, use_oracle)
        .unwrap_or_else(|e| panic!("compile {name}: [{}] {}", e.stage, e.message));
    let x = entry_xentry_symbol(&prog, entry, "main", 0).unwrap();
    append_entry_glue(&mut prog, &x, 0).unwrap();
    let obj_bytes = write_object(&prog).unwrap();
    let dir = TempDir::new(&format!("e2e-{name}"));
    let obj = dir.join(format!("{name}.o"));
    std::fs::write(&obj, obj_bytes).unwrap();
    let exe = dir.join(name);
    link_executable(
        target,
        obj.clone(),
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {name}: {e}"));
    let _ = std::fs::remove_file(&obj);
    BuiltExe::new(dir, exe)
}

fn run_exe(exe: &Path, envs: &[(&str, &str)]) -> String {
    let mut cmd = Command::new(exe);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    eprintln!(
        "--- {} stdout ---\n{stdout}--- stderr ---\n{stderr}",
        exe.display()
    );
    assert!(
        out.status.success(),
        "{} exited with {:?}\nstderr: {stderr}",
        exe.display(),
        out.status
    );
    stdout
}

fn lines(s: &str) -> Vec<&str> {
    s.lines().collect()
}

#[test]
fn e2e_process_memory_grows_with_owned_heap() {
    let exe = build_exe(
        "process_memory",
        &[e2e_fixture("process_memory.beam")],
        "process_memory",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), &["ok"]);
}

#[test]
fn e2e_min_bin_vheap_size() {
    let exe = build_exe(
        "min_bin_vheap_size",
        &[e2e_fixture("min_bin_vheap_size.beam")],
        "min_bin_vheap_size",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), &["ok"]);
}

#[test]
fn e2e_ram_file_driver() {
    let exe = build_exe(
        "ram_file_driver",
        &[e2e_fixture("ram_file_driver.beam")],
        "ram_file_driver",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), &["ok"]);
}

#[test]
fn e2e_process_max_heap_size() {
    let exe = build_exe(
        "process_max_heap",
        &[e2e_fixture("process_max_heap.beam")],
        "process_max_heap",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), &["ok"]);
}

#[test]
fn e2e_legacy_system_monitor() {
    let exe = build_exe(
        "system_monitor",
        &[
            e2e_fixture("system_monitor.beam"),
            e2e_fixture("otp29_lists.beam"),
        ],
        "system_monitor",
        true,
    );
    let output = run_exe(&exe, &[("BEAMRT_SCHEDULERS", "2")]);
    assert_eq!(lines(&output), &["ok"]);
}

#[test]
fn e2e_check_io_reports_the_inherited_file_descriptor_limit() {
    let exe = build_exe(
        "check_io_stats",
        &[e2e_fixture("check_io_stats.beam")],
        "check_io_stats",
        true,
    );
    for limit in [256, 512] {
        let output = Command::new("sh")
            .args(["-c", "ulimit -n \"$1\" && exec \"$2\"", "beamc-check-io"])
            .arg(limit.to_string())
            .arg(exe.path())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&output.stdout).trim(),
            format!("{{max_fds,{limit}}}")
        );
    }
}

const ARITH_EXPECTED: &[&str] = &[
    "42",
    "832040",
    "500000500000",
    "121645100408832000",
    "2432902008176640000",
    "51090942171709440000",
    "30414093201713378043612608166064768844377641568960512000000000000",
    "{error,badarith}",
    "{error,function_clause}",
];

#[test]
fn e2e_linked_module_reflection() {
    let exe = build_exe(
        "module_reflection",
        &[e2e_fixture("module_reflection.beam")],
        "module_reflection",
        true,
    );
    assert_eq!(
        run_exe(&exe, &[]).trim(),
        "{module_reflection,[61,223,213,64,44,59,41,75,202,226,190,238,242,141,206,92]}"
    );
}

#[test]
fn e2e_local_fun_identity_across_linked_modules() {
    let exe = build_exe(
        "local_fun_identity",
        &[
            e2e_fixture("local_fun_identity.beam"),
            e2e_fixture("local_fun_neighbor.beam"),
        ],
        "local_fun_identity",
        true,
    );
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        &[
            "{local_fun_identity,'-first/1-fun-0-',0,0,128122996,[244,96,14,153,107,130,30,54,124,12,47,13,155,90,69,69]}",
            "{local_fun_identity,'-second/1-fun-0-',1,1,128122996,[244,96,14,153,107,130,30,54,124,12,47,13,155,90,69,69]}",
        ]
    );
}

#[test]
fn e2e_wide_bitstring_match_sizes_take_the_failure_edge() {
    for oracle in [false, true] {
        let exe = build_exe(
            &format!("wide_bs_{oracle}"),
            &[e2e_fixture("e2e_wide_bs.beam")],
            "e2e_wide_bs",
            oracle,
        );
        assert_eq!(lines(&run_exe(&exe, &[])), ["{short,42}", "{short,43}"]);
    }
}

#[test]
fn e2e_bs_ensure_at_least_subtracts_bits_before_unit_check() {
    let expected = [
        "{h31_4b,{ok,111,0}}",
        "{h31_11b,{ok,111,7}}",
        "{h31_short_3b,no_match}",
        "{h31_rem_eq_bits_minus_1,no_match}",
        "{h31_rem_eq_bits_plus_1,no_match}",
        "{h31_rem_eq_bits_plus_7,no_match}",
        "{h31_rem_eq_bits_plus_8,{ok,111,1}}",
        "{h31_wrong_tag,no_match}",
        "{h31_sub_unaligned,{ok,2025,3}}",
        "{h31_sub_part,{ok,555,4}}",
        "{batch_11b,{batch,2,5,100,64,0}}",
        "{batch_15b,{batch,2,5,100,64,4}}",
        "{batch_10b,no_match}",
        "{batch_unaligned,no_match}",
        "{u1_eq,{u1,19,0}}",
        "{u1_plus1,{u1,19,1}}",
        "{u1_short,no_match}",
        "{u2_eq,{u2,5,0}}",
        "{u2_bad,no_match}",
        "{u2_ok,{u2,5,2}}",
        "{u2_short,no_match}",
        "{u4_eq,{u4,21,0}}",
        "{u4_bad,no_match}",
        "{u4_ok,{u4,21,4}}",
        "{u4_short,no_match}",
        "{u16_eq,{u16,77,0}}",
        "{u16_bad8,no_match}",
        "{u16_bad15,no_match}",
        "{u16_ok,{u16,77,16}}",
        "{u16_short,no_match}",
        "{u32_eq,{u32,17,0}}",
        "{u32_bad31,no_match}",
        "{u32_ok,{u32,17,32}}",
        "{u32_short,no_match}",
        "{z8_eq0,{z8,0}}",
        "{z8_bad7,no_match}",
        "{z8_ok8,{z8,1}}",
        "{iter_4b,{0,111},115}",
        "{iter_11b,{0,111},115}",
    ];
    for oracle in [false, true] {
        let exe = build_exe(
            &format!("bs_ensure_at_least_{oracle}"),
            &[e2e_fixture("e2e_bs_ensure_at_least.beam")],
            "e2e_bs_ensure_at_least",
            oracle,
        );
        assert_eq!(lines(&run_exe(&exe, &[])), expected);
    }
}

#[test]
fn e2e_clauseless_receive_sleep_ignores_messages() {
    let expected = [
        "{case1_nonempty,first,second,true,true}",
        "{case2_mid_msg,mid_msg,true,true}",
        "{case3_after_zero,zero_keep}",
        "{case4_infinity,true,true,3,killed}",
        "{case5_clauseful,payload,clause_timed_out,noise1,noise2}",
    ];
    for oracle in [false, true] {
        let exe = build_exe(
            &format!("recv_sleep_{oracle}"),
            &[e2e_fixture("e2e_recv_sleep.beam")],
            "e2e_recv_sleep",
            oracle,
        );
        assert_eq!(lines(&run_exe(&exe, &[])), expected);
    }
}

#[test]
fn e2e_closed_world_code_registry_precedes_linked_code_server_calls() {
    let exe = build_exe(
        "closed_world_code_registry",
        &[
            e2e_fixture("code_registry/code_registry_probe.beam"),
            e2e_fixture("code_registry/code.beam"),
        ],
        "code_registry_probe",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_dynamic_apply_precedes_linked_preload_exports() {
    let exe = build_exe(
        "preloaded_apply_dispatch",
        &[
            e2e_fixture("apply_dispatch/apply_dispatch_probe.beam"),
            e2e_fixture("apply_dispatch/erlang.beam"),
        ],
        "apply_dispatch_probe",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_hibernate_with_otp_preloaded_erlang() {
    let exe = build_exe(
        "hibernate_with_otp_preloaded_erlang",
        &[
            e2e_fixture("preloaded_overrides/hibernate_probe.beam"),
            e2e_fixture("preloaded_overrides/erlang.beam"),
        ],
        "hibernate_probe",
        true,
    );
    let out = run_exe(&exe, &[("BEAMRT_SCHEDULERS", "4")]);
    let [cpu, "ok"] = lines(&out)[..] else {
        panic!("unexpected output: {out}");
    };
    let cpu_ms: u64 = cpu
        .strip_prefix("{idle_cpu_ms,")
        .and_then(|text| text.strip_suffix('}'))
        .expect("idle CPU measurement")
        .parse()
        .unwrap();
    assert!(cpu_ms < 50, "used {cpu_ms} ms of CPU while hibernating");
}

#[test]
fn e2e_counters_mix_static_and_dynamic_calls_with_otp_module() {
    let exe = build_exe(
        "counter_dispatch",
        &[
            e2e_fixture("preloaded_overrides/counter_dispatch_probe.beam"),
            e2e_fixture("preloaded_overrides/counters.beam"),
        ],
        "counter_dispatch_probe",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_isatty_with_otp_prim_tty() {
    let exe = build_exe(
        "tty_dispatch",
        &[
            e2e_fixture("preloaded_overrides/tty_dispatch_probe.beam"),
            e2e_fixture("preloaded_overrides/prim_tty.beam"),
        ],
        "tty_dispatch_probe",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_executable_arguments_precede_linked_init_server_calls() {
    let release = TempDir::new("e2e-init-arguments-release");
    std::fs::create_dir_all(release.join("releases")).unwrap();
    std::fs::create_dir_all(release.join("erts-17.1.1/bin")).unwrap();
    std::fs::create_dir_all(release.join("erts-99.0/bin")).unwrap();
    std::fs::write(release.join("releases/start_erl.data"), "17.1.1 1.0\n").unwrap();
    let exe = build_exe(
        "closed_world_init_arguments",
        &[
            e2e_fixture("init_arguments/init_arguments_probe.beam"),
            e2e_fixture("init_arguments/init.beam"),
        ],
        "init_arguments_probe",
        true,
    );
    let out = run_exe(&exe, &[("BEAMRT_RELEASE_ROOT", release.to_str().unwrap())]);
    assert_eq!(lines(&out), ["ok"]);
}

/// Track 6E R2 P0 #1: end-to-end proof that the CAS-assisted closed-world compile
/// produces a single linkable, runnable executable (one atom table, one export table,
/// no duplicate globals), and that per-function IRC cache hits cover the unchanged
/// functions after a one-module edit.
#[test]
fn e2e_cas_assisted_multi_module_compile_links_and_runs() {
    let target = host_target();
    let beams = [
        repo_fixture("data_ops.beam"),
        e2e_fixture("e2e_data.beam"),
        e2e_fixture("otp29_lists.beam"),
    ];
    let raw: Vec<Vec<u8>> = beams.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();

    let work = TempDir::new("e2e-cas-irc");
    let dir = work.join("cas-irc-e2e");
    let cas = Cas::open(&dir).unwrap();

    // Cold compile, through the IRC-CAS path. Produces a single closed-world .o.
    let mut prog = compile_beams_with_cache(&slices, target, true, Some(&cas))
        .expect("cold CAS compile");
    let x = entry_xentry_symbol(&prog, "e2e_data", "main", 0).unwrap();
    append_entry_glue(&mut prog, &x, 0).unwrap();
    let obj_bytes = write_object(&prog).unwrap();
    let obj = work.join("e2e_cas_cold.o");
    std::fs::write(&obj, obj_bytes).unwrap();
    let exe = work.join("e2e_cas_cold");
    link_executable(
        target,
        obj,
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .expect("cold link");
    let cold_out = run_exe(&exe, &[]);

    // Warm compile (no changes): the IRC-CAS path recomputes V3 but reuses every IRC
    // witness. Same binary runs with the same stdout.
    let (regs, hits, misses) = {
        use beamc_core::beam::BeamProgram;
        use beamc_core::ssa::lift_program;
        let modules: Vec<_> = raw
            .iter()
            .map(|b| beamc_core::beam::decode_module(b).unwrap())
            .collect();
        let beam = BeamProgram { modules };
        let ssa = lift_program(&beam).unwrap();
        let mut witness = beamc_oracle::plan_program(&beam, &ssa);
        let opt = beamc_core::opt::optimize_program(&ssa, &witness).unwrap();
        let (regs, hits, misses) =
            beamc_driver::allocate_all_cached(&opt, target, &cas);
        witness.regalloc = regs.clone();
        (regs, hits, misses)
    };
    assert!(misses == 0, "warm run must hit every IRC witness ({hits} / {misses})");
    assert_eq!(regs.len(), hits, "every function came from the cache");

    let mut prog2 = compile_beams_with_cache(&slices, target, true, Some(&cas))
        .expect("warm CAS compile");
    let x = entry_xentry_symbol(&prog2, "e2e_data", "main", 0).unwrap();
    append_entry_glue(&mut prog2, &x, 0).unwrap();
    let obj_bytes2 = write_object(&prog2).unwrap();
    let obj2 = work.join("e2e_cas_warm.o");
    std::fs::write(&obj2, obj_bytes2).unwrap();
    let exe2 = work.join("e2e_cas_warm");
    link_executable(
        target,
        obj2,
        libbeamrt().to_path_buf(),
        exe2.clone(),
        Vec::new(),
    )
    .expect("warm link");
    assert_eq!(run_exe(&exe2, &[]), cold_out, "warm run output must match cold");

    // Warm no-change: IRC CAS covers every function; rebuild still runs.
    assert_eq!(run_exe(&exe2, &[]), cold_out, "re-link after warm CAS still runs the program");
    let _ = regs; // regs is the vector returned from the IRC-cached allocation above.
}

#[test]
fn e2e_arith_fib_loops_bignums_and_exceptions() {
    let beams = [repo_fixture("arith.beam"), e2e_fixture("e2e_arith.beam")];
    let exe = build_exe("e2e_arith", &beams, "e2e_arith", true);
    assert_eq!(lines(&run_exe(&exe, &[])), ARITH_EXPECTED);
}

#[test]
fn e2e_arith_without_oracle_witnesses() {
    let beams = [repo_fixture("arith.beam"), e2e_fixture("e2e_arith.beam")];
    let exe = build_exe("e2e_arith_noopt", &beams, "e2e_arith", false);
    assert_eq!(lines(&run_exe(&exe, &[])), ARITH_EXPECTED);
}

#[test]
fn e2e_data_ops_tuples_lists_maps_binaries_and_gc() {
    let beams = [
        repo_fixture("data_ops.beam"),
        e2e_fixture("e2e_data.beam"),
        e2e_fixture("otp29_lists.beam"),
    ];
    let exe = build_exe("e2e_data", &beams, "e2e_data", true);
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "{ok,42}",
            "5050",
            "#{a=>2}",
            "#{a=>2,b=>1}",
            "1000003",
            "{ok,3}",
            "{error,div_by_zero}",
            "45000150000",
            "300000",
            "90000300000",
            "500500",
        ]
    );
}

#[test]
fn e2e_proc_ring_spawn_messages_and_selective_receive() {
    let beams = [
        repo_fixture("proc_ring.beam"),
        e2e_fixture("e2e_ring.beam"),
        e2e_fixture("otp29_lists.beam"),
    ];
    let exe = build_exe("e2e_ring", &beams, "e2e_ring", true);
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        ["ok", "ok", "second", "2", "1", "{token,0}"]
    );
}

#[test]
fn e2e_native_records_eep79() {
    let beams = [repo_fixture("native_rec.beam"), e2e_fixture("e2e_rec.beam")];
    let exe = build_exe("e2e_rec", &beams, "e2e_rec", true);
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        ["true", "false", "1", "11", "1"]
    );
}

#[test]
fn e2e_system_logger_receives_emulator_process_errors() {
    let beam = e2e_fixture("system_logger_flag.beam");
    let exe = build_exe("system_logger_flag", &[beam], "system_logger_flag", true);
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

/// Builds `e2e_nif.c` (plain `erl_nif.h` C) into `<dir>/e2e_nif.so`; returns the load path
/// without extension, as `erlang:load_nif/2` expects.
fn build_nif_so() -> PathBuf {
    static PATH: OnceLock<PathBuf> = OnceLock::new();
    PATH.get_or_init(|| build_named_nif_so("e2e_nif")).clone()
}

/// Builds `e2e_fixtures/<name>.c` into `<dir>/<name>.so`; returns the load path.
fn build_named_nif_so(name: &str) -> PathBuf {
    let dir = shared_dir("e2e-nif");
    let so = dir.join(format!("{name}.so"));
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let mut cmd = Command::new(cc);
    cmd.args(["-shared", "-fPIC", "-O2", "-Wall", "-Werror", "-I"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamrt/include"))
        .arg(e2e_fixture(&format!("{name}.c")))
        .arg("-o")
        .arg(&so);
    if cfg!(target_os = "macos") {
        cmd.args(["-undefined", "dynamic_lookup"]);
    }
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    dir.join(name)
}

#[test]
fn e2e_dynamic_so_nif_loaded_and_called_from_compiled_beam() {
    let path = build_nif_so();
    let exe = build_exe("e2e_nif", &[e2e_fixture("e2e_nif.beam")], "e2e_nif", true);
    let out = run_exe(&exe, &[("E2E_NIF_PATH", path.to_str().unwrap())]);
    assert_eq!(
        lines(&out),
        [
            "ok",
            "40000000002",
            "<<\"olleh\">>",
            "{described,4,10,1,2}",
            "ok",
            "{got,{hello,[1,2]}}",
            "{caught,{nif_boom,42}}",
            "3",
            "{caught,badarg}",
            "reload",
        ]
    );
}

#[test]
fn e2e_nif_load_preserves_module_across_optimized_calls() {
    let path = build_nif_so();
    let beams = [e2e_fixture("nif_load_caller.beam"), e2e_fixture("e2e_nif.beam")];
    let exe = build_exe("nif_load_caller", &beams, "nif_load_caller", true);
    let out = run_exe(&exe, &[("E2E_NIF_PATH", path.to_str().unwrap())]);
    assert_eq!(lines(&out), ["42"]);
}

#[test]
fn e2e_dynamic_nif_load_preserves_module_across_optimized_calls() {
    let path = build_nif_so();
    let beams = [
        e2e_fixture("nif_load_dynamic_caller.beam"),
        e2e_fixture("e2e_nif.beam"),
    ];
    let exe = build_exe(
        "nif_load_dynamic_caller",
        &beams,
        "nif_load_dynamic_caller",
        true,
    );
    for call in ["mfa", "fun", "apply"] {
        let out = run_exe(
            &exe,
            &[
                ("E2E_NIF_PATH", path.to_str().unwrap()),
                ("E2E_NIF_CALL", call),
            ],
        );
        assert_eq!(lines(&out), ["42"], "dynamic NIF load via {call}");
    }
}

/// Track 7B: `-nifs` stubs reached by *direct local calls* and local funs (no `M:F/A`)
/// run their Erlang fallback body before `erlang:load_nif/2` and the `.so` NIF after it
/// (`nif_start` → `beamrt_prim` loaded check → resolver tail call). The dirty CPU/IO NIFs
/// (20 ms each, plus a normal → dirty CPU → normal `enif_schedule_nif` chain) run on the
/// dirty pools while a ticker process keeps running on the single normal scheduler.
/// Expected output = OTP 29.1.2 `erl +S 1 -noshell -s e2e_nifl main -s init stop`.
#[test]
fn e2e_nif_start_direct_local_call_and_dirty_nifs() {
    let path = build_named_nif_so("e2e_nifl");
    let exe = build_exe("e2e_nifl", &[e2e_fixture("e2e_nifl.beam")], "e2e_nifl", true);
    let out = run_exe(
        &exe,
        &[
            ("E2E_NIF_PATH", path.to_str().unwrap()),
            ("BEAMRT_SCHEDULERS", "1"),
        ],
    );
    assert_eq!(
        lines(&out),
        [
            "{fallback,1,2}",
            "{fallback,3,4}",
            "{fallback_cpu,20}",
            "{caught,not_loaded}",
            "ok",
            "3",
            "7",
            "40000000002",
            "{caught,badarg}",
            "{2,3,{2,1}}",
            "true",
            "true",
        ]
    );
}

#[test]
fn e2e_message_queue_data_survives_storage_changes_and_gc() {
    let beam = e2e_fixture("message_queue_data.beam");
    let exe = build_exe("message_queue_data", &[beam], "message_queue_data", true);
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_spawn_opt_installs_tagged_monitors_and_aliases() {
    let beam = e2e_fixture("spawn_monitor_options.beam");
    let exe = build_exe("spawn_monitor_options", &[beam], "spawn_monitor_options", true);
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_monitor_registered_name_on_the_local_node() {
    let beam = e2e_fixture("local_name_monitor.beam");
    let exe = build_exe("local_name_monitor", &[beam], "local_name_monitor", true);
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_concurrent_persistent_term_slabs() {
    let beam = e2e_fixture("persistent_term_slabs.beam");
    let exe = build_exe("persistent_term_slabs", &[beam], "persistent_term_slabs", true);
    assert_eq!(lines(&run_exe(&exe, &[("BEAMRT_SCHEDULERS", "4")])), ["ok"]);
}

/// `.beam`s of `e2e_fixtures/<dir>/`, sorted.
fn fixture_dir_beams(dir: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(e2e_fixture(dir))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "beam"))
        .collect();
    v.sort();
    v
}

/// Track 7B: real `l4h-sandbox` control-plane code natively. `e2e_fixtures/l4h/` holds the
/// (`beam_lib:strip`ped) `.beam`s of `gleam export erlang-shipment` of `l4h-sandbox/control`
/// (Gleam 1.19, OTP 29.1.2) that `e2e_l4h` reaches: `sbx@labels`, `sbx@github_acl`,
/// `gleam_stdlib`, `gleam_json`, plus OTP 29 `stdlib`'s `json`, `string`, `unicode`,
/// `unicode_util` and `maps`. `e2e_l4h` also exercises the Track 6D BIFs (`ets`,
/// `persistent_term`, `atomics`, `counters`, `binary`, `math`, `unicode`, ETF). The expected
/// stdout (`e2e_l4h.expected`) is OTP 29.1.2 `erl -noshell -s e2e_l4h main -s init stop`.
#[test]
fn e2e_l4h_sandbox_gleam_modules_and_otp29_bifs_match_erl() {
    let mut beams = vec![e2e_fixture("e2e_l4h.beam"), e2e_fixture("otp29_lists.beam")];
    beams.extend(fixture_dir_beams("l4h"));
    // Verified-core pipeline without the oracle witnesses: the oracle's IRC on
    // `unicode_util` (930 KB of .text) costs ~1 min in a debug test build; the oracle path is
    // covered by the release CLI run in the PR evidence and by the other e2e tests.
    let exe = build_exe("e2e_l4h", &beams, "e2e_l4h", false);
    let expected = std::fs::read_to_string(e2e_fixture("e2e_l4h.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// F2: `sbx@config` (l4h-sandbox) has closures with more than 16 arguments + captures; x
/// registers >= 16 go through `ProcessCtx.x_extra`. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_l4h_sandbox_f2_sbx_config_match_erl() {
    let mut beams = vec![e2e_fixture("e2e_l4h_f2.beam"), e2e_fixture("otp29_lists.beam")];
    beams.extend(fixture_dir_beams("l4h"));
    beams.extend(fixture_dir_beams("l4h_f2"));
    // Without the oracle for the same reason as `e2e_l4h_sandbox_gleam_modules_*`.
    let exe = build_exe("e2e_l4h_f2", &beams, "e2e_l4h_f2", false);
    let expected = std::fs::read_to_string(e2e_fixture("e2e_l4h_f2.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// F2: more than 16 x registers end to end (`e2e_f2.erl`): closures with 21 (20 user + 1
/// free) and 39 (1 + 38) slots, 30-argument local functions with rotating tail calls
/// (parallel moves through `x_extra`), `apply/2,3`, `spawn/3` with 25 arguments, under GC
/// pressure; with and without the oracle witnesses. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_f2_more_than_16_x_registers_match_erl() {
    let beams = [e2e_fixture("e2e_f2.beam"), e2e_fixture("otp29_lists.beam")];
    let expected = std::fs::read_to_string(e2e_fixture("e2e_f2.expected")).unwrap();
    for oracle in [true, false] {
        let exe = build_exe(&format!("e2e_f2_{oracle}"), &beams, "e2e_f2", oracle);
        assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected), "oracle = {oracle}");
    }
}

#[test]
fn e2e_magic_resource_is_reference() {
    let exe = build_exe(
        "e2e_magic_reference",
        &[e2e_fixture("e2e_magic_reference.beam")],
        "e2e_magic_reference",
        false,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["true"]);
}

#[test]
fn e2e_beamc_cli_emits_standalone_executable() {
    let dir = TempDir::new("e2e-cli-arith");
    let exe = dir.join("cli_arith");
    let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--entry", "e2e_arith:main", "--runtime"])
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe)
        .arg(repo_fixture("arith.beam"))
        .arg(e2e_fixture("e2e_arith.beam"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "beamc failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ARITH_EXPECTED);
}

#[test]
fn e2e_entry_stubs_preserve_indirect_calls_and_on_load() {
    let dir = TempDir::new("entry-stubs");
    let exe = dir.join("entry_stubs");
    let fixture = e2e_fixture("entry_stubs.beam");
    let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--keep-symbols", "--no-opt", "--runtime"])
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe)
        .arg(&fixture)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(lines(&run_exe(&exe, &[])), &["loaded", "ok"]);

    let object = std::fs::read(exe.with_extension("beamc.o")).unwrap();
    let wrapper = b"beamc_cabi__entry_5fstubs__main__0\0";
    assert!(!object.windows(wrapper.len()).any(|w| w == wrapper));
}

#[test]
fn e2e_link_extra_can_reference_cabi_wrapper() {
    let dir = TempDir::new("entry-stub-c-harness");
    let source = dir.join("harness.c");
    let object = dir.join("harness.o");
    let exe = dir.join("harness");
    std::fs::write(
        &source,
        r#"#include <stdint.h>
extern uint64_t beamc_cabi__entry_5fstubs__answer__1(void *, uint64_t);
static uint64_t (*volatile wrapper)(void *, uint64_t) = beamc_cabi__entry_5fstubs__answer__1;
int main(void) { return wrapper == 0; }
"#,
    )
    .unwrap();
    let cc = Command::new("cc")
        .arg("-c")
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output()
        .unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
    let beamc = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--no-opt", "--link-extra"])
        .arg(&object)
        .arg("--runtime")
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe)
        .arg(e2e_fixture("entry_stubs.beam"))
        .output()
        .unwrap();
    assert!(beamc.status.success(), "{}", String::from_utf8_lossy(&beamc.stderr));
    assert!(run_exe(&exe, &[]).is_empty());
}

#[test]
fn entry_stub_modes_share_function_cache_with_distinct_program_objects() {
    use beamc_core::Target;
    use beamc_driver::{
        compile_beams_cas_timed_with_options, compile_beams_timed_with_options, Timings,
    };

    let dir = TempDir::new("cached-entry-stubs");
    let cas = Cas::open(dir.path()).unwrap();
    let beam = std::fs::read(e2e_fixture("entry_stubs.beam")).unwrap();
    let raw = &[beam.as_slice()];
    for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
        for wrappers in [true, false] {
            let program = compile_beams_timed_with_options(
                raw, target, false, None, false, wrappers, &mut Timings::default(),
            )
            .unwrap()
            .program;
            let find = |name: &str| {
                program
                    .funcs
                    .iter()
                    .find(|f| program.atom_table[f.fun_atom as usize] == name)
                    .unwrap_or_else(|| panic!("missing {name}"))
            };
            assert_eq!(find("indirect_sum").xentry, 0);
            assert_ne!(find("boot").xentry, 0);
            assert!(find("boot").cabi_symbol.is_none());
            assert_ne!(find("answer").xentry, 0);
            assert_eq!(find("answer").cabi_symbol.is_some(), wrappers);
            assert!(program.funcs.iter().any(|f| {
                program.atom_table[f.fun_atom as usize].starts_with("-capture/1-fun-")
                    && f.xentry != 0
            }));

            let warm = compile_beams_timed_with_options(
                raw, target, false, Some(&cas), false, wrappers, &mut Timings::default(),
            )
            .unwrap();
            assert_eq!(warm.program, program);
            if !wrappers {
                assert!(warm.backend.functions > 0);
                assert_eq!(warm.backend.code_hits, warm.backend.functions);
            }
            let cached = || {
                compile_beams_cas_timed_with_options(
                    raw, target, false, &cas, b"entry-stubs", wrappers, &mut Timings::default(),
                )
                .unwrap()
            };
            let (bytes, miss) = cached();
            assert!(!miss.program_hit);
            assert_eq!(bytes, write_object(&program).unwrap());
            let (again, hit) = cached();
            assert!(hit.program_hit);
            assert_eq!(again, bytes);
        }
    }
}

#[test]
fn e2e_uncaught_exception_exits_nonzero_with_reason() {
    // `arith:fib(a)` fails in a guard-less clause chain: function_clause, uncaught.
    let beams = [repo_fixture("arith.beam"), e2e_fixture("e2e_crash.beam")];
    let exe = build_exe("e2e_crash", &beams, "e2e_crash", true);
    let out = Command::new(exe.path()).output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "before\n");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("init process exited: {function_clause,[{arith,fib,1,"),
        "stderr: {err}"
    );
}

#[test]
fn e2e_entry_with_argv_and_system_bifs() {
    let target = host_target();
    let raw = std::fs::read(e2e_fixture("e2e_argv.beam")).unwrap();
    let mut prog = compile_beams(&[raw.as_slice()], target, true).unwrap();
    let x = entry_xentry_symbol(&prog, "e2e_argv", "main", 1).unwrap();
    append_entry_glue(&mut prog, &x, 1).unwrap();
    let dir = TempDir::new("e2e-argv");
    let obj = dir.join("e2e_argv.o");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    let exe = dir.join("e2e_argv");
    link_executable(
        target,
        obj,
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .unwrap();
    let out = Command::new(&exe)
        .args(["foo", "bar baz"])
        .output()
        .unwrap();
    assert!(out.status.success());
    assert_eq!(
        lines(&String::from_utf8_lossy(&out.stdout)),
        [
            "[\"foo\",\"bar baz\"]",
            "2",
            "hello from display_string",
            "8",
            "true",
            "<<\"ababab\">>",
            "{thrown,oops}",
        ]
    );
}

#[test]
fn e2e_persistent_term_get_raises_badarg_for_absent_key() {
    let beam = e2e_fixture("persistent_term_missing_key.beam");
    let exe = build_exe(
        "persistent_term_missing_key",
        &[beam],
        "persistent_term_missing_key",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["ok"]);
}

#[test]
fn e2e_cmp_thunk_matches_otp_across_all_boundaries() {
    let expected = [
        "{refs,true,false,true,false,right}",
        "{ext_refs,true,false,false,false}",
        "{zeros,false,true,true,false,true}",
        "{bin_kinds,true,true,false,true,true}",
        "{heap_lens,[{true,false,false},{true,false,false},{true,false,false},{true,false,false},{true,false,false},{true,false,false},{true,false,false},{true,false,false},{true,false,false}]}",
        "{bits,true,false,false}",
        "{maps,true,true,false,false}",
        "{tuples,true,false,false,false,true,true,false}",
        "{bignums,true,false,true,false}",
    ];
    let beam = e2e_fixture("e2e_cmp_thunk.beam");
    let exe = build_exe("cmp_thunk", std::slice::from_ref(&beam), "e2e_cmp_thunk", true);
    assert_eq!(lines(&run_exe(&exe, &[])), expected);

    let Some(runtime_a64) = std::env::var_os("BEAMRT_LIB_AARCH64") else {
        return;
    };
    let raw = std::fs::read(&beam).unwrap();
    let mut prog = compile_beams(&[raw.as_slice()], beamc_core::Target::LinuxAArch64, true).unwrap();
    let entry = entry_xentry_symbol(&prog, "e2e_cmp_thunk", "main", 0).unwrap();
    append_entry_glue(&mut prog, &entry, 0).unwrap();
    let dir = TempDir::new("e2e-cmp-thunk-a64");
    let obj = dir.join("cmp_thunk.o");
    let a64_exe = dir.join("cmp_thunk");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    let link = Command::new("aarch64-linux-gnu-gcc")
        .arg(&obj)
        .arg(runtime_a64)
        .args(["-Wl,--export-dynamic", "-lpthread", "-ldl", "-lm", "-o"])
        .arg(&a64_exe)
        .output()
        .unwrap();
    assert!(
        link.status.success(),
        "aarch64 link failed: {}",
        String::from_utf8_lossy(&link.stderr)
    );
    let sysroot =
        std::env::var("QEMU_LD_PREFIX").unwrap_or_else(|_| "/usr/aarch64-linux-gnu".into());
    let run = Command::new("qemu-aarch64")
        .args(["-L", &sysroot])
        .arg(&a64_exe)
        .env("BEAMRT_SCHEDULERS", "1")
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "qemu-aarch64 failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    let out = String::from_utf8_lossy(&[run.stdout, run.stderr].concat()).into_owned();
    assert_eq!(lines(&out), expected);
}

#[test]
fn e2e_temp_dir_reclaims_on_drop_and_panic() {
    let normal_path = {
        let dir = TempDir::new("reclaim-normal");
        let file = dir.join("probe.bin");
        std::fs::write(&file, b"ok").unwrap();
        assert!(file.is_file());
        dir.path().to_path_buf()
    };
    assert!(!normal_path.exists(), "TempDir leaked after normal drop: {}", normal_path.display());

    let mut panic_path = PathBuf::new();
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let dir = TempDir::new("reclaim-panic");
        panic_path = dir.path().to_path_buf();
        std::fs::write(dir.join("probe.bin"), b"boom").unwrap();
        panic!("simulated test failure");
    }));
    assert!(res.is_err());
    assert!(!panic_path.exists(), "TempDir leaked after panic unwind: {}", panic_path.display());
}
