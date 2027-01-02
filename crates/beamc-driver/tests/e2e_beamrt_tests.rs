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

/// The `libbeamrt.a` cargo built for this test run (`beamrt-static` is a dev-dependency, built with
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
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt-static")) {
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
            .expect("libbeamrt.a not found (beamrt-static is a dev-dependency; or set BEAMRT_LIB)")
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

/// The construction in `dead_binaries_rss.erl` keeps a root in a callee-saved register on every
/// native target: a collection at that call (`e2e_dead_binaries_keep_the_resident_set_bounded`)
/// has to update it through `Process::cs_regs`, which the compiled entry `beamrt_prim_thunk`
/// fills before the helper runs and `return_to_compiled` reloads (`R-RT-OSBODY`).
#[test]
fn dead_binaries_construction_keeps_a_root_in_a_callee_saved_register() {
    // The safepoints of the construction: their nearest line entry is the `B = <<...>>` line.
    const CONSTRUCTION_LINE: u32 = 21;
    let beam = std::fs::read(e2e_fixture("dead_binaries_rss.beam")).unwrap();
    for target in [
        beamc_core::Target::LinuxX86_64,
        beamc_core::Target::LinuxAArch64,
        beamc_core::Target::MacOSAArch64,
    ] {
        let prog = compile_beams(&[beam.as_slice()], target, true).unwrap();
        let mut pcln = prog.pcln.clone();
        pcln.sort_by_key(|e| e.pc_offset);
        let at_construction = |pc: u32| {
            pcln.iter()
                .take_while(|e| e.pc_offset <= pc)
                .last()
                .is_some_and(|e| e.arity == 3 && e.line == CONSTRUCTION_LINE)
        };
        let maps: Vec<_> =
            prog.stack_maps.iter().filter(|sm| at_construction(sm.pc_offset)).collect();
        assert!(!maps.is_empty(), "{target:?}: no safepoint at the construction");
        assert!(
            maps.iter().all(|sm| sm
                .roots
                .iter()
                .any(|r| r.loc_kind == beamc_core::abi::GcLocKind::PhysReg)),
            "{target:?}: a construction safepoint keeps no root in a callee-saved register: {maps:?}"
        );
    }
}

/// Dead refc binaries built in a loop that allocates nothing on the process heap are collected
/// at the next binary construction (the runtime collects on entry to the construction when the
/// binary heap is over its limit): the peak resident set stays far below the 1000 MiB the loop
/// builds, and a heap term live across every construction (in a callee-saved register,
/// `dead_binaries_construction_keeps_a_root_in_a_callee_saved_register`) survives the collections.
#[cfg(target_os = "linux")]
#[test]
fn e2e_dead_binaries_keep_the_resident_set_bounded() {
    let exe = build_exe(
        "dead_binaries_rss",
        &[e2e_fixture("dead_binaries_rss.beam")],
        "dead_binaries_rss",
        true,
    );
    let mut child = Command::new(exe.path())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let status_file = format!("/proc/{}/status", child.id());
    let mut peak_kib: u64 = 0;
    let status = loop {
        if let Ok(text) = std::fs::read_to_string(&status_file) {
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("VmHWM:") {
                    let kib: u64 = rest.trim().trim_end_matches("kB").trim().parse().unwrap_or(0);
                    peak_kib = peak_kib.max(kib);
                }
            }
        }
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    let out = child.wait_with_output().unwrap();
    assert!(
        status.success(),
        "dead_binaries_rss exited with {status:?} (peak {peak_kib} KiB): {}",
        String::from_utf8_lossy(&out.stderr)
    );
    eprintln!("dead_binaries_rss peak {peak_kib} KiB");
    assert!(peak_kib > 0, "no resident set sample");
    assert!(peak_kib < 256 * 1024, "peak resident set {peak_kib} KiB");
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

/// Binaries a loop builds and drops are collected at the next construction once they pass
/// the virtual binary heap, not at the end of the slice (`gc::collect_wanted_at_call`).
#[test]
fn e2e_dead_binaries_are_collected_at_the_next_construction() {
    let exe = build_exe(
        "dead_binaries",
        &[e2e_fixture("dead_binaries.beam")],
        "dead_binaries",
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

/// A dense switch whose lowest key is 0 (`select_val` on an untagged `bs_match` integer,
/// `select_tuple_arity`) dispatches through a jump table that reads its index from `s0`; the
/// peepholes must not fold away the copy of the key into `s0` (it took the default or a stale
/// case, e.g. pgo's SCRAM-SHA-256 authentication request fell to the catch-all clause).
/// Expected lines are OTP 29.1.2's.
#[test]
fn e2e_raw_dense_switch_keeps_the_jump_table_index() {
    let expected = [
        "{decode,{ok,authentication_ok}}",
        "{decode,{ok,cleartext_password}}",
        "{decode,{ok,{md5_password,<<\"salt\">>}}}",
        "{decode,{ok,gss}}",
        "{decode,{ok,{gss_continue,<<\"gss\">>}}}",
        "{decode,{ok,{sasl,<<83,67,82,65,77,45,83,72,65,45,50,53,54,0,0>>}}}",
        "{decode,{ok,{sasl_final,<<\"v=final\">>}}}",
        "{decode,{error,<<0,0,0,13>>}}",
        "{decode,{error,<<0,0,0,4>>}}",
        "{sparse,a7}",
        "{sparse,a3}",
        "{sparse,a0}",
        "{sparse,{b,<<\"rest\">>}}",
        "{sparse,{error,<<0,0,0,1>>}}",
        "{sparse,{error,<<0,0,0,11>>}}",
        "{arity,t5}",
        "{arity,t0}",
        "{arity,t3}",
        "{arity,t6}",
        "{arity,t1}",
        "{arity,other}",
        "{arity,t2}",
        "{arity,t4}",
        "{arity,other}",
    ];
    for oracle in [false, true] {
        let exe = build_exe(
            &format!("raw_dense_switch_{oracle}"),
            &[e2e_fixture("e2e_raw_dense_switch.beam")],
            "e2e_raw_dense_switch",
            oracle,
        );
        assert_eq!(lines(&run_exe(&exe, &[])), expected);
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

/// The lifter drops the failure edge of a BIF that succeeds on its operand's type. `bnot` of an integer
/// is not one: at the bignum limit it raises `system_limit`, in a `try` and in a guard.
#[test]
fn e2e_bnot_at_the_bignum_limit_takes_the_failure_edge() {
    let expected = [
        "{caught_max,{error,system_limit}}",
        "{caught_min,non_negative}",
        "{caught_small,negative}",
        "{guard_max,failed}",
        "{guard_min,non_negative}",
        "{guard_small,negative}",
    ];
    for oracle in [false, true] {
        let exe = build_exe(
            &format!("bnot_limit_{oracle}"),
            &[e2e_fixture("e2e_bnot_limit.beam")],
            "e2e_bnot_limit",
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

/// A `wait_timeout` that no `loop_rec` precedes is woken by the messages that come while it waits and
/// by none that was there before, in a loop of any shape. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_a_wait_without_a_scan_is_woken_by_new_messages_alone() {
    let expected = std::fs::read_to_string(e2e_fixture("e2e_recv_wake.expected")).unwrap();
    let expected_lines = lines(&expected);
    let beams = [
        e2e_fixture("e2e_recv_wake.beam"),
        e2e_fixture("e2e_recv_wake_loop.beam"),
    ];
    std::thread::scope(|s| {
        let handles: Vec<_> = [false, true]
            .into_iter()
            .map(|oracle| {
                let beams = &beams;
                let expected_lines = &expected_lines;
                s.spawn(move || {
                    let exe = build_exe(
                        &format!("recv_wake_{oracle}"),
                        beams,
                        "e2e_recv_wake",
                        oracle,
                    );
                    // (With one scheduler a sender runs each time the process that waits is suspended.)
                    std::thread::scope(|inner| {
                        let runs: Vec<_> = ["1", "4"]
                            .into_iter()
                            .map(|schedulers| {
                                let exe = exe.path();
                                inner.spawn(move || {
                                    let out = run_exe(exe, &[("BEAMRT_SCHEDULERS", schedulers)]);
                                    assert_eq!(
                                        lines(&out),
                                        *expected_lines,
                                        "oracle={oracle} BEAMRT_SCHEDULERS={schedulers}"
                                    );
                                })
                            })
                            .collect();
                        for h in runs {
                            h.join().expect("recv_wake run panicked");
                        }
                    });
                })
            })
            .collect();
        for h in handles {
            h.join().expect("recv_wake build panicked");
        }
    });
}

/// A process that waits is `waiting` to `process_info/2` also when messages no clause takes are in its
/// queue, whether they came before the wait or after. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_a_process_with_unmatched_messages_is_waiting() {
    let expected = std::fs::read_to_string(e2e_fixture("e2e_process_status.expected")).unwrap();
    for oracle in [false, true] {
        let exe = build_exe(
            &format!("process_status_{oracle}"),
            &[e2e_fixture("e2e_process_status.beam")],
            "e2e_process_status",
            oracle,
        );
        assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
    }
}

/// `receive ... after T` with a `T` that is no timeout fails with the atom `timeout_value`, not a
/// tuple holding `T`, and takes no message. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_invalid_receive_timeouts_fail_as_otp() {
    let exe = build_exe(
        "e2e_timeout_value",
        &[e2e_fixture("e2e_timeout_value.beam")],
        "e2e_timeout_value",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_timeout_value.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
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

/// Spawning `erlang:apply/3` and `erlang:apply/2` on exported functions, in a program that
/// links OTP 29.1.2's own `erlang` module (META-LOAD's spawn-apply sentence): the new process
/// enters `M:F/|Args|` with `Args`. The output cannot tell whether `erlang.beam`'s `apply/2,3`
/// stub (a tail call) ran first; that beamrt unwraps before any export lookup is argued from
/// `resolve_call`, not tested. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_spawn_apply_enters_the_export_with_otp_preloaded_erlang() {
    let exe = build_exe(
        "spawn_apply_with_otp_preloaded_erlang",
        &[
            e2e_fixture("preloaded_overrides/spawn_apply_probe.beam"),
            e2e_fixture("preloaded_overrides/erlang.beam"),
        ],
        "spawn_apply_probe",
        true,
    );
    let expected =
        std::fs::read_to_string(e2e_fixture("preloaded_overrides/spawn_apply_probe.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// BIFs without side effects at the edges of their arguments, and the text of `erlang:display/1`.
/// Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_bif_arguments_answer_as_otp() {
    let exe = build_exe(
        "e2e_bif_arguments",
        &[e2e_fixture("e2e_bif_arguments.beam")],
        "e2e_bif_arguments",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_bif_arguments.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// Which exit signals a port sends (`e2e_port_signals.erl`): a normal end to linked processes that
/// trap exits only, `badsig` to the connected process for a message that is no request of its.
/// Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_port_signals_are_otps() {
    let exe = build_exe("e2e_port_signals", &[e2e_fixture("e2e_port_signals.beam")], "e2e_port_signals", true);
    let expected = std::fs::read_to_string(e2e_fixture("e2e_port_signals.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// What a port says when its program ends (`e2e_port_eof.erl`): `exit_status` before `eof`.
/// Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_port_says_the_exit_status_before_eof() {
    let exe = build_exe("e2e_port_eof", &[e2e_fixture("e2e_port_eof.beam")], "e2e_port_eof", true);
    let expected = std::fs::read_to_string(e2e_fixture("e2e_port_eof.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// The atoms a program may take to be there (`e2e_existing_atoms.erl`): what OTP's emulator always has,
/// though the runtime makes them only when it needs them. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_the_emulators_atoms_exist() {
    let exe = build_exe("e2e_existing_atoms", &[e2e_fixture("e2e_existing_atoms.beam")], "e2e_existing_atoms", true);
    let expected = std::fs::read_to_string(e2e_fixture("e2e_existing_atoms.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// ETS at the edges of its arguments: which specs `ets:select_replace/2` takes, options, default
/// objects, absent keys, a heir with and without data. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_ets_arguments_answer_as_otp() {
    let exe = build_exe(
        "e2e_ets_arguments",
        &[e2e_fixture("e2e_ets_arguments.beam")],
        "e2e_ets_arguments",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_ets_arguments.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// `unicode` on characters split over binaries and on refused chardata, in every encoding.
/// Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_unicode_chardata_answers_as_otp() {
    let exe = build_exe(
        "e2e_unicode_chardata",
        &[e2e_fixture("e2e_unicode_chardata.beam")],
        "e2e_unicode_chardata",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_unicode_chardata.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// Process BIFs: signal order after `exit(Pid, kill)`, monitors, aliases, timers and refused
/// options. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_process_bifs_answer_as_otp() {
    let exe = build_exe(
        "e2e_process_bifs",
        &[e2e_fixture("e2e_process_bifs.beam")],
        "e2e_process_bifs",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_process_bifs.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// `process_info` items, sensitive processes, clock monitors, and the place of the `'DOWN'` of a
/// process already gone. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_process_info_items_answer_as_otp() {
    let exe = build_exe(
        "e2e_process_info_items",
        &[e2e_fixture("e2e_process_info_items.beam")],
        "e2e_process_info_items",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_process_info_items.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// `erts_debug:copy_shared(Term, true)` puts the keys of a literal map in order: lookups and
/// comparisons take every flat map on the heap to be ordered. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_copy_shared_orders_the_keys_of_literal_maps() {
    let exe = build_exe(
        "e2e_copy_shared_literals",
        &[e2e_fixture("e2e_copy_shared_literals.beam")],
        "e2e_copy_shared_literals",
        true,
    );
    let expected = std::fs::read_to_string(e2e_fixture("e2e_copy_shared_literals.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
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
            beamc_driver::allocate_all_cached(&opt, target, &cas).unwrap();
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

/// `beamc --emit exe --cache-dir`: an unchanged rebuild reuses the cached object and the
/// cached link, and a change to anything either depends on (a constant in a module, the
/// entry, an option, the runtime archive's contents) misses.
#[test]
fn e2e_cli_executable_cache_hits_only_on_identical_inputs() {
    let work = TempDir::new("e2e-exe-cache");
    let cache = work.join("cache");
    let v1 = e2e_fixture("cache_const/v1/e2e_cache_const.beam");
    let v2 = e2e_fixture("cache_const/v2/e2e_cache_const.beam");
    let runtime_copy = work.join("libbeamrt-copy.a");
    std::fs::copy(libbeamrt(), &runtime_copy).unwrap();
    let mut n = 0;
    let mut build = |runtime: &Path, flags: &[&str], beam: &Path| -> (PathBuf, String) {
        n += 1;
        let exe = work.join(format!("exe{n}"));
        let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
            .args(["--emit", "exe", "--entry", "e2e_cache_const:main", "--runtime"])
            .arg(runtime)
            .arg("--cache-dir")
            .arg(&cache)
            .args(flags)
            .arg("-o")
            .arg(&exe)
            .arg(beam)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "beamc {flags:?}: {stderr}");
        let note = stderr.lines().last().unwrap_or_default().to_string();
        (exe, note)
    };
    let rt = libbeamrt();
    let (cold, note) = build(rt, &[], &v1);
    assert!(!note.contains("hit"), "cold build: {note}");
    assert_eq!(lines(&run_exe(&cold, &[])), ["1"]);

    let (warm, note) = build(rt, &[], &v1);
    assert!(note.contains("exe-object-hit, link-hit"), "unchanged rebuild: {note}");
    assert_eq!(std::fs::read(&warm).unwrap(), std::fs::read(&cold).unwrap());
    assert_eq!(lines(&run_exe(&warm, &[])), ["1"]);

    let (changed, note) = build(rt, &[], &v2);
    assert!(!note.contains("hit"), "changed constant: {note}");
    assert_eq!(lines(&run_exe(&changed, &[])), ["2"]);

    for flags in [&["--no-opt"][..], &["--keep-symbols"], &["--no-pack-relative-relocs"]] {
        let (_, note) = build(rt, flags, &v1);
        let object_hit = note.contains("exe-object-hit");
        let link_hit = note.contains("link-hit");
        match flags[0] {
            // Link flag only: the standalone object is always shared; link misses only on
            // hosts where RELR is enabled by default (ld.lld + glibc >= 2.36), while hosts
            // without default RELR emit the identical linker command and rightly hit.
            "--no-pack-relative-relocs" => assert!(object_hit, "{flags:?}: {note}"),
            // Compile flag: the object cache must miss; the content-addressed link cache
            // may legitimately hit if a trivial fixture emits identical `.o` bytes.
            "--no-opt" => assert!(!object_hit, "{flags:?}: {note}"),
            _ => assert!(!object_hit && !link_hit, "{flags:?}: {note}"),
        }
    }

    // The link cache names the runtime archive by its contents (`link_cache_key`), not by
    // its path or modification time: a copy elsewhere, or the same bytes written again later
    // (a rebuild that changed nothing), still hits. Changed contents miss
    // (`link::tests::link_cache_key_follows_nif_archive_contents_not_identity`).
    let (_, note) = build(&runtime_copy, &[], &v1);
    assert!(note.contains("exe-object-hit, link-hit"), "runtime copy: {note}");
    let later = std::fs::metadata(&runtime_copy).unwrap().modified().unwrap()
        + std::time::Duration::from_secs(60);
    std::fs::File::options()
        .write(true)
        .open(&runtime_copy)
        .unwrap()
        .set_modified(later)
        .unwrap();
    let (relinked, note) = build(&runtime_copy, &[], &v1);
    assert!(note.contains("link-hit"), "re-touched runtime: {note}");
    assert_eq!(lines(&run_exe(&relinked, &[])), ["1"]);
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

/// A bit-syntax size that is the atom `all` / `undefined` at run time is an invalid size; only
/// the literal operand means the default (whole binary, UTF). Expected lines are OTP 29.1.2's
/// output for the same `.beam` (`e2e_bs_default_size.erl`).
#[test]
fn e2e_bs_default_size_is_the_literal_operand_only() {
    let beam = e2e_fixture("e2e_bs_default_size.beam");
    let exe = build_exe("e2e_bs_default_size", &[beam], "e2e_bs_default_size", true);
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "{error,badarg}",
            "{error,badarg}",
            "<<1,2>>",
            "{error,badarg}",
            "{error,badarg}",
            "<<\"hi!\">>",
            "<<195,169,0,233,0,0,0,233>>",
            "nomatch",
            "{ok,<<1>>}",
            "{ok,<<2,3>>}",
            "nomatch",
            "nomatch",
        ]
    );
}

/// `bs_get_binary2` with the literal size `all` (hand-written assembly, `erlc +from_asm`; no
/// OTP 29 compiler emits it) takes the rest of a unit-aligned binary without moving the
/// position, and `bs_skip_bits2` with `all` does not match. Expected lines are OTP 29.1.2's.
#[test]
fn e2e_bs_get_binary2_all_is_the_tail() {
    let beam = e2e_fixture("e2e_bs_get_all.beam");
    let exe = build_exe("e2e_bs_get_all", &[beam], "e2e_bs_get_all", true);
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        ["nomatch", "{ok,<<2,3>>}", "nomatch", "nomatch"]
    );
}

/// Native record identity and the local / external reference forms. Expected lines are what
/// OTP 29.1.2 prints for the same modules (`e2e_nrec.erl`, `e2e_nrec_a.erl`).
#[test]
fn e2e_native_record_identity_and_reference_forms() {
    let beams = [e2e_fixture("e2e_nrec_a.beam"), e2e_fixture("e2e_nrec.beam")];
    let exe = build_exe("e2e_nrec", &beams, "e2e_nrec", true);
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "<<1>>",
            "<<1>>",
            "0",
            "{error,{badfield,{{m,pt},y}}}",
            "{error,{badrecord,#e2e_nrec_a:pub{a=1}}}",
            "{error,{badrecord,#e2e_nrec_a:pt{x=1,y=2}}}",
            "1",
            "{error,{badrecord,#e2e_nrec_a:pub{a=7}}}",
            "[]",
            "#e2e_nrec_a:pub{a=3}",
            "{error,{badrecord,{e2e_nrec_a,pt}}}",
            "{error,{badrecord,#other:pt{x=[],y=<<1>>}}}",
            "#e2e_nrec_a:pt{x=9,y=2}",
            "[true,false,false,false]",
            "[{x,1},{x,[]},nomatch,nomatch]",
            "[nomatch,{a,1}]",
            "{false,false,true,true,false}",
            "{95257350,82498680,91200185}",
            "false",
            "{true,false}",
        ]
    );
}

/// A native record literal carries its own `is_exported` flag, whatever its module declares.
/// `erlc` does not write such literals, so `e2e_nrec_lit_terms.escript` does. Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_native_record_literals_keep_their_own_exported_flag() {
    let beams = ["e2e_nrec_a.beam", "e2e_nrec_lit_terms.beam", "e2e_nrec_lit.beam"].map(e2e_fixture);
    let exe = build_exe("e2e_nrec_lit", &beams, "e2e_nrec_lit", true);
    let expected = std::fs::read_to_string(e2e_fixture("e2e_nrec_lit.expected")).unwrap();
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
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

#[test]
fn e2e_system_info_scheduler_id_is_the_running_scheduler() {
    let beams = [
        e2e_fixture("scheduler_id.beam"),
        e2e_fixture("otp29_lists.beam"),
    ];
    let exe = build_exe("scheduler_id", &beams, "scheduler_id", true);
    for schedulers in ["1", "4"] {
        let out = run_exe(&exe, &[("BEAMRT_SCHEDULERS", schedulers)]);
        assert_eq!(lines(&out), ["ok"], "BEAMRT_SCHEDULERS={schedulers}");
    }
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

/// `apply(M, F, Args)` whose `M` or `F` is a boxed non-atom raises `badarg` with the
/// original `M` and `F` in its `erlang:apply/3` frame, also when the heap asks for a
/// collection at the call (`e2e_apply_operand_gc.erl`). Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_apply_non_atom_operands_survive_gc() {
    let beams = [e2e_fixture("e2e_apply_operand_gc.beam")];
    let expected = std::fs::read_to_string(e2e_fixture("e2e_apply_operand_gc.expected")).unwrap();
    let exe = build_exe("e2e_apply_operand_gc", &beams, "e2e_apply_operand_gc", false);
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
}

/// Closed `U-RT-NEWFUN-ETF`: a decoded ETF `NEW_FUN_EXT` that names a function of this
/// program without its 16-byte `Uniq` is `{badfun, G}` however it is called, never runs the
/// program's code, and is another term than the real fun (`=:=`, map keys, `fun_info`,
/// `term_to_binary`); the unchanged bytes are the fun and run it (`e2e_newfun_etf.erl`). The first
/// 16 lines are OTP 29.1.2's `erl` output (the last two start a process on the fun, `spawn1`). The last 6 (the real `Uniq` with a forged `Index`,
/// `Arity` or `NumFree`) have no OTP answer (it reads past the closure): beamrt must refuse them.
#[test]
fn e2e_a_decoded_fun_without_the_programs_uniq_is_badfun() {
    let beams = [e2e_fixture("e2e_newfun_etf.beam")];
    let mut expected = std::fs::read_to_string(e2e_fixture("e2e_newfun_etf.expected")).unwrap();
    for fun in ["f0", "f2"] {
        // `==` compares module, index, OldUniq, NumFree and the free variables, not the arity
        for (case, eq) in [("index", false), ("arity", true), ("num_free", false)] {
            expected.push_str(&format!(
                "{{{fun},{case},[badfun],{{ran,false}},{{false,{eq},2,true,[true,true,true,true]}}}}\n"
            ));
        }
    }
    // case order: every OTP case of both funs, then the forged ones
    assert_eq!(lines(&expected).len(), 22);
    for oracle in [true, false] {
        let exe = build_exe(&format!("e2e_newfun_etf_{oracle}"), &beams, "e2e_newfun_etf", oracle);
        assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected), "oracle = {oracle}");
    }
}

/// `apply` with 256 or more arguments (`e2e_apply_long_args.erl`, APPLY-OTP-DIVERGENCE D2):
/// `undef` up to 1023, `system_limit` from 1024, `badarg` / `badfun` checked first.
/// Expected = OTP 29.1.2 `erl`.
#[test]
fn e2e_apply_long_argument_lists_follow_otp() {
    let beams = [e2e_fixture("e2e_apply_long_args.beam")];
    let expected = std::fs::read_to_string(e2e_fixture("e2e_apply_long_args.expected")).unwrap();
    let exe = build_exe("e2e_apply_long_args", &beams, "e2e_apply_long_args", false);
    assert_eq!(lines(&run_exe(&exe, &[])), lines(&expected));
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
fn e2e_runtime_allocations_are_collected_at_reduction_yields() {
    // The loop's map updates allocate only inside the runtime (overflow fragment); its
    // compiled code never reaches `beamrt_gc_alloc`, so the heap must be collected at its
    // reduction yields instead of growing by every update's garbage (~18M words here).
    let exe = build_exe(
        "e2e_map_loop_gc",
        &[e2e_fixture("e2e_map_loop_gc.beam")],
        "e2e_map_loop_gc",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["195", "true"]);
}

fn link_cli_arithmetic(exe: &Path, flags: &[&str]) {
    let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--entry", "e2e_arith:main", "--runtime"])
        .arg(libbeamrt())
        .args(flags)
        .arg("-o")
        .arg(exe)
        .arg(repo_fixture("arith.beam"))
        .arg(e2e_fixture("e2e_arith.beam"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "beamc failed for {flags:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// `beamc --emit exe` of one fixture; returns the executable's size and output lines.
fn cli_exe(dir: &TempDir, module: &str) -> (u64, Vec<String>) {
    cli_exe_env(dir, module, &[])
}

fn cli_exe_env(dir: &TempDir, module: &str, envs: &[(&str, &str)]) -> (u64, Vec<String>) {
    let exe = dir.join(module);
    cli_link(&exe, module, &[]);
    let size = std::fs::metadata(&exe).unwrap().len();
    let lines = lines(&run_exe(&exe, envs))
        .into_iter()
        .map(str::to_string)
        .collect();
    (size, lines)
}

fn cli_link(exe: &Path, module: &str, flags: &[&str]) {
    let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(flags)
        .args([
            "--emit",
            "exe",
            "--entry",
            &format!("{module}:main"),
            "--runtime",
        ])
        .arg(libbeamrt())
        .arg("-o")
        .arg(exe)
        .arg(e2e_fixture(&format!("{module}.beam")))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "beamc failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// The functions of `beamrt` in the executable of one fixture, by their mangled names.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn linked_runtime_functions(dir: &TempDir, module: &str) -> Vec<String> {
    use std::os::unix::fs::PermissionsExt;
    // `--keep-symbols` would keep all of the runtime as well: this link is as every other, but
    // for the flags that strip.
    let cc = dir.join("cc");
    let script = "#!/bin/sh\nfor arg do\n  shift\n  case $arg in\n    -Wl,--strip-all | -Wl,-S,-x) ;;\n    *) set -- \"$@\" \"$arg\" ;;\n  esac\ndone\nexec cc \"$@\"\n";
    std::fs::write(&cc, script).unwrap();
    std::fs::set_permissions(&cc, std::fs::Permissions::from_mode(0o755)).unwrap();
    let exe = dir.join(format!("{module}-symbols"));
    cli_link(&exe, module, &["--linker", cc.to_str().unwrap()]);
    let output = Command::new("nm").arg(&exe).output().expect("nm");
    assert!(output.status.success(), "{}: {output:?}", exe.display());
    let table = String::from_utf8(output.stdout).unwrap();
    let names: Vec<String> = table
        .lines()
        .filter_map(|line| line.split_whitespace().last())
        .filter(|name| name.contains("6beamrt"))
        .map(str::to_string)
        .collect();
    assert!(names.len() > 100, "{} is stripped", exe.display());
    names
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn assert_nif_exports(exe: &Path, expected: &[&str]) {
    let flags = if cfg!(target_os = "macos") {
        &["-gU"][..]
    } else {
        &["-D", "--defined-only"][..]
    };
    let output = Command::new("nm")
        .args(flags)
        .arg(exe)
        .output()
        .expect("inspect standalone dynamic symbols");
    assert!(output.status.success(), "{}: {output:?}", exe.display());
    let table = String::from_utf8(output.stdout).unwrap();
    let mut actual: Vec<_> = table
        .lines()
        .filter_map(|line| line.split_whitespace().last())
        .map(|name| name.trim_start_matches('_'))
        .filter(|name| name.starts_with("enif_"))
        .collect();
    actual.sort_unstable();
    assert_eq!(actual, expected, "{} dynamic NIF API", exe.display());
}

#[test]
fn e2e_standalone_control_bifs_do_not_require_nif_exports() {
    let dir = TempDir::new("e2e-bif-controls");
    let (_, out) = cli_exe(&dir, "e2e_family_controls");
    assert_eq!(out, ["control_ok"]);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    assert_nif_exports(&dir.join("e2e_family_controls"), &[]);
}

#[test]
fn e2e_bif_families_link_only_when_the_program_can_reach_them() {
    let dir = TempDir::new("e2e-bif-families");
    // `re` named statically, as an apply target, or made at run time by an atom source:
    // the family is linked and every call works.
    let (_, out) = cli_exe(&dir, "e2e_family_re_static");
    assert_eq!(out, ["{match,[[{1,1}],[{4,1}]]}"]);
    let (_, out) = cli_exe(&dir, "e2e_family_re_apply");
    assert_eq!(out, ["{match,[{1,1}]}"]);
    let atom_source = std::fs::read(e2e_fixture("e2e_family_re_list_to_atom.beam")).unwrap();
    let module = beamc_driver::decode_beam(&atom_source).unwrap();
    assert!(!module.atoms.iter().any(|name| name == "re"));
    assert!(module.atoms.iter().any(|name| name == "list_to_atom"));
    let (_, out) = cli_exe(&dir, "e2e_family_re_list_to_atom");
    assert_eq!(out, ["{match,[{2,1}]}"]);
    let (_, out) = cli_exe(&dir, "e2e_family_re_binary_to_term");
    assert_eq!(out, ["{match,[{0,1}]}"]);
    // Named only in a module attribute, read back through `module_info(attributes)`.
    let (_, out) = cli_exe(&dir, "e2e_family_re_attr");
    assert_eq!(out, ["re", "{match,[{1,1}]}"]);
    // Made by a NIF (`enif_make_atom`).
    let nif = build_named_nif_so("e2e_family_re_nif");
    let (_, out) = cli_exe_env(
        &dir,
        "e2e_family_re_nif",
        &[("E2E_FAMILY_NIF_PATH", nif.to_str().unwrap())],
    );
    assert_eq!(out, ["ok", "re", "{match,[{1,1}]}", "nif_families_ok"]);
    // A program that can never name `re` leaves the regex engine out of the executable.
    let (without_any, out) = cli_exe(&dir, "e2e_family_none");
    assert_eq!(out, ["hello"]);
    assert!(
        !beamrt::bif::registered()
            .iter()
            .any(|bif| bif.module == "re"),
        "default E2E runtime must not unify in the all-bif-families feature"
    );
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        let engine = |module: &str| {
            let mut names = linked_runtime_functions(&dir, module);
            // All that compiles or searches goes on in steps. A scope can drop patterns without it.
            names.retain(|name| name.contains("6beamrt2re") && name.contains("5go_on"));
            names
        };
        assert!(!engine("e2e_family_re_static").is_empty());
        assert_eq!(engine("e2e_family_none"), [""; 0]);
    }
    let (with_ets, out) = cli_exe(&dir, "e2e_family_ets_static");
    assert_eq!(out, ["ets_ok"]);
    let (with_file, out) = cli_exe(&dir, "e2e_family_file_apply");
    assert_eq!(out, ["file_ok"]);
    let (_, out) = cli_exe(&dir, "e2e_family_ets_file_attr");
    assert_eq!(out, ["attr_ok"]);
    let literal = std::fs::read(e2e_fixture("e2e_family_ets_literal.beam")).unwrap();
    let module = beamc_driver::decode_beam(&literal).unwrap();
    assert!(!module.atoms.iter().any(|name| name == "ets"));
    assert!(module.literals.iter().any(|lit| {
        let value = beamc_core::beam::etf::decode_etf(lit).unwrap();
        value
            .nodes
            .iter()
            .any(|node| matches!(node, beamc_core::beam::etf::EtfNode::Atom(a) if a == "ets"))
    }));
    let (_, out) = cli_exe(&dir, "e2e_family_ets_literal");
    assert_eq!(out, ["literal_ok"]);
    let existing = std::fs::read(e2e_fixture("e2e_family_nif_existing_atom.beam")).unwrap();
    let module = beamc_driver::decode_beam(&existing).unwrap();
    assert!(!module.atoms.iter().any(|name| name == "load_nif"));
    let (_, out) = cli_exe(&dir, "e2e_family_nif_existing_atom");
    assert_eq!(out, ["load_failed"]);
    for (family, with) in [("ets", with_ets), ("prim_file", with_file)] {
        assert!(
            with > without_any + 64_000,
            "{family} family not dropped: {with} vs {without_any} bytes"
        );
    }
    #[cfg(target_os = "linux")]
    {
        let mut expected: Vec<_> = beamrt::nif::ENIF_EXPORTS
            .0
            .iter()
            .map(|(name, _)| *name)
            .collect();
        expected.sort_unstable();
        assert_eq!(expected.len(), 180);
        for (fixture, names) in [
            ("e2e_family_none", &[][..]),
            ("e2e_family_ets_literal", &[][..]),
            ("e2e_family_re_nif", expected.as_slice()),
            ("e2e_family_re_list_to_atom", expected.as_slice()),
            ("e2e_family_re_binary_to_term", expected.as_slice()),
            ("e2e_family_nif_existing_atom", expected.as_slice()),
            ("e2e_family_file_apply", expected.as_slice()),
        ] {
            assert_nif_exports(&dir.join(fixture), names);
        }
    }
    // A program big enough for compacted startup metadata (the descriptor's version is
    // rewritten while the object is written): the family flag must survive that.
    let clbg = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures");
    let exe = dir.join("regexredux");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cmd.args(["--emit", "exe", "--entry", "regexredux:main/1", "--runtime"])
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe)
        .arg(clbg.join("regexredux.beam"));
    for m in [
        "lists",
        "io_lib",
        "io_lib_format",
        "io_real",
        "io_lib_pretty",
        "epp",
    ] {
        cmd.arg(clbg.join("otp29").join(format!("{m}.beam")));
    }
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(&exe)
        .arg("0")
        .stdin(std::fs::File::open(clbg.join("regexredux-input.txt")).unwrap())
        .output()
        .unwrap();
    let expected = std::fs::read_to_string(clbg.join("expected/regexredux.out")).unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    // The descriptor names exactly the reachable families.
    let atoms = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    assert!(beamc_driver::bif_families(&atoms(&["e2e_family_none", "main"])).is_empty());
    assert_eq!(
        beamc_driver::bif_families(&atoms(&["m", "re", "run"])),
        ["beamrt_bif_family_re"]
    );
    assert_eq!(
        beamc_driver::bif_families(&atoms(&["m", "ets", "lookup"])),
        ["beamrt_bif_family_ets"]
    );
    assert_eq!(
        beamc_driver::bif_families(&atoms(&["m", "prim_file", "internal_normalize_utf8"])),
        ["beamrt_bif_family_prim_file", "beamrt_bif_family_load_nif"]
    );
    assert_eq!(
        beamc_driver::bif_families(&atoms(&["erts_debug"])),
        ["beamrt_bif_family_erts_debug"]
    );
    assert_eq!(
        beamc_driver::bif_families(&atoms(&["beamc_rt", "scope_start"])),
        ["beamrt_bif_family_scope"]
    );
    macro_rules! control_family_symbols {
        ($( $family:ident, $symbol:literal; $( $m:literal : $n:literal / $a:literal => $f:path ),+ $(,)? );+ $(;)?) => {
            const CONTROL_FAMILIES: &[(&str, &[&str])] = &[$(($symbol, &[$($n),+])),+];
        };
    }
    beamc_core::control_bif_families!(control_family_symbols, crate);
    for &(symbol, names) in CONTROL_FAMILIES {
        for &name in names {
            if !beamc_core::abi_names::bif_family::ATOM_SOURCES.contains(&name) {
                assert_eq!(beamc_driver::bif_families(&atoms(&[name])), [symbol]);
            }
        }
    }
    use beamc_core::abi_names::bif_family::{FAMILIES, LOAD_NIF_FAMILY_SYMBOL};
    let symbols: Vec<_> = FAMILIES
        .iter()
        .filter(|family| !family.internal)
        .map(|family| family.symbol)
        .chain(CONTROL_FAMILIES.iter().map(|&(symbol, _)| symbol))
        .chain([LOAD_NIF_FAMILY_SYMBOL])
        .collect();
    for family in FAMILIES.iter().filter(|family| family.preloaded_nif) {
        assert_eq!(
            beamc_driver::bif_families(&atoms(&["m", family.module])),
            [family.symbol, LOAD_NIF_FAMILY_SYMBOL]
        );
    }
    for source in beamc_core::abi_names::bif_family::ATOM_SOURCES {
        assert_eq!(
            beamc_driver::bif_families(&atoms(&["m", source])),
            symbols,
            "{source}"
        );
    }
    for source in [
        "load_nif",
        "dist_ext_to_term",
        "list_to_existing_atom",
        "binary_to_existing_atom",
    ] {
        assert!(beamc_core::abi_names::bif_family::ATOM_SOURCES.contains(&source));
    }
}

#[test]
fn e2e_backtrace_depth_bounds_exception_stacktraces() {
    let exe = build_exe(
        "e2e_backtrace_depth",
        &[e2e_fixture("e2e_backtrace_depth.beam")],
        "e2e_backtrace_depth",
        true,
    );
    assert_eq!(lines(&run_exe(&exe, &[])), ["{true,true,true}"]);
}

/// R-GROW: compiled code run by the portable service (`user`, a Rust-native process, through
/// `call_xentry`) that exhausts its stack reservation ends that process with `system_limit`; the
/// rest of the instance runs on (`exports.rs` `exhaustion_ends_process`). Every target: the
/// fix does not depend on the platform (on OpenBSD the reservation is 1 MiB, still exhausted).
/// Then, as OTP 29.1.2 `user_drv` (`user_drv.erl:584-587`), the runtime restarts `user`: a new
/// pid has the name, `put_chars` requests to `user` (what `io:format(user, ...)` and kernel
/// `logger_std_h` send) write stdout and are answered `ok`, and a request to the old server ends
/// `terminated`. The same module on OTP 29.1.2 `erl -noshell`, with `exit(GL, kill)` for the
/// exhaustion, prints the same lines (`{down,killed}` first). The `io` module path itself is
/// checked with the OTP boot closure (`docs/OTP29_CONFORMANCE.md`).
#[test]
fn e2e_user_io_stack_exhaustion_ends_only_the_io_server() {
    let exe = build_exe(
        "e2e_user_io_stack",
        &[e2e_fixture("e2e_user_io_stack.beam")],
        "e2e_user_io_stack",
        true,
    );
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "{down,system_limit}",
            "after_io",
            "{new_user,true}",
            "via_user",
            "{format_user,ok}",
            "via_put_chars",
            "{put_chars_user,ok}",
            "{group_leader,true}",
            "{old_gl,{error,terminated}}",
        ]
    );
}

/// Stack exhaustion cannot be caught by `try ... catch` or legacy `catch` on native or Wasm:
/// only the overflowing process ends with `system_limit`, and the instance continues (#1770).
#[test]
fn e2e_stack_exhaustion_is_uncatchable_system_limit() {
    let exe = build_exe(
        "e2e_wasm_stack_exhaust",
        &[e2e_fixture("e2e_wasm_stack_exhaust.beam")],
        "e2e_wasm_stack_exhaust",
        true,
    );
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "{try_down,system_limit}",
            "{catch_down,system_limit}",
            "after_overflow",
        ]
    );
}

/// The restarted `user` refuses input, as in OTP 29.1.2, where `user_drv` keeps the old server as
/// its current group and answers reads from any other `{error, enotsup}` (`user_drv.erl:496-504`).
/// The old server reads `first`, is killed; the test then writes `second` and closes stdin.
/// Measured on OTP 29.1.2 `erl -noshell` with the same module and input: the same five lines,
/// and there, at times, a `user_sup` supervisor report from logger, which this test does not link.
#[test]
fn e2e_user_io_restarted_user_refuses_input() {
    use std::io::{BufRead, Write};
    let exe = build_exe(
        "e2e_user_stdin_restart",
        &[e2e_fixture("e2e_user_stdin_restart.beam")],
        "e2e_user_stdin_restart",
        true,
    );
    let mut child = Command::new(&*exe)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take();
    stdin.as_mut().unwrap().write_all(b"first\n").unwrap();
    let mut out = Vec::new();
    for line in std::io::BufReader::new(child.stdout.take().unwrap()).lines() {
        let line = line.unwrap();
        if line == "ready" {
            let mut w = stdin.take().unwrap();
            // Nothing reads `second`: the restarted `user` refuses without reading, so the
            // program can print its last two lines, exit and close the pipe before this write.
            // That write then fails with `BrokenPipe`; any other error is a failure.
            match w.write_all(b"second\n") {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {}
                Err(e) => panic!("writing `second`: {e}"),
            }
        }
        out.push(line);
    }
    drop(stdin);
    assert!(child.wait().unwrap().success());
    assert_eq!(
        out,
        [
            "{first,\"first\\n\"}",
            "{new_user,true}",
            "ready",
            "{second,{error,enotsup}}",
            "{then,{error,enotsup}}",
        ]
    );
}

/// `user` traps exits, as OTP's `group` (`group.erl:133`): `exit(user, shutdown)` and any other
/// exit signal but `kill` leave it running under the same pid and name (measured on OTP 29.1.2
/// `erl -noshell` with the same module: the same four lines).
#[test]
fn e2e_user_io_ignores_exit_signals_other_than_kill() {
    let exe = build_exe(
        "e2e_user_exit_signals",
        &[e2e_fixture("e2e_user_exit_signals.beam")],
        "e2e_user_exit_signals",
        true,
    );
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "alive",
            "{same_user,true}",
            "via_user",
            "{put_chars_user,ok}",
        ]
    );
}

/// R-RT-FETCH-LOCAL (TCB_UNTESTED `U-RT-FETCH-LOCAL`): every admitted builtin answers the same,
/// and writes the same output, with and without an early drain of the inbound queue
/// (`e2e_fetch_local.erl`: signals to itself left on the inbound queue, the builtin called, the
/// queue drained into the mailbox by a `receive ... after 0`, the builtin called again). The cases
/// cover every `ADMITTED` row, each `fetch_local = true`, normal returns of `get_module_info` and
/// `load_nif` included (the module is loaded); a row added to `ADMITTED` fails the coverage check
/// until it has a case here. Two argument rows of K2's `ARG_ADMITTED` (#1772) have a case too:
/// `process_flag(trap_exit, true)` and `process_flag(message_queue_data, off_heap)`, each set and
/// put back to its old value, so both calls answer `{Old, Value}` alike. A message to itself goes
/// to the inbound queue
/// (`scheduler::send_untraced` -> `deliver_to_pid`, `sh.inbound.push`), not to the mailbox; Erlang
/// cannot observe that queue without draining it (`process_info(self(), message_queue_len)`
/// fetches first, `process_request.rs` `process_info`), so the "undrained at the first call" half
/// is asserted at the runtime level by `scheduler::tests::
/// admitted_builtins_answer_the_same_before_and_after_a_drain` (queue non-empty and mailbox empty
/// before and after the call, mailbox 3 after the drain).
#[test]
fn e2e_admitted_builtins_answer_the_same_after_an_early_drain() {
    const COVERED: [&str; 273] = [
        "erlang:get_module_info/1",
        "erlang:get_module_info/2",
        "erlang:display/1",
        "erlang:halt/2",
        "erlang:load_nif/2",
        "erlang:nif_error/1",
        "erlang:exit/1",
        "erlang:monotonic_time/1",
        "ets:whereis/1",
        "ets:safe_fixtable/2",
        "erlang:alias/1",
        "os:system_time/1",
        "maps:remove/2",
        "ets:insert/2",
        "ets:member/2",
        "persistent_term:put/2",
        "ets:lookup/2",
        "ets:lookup_element/3",
        "persistent_term:get/1",
        "persistent_term:get/2",
        "erlang:whereis/1",
        "erlang:get/1",
        "erlang:node/0",
        "erlang:nodes/0",
        "erlang:node/1",
        "erlang:band/2",
        "erlang:bor/2",
        "erlang:bxor/2",
        "erlang:error/1",
        "erlang:error/2",
        "erlang:error/3",
        "erlang:throw/1",
        "erlang:atom_to_list/1",
        "erlang:=:=/2",
        "erlang:=/=/2",
        "erlang:++/2",
        "lists:member/2",
        "lists:reverse/2",
        "lists:keyfind/3",
        "erlang:length/1",
        "erlang:integer_to_list/1",
        "erlang:--/2",
        "erlang:bsl/2",
        "erlang:bsr/2",
        "erlang:div/2",
        "maps:merge/2",
        "lists:keymember/3",
        "erlang:binary_to_list/1",
        "erlang:list_to_binary/1",
        "erlang:hd/1",
        "erlang:self/0",
        "erlang:list_to_atom/1",
        "erlang:is_atom/1",
        "erlang:byte_size/1",
        "erlang:-/1",
        "erlang:-/2",
        "erlang:float_to_list/1",
        "erts_internal:binary_to_integer/2",
        "ets:first/1",
        "ets:next/2",
        "ets:delete/2",
        "ets:delete_object/2",
        "ets:new/2",
        "erlang:make_ref/0",
        "erlang:rem/2",
        "erlang:iolist_to_binary/1",
        "erlang:integer_to_list/2",
        "maps:keys/1",
        "maps:from_list/1",
        "lists:keysearch/3",
        "erlang:element/2",
        "erlang:map_get/2",
        "erlang:>=/2",
        "maps:find/2",
        "erlang:is_map_key/2",
        "erlang:map_size/1",
        "maps:put/3",
        "erlang:tuple_size/1",
        "erlang:max/2",
        "erlang:min/2",
        "maps:take/2",
        "erlang:+/2",
        "erlang:*/2",
        "erlang:not/1",
        "erlang:split_binary/2",
        "ets:take/2",
        "erlang:abs/1",
        "erlang:monotonic_time/0",
        "ets:info/2",
        "erlang:tl/1",
        "erlang:bit_size/1",
        "erlang:setelement/3",
        "maps:is_key/2",
        "maps:update/3",
        "erlang:bnot/1",
        "erlang:and/2",
        "erlang:or/2",
        "erlang:xor/2",
        "erlang:float/1",
        "erlang:trunc/1",
        "erlang:round/1",
        "erlang:ceil/1",
        "erlang:floor/1",
        "erlang:size/1",
        "erlang:==/2",
        "erlang:/=/2",
        "erlang:</2",
        "erlang:=</2",
        "erlang:>/2",
        "erlang:is_binary/1",
        "erlang:is_bitstring/1",
        "erlang:is_boolean/1",
        "erlang:is_float/1",
        "erlang:is_function/1",
        "erlang:is_integer/1",
        "erlang:is_list/1",
        "erlang:is_map/1",
        "erlang:is_number/1",
        "erlang:is_pid/1",
        "erlang:is_port/1",
        "erlang:is_reference/1",
        "erlang:is_tuple/1",
        "erlang:is_function/2",
        "erlang:is_record/2",
        "erlang:is_record/3",
        "erlang:is_integer/3",
        "erlang:+/1",
        "erlang://2",
        "erlang:binary_part/3",
        "erlang:insert_element/3",
        "erlang:delete_element/2",
        "maps:get/2",
        "binary:first/1",
        "binary:last/1",
        "binary:at/2",
        "binary:part/2",
        "binary:part/3",
        "erts_internal:cmp_term/2",
        "math:sqrt/1",
        "math:floor/1",
        "math:ceil/1",
        "math:log/1",
        "math:log2/1",
        "math:log10/1",
        "math:exp/1",
        "math:pow/2",
        "erlang:binary_part/2",
        "erlang:float_to_binary/1",
        "erlang:float_to_binary/2",
        "erlang:float_to_list/2",
        "erlang:binary_to_float/1",
        "erlang:list_to_float/1",
        "erts_internal:time_unit/0",
        "erts_internal:perf_counter_unit/0",
        "erlang:integer_to_binary/1",
        "erlang:integer_to_binary/2",
        "erlang:atom_to_binary/2",
        "binary:encode_unsigned/1",
        "binary:encode_unsigned/2",
        "binary:decode_unsigned/1",
        "binary:decode_unsigned/2",
        "binary:referenced_byte_size/1",
        "unicode:bin_is_7bit/1",
        "erlang:binary_to_atom/2",
        "erlang:binary_to_existing_atom/2",
        "erlang:list_to_existing_atom/1",
        "erlang:system_time/0",
        "erlang:system_time/1",
        "os:system_time/0",
        "erlang:timestamp/0",
        "erlang:time_offset/0",
        "erlang:time_offset/1",
        "os:timestamp/0",
        "os:perf_counter/0",
        "erlang:iolist_size/1",
        "erlang:iolist_to_iovec/1",
        "binary:list_to_bin/1",
        "erlang:binary_to_list/3",
        "erlang:bitstring_to_list/1",
        "maps:values/1",
        "erlang:md5/1",
        "erlang:crc32/1",
        "erlang:crc32/2",
        "erlang:adler32/1",
        "erlang:adler32/2",
        "erlang:tuple_to_list/1",
        "erlang:unique_integer/0",
        "erlang:get/0",
        "ets:is_compiled_ms/1",
        "maps:from_keys/2",
        "erlang:make_tuple/2",
        "erlang:make_tuple/3",
        "binary:copy/1",
        "binary:copy/2",
        "erlang:phash2/1",
        "erlang:phash2/2",
        "erlang:phash/2",
        "erlang:external_size/1",
        "erlang:external_size/2",
        "ets:info/1",
        "ets:last/1",
        "ets:prev/2",
        "ets:first_lookup/1",
        "ets:last_lookup/1",
        "ets:next_lookup/2",
        "ets:prev_lookup/2",
        "ets:rename/2",
        "ets:setopts/2",
        "atomics:get/2",
        "atomics:put/3",
        "atomics:add/3",
        "atomics:add_get/3",
        "atomics:exchange/3",
        "erts_internal:counters_get/2",
        "erts_internal:counters_put/3",
        "ets:insert_new/2",
        "ets:update_counter/3",
        "ets:update_element/3",
        "ets:slot/2",
        "ets:match_spec_compile/1",
        "erts_internal:counters_add/3",
        "erts_internal:map_next/3",
        "erlang:unique_integer/1",
        "erlang:append_element/2",
        "erlang:decode_packet/3",
        "binary:split/2",
        "binary:split/3",
        "binary:match/2",
        "binary:match/3",
        "binary:matches/2",
        "binary:matches/3",
        "binary:compile_pattern/1",
        "ets:match_spec_run_r/3",
        "erlang:term_to_binary/1",
        "erlang:term_to_binary/2",
        "erlang:term_to_iovec/1",
        "erlang:term_to_iovec/2",
        "erlang:system_info/1",
        "os:getenv/1",
        "erlang:module_loaded/1",
        "file:native_name_encoding/0",
        "erlang:registered/0",
        "erlang:processes/0",
        "erlang:ports/0",
        "erlang:has_prepared_code_on_load/1",
        "erlang:display_string/2",
        "erlang:list_to_tuple/1",
        "unicode:characters_to_list/2",
        "erlang:function_exported/3",
        "unicode:characters_to_binary/2",
        "erlang:pid_to_list/1",
        "erlang:port_to_list/1",
        "erlang:is_builtin/3",
        "erlang:md5_update/2",
        "erlang:nodes/1",
        "erts_internal:list_to_integer/2",
        "erlang:loaded/0",
        "erlang:md5_final/1",
        "erlang:md5_init/0",
        "erlang:nodes/2",
        "erlang:pre_loaded/0",
        "erlang:ref_to_list/1",
        "os:getpid/0",
        "net_kernel:dflag_unicode_io/1",
        "io:printable_range/0",
        "error_logger:warning_map/0",
        "string:list_to_float/1",
        "re:run/3",
        "re:run/2",
        "erlang:cancel_timer/1",
        "erlang:read_timer/1",
        "erlang:fun_info/2",
        "erlang:fun_info_mfa/1",
    ];
    use beamc_core::mach_verify::linear::table::ADMITTED;
    use std::collections::BTreeSet;
    let admitted: BTreeSet<String> = ADMITTED
        .iter()
        .map(|a| {
            let name = format!("{}:{}/{}", a.module, a.function, a.arity);
            assert!(a.fetch_local, "{name} is admitted with fetch_local = false");
            name
        })
        .collect();
    let covered: BTreeSet<String> = COVERED.iter().map(|s| s.to_string()).collect();
    assert_eq!(admitted, covered, "every ADMITTED row needs a case in e2e_fetch_local.erl");
    let exe = build_exe(
        "e2e_fetch_local",
        &[e2e_fixture("e2e_fetch_local.beam")],
        "e2e_fetch_local",
        true,
    );
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        [
            "{get_module_info_1,true}",
            "{get_module_info_2_module,true}",
            "{get_module_info_2_exports,true}",
            "{get_module_info_2_attributes,true}",
            "{get_module_info_2_compile,true}",
            "{get_module_info_2_md5,true}",
            "{get_module_info_1_badarg,true}",
            "{get_module_info_2_badarg,true}",
            "{drain_case,1}",
            "{drain_case,1}",
            "{display_1,true}",
            "{halt_2_badarg,true}",
            "{load_nif_2,true}",
            "{load_nif_2_badarg,true}",
            "{nif_error_1,true}",
            "{exit_1,true}",
            "{monotonic_time_1,true}",
            "{monotonic_time_1_badarg,true}",
            "{ets_whereis_1,true}",
            "{ets_whereis_1_undefined,true}",
            "{ets_safe_fixtable_2,true}",
            "{ets_safe_fixtable_2_badarg,true}",
            "{alias_1,true}",
            "{alias_1_badarg,true}",
            "{os_system_time_1,true}",
            "{os_system_time_1_badarg,true}",
            "{maps_remove_2,true}",
            "{maps_remove_2_large,true}",
            "{maps_remove_2_absent,true}",
            "{maps_remove_2_badmap,true}",
            "{ets_insert_2,true}",
            "{ets_insert_2_map_key,true}",
            "{ets_insert_2_badarg,true}",
            "{ets_member_2,true}",
            "{ets_member_2_map_key,true}",
            "{ets_member_2_badarg,true}",
            "{pt_put_2,true}",
            "{ets_lookup_2,true}",
            "{ets_lookup_2_none,true}",
            "{ets_lookup_2_badarg,true}",
            "{ets_lookup_element_3,true}",
            "{ets_lookup_element_3_badarg,true}",
            "{pt_get_1,true}",
            "{pt_get_1_map_key,true}",
            "{pt_get_1_badarg,true}",
            "{pt_get_2,true}",
            "{pt_get_2_default,true}",
            "{whereis_1,true}",
            "{whereis_1_none,true}",
            "{whereis_1_badarg,true}",
            "{get_1,true}",
            "{get_1_map_key,true}",
            "{get_1_none,true}",
            "{node_0,true}",
            "{nodes_0,true}",
            "{node_1,true}",
            "{node_1_badarg,true}",
            "{band_2,true}",
            "{bor_2,true}",
            "{bxor_2,true}",
            "{bxor_2_badarith,true}",
            "{error_1,true}",
            "{error_2,true}",
            "{error_2_none,true}",
            "{error_3,true}",
            "{throw_1,true}",
            "{atom_to_list_1,true}",
            "{atom_to_list_1_badarg,true}",
            "{eqx_2,true}",
            "{nex_2,true}",
            "{append_2,true}",
            "{append_2_badarg,true}",
            "{append_2_long,true}",
            "{list_member_2,true}",
            "{list_member_2_badarg,true}",
            "{list_member_2_long,true}",
            "{reverse_2,true}",
            "{reverse_2_badarg,true}",
            "{reverse_2_long,true}",
            "{keyfind_3,true}",
            "{keyfind_3_badarg,true}",
            "{keyfind_3_long,true}",
            "{length_1,true}",
            "{length_1_badarg,true}",
            "{length_1_long,true}",
            "{integer_to_list_1,true}",
            "{integer_to_list_1_badarg,true}",
            "{integer_to_list_1_long,true}",
            "{subtract_2,true}",
            "{subtract_2_bad,true}",
            "{subtract_2_long,true}",
            "{bsl_2,true}",
            "{bsl_2_bad,true}",
            "{bsl_2_long,true}",
            "{bsr_2,true}",
            "{bsr_2_bad,true}",
            "{bsr_2_long,true}",
            "{div_2,true}",
            "{div_2_bad,true}",
            "{div_2_long,true}",
            "{maps_merge_2,true}",
            "{maps_merge_2_bad,true}",
            "{maps_merge_2_long,true}",
            "{keymember_3,true}",
            "{keymember_3_bad,true}",
            "{keymember_3_long,true}",
            "{binary_to_list_1,true}",
            "{binary_to_list_1_bad,true}",
            "{binary_to_list_1_long,true}",
            "{list_to_binary_1,true}",
            "{list_to_binary_1_bad,true}",
            "{list_to_binary_1_long,true}",
            "{hd_1,true}",
            "{hd_1_badarg,true}",
            "{self_0,true}",
            "{list_to_atom_1,true}",
            "{list_to_atom_1_bad,true}",
            "{is_atom_1,true}",
            "{byte_size_1,true}",
            "{byte_size_1_bad,true}",
            "{minus_1,true}",
            "{minus_1_bad,true}",
            "{minus_2,true}",
            "{minus_2_bad,true}",
            "{float_to_list_1,true}",
            "{float_to_list_1_bad,true}",
            "{binary_to_integer_2,true}",
            "{ets_first_1,true}",
            "{ets_first_1_bad,true}",
            "{ets_next_2,true}",
            "{ets_next_2_bad,true}",
            "{ets_delete_2,true}",
            "{ets_delete_2_bad,true}",
            "{ets_delete_object_2,true}",
            "{ets_delete_object_2_bad,true}",
            "{ets_new_2,true}",
            "{ets_new_2_bad,true}",
            "{make_ref_0,true}",
            "{rem_2,true}",
            "{rem_2_bad,true}",
            "{rem_2_long,true}",
            "{iolist_to_binary_1,true}",
            "{iolist_to_binary_1_bad,true}",
            "{iolist_to_binary_1_long,true}",
            "{integer_to_list_2,true}",
            "{integer_to_list_2_bad,true}",
            "{integer_to_list_2_long,true}",
            "{maps_keys_1,true}",
            "{maps_keys_1_bad,true}",
            "{maps_keys_1_long,true}",
            "{maps_from_list_1,true}",
            "{maps_from_list_1_bad,true}",
            "{maps_from_list_1_long,true}",
            "{keysearch_3,true}",
            "{keysearch_3_bad,true}",
            "{keysearch_3_long,true}",
            "{element_2,true}",
            "{element_2_bad,true}",
            "{map_get_2,true}",
            "{map_get_2_bad,true}",
            "{ge_2,true}",
            "{maps_find_2,true}",
            "{maps_find_2_bad,true}",
            "{is_map_key_2,true}",
            "{is_map_key_2_bad,true}",
            "{map_size_1,true}",
            "{map_size_1_bad,true}",
            "{maps_put_3,true}",
            "{maps_put_3_bad,true}",
            "{tuple_size_1,true}",
            "{tuple_size_1_bad,true}",
            "{max_2,true}",
            "{min_2,true}",
            "{maps_take_2,true}",
            "{maps_take_2_bad,true}",
            "{add_2,true}",
            "{add_2_bad,true}",
            "{mul_2,true}",
            "{mul_2_bad,true}",
            "{not_1,true}",
            "{not_1_bad,true}",
            "{split_binary_2,true}",
            "{split_binary_2_bad,true}",
            "{abs_1,true}",
            "{abs_1_bad,true}",
            "{monotonic_time_0,true}",
            "{ets_info_2,true}",
            "{ets_info_2_bad,true}",
            "{tl_1,true}",
            "{tl_1_bad,true}",
            "{bit_size_1,true}",
            "{bit_size_1_bad,true}",
            "{setelement_3,true}",
            "{setelement_3_bad,true}",
            "{maps_is_key_2,true}",
            "{maps_is_key_2_bad,true}",
            "{maps_update_3,true}",
            "{maps_update_3_bad,true}",
            "{bnot_1,true}",
            "{bnot_1_bad,true}",
            "{and_2,true}",
            "{and_2_bad,true}",
            "{or_2,true}",
            "{or_2_bad,true}",
            "{xor_2,true}",
            "{xor_2_bad,true}",
            "{float_1,true}",
            "{float_1_bad,true}",
            "{trunc_1,true}",
            "{trunc_1_bad,true}",
            "{round_1,true}",
            "{round_1_bad,true}",
            "{ceil_1,true}",
            "{ceil_1_bad,true}",
            "{floor_1,true}",
            "{floor_1_bad,true}",
            "{size_1,true}",
            "{size_1_bad,true}",
            "{eq_2,true}",
            "{ne_2,true}",
            "{lt_2,true}",
            "{le_2,true}",
            "{gt_2,true}",
            "{is_binary_1,true}",
            "{is_bitstring_1,true}",
            "{is_boolean_1,true}",
            "{is_float_1,true}",
            "{is_function_1,true}",
            "{is_integer_1,true}",
            "{is_list_1,true}",
            "{is_map_1,true}",
            "{is_number_1,true}",
            "{is_pid_1,true}",
            "{is_port_1,true}",
            "{is_reference_1,true}",
            "{is_tuple_1,true}",
            "{is_function_2,true}",
            "{is_function_2_bad,true}",
            "{is_record_2,true}",
            "{is_record_2_bad,true}",
            "{is_record_3,true}",
            "{is_record_3_bad,true}",
            "{is_integer_3,true}",
            "{is_integer_3_bad,true}",
            "{plus_1,true}",
            "{plus_1_bad,true}",
            "{fdiv_2,true}",
            "{fdiv_2_bad,true}",
            "{binary_part_3,true}",
            "{binary_part_3_bad,true}",
            "{insert_element_3,true}",
            "{insert_element_3_bad,true}",
            "{delete_element_2,true}",
            "{delete_element_2_bad,true}",
            "{maps_get_2,true}",
            "{maps_get_2_bad,true}",
            "{binary_first_1,true}",
            "{binary_first_1_bad,true}",
            "{binary_last_1,true}",
            "{binary_last_1_bad,true}",
            "{binary_at_2,true}",
            "{binary_at_2_bad,true}",
            "{binary_part_2,true}",
            "{binary_part_2_bad,true}",
            "{binary_part_3_b,true}",
            "{binary_part_3_b_bad,true}",
            "{cmp_term_2,true}",
            "{math_sqrt_1,true}",
            "{math_sqrt_1_bad,true}",
            "{math_floor_1,true}",
            "{math_floor_1_bad,true}",
            "{math_ceil_1,true}",
            "{math_ceil_1_bad,true}",
            "{math_log_1,true}",
            "{math_log_1_bad,true}",
            "{math_log2_1,true}",
            "{math_log2_1_bad,true}",
            "{math_log10_1,true}",
            "{math_log10_1_bad,true}",
            "{math_exp_1,true}",
            "{math_exp_1_bad,true}",
            "{math_pow_2,true}",
            "{math_pow_2_bad,true}",
            "{binary_part_2_e,true}",
            "{binary_part_2_e_bad,true}",
            "{float_to_binary_1,true}",
            "{float_to_binary_1_bad,true}",
            "{float_to_binary_2,true}",
            "{float_to_binary_2_bad,true}",
            "{float_to_list_2,true}",
            "{float_to_list_2_bad,true}",
            "{binary_to_float_1,true}",
            "{binary_to_float_1_bad,true}",
            "{list_to_float_1,true}",
            "{list_to_float_1_bad,true}",
            "{time_unit_0,true}",
            "{perf_counter_unit_0,true}",
            "{integer_to_binary_1,true}",
            "{integer_to_binary_1_bad,true}",
            "{integer_to_binary_2,true}",
            "{integer_to_binary_2_bad,true}",
            "{atom_to_binary_2,true}",
            "{atom_to_binary_2_bad,true}",
            "{encode_unsigned_1,true}",
            "{encode_unsigned_1_bad,true}",
            "{encode_unsigned_2,true}",
            "{encode_unsigned_2_bad,true}",
            "{decode_unsigned_1,true}",
            "{decode_unsigned_1_bad,true}",
            "{decode_unsigned_2,true}",
            "{decode_unsigned_2_bad,true}",
            "{referenced_byte_size_1,true}",
            "{referenced_byte_size_1_bad,true}",
            "{bin_is_7bit_1,true}",
            "{bin_is_7bit_1_nonbin,true}",
            "{binary_to_atom_2,true}",
            "{binary_to_atom_2_bad,true}",
            "{binary_to_existing_atom_2,true}",
            "{binary_to_existing_atom_2_bad,true}",
            "{list_to_existing_atom_1,true}",
            "{list_to_existing_atom_1_bad,true}",
            "{erlang_system_time_0,true}",
            "{erlang_system_time_1,true}",
            "{erlang_system_time_1_bad,true}",
            "{os_system_time_0,true}",
            "{erlang_timestamp_0,true}",
            "{time_offset_0,true}",
            "{time_offset_1,true}",
            "{time_offset_1_bad,true}",
            "{os_timestamp_0,true}",
            "{os_perf_counter_0,true}",
            "{iolist_size_1,true}",
            "{iolist_size_1_bad,true}",
            "{iolist_to_iovec_1,true}",
            "{iolist_to_iovec_1_bad,true}",
            "{list_to_bin_1,true}",
            "{list_to_bin_1_bad,true}",
            "{binary_to_list_3,true}",
            "{binary_to_list_3_bad,true}",
            "{bitstring_to_list_1,true}",
            "{bitstring_to_list_1_bad,true}",
            "{maps_values_1,true}",
            "{maps_values_1_bad,true}",
            "{md5_1,true}",
            "{md5_1_bad,true}",
            "{crc32_1,true}",
            "{crc32_1_bad,true}",
            "{crc32_2,true}",
            "{crc32_2_bad,true}",
            "{adler32_1,true}",
            "{adler32_1_bad,true}",
            "{adler32_2,true}",
            "{adler32_2_bad,true}",
            "{tuple_to_list_1,true}",
            "{tuple_to_list_1_bad,true}",
            "{unique_integer_0,true}",
            "{get_0,true}",
            "{ets_is_compiled_ms_1,true}",
            "{maps_from_keys_2,true}",
            "{maps_from_keys_2_bad,true}",
            "{make_tuple_2,true}",
            "{make_tuple_2_bad,true}",
            "{make_tuple_3,true}",
            "{make_tuple_3_bad,true}",
            "{binary_copy_1,true}",
            "{binary_copy_1_bad,true}",
            "{binary_copy_2,true}",
            "{binary_copy_2_bad,true}",
            "{phash2_1,true}",
            "{phash2_2,true}",
            "{phash2_2_bad,true}",
            "{phash_2,true}",
            "{phash_2_bad,true}",
            "{external_size_1,true}",
            "{external_size_2,true}",
            "{external_size_2_bad,true}",
            "{ets_info_1,true}",
            "{ets_info_1_bad,true}",
            "{ets_last_1,true}",
            "{ets_last_1_bad,true}",
            "{ets_prev_2,true}",
            "{ets_prev_2_bad,true}",
            "{ets_first_lookup_1,true}",
            "{ets_first_lookup_1_bad,true}",
            "{ets_last_lookup_1,true}",
            "{ets_last_lookup_1_bad,true}",
            "{ets_next_lookup_2,true}",
            "{ets_next_lookup_2_bad,true}",
            "{ets_prev_lookup_2,true}",
            "{ets_prev_lookup_2_bad,true}",
            "{ets_rename_2,true}",
            "{ets_rename_2_bad,true}",
            "{ets_setopts_2,true}",
            "{ets_setopts_2_bad,true}",
            "{atomics_get_2,true}",
            "{atomics_get_2_bad,true}",
            "{atomics_put_3,true}",
            "{atomics_put_3_bad,true}",
            "{atomics_add_3,true}",
            "{atomics_add_3_bad,true}",
            "{atomics_add_get_3,true}",
            "{atomics_add_get_3_bad,true}",
            "{atomics_exchange_3,true}",
            "{atomics_exchange_3_bad,true}",
            "{counters_get_2,true}",
            "{counters_get_2_bad,true}",
            "{counters_put_3,true}",
            "{counters_put_3_bad,true}",
            "{ets_insert_new_2,true}",
            "{ets_insert_new_2_bad,true}",
            "{ets_update_counter_3,true}",
            "{ets_update_counter_3_bad,true}",
            "{ets_update_element_3,true}",
            "{ets_update_element_3_bad,true}",
            "{ets_slot_2,true}",
            "{ets_slot_2_bad,true}",
            "{ets_match_spec_compile_1,true}",
            "{ets_match_spec_compile_1_bad,true}",
            "{counters_add_3,true}",
            "{counters_add_3_bad,true}",
            "{map_next_3,true}",
            "{map_next_3_bad,true}",
            "{unique_integer_1,true}",
            "{unique_integer_1_bad,true}",
            "{append_element_2,true}",
            "{append_element_2_bad,true}",
            "{decode_packet_3,true}",
            "{decode_packet_3_bad,true}",
            "{binary_split_2,true}",
            "{binary_split_2_bad,true}",
            "{binary_split_3,true}",
            "{binary_split_3_bad,true}",
            "{binary_match_2,true}",
            "{binary_match_2_bad,true}",
            "{binary_match_3,true}",
            "{binary_match_3_bad,true}",
            "{binary_matches_2,true}",
            "{binary_matches_2_bad,true}",
            "{binary_matches_3,true}",
            "{binary_matches_3_bad,true}",
            "{compile_pattern_1,true}",
            "{compile_pattern_1_bad,true}",
            "{match_spec_run_r_3,true}",
            "{match_spec_run_r_3_bad,true}",
            "{term_to_binary_1,true}",
            "{term_to_binary_2,true}",
            "{term_to_binary_2_bad,true}",
            "{term_to_iovec_1,true}",
            "{term_to_iovec_2,true}",
            "{term_to_iovec_2_bad,true}",
            "{system_info_1,true}",
            "{system_info_1_bad,true}",
            "{os_getenv_1,true}",
            "{os_getenv_1_bad,true}",
            "{module_loaded_1,true}",
            "{module_loaded_1_bad,true}",
            "{native_name_encoding_0,true}",
            "{registered_0,true}",
            "{processes_0,true}",
            "{ports_0,true}",
            "{has_prepared_code_on_load_1,true}",
            "{has_prepared_code_on_load_1_bad,true}",
            "{display_string_2,true}",
            "{display_string_2_bad,true}",
            "{list_to_tuple_1,true}",
            "{list_to_tuple_1_bad,true}",
            "{characters_to_list_2,true}",
            "{characters_to_list_2_bad,true}",
            "{function_exported_3,true}",
            "{function_exported_3_bad,true}",
            "{characters_to_binary_2,true}",
            "{characters_to_binary_2_bad,true}",
            "{pid_to_list_1,true}",
            "{pid_to_list_1_bad,true}",
            "{port_to_list_1,true}",
            "{port_to_list_1_bad,true}",
            "{is_builtin_3,true}",
            "{is_builtin_3_bad,true}",
            "{md5_update_2,true}",
            "{md5_update_2_bad,true}",
            "{nodes_1,true}",
            "{nodes_1_bad,true}",
            "{erts_list_to_integer_2,true}",
            "{erts_list_to_integer_2_bad,true}",
            "{loaded_0,true}",
            "{md5_final_1,true}",
            "{md5_final_1_bad,true}",
            "{md5_init_0,true}",
            "{nodes_2,true}",
            "{nodes_2_bad,true}",
            "{pre_loaded_0,true}",
            "{ref_to_list_1,true}",
            "{ref_to_list_1_bad,true}",
            "{os_getpid_0,true}",
            "{dflag_unicode_io_1,true}",
            "{printable_range_0,true}",
            "{warning_map_0,true}",
            "{string_list_to_float_1,true}",
            "{string_list_to_float_1_bad,true}",
            "{ets_match_2,true}",
            "{ets_match_2_bad,true}",
            "{ets_select_2,true}",
            "{ets_select_2_bad,true}",
            "{re_run_3,true}",
            "{re_run_3_bad,true}",
            "{re_run_2,true}",
            "{re_run_2_bad,true}",
            "{cancel_timer_1,true}",
            "{cancel_timer_1_bad,true}",
            "{read_timer_1,true}",
            "{read_timer_1_bad,true}",
            "{fun_info_2,true}",
            "{fun_info_2_bad,true}",
            "{fun_info_mfa_1,true}",
            "{fun_info_mfa_1_bad,true}",
            "{ets_take_2,true}",
            "{ets_take_2_bad,true}",
            "{pt_put_2_map_key,true}",
            "{process_flag_2_trap_exit,true}",
            "{process_flag_2_message_queue_data,true}",
            "{drained,true}",
        ]
    );
}

#[test]
fn e2e_beamc_cli_emits_standalone_executable() {
    let dir = TempDir::new("e2e-cli-arith");
    let exe = dir.join("cli_arith");
    link_cli_arithmetic(&exe, &[]);
    assert_eq!(lines(&run_exe(&exe, &[])), ARITH_EXPECTED);
    assert!(!exe.with_extension("beamc.o").exists());
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn e2e_beamc_cli_native_lld_packs_relative_relocations() {
    let Ok(lld) = Command::new("ld.lld").arg("--version").output() else {
        eprintln!("native linker: skipped; ld.lld is unavailable");
        return;
    };
    assert!(lld.status.success());
    let glibc = Command::new("getconf")
        .arg("GNU_LIBC_VERSION")
        .output()
        .unwrap();
    assert!(glibc.status.success());
    let version = String::from_utf8(glibc.stdout).unwrap();
    let mut numbers = version.trim().strip_prefix("glibc ").unwrap().split('.');
    let major = numbers.next().unwrap().parse::<u32>().unwrap();
    let minor = numbers.next().unwrap().parse::<u32>().unwrap();
    if (major, minor) < (2, 36) {
        eprintln!("native linker: skipped; glibc {major}.{minor} cannot load DT_RELR");
        return;
    }
    eprintln!(
        "native linker: glibc {major}.{minor}, {}",
        String::from_utf8_lossy(&lld.stdout).trim()
    );

    let dir = TempDir::new("e2e-cli-native-lld");
    for (name, flags, expect_relr) in [
        ("default", &[][..], true),
        ("enabled", &["--pack-relative-relocs"][..], true),
        ("disabled", &["--no-pack-relative-relocs"][..], false),
    ] {
        let exe = dir.join(name);
        link_cli_arithmetic(&exe, flags);
        assert_eq!(lines(&run_exe(&exe, &[])), ARITH_EXPECTED);
        let elf = Command::new("readelf")
            .args(["--dynamic", "--string-dump=.comment"])
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            elf.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&elf.stderr)
        );
        let elf = String::from_utf8_lossy(&elf.stdout);
        let used_lld = elf
            .lines()
            .filter_map(|line| line.split_once("Linker: "))
            .any(|(_, version)| version.split_whitespace().any(|word| word == "LLD"));
        assert!(used_lld, "{name}: {elf}");
        for tag in ["(RELR)", "(RELRSZ)", "(RELRENT)"] {
            assert_eq!(elf.contains(tag), expect_relr, "{name}: {tag}");
        }
        assert!(!exe.with_extension("beamc.o").exists(), "{name}");
    }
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

    // `--keep-symbols` keeps the symbol table: the unused C ABI wrapper must not be there.
    let linked = std::fs::read(&exe).unwrap();
    let wrapper = b"beamc_cabi__entry_5fstubs__main__0\0";
    assert!(!linked.windows(wrapper.len()).any(|w| w == wrapper));
    // The intermediate object is removed once linked.
    assert!(!exe.with_extension("beamc.o").exists());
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
fn e2e_standalone_with_static_nif_omits_cabi_wrappers() {
    let dir = TempDir::new("entry-stub-static-nif-gate");
    let nif_c = dir.join("static_nif.c");
    let nif_o = dir.join("static_nif.o");
    let ref_c = dir.join("cabi_ref.c");
    let ref_o = dir.join("cabi_ref.o");
    let exe_nif = dir.join("standalone_nif");
    let exe_ref = dir.join("standalone_cabi_ref");

    // 1. Plain static native object (no `beamc_cabi__*` reference): wrappers omitted.
    std::fs::write(&nif_c, "int beamc_test_static_nif_helper(void) { return 42; }\n").unwrap();
    let cc = Command::new("cc")
        .args(["-c", "-o"])
        .arg(&nif_o)
        .arg(&nif_c)
        .output()
        .unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));

    let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--no-opt", "--keep-symbols", "--entry", "entry_stubs:main/0", "--link-extra"])
        .arg(&nif_o)
        .arg("--runtime")
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe_nif)
        .arg(e2e_fixture("entry_stubs.beam"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(lines(&run_exe(&exe_nif, &[])), &["loaded", "ok"]);
    let linked = std::fs::read(&exe_nif).unwrap();
    let wrapper = b"beamc_cabi__entry_5fstubs__main__0\0";
    assert!(
        !linked.windows(wrapper.len()).any(|w| w == wrapper),
        "standalone exe with non-C-ABI --link-extra must omit beamc_cabi__* wrappers"
    );

    // 2. Standalone exe whose `--link-extra` object references a `beamc_cabi__*` symbol still links and runs.
    std::fs::write(
        &ref_c,
        "#include <stdint.h>\nextern uint64_t beamc_cabi__entry_5fstubs__answer__1(void *, uint64_t);\nvoid *beamc_test_keep_cabi_ref(void) { return (void *)beamc_cabi__entry_5fstubs__answer__1; }\n",
    )
    .unwrap();
    let cc2 = Command::new("cc")
        .args(["-c", "-o"])
        .arg(&ref_o)
        .arg(&ref_c)
        .output()
        .unwrap();
    assert!(cc2.status.success(), "{}", String::from_utf8_lossy(&cc2.stderr));

    let out2 = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--no-opt", "--entry", "entry_stubs:main/0", "--link-extra"])
        .arg(&ref_o)
        .arg("--runtime")
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe_ref)
        .arg(e2e_fixture("entry_stubs.beam"))
        .output()
        .unwrap();
    assert!(out2.status.success(), "{}", String::from_utf8_lossy(&out2.stderr));
    assert_eq!(lines(&run_exe(&exe_ref, &[])), &["loaded", "ok"]);
}

/// A static NIF library in an archive, a module that loads it from its application's priv
/// directory as OTP's crypto does, and nothing else: no registration code, no patched
/// `code:priv_dir/1` call, no extra flag.
#[test]
fn e2e_static_nif_archive_loads_from_the_bundle_without_glue() {
    let dir = TempDir::new("bundle-static-nif");
    let nif_c = dir.join("beamc_bundle_nif.c");
    let nif_o = dir.join("beamc_bundle_nif.o");
    let archive = dir.join("libbeamc_bundle_nif.a");
    let exe = dir.join("bundle_static_nif");
    std::fs::write(
        &nif_c,
        r#"#include <erl_nif.h>
static ERL_NIF_TERM add(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int a, b;
    if (argc != 2 || !enif_get_int(env, argv[0], &a) || !enif_get_int(env, argv[1], &b))
        return enif_make_badarg(env);
    return enif_make_int(env, a + b);
}
static ErlNifFunc funcs[] = {{"add", 2, add, 0}};
ERL_NIF_INIT(beamc_bundle_nif, funcs, NULL, NULL, NULL, NULL)
"#,
    )
    .unwrap();
    let include = Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamrt/include");
    let cc = Command::new("cc")
        .args(["-c", "-O2", "-Wall", "-Werror", "-DSTATIC_ERLANG_NIF", "-I"])
        .arg(&include)
        .arg(&nif_c)
        .arg("-o")
        .arg(&nif_o)
        .output()
        .unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
    // Only the bundle's reference to `beamc_bundle_nif_nif_init` pulls this member in.
    let ar = Command::new("ar").arg("rcs").arg(&archive).arg(&nif_o).output().unwrap();
    assert!(ar.status.success(), "{}", String::from_utf8_lossy(&ar.stderr));

    let beamc = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--entry", "beamc_bundle_nif:main/0", "--link-extra"])
        .arg(&archive)
        .arg("--runtime")
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe)
        .arg(e2e_fixture("static_nif_app/ebin/beamc_bundle_nif.beam"))
        .arg(e2e_fixture("static_nif_app/otp/filename.beam"))
        .output()
        .unwrap();
    assert!(beamc.status.success(), "{}", String::from_utf8_lossy(&beamc.stderr));

    // Run in an empty directory: there is no `lib/` beside the executable.
    assert_eq!(
        lines(&run_exe(&exe, &[])),
        &[
            r#""/__beamrt__/lib/beamc_bundle_app""#,
            r#""/__beamrt__/lib/beamc_bundle_app/priv""#,
            "{error,bad_name}",
            "42",
        ]
    );

    // So does a library directory named in ERL_LIBS, which comes before the release.
    let library = dir.join("build/lib/beamc_bundle_app");
    std::fs::create_dir_all(library.join("ebin")).unwrap();
    std::fs::write(library.join("ebin/beamc_bundle_app.app"), "{application, beamc_bundle_app, []}.\n")
        .unwrap();
    let libs = dir.join("build/lib");
    let out = run_exe(&exe, &[("ERL_LIBS", libs.to_str().unwrap())]);
    let in_library = library.to_str().unwrap();
    assert_eq!(
        lines(&out),
        &[
            format!("{in_library:?}").as_str(),
            format!("{:?}", format!("{in_library}/priv")).as_str(),
            "{error,bad_name}",
            "42",
        ]
    );

    // A release on disk that has the application still answers for it.
    let app = dir.join("release/lib/beamc_bundle_app-1");
    std::fs::create_dir_all(app.join("priv")).unwrap();
    let root = dir.join("release");
    let out = run_exe(&exe, &[("BEAMRT_RELEASE_ROOT", root.to_str().unwrap())]);
    let on_disk = app.to_str().unwrap();
    assert_eq!(
        lines(&out),
        &[
            format!("{on_disk:?}").as_str(),
            format!("{:?}", format!("{on_disk}/priv")).as_str(),
            "{error,bad_name}",
            "42",
        ]
    );
}

/// `--embed app/priv=DIR`: the files are in the executable, and prim_file (what every OTP
/// file operation ends in) reads them from there, lists their directories and refuses
/// every change.
#[test]
fn e2e_embedded_priv_files_are_read_from_the_executable() {
    let dir = TempDir::new("bundle-embedded-files");
    let exe = dir.join("embedded_files");
    let cache = dir.join("cache");
    let build = || {
        let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
            .args(["--emit", "exe", "--entry", "beamc_embedded_files:main/0", "--embed"])
            .arg(format!(
                "beamc_files_app/priv={}",
                e2e_fixture("embedded_files/priv").display()
            ))
            .arg("--cache-dir")
            .arg(&cache)
            .arg("--runtime")
            .arg(libbeamrt())
            .arg("-o")
            .arg(&exe)
            .arg(e2e_fixture("embedded_files/beamc_embedded_files.beam"))
            .arg(e2e_fixture("embedded_files/otp/prim_file.beam"))
            .arg(e2e_fixture("embedded_files/otp/prim_buffer.beam"))
            .arg(e2e_fixture("static_nif_app/otp/filename.beam"))
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures/otp29/lists.beam"))
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    build();
    let erofs = ["{error,erofs}"; 10].join(",");
    let expected = [
        r#"{priv,"/__beamrt__/lib/beamc_files_app/priv","/__beamrt__/lib/beamc_files_app",{ok,[["/__beamrt__"]]}}"#.to_string(),
        // "hello from the executable\n", then 5000 bytes with their CRC.
        "{read_file,<<104,101,108,108,111,32,102,114,111,109,32,116,104,101,32,101,120,101,99,117,116,97,98,108,101,10>>,5000,3526989537,5000}".to_string(),
        r#"{list_dir,["hello.txt","static"],["big.bin","deep","empty"],["lib"]}"#.to_string(),
        "{file_info,5000,292}".to_string(),
        "{open,3000,true}".to_string(),
        format!("{{read_only,{erofs}}}"),
        "{missing,{error,enoent},{error,enoent},{error,eisdir},{error,enoent},{error,eisdir},{error,enoent},{error,enotdir},{error,enoent},{error,einval}}".to_string(),
        "{host,{error,enoent},error}".to_string(),
    ];
    assert_eq!(lines(&run_exe(&exe, &[])), expected);

    // The files are part of the executable: it runs the same from anywhere, and a release
    // on disk that has the application does not take its directory over (only the root).
    let moved = dir.join("elsewhere/moved");
    std::fs::create_dir_all(moved.parent().unwrap()).unwrap();
    std::fs::copy(&exe, &moved).unwrap();
    let release = dir.join("release");
    std::fs::create_dir_all(release.join("lib/beamc_files_app-1/priv")).unwrap();
    let root = release.to_str().unwrap();
    let out = run_exe(&moved, &[("BEAMRT_RELEASE_ROOT", root)]);
    let mut on_disk = expected.clone();
    on_disk[0] = format!(
        r#"{{priv,"/__beamrt__/lib/beamc_files_app/priv","/__beamrt__/lib/beamc_files_app",{{ok,[[{root:?}]]}}}}"#
    );
    assert_eq!(lines(&out), on_disk);

    // Nor does a library directory in ERL_LIBS: with its files in the executable, the
    // application lives there.
    let library = dir.join("build/lib/beamc_files_app");
    std::fs::create_dir_all(library.join("priv")).unwrap();
    std::fs::create_dir_all(library.join("ebin")).unwrap();
    std::fs::write(library.join("ebin/beamc_files_app.app"), "{application, beamc_files_app, []}.\n")
        .unwrap();
    let libs = dir.join("build/lib");
    assert_eq!(lines(&run_exe(&exe, &[("ERL_LIBS", libs.to_str().unwrap())])), expected);

    // Built again from the same directory, the object comes from the cache with its files.
    assert!(build().contains("hit"), "second build must come from the cache");
    assert_eq!(lines(&run_exe(&exe, &[])), expected);
}

/// The name resolver program of the executable's release tree is the runtime's own: a
/// port opened on it answers `inet_gethost_native`'s requests from the C library's
/// resolver, and is an ordinary port to open, name and close.
#[test]
fn e2e_inet_gethost_of_the_release_tree_is_served_by_the_runtime() {
    let dir = TempDir::new("bundle-inet-gethost");
    let exe = dir.join("inet_gethost_probe");
    let out = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(["--emit", "exe", "--entry", "beamc_inet_gethost:main/0", "--embed"])
        .arg(format!(
            "beamc_files_app/priv={}",
            e2e_fixture("embedded_files/priv").display()
        ))
        .arg("--runtime")
        .arg(libbeamrt())
        .arg("-o")
        .arg(&exe)
        .arg(e2e_fixture("embedded_files/beamc_inet_gethost.beam"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(lines(&run_exe(&exe, &[])), &["ok"]);
}

#[test]
fn embed_collects_regular_files_and_refuses_what_leaves_the_directory() {
    use beamc_driver::{embed_priv, parse_embed_spec, Bundle, EmbeddedFile};

    assert_eq!(
        parse_embed_spec("my_app/priv=/some/dir").unwrap(),
        ("my_app".to_string(), PathBuf::from("/some/dir"))
    );
    for bad in ["my_app=/dir", "my_app/ebin=/dir", "/priv=/dir", "../x/priv=/dir", "a/b/priv=/dir", "my_app/priv=", "my_app/priv"] {
        assert!(parse_embed_spec(bad).is_err(), "{bad}");
    }

    let dir = TempDir::new("bundle-embed-collect");
    let root = dir.join("priv");
    std::fs::create_dir_all(root.join("b/c")).unwrap();
    std::fs::create_dir_all(root.join("empty_dir")).unwrap();
    std::fs::write(root.join("b/c/deep.txt"), b"deep").unwrap();
    std::fs::write(root.join("a.txt"), b"a").unwrap();
    std::fs::write(root.join("b.txt"), b"").unwrap();
    std::os::unix::fs::symlink("a.txt", root.join("link.txt")).unwrap();
    let files = embed_priv("my_app", "my_app", &root).unwrap();
    let listed: Vec<(&str, &[u8])> =
        files.iter().map(|f| (f.path.as_str(), f.data.as_slice())).collect();
    assert_eq!(
        listed,
        [
            ("lib/my_app/priv/a.txt", b"a".as_slice()),
            ("lib/my_app/priv/b.txt", b""),
            ("lib/my_app/priv/b/c/deep.txt", b"deep"),
            ("lib/my_app/priv/link.txt", b"a"),
        ]
    );

    // A link out of the directory, to a directory, or to nothing is an error, not a file.
    let outside = dir.join("outside.txt");
    std::fs::write(&outside, b"secret").unwrap();
    for (target, what) in [
        (outside.to_str().unwrap(), "out of the embedded directory"),
        ("b", "a symbolic link to a directory"),
        ("nowhere", "No such file"),
    ] {
        let link = root.join("bad");
        std::os::unix::fs::symlink(target, &link).unwrap();
        let error = embed_priv("my_app", "my_app", &root).unwrap_err();
        assert!(error.contains(what) && error.contains("bad"), "{error}");
        std::fs::remove_file(&link).unwrap();
    }
    assert!(embed_priv("my_app", "my_app", &root.join("a.txt")).is_err());
    assert!(embed_priv("my_app", "my_app", &dir.join("missing")).is_err());

    // Two directories for one application merge, unless they disagree.
    let file = |path: &str| EmbeddedFile { path: path.into(), data: Vec::new() };
    let mut merged = Bundle { files: vec![file("lib/a/priv/y"), file("lib/a/priv/x")], ..Bundle::default() };
    merged.normalize().unwrap();
    assert_eq!(merged.files[0].path, "lib/a/priv/x");
    let mut twice = Bundle { files: vec![file("lib/a/priv/x"), file("lib/a/priv/x")], ..Bundle::default() };
    assert!(twice.normalize().unwrap_err().contains("two files for lib/a/priv/x"));
    let mut both = Bundle {
        files: vec![file("lib/a/priv/x"), file("lib/a/priv/x.y"), file("lib/a/priv/x/z")],
        ..Bundle::default()
    };
    assert!(both.normalize().unwrap_err().contains("lib/a/priv/x is a file, and a directory"));
    // A file's bytes are part of what the bundle is.
    let changed = Bundle { files: vec![EmbeddedFile { path: "lib/a/priv/x".into(), data: vec![1] }], ..Bundle::default() };
    let same_path = Bundle { files: vec![file("lib/a/priv/x")], ..Bundle::default() };
    assert_ne!(changed.cache_salt(), same_path.cache_salt());
}

/// The bundle's tree is laid out as the release the inputs come from: an application's
/// directory keeps its version, so a boot script's `$ROOT/lib/<app>-<vsn>/ebin` is there.
#[test]
fn bundle_tree_is_laid_out_as_an_otp_release() {
    use beamc_driver::{bundle_tree, sibling_app_files, Bundle};

    let dir = TempDir::new("bundle-release-tree");
    let app_file = |lib_dir: &str, app: &str| {
        let ebin = dir.join("lib").join(lib_dir).join("ebin");
        std::fs::create_dir_all(&ebin).unwrap();
        let file = ebin.join(format!("{app}.app"));
        std::fs::write(&file, format!("{{application, {app}, [{{modules, [{app}]}}]}}.\n")).unwrap();
        (app.to_string(), file)
    };
    let kernel = app_file("kernel-11.0.4", "kernel");
    let web = app_file("web", "web");
    // A hyphen in the name, and a directory that is not the application's.
    let dashed = app_file("my-app-2.0", "my-app");
    let flat = dir.join("flat.app");
    std::fs::write(&flat, "{application, flat, []}.\n").unwrap();
    let other = app_file("otherdir-1.0", "misplaced");

    let priv_dir = dir.join("assets");
    std::fs::create_dir_all(&priv_dir).unwrap();
    std::fs::write(priv_dir.join("index.html"), b"<html>").unwrap();
    let boot = dir.join("start_clean.boot");
    let second = dir.join("start.boot");
    std::fs::write(&boot, boot_script("clean", &[])).unwrap();
    std::fs::write(&second, boot_script("start", &[])).unwrap();

    let app_files = [kernel.clone(), web, dashed, ("flat".to_string(), flat), other, kernel];
    let embeds = [
        ("kernel".to_string(), priv_dir.clone()),
        ("unknown".to_string(), priv_dir.clone()),
    ];
    let tree = bundle_tree(&app_files, &embeds, std::slice::from_ref(&boot)).unwrap();
    assert_eq!(tree.lib_dir("kernel"), Some("kernel-11.0.4"));
    assert_eq!(tree.lib_dir("flat"), Some("flat"));
    assert_eq!(tree.lib_dir("unknown"), None);
    let (apps, files) = (tree.apps, tree.files);
    assert_eq!(apps, ["kernel", "web", "my-app", "flat", "misplaced", "kernel", "unknown"]);
    let mut bundle = Bundle { apps, files, ..Bundle::default() };
    bundle.normalize().unwrap();
    assert_eq!(bundle.apps, ["flat", "kernel", "misplaced", "my-app", "unknown", "web"]);
    let paths: Vec<&str> = bundle.files.iter().map(|f| f.path.as_str()).collect();
    assert_eq!(
        paths,
        [
            // The first script is also the one init boots by default.
            "bin/start.boot",
            "bin/start_clean.boot",
            "lib/flat/ebin/flat.app",
            "lib/kernel-11.0.4/ebin/kernel.app",
            // An application's priv directory is in its one directory.
            "lib/kernel-11.0.4/priv/index.html",
            "lib/misplaced/ebin/misplaced.app",
            "lib/my-app-2.0/ebin/my-app.app",
            "lib/unknown/priv/index.html",
            "lib/web/ebin/web.app",
        ]
    );
    let boot_file = |path: &str| {
        bundle.files.iter().find(|f| f.path == path).map(|f| f.data.as_slice())
    };
    assert_eq!(boot_file("bin/start.boot"), Some(&boot_script("clean", &[])[..]));

    // A script named start.boot is the default itself, wherever it comes in the list.
    for order in [[second.clone(), boot.clone()], [boot.clone(), second.clone()]] {
        let files = bundle_tree(&[], &[], &order).unwrap().files;
        let mut both = Bundle { files, ..Bundle::default() };
        both.normalize().unwrap();
        let listed: Vec<(&str, &[u8])> =
            both.files.iter().map(|f| (f.path.as_str(), f.data.as_slice())).collect();
        let (start, clean) = (boot_script("start", &[]), boot_script("clean", &[]));
        assert_eq!(
            listed,
            [("bin/start.boot", &start[..]), ("bin/start_clean.boot", &clean[..])],
            "{order:?}"
        );
    }
    assert!(bundle_tree(&[], &[], &[dir.join("missing.boot")]).is_err());
    // Two scripts of one name are refused as scripts, before any is read.
    let other_dir = dir.join("other");
    std::fs::create_dir_all(&other_dir).unwrap();
    let same_name = other_dir.join("start_clean.boot");
    std::fs::write(&same_name, boot_script("other", &[])).unwrap();
    let error = bundle_tree(&[], &[], &[boot.clone(), same_name]).unwrap_err();
    assert!(
        error.starts_with("--keep-boot: two scripts named start_clean.boot"),
        "{error}"
    );

    // The `.app` files beside the inputs are the ones carried.
    let found = sibling_app_files(&[dir.join("lib/kernel-11.0.4/ebin/kernel.beam")]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].0, "kernel");
    assert!(found[0].1.ends_with("lib/kernel-11.0.4/ebin/kernel.app"));
}

/// `{script, {Name, "1"}, Instructions}` in ETF, as `systools` writes a `.boot` file.
/// Each `(app, vsn, path)` adds `{path, [Path]}` (when given) and
/// `{apply, {application, load, [{application, App, [{vsn, Vsn}]}]}}`.
fn boot_script(name: &str, apps: &[(&str, &str, Option<&str>)]) -> Vec<u8> {
    fn atom(out: &mut Vec<u8>, name: &str) {
        out.extend([119, name.len() as u8]);
        out.extend(name.as_bytes());
    }
    fn string(out: &mut Vec<u8>, text: &str) {
        out.push(107);
        out.extend((text.len() as u16).to_be_bytes());
        out.extend(text.as_bytes());
    }
    let mut instructions = 0u32;
    let mut body = Vec::new();
    for (app, vsn, path) in apps {
        if let Some(path) = path {
            body.extend([104, 2]);
            atom(&mut body, "path");
            body.push(108);
            body.extend(1u32.to_be_bytes());
            string(&mut body, path);
            body.push(106);
            instructions += 1;
        }
        body.extend([104, 2]);
        atom(&mut body, "apply");
        body.extend([104, 3]);
        atom(&mut body, "application");
        atom(&mut body, "load");
        body.push(108);
        body.extend(1u32.to_be_bytes());
        body.extend([104, 3]);
        atom(&mut body, "application");
        atom(&mut body, app);
        body.push(108);
        body.extend(1u32.to_be_bytes());
        body.extend([104, 2]);
        atom(&mut body, "vsn");
        string(&mut body, vsn);
        body.extend([106, 106]);
        instructions += 1;
    }
    let mut out = vec![131, 104, 3];
    atom(&mut out, "script");
    out.extend([104, 2]);
    string(&mut out, name);
    string(&mut out, "1");
    if instructions == 0 {
        out.push(106);
    } else {
        out.push(108);
        out.extend(instructions.to_be_bytes());
        out.extend(body);
        out.push(106);
    }
    out
}

/// An application a boot script loads is in the tree even with no `.app` file beside the
/// inputs: its `.app` is the specification the script carries, in the directory its
/// `{path, ...}` names. A path no application of the executable is in fails the build.
#[test]
fn bundle_tree_carries_the_applications_a_boot_script_loads() {
    use beamc_driver::bundle_tree;

    let dir = TempDir::new("bundle-boot-apps");
    // A `.app` beside the inputs, in a directory without the version: the script's layout wins.
    let flat = dir.join("given.app");
    std::fs::write(&flat, "{application, given, [{vsn, \"from file\"}]}.\n").unwrap();
    let boot = dir.join("start_clean.boot");
    std::fs::write(
        &boot,
        boot_script(
            "clean",
            &[
                ("given", "2.0", Some("$ROOT/lib/given-2.0/ebin")),
                ("synth", "1.2", Some("$ROOT/lib/synth-1.2/ebin")),
            ],
        ),
    )
    .unwrap();
    let bundle =
        bundle_tree(&[("given".to_string(), flat)], &[], std::slice::from_ref(&boot)).unwrap();
    assert_eq!(bundle.apps, ["given", "synth"]);
    assert_eq!(
        bundle.lib_dirs,
        [("given".to_string(), "given-2.0".to_string()), ("synth".to_string(), "synth-1.2".to_string())]
    );
    let tree: Vec<(&str, &str)> = bundle
        .files
        .iter()
        .filter(|f| f.path.starts_with("lib/"))
        .map(|f| (f.path.as_str(), std::str::from_utf8(&f.data).unwrap()))
        .collect();
    assert_eq!(
        tree,
        [
            ("lib/given-2.0/ebin/given.app", "{application, given, [{vsn, \"from file\"}]}.\n"),
            ("lib/synth-1.2/ebin/synth.app", "{application,synth,[{vsn,\"1.2\"}]}.\n"),
        ]
    );

    // A path that names no application the executable carries.
    let stray = dir.join("stray.boot");
    std::fs::write(&stray, boot_script("stray", &[("synth", "1.2", Some("$ROOT/lib/other-9/ebin"))]))
        .unwrap();
    let error = bundle_tree(&[], &[], &[stray]).unwrap_err();
    assert!(error.contains("names $ROOT/lib/other-9/ebin"), "{error}");
    // Not a boot script at all.
    let junk = dir.join("junk.boot");
    std::fs::write(&junk, b"clean").unwrap();
    assert!(bundle_tree(&[], &[], &[junk]).unwrap_err().starts_with("--keep-boot "));
}

/// For OTP's loader, the tree holds the digest of an on-load module's object file where
/// the object file would be.
#[test]
fn on_load_modules_have_their_object_digest_in_the_tree() {
    use beamc_driver::cas::Sha256;
    use beamc_driver::{bundle_tree, on_load_objects, sibling_app_files, BundleTree};

    let with_on_load = e2e_fixture("static_nif_app/ebin/beamc_bundle_nif.beam");
    let without = e2e_fixture("static_nif_app/otp/filename.beam");
    // The same module in a directory that is no application's.
    let dir = TempDir::new("bundle-on-load-objects");
    let stray = dir.join("beamc_bundle_nif.beam");
    std::fs::copy(&with_on_load, &stray).unwrap();
    let inputs = [with_on_load.clone(), without, stray];
    let raw: Vec<Vec<u8>> = inputs.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = raw.iter().map(Vec::as_slice).collect();
    let app_files = sibling_app_files(&inputs);
    assert_eq!(app_files.len(), 1);

    let tree = bundle_tree(&app_files, &[], &[]).unwrap();
    let files = on_load_objects(&inputs, &slices, &app_files, &tree).unwrap();
    assert_eq!(files.len(), 1);
    assert_eq!(files[0].path, "lib/beamc_bundle_app/ebin/beamc_bundle_nif.beam");
    assert_eq!(files[0].data, Sha256::digest(&raw[0]));
    assert_eq!(files[0].data.len(), 32);
    // No application, no place in the tree.
    assert!(on_load_objects(&inputs, &slices, &[], &BundleTree::default()).unwrap().is_empty());

    // A boot script names the application's directory with its version: the module's
    // stand-in is in that directory, beside the application's `.app` file.
    let boot = dir.join("start.boot");
    std::fs::write(
        &boot,
        boot_script("start", &[("beamc_bundle_app", "0.1", Some("$ROOT/lib/beamc_bundle_app-0.1/ebin"))]),
    )
    .unwrap();
    let tree = bundle_tree(&app_files, &[], std::slice::from_ref(&boot)).unwrap();
    let files = on_load_objects(&inputs, &slices, &app_files, &tree).unwrap();
    assert_eq!(files.len(), 1);
    assert_eq!(files[0].path, "lib/beamc_bundle_app-0.1/ebin/beamc_bundle_nif.beam");
    assert!(tree.files.iter().any(|f| f.path == "lib/beamc_bundle_app-0.1/ebin/beamc_bundle_app.app"));
}

#[test]
fn only_applications_with_a_module_among_the_inputs_are_compiled_in() {
    use beamc_driver::sibling_apps;

    let dir = TempDir::new("bundle-sibling-apps");
    let ebin = dir.join("ebin");
    std::fs::create_dir_all(&ebin).unwrap();
    let app = |name: &str, modules: &str| {
        std::fs::write(
            ebin.join(format!("{name}.app")),
            format!("{{application, {name},\n [{{vsn, \"1\"}},\n  {{modules , [{modules}]}},\n  {{applications, [kernel]}}]}}.\n"),
        )
        .unwrap();
    };
    app("mine", "other_mod, 'Elixir.Mine.Worker',\n mine_app");
    app("unrelated", "unrelated_a, unrelated_b");
    app("no_modules", "");
    std::fs::write(ebin.join("not_an_app.app"), "garbage {modules").unwrap();
    let inputs = [ebin.join("mine_app.beam"), ebin.join("standalone.beam")];
    assert_eq!(sibling_apps(&inputs), ["mine"]);
    assert_eq!(sibling_apps(&[ebin.join("Elixir.Mine.Worker.beam")]), ["mine"]);
    assert!(sibling_apps(&[ebin.join("standalone.beam")]).is_empty());
    // The fixture application of the static NIF test is found by its one module.
    assert_eq!(
        sibling_apps(&[e2e_fixture("static_nif_app/ebin/beamc_bundle_nif.beam")]),
        ["beamc_bundle_app"]
    );
}

/// The bundle block the descriptor points to: library and application records whose
/// addresses are relocations, in the same shape for ELF and Mach-O.
#[test]
fn bundle_descriptor_lists_static_nifs_and_apps_on_every_target() {
    use beamc_core::abi_names::tables::{
        BundleDesc, EmbeddedAppEntry, EmbeddedFileEntry, IslandEntry, StaticNifEntry, BUNDLE_VERSION,
        PROGRAM_DESC_FLAG_BUNDLE,
    };
    use beamc_core::Target;
    use beamc_driver::{
        append_entry_glue_for_link, append_entry_glue_with_bundle,
        compile_beams_timed_with_options, Bundle, EmbeddedFile, Islands, Timings, PROGRAM_DESC_SYMBOL,
    };
    use std::mem::size_of;

    let beam = std::fs::read(e2e_fixture("entry_stubs.beam")).unwrap();
    let raw = &[beam.as_slice()];
    let mut bundle = Bundle {
        static_nifs: vec!["crypto".into(), "asn1rt_nif".into(), "crypto".into()],
        apps: vec!["crypto".into(), "asn1".into()],
        ..Bundle::default()
    };
    bundle.normalize().unwrap();
    assert_eq!(bundle.static_nifs, ["asn1rt_nif", "crypto"]);
    assert!(Bundle::default().cache_salt().is_empty());
    assert_ne!(bundle.cache_salt(), Bundle { apps: Vec::new(), ..bundle.clone() }.cache_salt());

    for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
        let compile = || {
            compile_beams_timed_with_options(
                raw, target, false, None, false, false, &mut Timings::default(),
            )
            .unwrap()
            .program
        };
        let x = entry_xentry_symbol(&compile(), "entry_stubs", "main", 0).unwrap();

        // An empty bundle changes nothing about the descriptor.
        let mut plain = compile();
        append_entry_glue_for_link(&mut plain, &x, 0, true).unwrap();
        let mut empty = compile();
        append_entry_glue_with_bundle(&mut empty, &x, 0, true, &Bundle::default()).unwrap();
        assert_eq!(plain.relro, empty.relro);
        assert_eq!(plain.relro_relocs.len(), empty.relro_relocs.len());

        let mut program = compile();
        append_entry_glue_with_bundle(&mut program, &x, 0, true, &bundle).unwrap();
        let symbol = |name: &str| {
            program.symbols.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("{name}"))
        };
        let word = |at: usize| u64::from_le_bytes(program.relro[at..at + 8].try_into().unwrap());
        let target_of = |at: usize| {
            let reloc = program
                .relro_relocs
                .iter()
                .find(|r| r.offset as usize == at)
                .unwrap_or_else(|| panic!("no relocation at {at}"));
            (reloc.symbol.as_str(), reloc.addend as usize)
        };

        // One more descriptor word than a program without a bundle, flagged in the magic.
        let desc = symbol(PROGRAM_DESC_SYMBOL);
        let plain_desc = plain.symbols.iter().find(|s| s.name == PROGRAM_DESC_SYMBOL).unwrap();
        assert_eq!(desc.size, plain_desc.size + 8);
        assert_ne!(word(desc.offset as usize) & PROGRAM_DESC_FLAG_BUNDLE, 0);
        assert_eq!(target_of((desc.offset + desc.size) as usize - 8), ("beamc_bundle", 0));

        let block = symbol("beamc_bundle");
        assert!(!block.global);
        let base = block.offset as usize;
        assert_eq!(base % 8, 0);
        let u32_at = |at: usize| u32::from_le_bytes(program.relro[at..at + 4].try_into().unwrap());
        assert_eq!(u32_at(base), BUNDLE_VERSION);
        let name = |at: usize| {
            let (symbol, start) = target_of(at);
            assert_eq!(symbol, "beamc_bundle");
            let len = word(at + 8) as usize;
            std::str::from_utf8(&program.relro[base + start..base + start + len]).unwrap()
        };
        // static_nifs, apps, then no files.
        let (_, nifs) = target_of(base + 8);
        assert_eq!(nifs, size_of::<BundleDesc>());
        assert_eq!(word(base + 16), 2);
        let (_, apps) = target_of(base + 24);
        assert_eq!(apps, nifs + 2 * size_of::<StaticNifEntry>());
        assert_eq!(word(base + 32), 2);
        assert_eq!((word(base + 40), word(base + 48)), (0, 0));
        assert_eq!((word(base + 56), word(base + 64)), (0, 0));
        assert_eq!((word(base + 72), word(base + 80)), (0, 0));
        assert!(program.symbols.iter().all(|s| s.name != "beamc_bundle_data"));
        for (i, library) in ["asn1rt_nif", "crypto"].into_iter().enumerate() {
            let at = base + nifs + i * size_of::<StaticNifEntry>();
            assert_eq!(name(at), library);
            assert_eq!(target_of(at + 16), (format!("{library}_nif_init").as_str(), 0));
        }
        for (i, app) in ["asn1", "crypto"].into_iter().enumerate() {
            assert_eq!(name(base + apps + i * size_of::<EmbeddedAppEntry>()), app);
        }
        // The object writer accepts the block on this target.
        write_object(&program).unwrap();

        // With files: their records follow the applications', and point into rodata.
        let mut with_files = bundle.clone();
        for (path, data) in [("lib/asn1/priv/b.bin", &b"bytes"[..]), ("lib/asn1/priv/a", b"")] {
            with_files.files.push(EmbeddedFile { path: path.into(), data: data.to_vec() });
        }
        // And the arguments init is given, in their order.
        with_files.boot_args = vec!["-noshell".into(), "-mode".into(), "embedded".into()];
        with_files.normalize().unwrap();
        assert_ne!(with_files.cache_salt(), Bundle { boot_args: Vec::new(), ..with_files.clone() }.cache_salt());
        let mut program = compile();
        let rodata_before = program.rodata.len();
        append_entry_glue_with_bundle(&mut program, &x, 0, true, &with_files).unwrap();
        let find = |name: &str| program.symbols.iter().find(|s| s.name == name).unwrap();
        let (block, data) = (find("beamc_bundle"), find("beamc_bundle_data"));
        assert_eq!(data.offset as usize, rodata_before);
        assert_eq!(&program.rodata[rodata_before..], b"lib/asn1/priv/alib/asn1/priv/b.binbytes");
        let base = block.offset as usize;
        let word = |at: usize| u64::from_le_bytes(program.relro[at..at + 8].try_into().unwrap());
        let target_of = |at: usize| {
            let reloc = program.relro_relocs.iter().find(|r| r.offset as usize == at).unwrap();
            (reloc.symbol.as_str(), reloc.addend as usize)
        };
        let files = apps + 2 * size_of::<EmbeddedAppEntry>();
        assert_eq!(target_of(base + 40), ("beamc_bundle", files));
        assert_eq!(word(base + 48), 2);
        // (path, length, data, length) per file, sorted by path.
        let record = |i: usize| {
            let at = base + files + i * size_of::<EmbeddedFileEntry>();
            (target_of(at), word(at + 8), target_of(at + 16), word(at + 24))
        };
        assert_eq!(record(0), (("beamc_bundle_data", 0), 15, ("beamc_bundle_data", 15), 0));
        assert_eq!(record(1), (("beamc_bundle_data", 15), 19, ("beamc_bundle_data", 34), 5));
        let boot_args = files + 2 * size_of::<EmbeddedFileEntry>();
        assert_eq!(target_of(base + 56), ("beamc_bundle", boot_args));
        assert_eq!(word(base + 64), 3);
        let listed: Vec<&str> = (0..3)
            .map(|i| {
                let at = base + boot_args + i * 16;
                let (symbol, start) = target_of(at);
                assert_eq!(symbol, "beamc_bundle");
                let len = word(at + 8) as usize;
                std::str::from_utf8(&program.relro[base + start..base + start + len]).unwrap()
            })
            .collect();
        assert_eq!(listed, ["-noshell", "-mode", "embedded"]);
        write_object(&program).unwrap();

        // The marks of the modules of Islands alone.
        let islands = Islands::new(&["plugins=entry_*".into()], &["entry_stubs".into(), "other".into()]).unwrap();
        let marked = Bundle { islands, ..Bundle::default() };
        assert!(!marked.is_empty());
        assert_ne!(marked.cache_salt(), Bundle::default().cache_salt());
        let mut program = compile();
        append_entry_glue_with_bundle(&mut program, &x, 0, true, &marked).unwrap();
        let base = program.symbols.iter().find(|s| s.name == "beamc_bundle").unwrap().offset as usize;
        let mark = program.relro_relocs.iter().find(|r| r.offset as usize == base + 72).unwrap();
        assert_eq!((mark.symbol.as_str(), mark.addend as usize), ("beamc_bundle", size_of::<BundleDesc>()));
        assert_eq!(program.relro[base + 80..base + 88], 1u64.to_le_bytes());
        let at = base + size_of::<BundleDesc>();
        let atom = program.atom_table.iter().position(|a| a == "entry_stubs").unwrap() as u32;
        let entry = [atom.to_le_bytes(), 1u32.to_le_bytes()].concat();
        assert_eq!(program.relro[at..at + size_of::<IslandEntry>()], entry);
    }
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

/// Shows in the log that this host leaves this file's AArch64 runs out (see
/// `common::Aarch64Runner`); with `--ignored` it fails unless they can run.
#[cfg(not(all(target_arch = "aarch64", target_os = "linux")))]
#[test]
#[ignore = "the AArch64 runs of this file need an AArch64 Linux host (CI: check-aarch64) or BEAMRT_LIB_AARCH64 + qemu-aarch64"]
fn aarch64_runs_need_an_aarch64_host() {
    assert!(
        common::Aarch64Runner::get().is_some(),
        "set BEAMRT_LIB_AARCH64 (an aarch64-unknown-linux-gnu libbeamrt.a) and install qemu-aarch64"
    );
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

    // On an AArch64 host the run above is the AArch64 one; elsewhere, see
    // `aarch64_runs_need_an_aarch64_host`.
    let Some(a64) = common::Aarch64Runner::get().filter(|runner| !runner.prefix.is_empty()) else {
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
    link_executable(
        beamc_core::Target::LinuxAArch64,
        obj,
        a64.runtime.clone(),
        a64_exe.clone(),
        Vec::new(),
    )
    .unwrap();
    let run = a64.command(&a64_exe).env("BEAMRT_SCHEDULERS", "1").output().unwrap();
    assert!(
        run.status.success(),
        "AArch64 run failed: {}",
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

#[test]
fn e2e_inline_bif_fast_paths_and_boundaries() {
    use beamc_core::ssa::{
        BlockId, CallConv, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm,
        ValId, ValType, WELL_KNOWN_ATOM_NAMES,
    };
    use beamc_core::witness::ProgramWitness;

    let mut atom_table: Vec<String> = WELL_KNOWN_ATOM_NAMES
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    let mut atom = |name: &str| -> u32 {
        if let Some(pos) = atom_table.iter().position(|a| a == name) {
            pos as u32
        } else {
            let id = atom_table.len() as u32;
            atom_table.push(name.to_owned());
            id
        }
    };

    let m_test = atom("inline_bif_test");
    let f_main = atom("main");
    let f_tail_abs = atom("tail_abs");
    let f_tail_get3 = atom("tail_get3");
    let f_tail_put3 = atom("tail_put3");
    let f_tail_cmp = atom("tail_cmp");
    let f_tail_int3 = atom("tail_int3");
    let m_erlang = atom("erlang");
    let m_maps = atom("maps");
    let a_display = atom("display");
    let a_abs = atom("abs");
    let a_min = atom("min");
    let a_max = atom("max");
    let a_is_integer = atom("is_integer");
    let a_lt = atom("<");
    let a_le = atom("=<");
    let a_gt = atom(">");
    let a_ge = atom(">=");
    let a_map_get = atom("map_get");
    let a_get = atom("get");
    let a_put = atom("put");
    let a_update = atom("update");
    let a_size = atom("size");
    let a_is_key = atom("is_key");
    let a_new = atom("new");
    let a_k1 = atom("k1");
    let a_k2 = atom("k2");
    let a_miss = atom("miss");
    let a_def = atom("def");
    let a_not_a_map = atom("not_a_map");
    let a_caught = atom("caught");

    // Helper: tail-call wrapper functions exercising `SsaTerm::TailCallBif`.
    let make_tail_bif = |id: u32, fun_atom: u32, arity: usize, bmod: u32, bfun: u32| {
        let params: Vec<ValId> = (0..arity as u32).map(ValId).collect();
        SsaFunction {
            id: FuncId(id),
            mod_atom: m_test,
            fun_atom,
            arity: arity as u16,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term; arity],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; arity],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: params.clone(),
                instrs: vec![],
                term: SsaTerm::TailCallBif {
                    mod_atom: bmod,
                    fun_atom: bfun,
                    args: params,
                },
            }],
        }
    };

    let f1 = make_tail_bif(1, f_tail_abs, 1, m_erlang, a_abs);
    let f2 = make_tail_bif(2, f_tail_get3, 3, m_maps, a_get);
    let f3 = make_tail_bif(3, f_tail_put3, 3, m_maps, a_put);
    let f4 = make_tail_bif(4, f_tail_cmp, 2, m_erlang, a_lt);
    let f5 = make_tail_bif(5, f_tail_int3, 3, m_erlang, a_is_integer);

    // Main function (FuncId 0): exercise fast paths, slow paths, MIN_SMALL overflow,
    // exceptions, flat maps, non-const default, and tail-call BIFs.
    let mut val_types = Vec::new();
    let mut blocks = Vec::new();
    let new_v = |vt: &mut Vec<ValType>, ty: ValType| -> ValId {
        let id = ValId(vt.len() as u32);
        vt.push(ty);
        id
    };
    let new_b = |bs: &mut Vec<SsaBlock>| -> BlockId {
        let id = BlockId(bs.len() as u32);
        bs.push(SsaBlock {
            id,
            params: vec![],
            instrs: vec![],
            term: SsaTerm::Unreachable,
        });
        id
    };

    let b0 = new_b(&mut blocks);
    let b_catch_abs = new_b(&mut blocks);
    let b_after_abs = new_b(&mut blocks);
    let b_catch_int3 = new_b(&mut blocks);
    let b_after_int3 = new_b(&mut blocks);
    let b_catch_get2 = new_b(&mut blocks);
    let b_after_get2 = new_b(&mut blocks);

    let emit_small = |bs: &mut [SsaBlock], vt: &mut Vec<ValType>, b: BlockId, v: i64| {
        let d = new_v(vt, ValType::Term);
        bs[b.0 as usize].instrs.push(SsaInstr::ConstSmall { dst: d, val: v });
        d
    };
    let emit_atom = |bs: &mut [SsaBlock], vt: &mut Vec<ValType>, b: BlockId, a: u32| {
        let d = new_v(vt, ValType::Term);
        bs[b.0 as usize].instrs.push(SsaInstr::ConstAtom { dst: d, atom_id: a });
        d
    };
    let emit_bif = |bs: &mut [SsaBlock],
                    vt: &mut Vec<ValType>,
                    b: BlockId,
                    m: u32,
                    f: u32,
                    args: Vec<ValId>,
                    exc: Option<BlockId>| {
        let d = new_v(vt, ValType::Term);
        bs[b.0 as usize].instrs.push(SsaInstr::CallBif {
            dst: d,
            mod_atom: m,
            fun_atom: f,
            args,
            exc,
        });
        d
    };
    let emit_call = |bs: &mut [SsaBlock],
                     vt: &mut Vec<ValType>,
                     b: BlockId,
                     callee: FuncId,
                     args: Vec<ValId>| {
        let d = new_v(vt, ValType::Term);
        bs[b.0 as usize].instrs.push(SsaInstr::CallDirect {
            dsts: vec![d],
            callee,
            args,
            exc: None,
        });
        d
    };
    let emit_tuple = |bs: &mut [SsaBlock], vt: &mut Vec<ValType>, b: BlockId, elems: Vec<ValId>| {
        let d = new_v(vt, ValType::Term);
        bs[b.0 as usize].instrs.push(SsaInstr::MakeTuple {
            dst: d,
            elems,
            stack_alloc: false,
        });
        d
    };
    let emit_display = |bs: &mut [SsaBlock], vt: &mut Vec<ValType>, b: BlockId, v: ValId| {
        let _ = emit_bif(bs, vt, b, m_erlang, a_display, vec![v], None);
    };

    // 1. abs/1: 0, 42, -42, -(1<<59)+1, -(1<<59) (MIN_SMALL -> bignum), plus tail_abs(MIN_SMALL)
    let min_small: i64 = -(1i64 << 59);
    let c0 = emit_small(&mut blocks, &mut val_types, b0, 0);
    let c42 = emit_small(&mut blocks, &mut val_types, b0, 42);
    let cm42 = emit_small(&mut blocks, &mut val_types, b0, -42);
    let cmin_p1 = emit_small(&mut blocks, &mut val_types, b0, min_small + 1);
    let cmin = emit_small(&mut blocks, &mut val_types, b0, min_small);
    let r_abs0 = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_abs, vec![c0], None);
    let r_abs42 = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_abs, vec![c42], None);
    let r_absm42 = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_abs, vec![cm42], None);
    let r_abs_p1 = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_abs, vec![cmin_p1], None);
    let r_abs_min = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_abs, vec![cmin], None);
    let r_tabs_min = emit_call(&mut blocks, &mut val_types, b0, FuncId(1), vec![cmin]);
    let t_abs = emit_tuple(
        &mut blocks,
        &mut val_types,
        b0,
        vec![r_abs0, r_abs42, r_absm42, r_abs_p1, r_abs_min, r_tabs_min],
    );
    emit_display(&mut blocks, &mut val_types, b0, t_abs);

    // 2. min/2, max/2, </2, =</2, >/2, >=/2 (small ints + mixed atom/int + tail_cmp)
    let ak1 = emit_atom(&mut blocks, &mut val_types, b0, a_k1);
    let r_min = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_min, vec![c42, cm42], None);
    let r_max = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_max, vec![c42, cm42], None);
    let r_min_mix = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_min, vec![ak1, c42], None);
    let r_lt = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_lt, vec![cm42, c42], None);
    let r_le = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_le, vec![c42, c42], None);
    let r_gt = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_gt, vec![cm42, c42], None);
    let r_ge = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_ge, vec![c42, cm42], None);
    let r_tcmp = emit_call(&mut blocks, &mut val_types, b0, FuncId(4), vec![c42, ak1]);
    let t_cmp = emit_tuple(
        &mut blocks,
        &mut val_types,
        b0,
        vec![r_min, r_max, r_min_mix, r_lt, r_le, r_gt, r_ge, r_tcmp],
    );
    emit_display(&mut blocks, &mut val_types, b0, t_cmp);

    // 3. is_integer/3: in-range, out-of-range, non-int X, tail_int3
    let r_i1 = emit_bif(
        &mut blocks,
        &mut val_types,
        b0,
        m_erlang,
        a_is_integer,
        vec![c0, cm42, c42],
        None,
    );
    let r_i2 = emit_bif(
        &mut blocks,
        &mut val_types,
        b0,
        m_erlang,
        a_is_integer,
        vec![c42, cm42, c0],
        None,
    );
    let r_i3 = emit_bif(
        &mut blocks,
        &mut val_types,
        b0,
        m_erlang,
        a_is_integer,
        vec![ak1, cm42, c42],
        None,
    );
    let r_ti = emit_call(&mut blocks, &mut val_types, b0, FuncId(5), vec![c42, c0, c42]);
    let t_int3 = emit_tuple(&mut blocks, &mut val_types, b0, vec![r_i1, r_i2, r_i3, r_ti]);
    emit_display(&mut blocks, &mut val_types, b0, t_int3);

    // 4. Flat map BIFs: maps:put/3, maps:update/3, maps:size/1, maps:is_key/2,
    //    erlang:map_get/2, maps:get/2, maps:get/3 (const & non-const default), tail_get3, tail_put3
    let ak2 = emit_atom(&mut blocks, &mut val_types, b0, a_k2);
    let amiss = emit_atom(&mut blocks, &mut val_types, b0, a_miss);
    let adef = emit_atom(&mut blocks, &mut val_types, b0, a_def);
    let m0 = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_new, vec![], None);
    let m1 = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_put, vec![ak1, c42, m0], None);
    let m2 = emit_call(&mut blocks, &mut val_types, b0, FuncId(3), vec![ak2, cm42, m1]);
    // Existing-key update via FlatMapPut1 fast path
    let m3 = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_update, vec![ak1, c0, m2], None);
    let r_sz = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_size, vec![m3], None);
    let r_ik1 = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_is_key, vec![ak1, m3], None);
    let r_ikm = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_is_key, vec![amiss, m3], None);
    let r_mg = emit_bif(&mut blocks, &mut val_types, b0, m_erlang, a_map_get, vec![ak1, m3], None);
    let r_g2 = emit_bif(&mut blocks, &mut val_types, b0, m_maps, a_get, vec![ak2, m3], None);
    let r_g3c = emit_bif(
        &mut blocks,
        &mut val_types,
        b0,
        m_maps,
        a_get,
        vec![amiss, m3, adef],
        None,
    );
    // Non-constant default (`t_int3` is a freshly allocated tuple).
    let r_g3d = emit_bif(
        &mut blocks,
        &mut val_types,
        b0,
        m_maps,
        a_get,
        vec![amiss, m3, r_sz],
        None,
    );
    let r_tg3 = emit_call(&mut blocks, &mut val_types, b0, FuncId(2), vec![ak2, m3, adef]);
    let t_map = emit_tuple(
        &mut blocks,
        &mut val_types,
        b0,
        vec![r_sz, r_ik1, r_ikm, r_mg, r_g2, r_g3c, r_g3d, r_tg3],
    );
    emit_display(&mut blocks, &mut val_types, b0, t_map);

    // 5. Exception paths: abs(atom) -> badarg, is_integer(1, atom, 2) -> badarg,
    //    maps:get(miss, m3) -> {badkey, miss}
    let _ = emit_bif(
        &mut blocks,
        &mut val_types,
        b0,
        m_erlang,
        a_abs,
        vec![ak1],
        Some(b_catch_abs),
    );
    blocks[b0.0 as usize].term = SsaTerm::Jump {
        target: b_after_abs,
        args: vec![],
    };

    let acaught = emit_atom(&mut blocks, &mut val_types, b_catch_abs, a_caught);
    let exc1 = new_v(&mut val_types, ValType::Term);
    blocks[b_catch_abs.0 as usize].instrs.push(SsaInstr::Prim {
        dsts: vec![exc1],
        op: PrimOp::CatchValue,
        args: vec![],
        fail: None,
    });
    let t_e1 = emit_tuple(&mut blocks, &mut val_types, b_catch_abs, vec![acaught, exc1]);
    emit_display(&mut blocks, &mut val_types, b_catch_abs, t_e1);
    blocks[b_catch_abs.0 as usize].term = SsaTerm::Jump {
        target: b_after_abs,
        args: vec![],
    };

    let _ = emit_bif(
        &mut blocks,
        &mut val_types,
        b_after_abs,
        m_erlang,
        a_is_integer,
        vec![c0, ak1, c42],
        Some(b_catch_int3),
    );
    blocks[b_after_abs.0 as usize].term = SsaTerm::Jump {
        target: b_after_int3,
        args: vec![],
    };

    let acaught2 = emit_atom(&mut blocks, &mut val_types, b_catch_int3, a_caught);
    let exc2 = new_v(&mut val_types, ValType::Term);
    blocks[b_catch_int3.0 as usize].instrs.push(SsaInstr::Prim {
        dsts: vec![exc2],
        op: PrimOp::CatchValue,
        args: vec![],
        fail: None,
    });
    let t_e2 = emit_tuple(&mut blocks, &mut val_types, b_catch_int3, vec![acaught2, exc2]);
    emit_display(&mut blocks, &mut val_types, b_catch_int3, t_e2);
    blocks[b_catch_int3.0 as usize].term = SsaTerm::Jump {
        target: b_after_int3,
        args: vec![],
    };

    let anotmap = emit_atom(&mut blocks, &mut val_types, b_after_int3, a_not_a_map);
    let _ = emit_bif(
        &mut blocks,
        &mut val_types,
        b_after_int3,
        m_maps,
        a_get,
        vec![ak1, anotmap],
        Some(b_catch_get2),
    );
    blocks[b_after_int3.0 as usize].term = SsaTerm::Jump {
        target: b_after_get2,
        args: vec![],
    };

    let acaught3 = emit_atom(&mut blocks, &mut val_types, b_catch_get2, a_caught);
    let exc3 = new_v(&mut val_types, ValType::Term);
    blocks[b_catch_get2.0 as usize].instrs.push(SsaInstr::Prim {
        dsts: vec![exc3],
        op: PrimOp::CatchValue,
        args: vec![],
        fail: None,
    });
    let t_e3 = emit_tuple(&mut blocks, &mut val_types, b_catch_get2, vec![acaught3, exc3]);
    emit_display(&mut blocks, &mut val_types, b_catch_get2, t_e3);
    blocks[b_catch_get2.0 as usize].term = SsaTerm::Jump {
        target: b_after_get2,
        args: vec![],
    };

    let ok_ret = emit_small(&mut blocks, &mut val_types, b_after_get2, 0);
    blocks[b_after_get2.0 as usize].term = SsaTerm::Return(vec![ok_ret]);

    let f0 = SsaFunction {
        id: FuncId(0),
        mod_atom: m_test,
        fun_atom: f_main,
        arity: 0,
        conv: CallConv::Boxed,
        param_types: vec![],
        ret_types: vec![ValType::Term],
        val_types,
        blocks,
    };

    let ssa = SsaProgram {
        atom_table,
        functions: vec![f0, f1, f2, f3, f4, f5],
        exports: vec![(m_test, f_main, 0, FuncId(0))],
        ..Default::default()
    };

    let expected = [
        "{0,42,42,576460752303423487,576460752303423488,576460752303423488}",
        "{-42,42,42,true,true,false,true,true}",
        "{true,false,false,true}",
        "{2,true,false,0,-42,def,2,-42}",
    ];

    let target = host_target();
    let mut prog = beamc_driver::compile_ssa(&ssa, target, &ProgramWitness::default()).unwrap();
    let entry = entry_xentry_symbol(&prog, "inline_bif_test", "main", 0).unwrap();
    append_entry_glue(&mut prog, &entry, 0).unwrap();
    let dir = TempDir::new("e2e-inline-bif");
    let obj = dir.join("inline_bif.o");
    let exe = dir.join("inline_bif");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    link_executable(target, obj, libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();
    let out = run_exe(&exe, &[]);
    let out_lines = lines(&out);
    assert_eq!(&out_lines[..4], &expected);
    assert!(out_lines[4].starts_with("{caught,{'EXIT',{badarg,"), "got: {}", out_lines[4]);
    assert!(out_lines[5].starts_with("{caught,{'EXIT',{badarg,"), "got: {}", out_lines[5]);
    assert!(
        out_lines[6].starts_with("{caught,{'EXIT',{{badmap,not_a_map},"),
        "got: {}",
        out_lines[6]
    );

    // On an AArch64 host the run above is the AArch64 one; elsewhere, see
    // `aarch64_runs_need_an_aarch64_host`.
    let Some(a64) = common::Aarch64Runner::get().filter(|runner| !runner.prefix.is_empty()) else {
        return;
    };
    let mut prog_a64 = beamc_driver::compile_ssa(
        &ssa,
        beamc_core::Target::LinuxAArch64,
        &ProgramWitness::default(),
    )
    .unwrap();
    let entry_a64 = entry_xentry_symbol(&prog_a64, "inline_bif_test", "main", 0).unwrap();
    append_entry_glue(&mut prog_a64, &entry_a64, 0).unwrap();
    let obj_a64 = dir.join("inline_bif_a64.o");
    let exe_a64 = dir.join("inline_bif_a64");
    std::fs::write(&obj_a64, write_object(&prog_a64).unwrap()).unwrap();
    link_executable(
        beamc_core::Target::LinuxAArch64,
        obj_a64,
        a64.runtime.clone(),
        exe_a64.clone(),
        Vec::new(),
    )
    .unwrap();
    let run = a64.command(&exe_a64).env("BEAMRT_SCHEDULERS", "1").output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let out_a64 = String::from_utf8_lossy(&[run.stdout, run.stderr].concat()).into_owned();
    let a64_lines = lines(&out_a64);
    assert_eq!(&a64_lines[..4], &expected);
    assert!(a64_lines[4].starts_with("{caught,{'EXIT',{badarg,"), "got: {}", a64_lines[4]);
    assert!(a64_lines[5].starts_with("{caught,{'EXIT',{badarg,"), "got: {}", a64_lines[5]);
    assert!(
        a64_lines[6].starts_with("{caught,{'EXIT',{{badmap,not_a_map},"),
        "got: {}",
        a64_lines[6]
    );
}

#[cfg(unix)]
#[test]
fn standalone_os_signal_default_and_lifecycle() {
    use std::io::{BufRead, BufReader};
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;
    use std::time::{Duration, Instant};

    let target = host_target();
    let raw = std::fs::read(e2e_fixture("os_signal_e2e.beam")).unwrap();
    let mut prog = compile_beams(&[raw.as_slice()], target, false).unwrap();
    let x = entry_xentry_symbol(&prog, "os_signal_e2e", "main", 1).unwrap();
    append_entry_glue(&mut prog, &x, 1).unwrap();
    let dir = TempDir::new("e2e-os-signal");
    let obj = dir.join("os_signal_e2e.o");
    let exe = dir.join("os_signal_e2e");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    link_executable(target, obj, libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();

    let send_sig = |pid: u32, sig: &str| {
        let st = Command::new("kill")
            .args([sig, &pid.to_string()])
            .status()
            .expect("invoke kill");
        assert!(st.success(), "kill {sig} {pid} failed: {st:?}");
    };
    let read_line = |reader: &mut BufReader<_>| -> String {
        let mut line = String::new();
        reader.read_line(&mut line).expect("read child stdout");
        line.trim().to_string()
    };
    let wait_within = |child: &mut std::process::Child, limit: Duration| {
        let deadline = Instant::now() + limit;
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                return status;
            }
            assert!(Instant::now() < deadline, "child did not exit within {limit:?}");
            std::thread::sleep(Duration::from_millis(10));
        }
    };

    // 1. Non-OTP standalone executable keeps POSIX default SIGTERM (terminates with signal 15).
    let mut child = Command::new(&exe)
        .arg("default")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = BufReader::new(child.stdout.take().unwrap());
    assert_eq!(read_line(&mut out), "ready_default");
    send_sig(child.id(), "-TERM");
    let status = wait_within(&mut child, Duration::from_secs(2));
    assert_eq!(status.signal(), Some(15), "standalone default SIGTERM: {status:?}");

    // A spawned OS command keeps default SIGTERM too. If the scheduler's mask
    // leaked into the child, the shell would survive its self-signal and return 42.
    let shell = Command::new(&exe).arg("child").output().unwrap();
    assert!(shell.status.success(), "{shell:?}");
    assert_eq!(shell.stdout, b"143\n");

    // 2. Explicit os:set_signal(sigterm, ignore -> handle -> default) lifecycle.
    let mut child = Command::new(&exe)
        .arg("lifecycle")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = BufReader::new(child.stdout.take().unwrap());
    assert_eq!(read_line(&mut out), "ready_ignore");
    send_sig(child.id(), "-TERM");
    send_sig(child.id(), "-USR1");
    assert_eq!(read_line(&mut out), "ready_handle");
    send_sig(child.id(), "-TERM");
    assert_eq!(read_line(&mut out), "got_sigterm");
    assert_eq!(read_line(&mut out), "ready_restore_default");
    send_sig(child.id(), "-TERM");
    let status = wait_within(&mut child, Duration::from_secs(2));
    assert_eq!(status.signal(), Some(15), "restored default SIGTERM: {status:?}");
}

#[test]
fn csr_gc_yield_tailcall_and_exception_e2e() {
    use beamc_core::abi::GcLocKind;
    use beamc_core::abi_names::WELL_KNOWN_ATOM_NAMES;
    use beamc_core::ssa::{
        BlockId, CallConv, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm,
        ValId, ValType,
    };
    use beamc_core::witness::ProgramWitness;

    let mut atom_table: Vec<String> = WELL_KNOWN_ATOM_NAMES
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    let mut atom = |name: &str| -> u32 {
        if let Some(pos) = atom_table.iter().position(|a| a == name) {
            pos as u32
        } else {
            let id = atom_table.len() as u32;
            atom_table.push(name.to_owned());
            id
        }
    };
    let m_mod = atom("csr_e2e");
    let f_main = atom("main");
    let f_churn = atom("churn");
    let f_leaf = atom("tail_leaf");
    let f_mid = atom("tail_mid");
    let f_deep = atom("deep_frame");
    let f_boom = atom("boom_inner");
    let m_erl = atom("erlang");
    let f_disp = atom("display");
    let f_gc = atom("garbage_collect");
    let a_ok = atom("ok");
    let a_caught = atom("caught");

    // f1: churn(n) -> if n == 0 { garbage_collect(); ok } else { _ = {n, n, n}; churn(n - 1) }
    // Forces both moving GC and preemptive beamrt_yield reduction exhaustion.
    let f1 = SsaFunction {
        id: FuncId(1),
        mod_atom: m_mod,
        fun_atom: f_churn,
        arity: 1,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vec![
            ValType::Term, // v0: n
            ValType::Term, // v1: 0
            ValType::Bool, // v2: n == 0
            ValType::Term, // v3: gc_ret
            ValType::Term, // v4: ok
            ValType::Term, // v5: garbage tuple {n, n, n}
            ValType::Term, // v6: 1
            ValType::Term, // v7: n - 1
        ],
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(1), val: 0 },
                    SsaInstr::CmpEq { dst: ValId(2), lhs: ValId(0), rhs: ValId(1) },
                ],
                term: SsaTerm::Branch {
                    cond: ValId(2),
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(2),
                    else_args: vec![],
                },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![],
                instrs: vec![
                    SsaInstr::CallBif {
                        dst: ValId(3),
                        mod_atom: m_erl,
                        fun_atom: f_gc,
                        args: vec![],
                        exc: None,
                    },
                    SsaInstr::ConstAtom { dst: ValId(4), atom_id: a_ok },
                ],
                term: SsaTerm::Return(vec![ValId(4)]),
            },
            SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![
                    SsaInstr::MakeTuple {
                        dst: ValId(5),
                        elems: vec![ValId(0), ValId(0), ValId(0)],
                        stack_alloc: false,
                    },
                    SsaInstr::ConstSmall { dst: ValId(6), val: 1 },
                    SsaInstr::Sub {
                        dst: ValId(7),
                        lhs: ValId(0),
                        rhs: ValId(6),
                        overflow: None,
                    },
                ],
                term: SsaTerm::TailCallDirect {
                    callee: FuncId(1),
                    args: vec![ValId(7)],
                },
            },
        ],
    };

    // f2: tail_leaf(a, b, c) -> {a, b, c}
    let f2 = SsaFunction {
        id: FuncId(2),
        mod_atom: m_mod,
        fun_atom: f_leaf,
        arity: 3,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term, ValType::Term, ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vec![ValType::Term; 4],
        blocks: vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0), ValId(1), ValId(2)],
            instrs: vec![SsaInstr::MakeTuple {
                dst: ValId(3),
                elems: vec![ValId(0), ValId(1), ValId(2)],
                stack_alloc: false,
            }],
            term: SsaTerm::Return(vec![ValId(3)]),
        }],
    };

    // f3: tail_mid(a, b, c) -> t = {a, b}; churn(500); TailCallDirect tail_leaf(t, b, c)
    // Keeps t, b, c live across churn(500) in CSRs, then restores CSRs before TailCallDirect.
    let f3 = SsaFunction {
        id: FuncId(3),
        mod_atom: m_mod,
        fun_atom: f_mid,
        arity: 3,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term, ValType::Term, ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vec![ValType::Term; 6],
        blocks: vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0), ValId(1), ValId(2)],
            instrs: vec![
                SsaInstr::MakeTuple {
                    dst: ValId(3),
                    elems: vec![ValId(0), ValId(1)],
                    stack_alloc: false,
                },
                SsaInstr::ConstSmall { dst: ValId(4), val: 500 },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(5)],
                    callee: FuncId(1),
                    args: vec![ValId(4)],
                    exc: None,
                },
            ],
            term: SsaTerm::TailCallDirect {
                callee: FuncId(2),
                args: vec![ValId(3), ValId(1), ValId(2)],
            },
        }],
    };

    // f4: deep_frame(depth, tag) ->
    //   p1 = {depth, tag}; p2 = {tag, depth}; p3 = {p1, p2};
    //   if depth == 0 { churn(6000); tail_mid(p1, p2, p3) }
    //   else { res = deep_frame(depth - 1, tag); {depth, p1, p2, res} }
    // Keeps 3 heap tuples live in CSRs across 4+ stacked frames while moving GC + yield run.
    let f4 = SsaFunction {
        id: FuncId(4),
        mod_atom: m_mod,
        fun_atom: f_deep,
        arity: 2,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term, ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vec![
            ValType::Term, // v0: depth
            ValType::Term, // v1: tag
            ValType::Term, // v2: p1 = {depth, tag}
            ValType::Term, // v3: p2 = {tag, depth}
            ValType::Term, // v4: p3 = {p1, p2}
            ValType::Term, // v5: 0
            ValType::Bool, // v6: depth == 0
            ValType::Term, // v7: 6000
            ValType::Term, // v8: churn_res
            ValType::Term, // v9: 1
            ValType::Term, // v10: depth - 1
            ValType::Term, // v11: rec_res
            ValType::Term, // v12: out = {depth, p1, p2, rec_res}
        ],
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1)],
                instrs: vec![
                    SsaInstr::MakeTuple {
                        dst: ValId(2),
                        elems: vec![ValId(0), ValId(1)],
                        stack_alloc: false,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(3),
                        elems: vec![ValId(1), ValId(0)],
                        stack_alloc: false,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(4),
                        elems: vec![ValId(2), ValId(3)],
                        stack_alloc: false,
                    },
                    SsaInstr::ConstSmall { dst: ValId(5), val: 0 },
                    SsaInstr::CmpEq { dst: ValId(6), lhs: ValId(0), rhs: ValId(5) },
                ],
                term: SsaTerm::Branch {
                    cond: ValId(6),
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(2),
                    else_args: vec![],
                },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(7), val: 6000 },
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(8)],
                        callee: FuncId(1),
                        args: vec![ValId(7)],
                        exc: None,
                    },
                ],
                term: SsaTerm::TailCallDirect {
                    callee: FuncId(3),
                    args: vec![ValId(2), ValId(3), ValId(4)],
                },
            },
            SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(9), val: 1 },
                    SsaInstr::Sub {
                        dst: ValId(10),
                        lhs: ValId(0),
                        rhs: ValId(9),
                        overflow: None,
                    },
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(11)],
                        callee: FuncId(4),
                        args: vec![ValId(10), ValId(1)],
                        exc: None,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(12),
                        elems: vec![ValId(0), ValId(2), ValId(3), ValId(11)],
                        stack_alloc: false,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(12)]),
            },
        ],
    };

    // f5: boom_inner(x) -> t = {x, x}; churn(200); throw(t)
    let f5 = SsaFunction {
        id: FuncId(5),
        mod_atom: m_mod,
        fun_atom: f_boom,
        arity: 1,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vec![ValType::Term; 4],
        blocks: vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![
                SsaInstr::MakeTuple {
                    dst: ValId(1),
                    elems: vec![ValId(0), ValId(0)],
                    stack_alloc: false,
                },
                SsaInstr::ConstSmall { dst: ValId(2), val: 200 },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(3)],
                    callee: FuncId(1),
                    args: vec![ValId(2)],
                    exc: None,
                },
            ],
            term: SsaTerm::Raise {
                class: beamc_core::abi::EXC_THROW,
                reason: ValId(1),
            },
        }],
    };

    // f0: main() ->
    //   r1 = deep_frame(3, 77); erlang:display(r1);
    //   keep = {123, 456};
    //   try boom_inner(99) catch val -> erlang:display({caught, keep, val}) end; ok
    let f0 = SsaFunction {
        id: FuncId(0),
        mod_atom: m_mod,
        fun_atom: f_main,
        arity: 0,
        conv: CallConv::Boxed,
        param_types: vec![],
        ret_types: vec![ValType::Term],
        val_types: vec![
            ValType::Term, // v0: 3
            ValType::Term, // v1: 77
            ValType::Term, // v2: r1
            ValType::Term, // v3: disp1
            ValType::Term, // v4: 123
            ValType::Term, // v5: 456
            ValType::Term, // v6: keep = {123, 456}
            ValType::Term, // v7: 99
            ValType::Term, // v8: boom_ret
            ValType::Term, // v9: caught_val
            ValType::Term, // v10: caught atom
            ValType::Term, // v11: {caught, keep, caught_val}
            ValType::Term, // v12: disp2
            ValType::Term, // v13: ok
        ],
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(0), val: 3 },
                    SsaInstr::ConstSmall { dst: ValId(1), val: 77 },
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(2)],
                        callee: FuncId(4),
                        args: vec![ValId(0), ValId(1)],
                        exc: None,
                    },
                    SsaInstr::CallBif {
                        dst: ValId(3),
                        mod_atom: m_erl,
                        fun_atom: f_disp,
                        args: vec![ValId(2)],
                        exc: None,
                    },
                    SsaInstr::ConstSmall { dst: ValId(4), val: 123 },
                    SsaInstr::ConstSmall { dst: ValId(5), val: 456 },
                    SsaInstr::MakeTuple {
                        dst: ValId(6),
                        elems: vec![ValId(4), ValId(5)],
                        stack_alloc: false,
                    },
                    SsaInstr::ConstSmall { dst: ValId(7), val: 99 },
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(8)],
                        callee: FuncId(5),
                        args: vec![ValId(7)],
                        exc: Some(BlockId(1)),
                    },
                ],
                term: SsaTerm::Return(vec![ValId(8)]),
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![],
                instrs: vec![
                    SsaInstr::Prim {
                        dsts: vec![ValId(9)],
                        op: PrimOp::CatchValue,
                        args: vec![],
                        fail: None,
                    },
                    SsaInstr::ConstAtom { dst: ValId(10), atom_id: a_caught },
                    SsaInstr::MakeTuple {
                        dst: ValId(11),
                        elems: vec![ValId(10), ValId(6), ValId(9)],
                        stack_alloc: false,
                    },
                    SsaInstr::CallBif {
                        dst: ValId(12),
                        mod_atom: m_erl,
                        fun_atom: f_disp,
                        args: vec![ValId(11)],
                        exc: None,
                    },
                    SsaInstr::ConstAtom { dst: ValId(13), atom_id: a_ok },
                ],
                term: SsaTerm::Return(vec![ValId(13)]),
            },
        ],
    };

    let ssa = SsaProgram {
        atom_table,
        functions: vec![f0, f1, f2, f3, f4, f5],
        exports: vec![(m_mod, f_main, 0, FuncId(0))],
        ..Default::default()
    };

    let target = host_target();
    let mut witness = ProgramWitness::default();
    for f in &ssa.functions {
        let (w, _) = beamc_oracle::regalloc::allocate_function(f, target);
        witness.regalloc.push(w);
    }
    let mut prog = beamc_driver::compile_ssa(&ssa, target, &witness).unwrap();

    // Verify CSR metadata (`SavedCsrMask` + `PhysReg`) was genuinely emitted.
    let has_mask = prog.stack_maps.iter().any(|sm| {
        sm.roots
            .iter()
            .any(|r| r.loc_kind == GcLocKind::SavedCsrMask && r.reg_or_slot > 0)
    });
    let has_phys = prog
        .stack_maps
        .iter()
        .any(|sm| sm.roots.iter().any(|r| r.loc_kind == GcLocKind::PhysReg));
    assert!(has_mask, "expected SavedCsrMask root in compiled stack maps");
    assert!(has_phys, "expected PhysReg root in compiled stack maps");

    let entry = entry_xentry_symbol(&prog, "csr_e2e", "main", 0).unwrap();
    append_entry_glue(&mut prog, &entry, 0).unwrap();
    let dir = TempDir::new("e2e-csr-gc-yield");
    let obj = dir.join("csr_e2e.o");
    let exe = dir.join("csr_e2e");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    link_executable(target, obj, libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();
    let out = run_exe(&exe, &[]);
    let out_lines = lines(&out);
    assert_eq!(
        out_lines,
        vec![
            "{3,{3,77},{77,3},{2,{2,77},{77,2},{1,{1,77},{77,1},{{{0,77},{77,0}},{77,0},{{0,77},{77,0}}}}}}",
            "{caught,{123,456},{99,99}}",
        ],
        "unexpected CSR GC/yield/tailcall/exception output: {out_lines:?}"
    );
}

#[test]
fn e2e_int_bitwise_unbox_spec_and_edge_cases() {
    use beamc_core::abi_names::WELL_KNOWN_ATOM_NAMES;
    use beamc_core::ssa::{
        BlockId, CallConv, FuncId, InlineBif, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram,
        SsaTerm, ValId, ValType,
    };
    use beamc_core::witness::ProgramWitness;

    let mut atom_table: Vec<String> = WELL_KNOWN_ATOM_NAMES
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    let mut atom = |name: &str| -> u32 {
        if let Some(pos) = atom_table.iter().position(|a| a == name) {
            pos as u32
        } else {
            let id = atom_table.len() as u32;
            atom_table.push(name.to_owned());
            id
        }
    };
    let a_ok = atom("ok");
    let m_mod = atom("bit_e2e");
    let f_main = atom("main");
    let m_erl = atom("erlang");
    let f_disp = atom("display");
    let f_band = atom("band");
    let f_bor = atom("bor");
    let f_bxor = atom("bxor");
    let f_bnot = atom("bnot");
    let f_bsl = atom("bsl");
    let f_bsr = atom("bsr");
    let f_work = atom("work_loop");
    let f_shl = atom("shl_loop");
    let f_edges = atom("edges");

    // Func 1: work_loop(H, I, Iters) -> specialized unboxed bitwise loop.
    let mut vt1 = vec![ValType::Term; 20];
    vt1[5] = ValType::Bool;
    let f1 = SsaFunction {
        id: FuncId(1),
        mod_atom: m_mod,
        fun_atom: f_work,
        arity: 3,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term, ValType::Term, ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vt1,
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1), ValId(2)],
                instrs: vec![],
                term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(0), ValId(1)] },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![ValId(3), ValId(4)],
                instrs: vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::CmpLt { dst: ValId(5), lhs: ValId(4), rhs: ValId(2) },
                ],
                term: SsaTerm::Branch {
                    cond: ValId(5),
                    then_bb: BlockId(2),
                    then_args: vec![],
                    else_bb: BlockId(3),
                    else_args: vec![],
                },
            },
            SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(6), val: 1_664_525 },
                    SsaInstr::Mul { dst: ValId(7), lhs: ValId(3), rhs: ValId(6), overflow: None },
                    SsaInstr::ConstSmall { dst: ValId(8), val: 1_013_904_223 },
                    SsaInstr::Add { dst: ValId(9), lhs: ValId(7), rhs: ValId(8), overflow: None },
                    SsaInstr::ConstSmall { dst: ValId(10), val: 0xFFFF_FFFF },
                    SsaInstr::Prim {
                        dsts: vec![ValId(11)],
                        op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: m_erl, fun_atom: f_band },
                        args: vec![ValId(9), ValId(10)],
                        fail: None,
                    },
                    SsaInstr::ConstSmall { dst: ValId(12), val: 13 },
                    SsaInstr::Prim {
                        dsts: vec![ValId(13)],
                        op: PrimOp::Bif { bif: InlineBif::Bsr, mod_atom: m_erl, fun_atom: f_bsr },
                        args: vec![ValId(3), ValId(12)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(14)],
                        op: PrimOp::Bif { bif: InlineBif::Bxor, mod_atom: m_erl, fun_atom: f_bxor },
                        args: vec![ValId(11), ValId(13)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(15)],
                        op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: m_erl, fun_atom: f_band },
                        args: vec![ValId(4), ValId(10)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(16)],
                        op: PrimOp::Bif { bif: InlineBif::Bxor, mod_atom: m_erl, fun_atom: f_bxor },
                        args: vec![ValId(14), ValId(15)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(17)],
                        op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: m_erl, fun_atom: f_band },
                        args: vec![ValId(16), ValId(10)],
                        fail: None,
                    },
                    SsaInstr::ConstSmall { dst: ValId(18), val: 1 },
                    SsaInstr::Add { dst: ValId(19), lhs: ValId(4), rhs: ValId(18), overflow: None },
                ],
                term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(17), ValId(19)] },
            },
            SsaBlock {
                id: BlockId(3),
                params: vec![],
                instrs: vec![],
                term: SsaTerm::Return(vec![ValId(3)]),
            },
        ],
    };

    // Func 2: shl_loop(Acc, I, N) -> Acc bsl 4 each iteration; overflows i64 into bignum via deopt.
    let mut vt2 = vec![ValType::Term; 10];
    vt2[5] = ValType::Bool;
    let f2 = SsaFunction {
        id: FuncId(2),
        mod_atom: m_mod,
        fun_atom: f_shl,
        arity: 3,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term, ValType::Term, ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vt2,
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1), ValId(2)],
                instrs: vec![],
                term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(0), ValId(1)] },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![ValId(3), ValId(4)],
                instrs: vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::CmpLt { dst: ValId(5), lhs: ValId(4), rhs: ValId(2) },
                ],
                term: SsaTerm::Branch {
                    cond: ValId(5),
                    then_bb: BlockId(2),
                    then_args: vec![],
                    else_bb: BlockId(3),
                    else_args: vec![],
                },
            },
            SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(6), val: 4 },
                    SsaInstr::Prim {
                        dsts: vec![ValId(7)],
                        op: PrimOp::Bif { bif: InlineBif::Bsl, mod_atom: m_erl, fun_atom: f_bsl },
                        args: vec![ValId(3), ValId(6)],
                        fail: None,
                    },
                    SsaInstr::ConstSmall { dst: ValId(8), val: 1 },
                    SsaInstr::Add { dst: ValId(9), lhs: ValId(4), rhs: ValId(8), overflow: None },
                ],
                term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(7), ValId(9)] },
            },
            SsaBlock {
                id: BlockId(3),
                params: vec![],
                instrs: vec![],
                term: SsaTerm::Return(vec![ValId(3)]),
            },
        ],
    };

    // Func 3: edges(Neg1, Pos16, Pos4, Pos12345) -> tests negative operands, negative shifts,
    // large shifts (>= 60, >= 64), bor, bnot inside a real 1-iteration loop with back-edge so
    // spec_loops specializes the loop body into unboxed IntBitOp instructions.
    let mut vt3 = vec![ValType::Term; 24];
    vt3[5] = ValType::Bool;
    let f3 = SsaFunction {
        id: FuncId(3),
        mod_atom: m_mod,
        fun_atom: f_edges,
        arity: 4,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
        ret_types: vec![ValType::Term],
        val_types: vt3,
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1), ValId(2), ValId(3)],
                instrs: vec![SsaInstr::ConstSmall { dst: ValId(4), val: 0 }],
                term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(4), ValId(4)] },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![ValId(6), ValId(23)],
                instrs: vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstSmall { dst: ValId(7), val: 1 },
                    SsaInstr::CmpLt { dst: ValId(5), lhs: ValId(6), rhs: ValId(7) },
                ],
                term: SsaTerm::Branch {
                    cond: ValId(5),
                    then_bb: BlockId(2),
                    then_args: vec![],
                    else_bb: BlockId(3),
                    else_args: vec![],
                },
            },
            SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(8), val: 0xFF },
                    // -1 band 0xFF = 255
                    SsaInstr::Prim {
                        dsts: vec![ValId(9)],
                        op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: m_erl, fun_atom: f_band },
                        args: vec![ValId(0), ValId(8)],
                        fail: None,
                    },
                    // -1 bsr 1 = -1
                    SsaInstr::Prim {
                        dsts: vec![ValId(10)],
                        op: PrimOp::Bif { bif: InlineBif::Bsr, mod_atom: m_erl, fun_atom: f_bsr },
                        args: vec![ValId(0), ValId(7)],
                        fail: None,
                    },
                    // -1 bsl 1 = -2
                    SsaInstr::Prim {
                        dsts: vec![ValId(11)],
                        op: PrimOp::Bif { bif: InlineBif::Bsl, mod_atom: m_erl, fun_atom: f_bsl },
                        args: vec![ValId(0), ValId(7)],
                        fail: None,
                    },
                    SsaInstr::ConstSmall { dst: ValId(12), val: -2 },
                    // 16 bsl -2 = 4
                    SsaInstr::Prim {
                        dsts: vec![ValId(13)],
                        op: PrimOp::Bif { bif: InlineBif::Bsl, mod_atom: m_erl, fun_atom: f_bsl },
                        args: vec![ValId(1), ValId(12)],
                        fail: None,
                    },
                    // 4 bsr -2 = 16
                    SsaInstr::Prim {
                        dsts: vec![ValId(14)],
                        op: PrimOp::Bif { bif: InlineBif::Bsr, mod_atom: m_erl, fun_atom: f_bsr },
                        args: vec![ValId(2), ValId(12)],
                        fail: None,
                    },
                    SsaInstr::ConstSmall { dst: ValId(15), val: 64 },
                    // -1 bsr 64 = -1
                    SsaInstr::Prim {
                        dsts: vec![ValId(16)],
                        op: PrimOp::Bif { bif: InlineBif::Bsr, mod_atom: m_erl, fun_atom: f_bsr },
                        args: vec![ValId(0), ValId(15)],
                        fail: None,
                    },
                    // 12345 bsr 64 = 0
                    SsaInstr::Prim {
                        dsts: vec![ValId(17)],
                        op: PrimOp::Bif { bif: InlineBif::Bsr, mod_atom: m_erl, fun_atom: f_bsr },
                        args: vec![ValId(3), ValId(15)],
                        fail: None,
                    },
                    // bnot -1 = 0
                    SsaInstr::Prim {
                        dsts: vec![ValId(18)],
                        op: PrimOp::Bif { bif: InlineBif::Bnot, mod_atom: m_erl, fun_atom: f_bnot },
                        args: vec![ValId(0)],
                        fail: None,
                    },
                    // bnot 255 = -256
                    SsaInstr::Prim {
                        dsts: vec![ValId(19)],
                        op: PrimOp::Bif { bif: InlineBif::Bnot, mod_atom: m_erl, fun_atom: f_bnot },
                        args: vec![ValId(9)],
                        fail: None,
                    },
                    // 16 bor 4 = 20
                    SsaInstr::Prim {
                        dsts: vec![ValId(20)],
                        op: PrimOp::Bif { bif: InlineBif::Bor, mod_atom: m_erl, fun_atom: f_bor },
                        args: vec![ValId(1), ValId(2)],
                        fail: None,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(21),
                        elems: vec![
                            ValId(9), ValId(10), ValId(11), ValId(13), ValId(14),
                            ValId(16), ValId(17), ValId(18), ValId(19), ValId(20),
                        ],
                        stack_alloc: false,
                    },
                    SsaInstr::Add { dst: ValId(22), lhs: ValId(6), rhs: ValId(7), overflow: None },
                ],
                term: SsaTerm::Jump {
                    target: BlockId(1),
                    args: vec![ValId(22), ValId(21)],
                },
            },
            SsaBlock {
                id: BlockId(3),
                params: vec![],
                instrs: vec![],
                term: SsaTerm::Return(vec![ValId(23)]),
            },
        ],
    };

    // Func 0: main() -> calls work_loop, shl_loop, edges and displays results.
    let f0 = SsaFunction {
        id: FuncId(0),
        mod_atom: m_mod,
        fun_atom: f_main,
        arity: 0,
        conv: CallConv::Boxed,
        param_types: vec![],
        ret_types: vec![ValType::Term],
        val_types: vec![ValType::Term; 16],
        blocks: vec![SsaBlock {
            id: BlockId(0),
            params: vec![],
            instrs: vec![
                SsaInstr::RedsCheck { cost: 1 },
                SsaInstr::ConstSmall { dst: ValId(0), val: 0x9E37_79B9 },
                SsaInstr::ConstSmall { dst: ValId(1), val: 0 },
                SsaInstr::ConstSmall { dst: ValId(2), val: 1000 },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(3)],
                    callee: FuncId(1),
                    args: vec![ValId(0), ValId(1), ValId(2)],
                    exc: None,
                },
                SsaInstr::CallBif {
                    dst: ValId(4),
                    mod_atom: m_erl,
                    fun_atom: f_disp,
                    args: vec![ValId(3)],
                    exc: None,
                },
                SsaInstr::ConstSmall { dst: ValId(5), val: 1 },
                SsaInstr::ConstSmall { dst: ValId(6), val: 20 },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(7)],
                    callee: FuncId(2),
                    args: vec![ValId(5), ValId(1), ValId(6)],
                    exc: None,
                },
                SsaInstr::CallBif {
                    dst: ValId(8),
                    mod_atom: m_erl,
                    fun_atom: f_disp,
                    args: vec![ValId(7)],
                    exc: None,
                },
                SsaInstr::ConstSmall { dst: ValId(9), val: -1 },
                SsaInstr::ConstSmall { dst: ValId(10), val: 16 },
                SsaInstr::ConstSmall { dst: ValId(11), val: 4 },
                SsaInstr::ConstSmall { dst: ValId(12), val: 12345 },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(13)],
                    callee: FuncId(3),
                    args: vec![ValId(9), ValId(10), ValId(11), ValId(12)],
                    exc: None,
                },
                SsaInstr::CallBif {
                    dst: ValId(14),
                    mod_atom: m_erl,
                    fun_atom: f_disp,
                    args: vec![ValId(13)],
                    exc: None,
                },
                SsaInstr::ConstAtom { dst: ValId(15), atom_id: a_ok },
            ],
            term: SsaTerm::Return(vec![ValId(15)]),
        }],
    };

    let ssa = SsaProgram {
        atom_table,
        functions: vec![f0, f1, f2, f3],
        exports: vec![(m_mod, f_main, 0, FuncId(0))],
        ..Default::default()
    };

    let (opt_ssa, st) =
        beamc_core::opt::optimize_program_with_stats(&ssa, &ProgramWitness::default()).unwrap();
    assert!(!st.fell_back, "optimizer fell back");
    assert!(
        st.spec_loops >= 3,
        "expected work_loop, shl_loop, and edges to specialize: {st:?}"
    );
    // Verify edges/4 specialized its loop body to unboxed IntBitOp variants (including negative
    // shift `bsl -2 -> Sar(2)`, large shift `bsr 64 -> Sar(63)`, `Bnot`, `Bor`, `Band`) with
    // zero residual dynamic bitwise BIFs.
    let mut edge_ops = Vec::new();
    let mut edge_bifs = 0usize;
    let mut edge_ovf_muls = 0usize;
    for blk in &opt_ssa.functions[3].blocks {
        for ins in &blk.instrs {
            match ins {
                SsaInstr::Prim {
                    op: PrimOp::IntBitOp(bop),
                    ..
                } => edge_ops.push(*bop),
                SsaInstr::Prim {
                    op: PrimOp::Bif { .. },
                    ..
                } => edge_bifs += 1,
                SsaInstr::Mul {
                    overflow: Some(_), ..
                } => edge_ovf_muls += 1,
                _ => {}
            }
        }
    }
    assert_eq!(edge_bifs, 0, "edges/4 fast loop should have zero dynamic bitwise BIFs");
    assert!(edge_ops.contains(&beamc_core::ssa::IntBitOp::Band), "missing Band: {edge_ops:?}");
    assert!(edge_ops.contains(&beamc_core::ssa::IntBitOp::Bor), "missing Bor: {edge_ops:?}");
    assert!(edge_ops.contains(&beamc_core::ssa::IntBitOp::Bnot), "missing Bnot: {edge_ops:?}");
    assert!(edge_ops.contains(&beamc_core::ssa::IntBitOp::Sar(1)), "missing Sar(1): {edge_ops:?}");
    assert!(edge_ops.contains(&beamc_core::ssa::IntBitOp::Sar(2)), "missing negative-shift Sar(2): {edge_ops:?}");
    assert!(edge_ops.contains(&beamc_core::ssa::IntBitOp::Sar(63)), "missing large-shift Sar(63): {edge_ops:?}");
    assert!(edge_ovf_muls >= 2, "expected checked overflow Mul for unproven Bsl(1) and Bsr(-2): {edge_ovf_muls}");

    let target = host_target();
    let mut witness = ProgramWitness::default();
    for f in &opt_ssa.functions {
        let (w, _) = beamc_oracle::regalloc::allocate_function(f, target);
        witness.regalloc.push(w);
    }
    let mut prog = beamc_driver::compile_ssa(&opt_ssa, target, &witness).unwrap();
    let entry = entry_xentry_symbol(&prog, "bit_e2e", "main", 0).unwrap();
    append_entry_glue(&mut prog, &entry, 0).unwrap();
    let dir = TempDir::new("e2e-int-bitwise");
    let obj = dir.join("bit_e2e.o");
    let exe = dir.join("bit_e2e");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    link_executable(target, obj, libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();
    let out = run_exe(&exe, &[]);
    let out_lines = lines(&out);

    // Compute exact reference for work_loop(0x9E3779B9, 0, 1000).
    let mut h: u64 = 0x9E37_79B9;
    for i in 0u64..1000 {
        let t = (h.wrapping_mul(1_664_525).wrapping_add(1_013_904_223)) & 0xFFFF_FFFF;
        h = ((t ^ (h >> 13)) ^ (i & 0xFFFF_FFFF)) & 0xFFFF_FFFF;
    }
    assert_eq!(
        out_lines,
        vec![
            h.to_string(),
            String::from("1208925819614629174706176"),
            String::from("{255,-1,-2,4,16,-1,0,0,-256,20}"),
        ],
        "unexpected bitwise e2e output: {out_lines:?}"
    );
}
