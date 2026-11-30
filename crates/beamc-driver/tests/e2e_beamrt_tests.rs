//! End-to-end tests: real OTP 29 `.beam` files → beamc (oracle + verified core) → native
//! object + startup glue → standalone executable linked against the real `libbeamrt.a`
//! (no C stub runtime) → run as an OS process, asserting its exact output.
//!
//! The expected outputs are what the reference OTP 29 BEAM VM prints for the same modules
//! (`erl -noshell -s <mod> main -s init stop`). Sources of the fixtures live next to the
//! `.beam` files in `tests/e2e_fixtures/` (and `tests/fixtures/` at the repository root);
//! `otp29_lists.beam` is OTP 29.1.2's own `stdlib` `lists` module, compiled in unchanged.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};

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

fn out_dir() -> PathBuf {
    let d = std::env::temp_dir().join(format!("beamc-e2e-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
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
fn build_exe(name: &str, beams: &[PathBuf], entry: &str, use_oracle: bool) -> PathBuf {
    let target = host_target();
    let raw: Vec<Vec<u8>> = beams.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let mut prog = compile_beams(&slices, target, use_oracle)
        .unwrap_or_else(|e| panic!("compile {name}: [{}] {}", e.stage, e.message));
    let x = entry_xentry_symbol(&prog, entry, "main", 0).unwrap();
    append_entry_glue(&mut prog, &x, 0).unwrap();
    let obj_bytes = write_object(&prog).unwrap();
    let dir = out_dir();
    let obj = dir.join(format!("{name}.o"));
    std::fs::write(&obj, obj_bytes).unwrap();
    let exe = dir.join(name);
    link_executable(
        target,
        obj,
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {name}: {e}"));
    exe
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

/// Builds `e2e_nif.c` (plain `erl_nif.h` C) into `<dir>/e2e_nif.so`; returns the load path
/// without extension, as `erlang:load_nif/2` expects.
fn build_nif_so() -> PathBuf {
    let dir = out_dir().join("nif");
    std::fs::create_dir_all(&dir).unwrap();
    let so = dir.join("e2e_nif.so");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let mut cmd = Command::new(cc);
    cmd.args(["-shared", "-fPIC", "-O2", "-Wall", "-Werror", "-I"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamrt/include"))
        .arg(e2e_fixture("e2e_nif.c"))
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
    dir.join("e2e_nif")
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
fn e2e_beamc_cli_emits_standalone_executable() {
    let dir = out_dir();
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
fn e2e_uncaught_exception_exits_nonzero_with_reason() {
    // `arith:fib(a)` fails in a guard-less clause chain: function_clause, uncaught.
    let beams = [repo_fixture("arith.beam"), e2e_fixture("e2e_crash.beam")];
    let exe = build_exe("e2e_crash", &beams, "e2e_crash", true);
    let out = Command::new(&exe).output().unwrap();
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
    let dir = out_dir();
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
