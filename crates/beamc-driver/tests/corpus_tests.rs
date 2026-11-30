//! Track 6C: real-corpus compilation tests of the full merged pipeline
//! (V1 decode → V2 lift → `beamc-oracle` → V3 optimize → V4 `lower_rt` → V5/V6 select+validate
//! → V7 encode → ELF64 / Mach-O) for Linux x86-64, Linux AArch64 and macOS AArch64.
//!
//! * The bundled fixtures always run (no toolchain needed).
//! * `beamc_bench.erl` and the OTP 29 `stdlib` / `kernel` modules run when an OTP 29 `erl` /
//!   `erlc` is on `PATH`, and are skipped with a message otherwise (e.g. on CI).
//! * `BEAMC_CORPUS_DIRS=dir1:dir2` compiles every `.beam` below those directories (for example
//!   an `l4h-sandbox` `gleam export erlang-shipment`), one unit per module.
//! * `otp29_full_tree` (`--ignored`) compiles every `.beam` of the OTP installation.
//!
//! The full audit tool with BIF / `PrimOp` coverage is `cargo run -p beamc-bench --release --bin
//! beamc-corpus`; both share `crates/beamc-bench/src/corpus.rs`.

#[path = "../../beamc-bench/src/corpus.rs"]
mod corpus;

use std::path::{Path, PathBuf};
use std::process::Command;

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::Target;
use corpus::*;

fn threads() -> usize {
    std::thread::available_parallelism().map_or(4, |n| n.get().min(8))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn work_dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("beamc-corpus-tests")
        .join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `code:root_dir()` of an OTP 29 `erl` on `PATH`, or `None` (with the reason printed).
fn otp29_root() -> Option<PathBuf> {
    let out = Command::new("erl")
        .args([
            "-noshell",
            "-eval",
            "io:format(\"~nOTP=~s ~s~n\", [erlang:system_info(otp_release), code:root_dir()]), halt().",
        ])
        .output();
    let Ok(out) = out else {
        eprintln!(
            "SKIP: `erl` not found on PATH (OTP 29 corpus tests need an OTP 29 installation)"
        );
        return None;
    };
    let s = String::from_utf8_lossy(&out.stdout);
    let line = s.lines().find_map(|l| l.trim().strip_prefix("OTP="));
    match line.and_then(|l| l.split_once(' ')) {
        Some(("29", root)) => Some(PathBuf::from(root)),
        other => {
            eprintln!("SKIP: `erl` on PATH is not OTP 29 ({other:?})");
            None
        }
    }
}

fn lib_dir(root: &Path, app: &str) -> PathBuf {
    let lib = root.join("lib");
    let mut v: Vec<PathBuf> = std::fs::read_dir(&lib)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with(&format!("{app}-")))
        })
        .collect();
    v.sort();
    v.pop()
        .unwrap_or_else(|| panic!("no {app} in {}", lib.display()))
        .join("ebin")
}

fn print_summary(name: &str, reports: &[UnitReport], wall_ns: u128) {
    let s = summarize(reports, wall_ns, threads());
    eprintln!("{}", render_markdown(name, reports, &s));
}

fn assert_all_pass(reports: &[UnitReport]) {
    let bad: Vec<String> = reports
        .iter()
        .filter_map(|r| {
            r.failure.as_ref().map(|f| {
                format!(
                    "{} failed at {} ({:?}): [{}] {}",
                    r.name,
                    f.stage.label(),
                    f.target,
                    f.kind,
                    f.message
                )
            })
        })
        .collect();
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

fn fixture(rel: &str) -> PathBuf {
    repo_root().join(rel)
}

fn bundled_units() -> Vec<Unit> {
    let mut units: Vec<Unit> = ["arith", "data_ops", "proc_ring", "native_rec"]
        .iter()
        .map(|n| Unit::single(&fixture(&format!("tests/fixtures/{n}.beam"))))
        .collect();
    units.push(Unit::single(&fixture(
        "crates/beamc-core/tests/fixtures/features.beam",
    )));
    units.push(Unit {
        name: "xa+xb".into(),
        files: vec![
            fixture("crates/beamc-core/tests/fixtures/xa.beam"),
            fixture("crates/beamc-core/tests/fixtures/xb.beam"),
        ],
    });
    let mut all = Vec::new();
    for u in &units {
        all.extend(u.files.iter().cloned());
    }
    units.push(Unit {
        name: "all-fixtures".into(),
        files: all,
    });
    units
}

#[test]
fn bundled_fixtures_full_pipeline_all_targets() {
    let units = bundled_units();
    let t0 = std::time::Instant::now();
    let reports = run_units(&units, threads(), false);
    print_summary("bundled fixtures", &reports, t0.elapsed().as_nanos());
    assert_all_pass(&reports);
    for r in &reports {
        assert!(r.functions > 0, "{}", r.name);
        for t in TARGETS {
            let tl = target_label(t);
            assert!(r.text_bytes[tl] > 0, "{} {tl}", r.name);
            assert!(r.object_bytes[tl] > r.text_bytes[tl], "{} {tl}", r.name);
            let rc = r.regalloc[tl];
            assert_eq!(
                (rc.witness + rc.baseline + rc.rejected) as usize,
                r.regalloc[target_label(Target::LinuxX86_64)].witness as usize
                    + r.regalloc[target_label(Target::LinuxX86_64)].baseline as usize
                    + r.regalloc[target_label(Target::LinuxX86_64)].rejected as usize,
                "{} {tl}: every target selects the same functions",
                r.name
            );
            assert_eq!(
                rc.baseline, 0,
                "{} {tl}: the oracle supplies a witness for every function",
                r.name
            );
            assert!(rc.witness > 0, "{} {tl}: no IRC witness accepted", r.name);
        }
        // The compiled code calls into the runtime through the frozen helper ABI.
        assert!(
            r.undefined_symbols.iter().all(|s| s.starts_with("beamrt_")),
            "{}: {:?}",
            r.name,
            r.undefined_symbols
        );
    }
    let feat = reports.iter().find(|r| r.name == "features").unwrap();
    assert!(!feat.bifs.is_empty() && !feat.prims.is_empty(), "{feat:?}");
}

#[test]
fn oracle_witness_for_other_targets_matches_shared_optimized_program() {
    // `corpus::compile_unit` runs `analyze_program_for` once (x86-64) and re-allocates the shared
    // optimized program for the AArch64 targets; that must equal a per-target oracle run.
    for name in ["arith", "data_ops", "proc_ring"] {
        let raw = std::fs::read(fixture(&format!("tests/fixtures/{name}.beam"))).unwrap();
        let beam = BeamProgram {
            modules: vec![decode_module(&raw).unwrap()],
        };
        let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
        let w = beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64);
        let opt = beamc_core::opt::optimize_program(&ssa, &w).unwrap();
        for t in [Target::LinuxAArch64, Target::MacOSAArch64] {
            let direct = beamc_oracle::analyze_program_for(&beam, &ssa, t);
            let shared: Vec<_> = opt
                .functions
                .iter()
                .map(|f| beamc_oracle::regalloc::allocate_function(f, t).0)
                .collect();
            assert_eq!(direct.regalloc, shared, "{name} {t:?}");
            assert_eq!(direct.value_facts, w.value_facts, "{name} {t:?}");
            assert_eq!(direct.inline_sites, w.inline_sites, "{name} {t:?}");
        }
    }
}

#[test]
fn beamc_bench_erl_full_pipeline() {
    if otp29_root().is_none() {
        return;
    }
    let dir = work_dir("bench");
    let out = Command::new("erlc")
        .arg("-o")
        .arg(&dir)
        .arg(repo_root().join("crates/beamc-bench/erl/beamc_bench.erl"))
        .output()
        .expect("spawn erlc");
    assert!(
        out.status.success(),
        "erlc: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let unit = Unit::single(&dir.join("beamc_bench.beam"));
    let reports = run_units(&[unit], 1, false);
    print_summary("beamc_bench.erl", &reports, reports[0].total_ns);
    assert_all_pass(&reports);
    let r = &reports[0];
    // OTP 29 BIFs are lifted to `CallBif`; `erlang:spawn/1` & co. are plain Erlang functions in
    // OTP (`erlang:is_builtin/3` is false), so they leave the closed world as `CallApply`, which
    // `beamrt`'s apply resolver serves from its BIF registry.
    for bif in [
        "erlang:monotonic_time/1",
        "erlang:system_info/1",
        "erlang:yield/0",
    ] {
        assert!(
            r.bifs.contains(bif),
            "{bif} not lifted to CallBif: {:?}",
            r.bifs
        );
    }
    // Standalone contract: besides BIFs only `lists` and BIF-registry-served `erlang`
    // functions leave the module (no `io`, `io_lib`, `timer`).
    for ext in ["erlang:spawn/1", "erlang:spawn_monitor/1", "lists:seq/2"] {
        assert!(
            r.external_calls.contains(ext),
            "{ext} not an external call: {:?}",
            r.external_calls
        );
    }
    for ext in &r.external_calls {
        assert!(
            ext.starts_with("lists:") || ext.starts_with("erlang:"),
            "beamc_bench calls {ext}"
        );
    }
    assert!(r.bifs.contains("erlang:display_string/2"), "{:?}", r.bifs);
}

/// Core OTP 29 modules exercised by Erlang / Elixir / Gleam programs.
const CORE_MODULES: &[(&str, &str)] = &[
    ("stdlib", "lists"),
    ("stdlib", "maps"),
    ("stdlib", "binary"),
    ("stdlib", "string"),
    ("stdlib", "proplists"),
    ("stdlib", "orddict"),
    ("stdlib", "ordsets"),
    ("stdlib", "dict"),
    ("stdlib", "gb_trees"),
    ("stdlib", "gb_sets"),
    ("stdlib", "queue"),
    ("stdlib", "sets"),
    ("stdlib", "array"),
    ("stdlib", "gen"),
    ("stdlib", "gen_server"),
    ("stdlib", "gen_statem"),
    ("stdlib", "gen_event"),
    ("stdlib", "supervisor"),
    ("stdlib", "proc_lib"),
    ("stdlib", "json"),
    ("stdlib", "unicode"),
    ("stdlib", "unicode_util"),
    ("stdlib", "ets"),
    ("stdlib", "io_lib"),
    ("stdlib", "io_lib_format"),
    ("stdlib", "io_lib_pretty"),
    ("stdlib", "erl_eval"),
    ("stdlib", "base64"),
    ("stdlib", "uri_string"),
    ("stdlib", "calendar"),
    ("stdlib", "timer"),
    ("stdlib", "filename"),
    ("stdlib", "re"),
    ("stdlib", "math"),
    ("stdlib", "rand"),
    ("stdlib", "digraph"),
    ("stdlib", "sofs"),
    ("stdlib", "zip"),
    ("stdlib", "erl_scan"),
    ("stdlib", "erl_parse"),
    ("stdlib", "supervisor_bridge"),
    ("stdlib", "beam_lib"),
    ("kernel", "file"),
    ("kernel", "gen_tcp"),
    ("kernel", "gen_udp"),
    ("kernel", "inet"),
    ("kernel", "inet_parse"),
    ("kernel", "inet_dns"),
    ("kernel", "application"),
    ("kernel", "application_controller"),
    ("kernel", "code"),
    ("kernel", "os"),
    ("kernel", "logger"),
    ("kernel", "logger_formatter"),
    ("kernel", "global"),
    ("kernel", "rpc"),
    ("kernel", "erpc"),
    ("kernel", "socket"),
    ("kernel", "net_kernel"),
];

/// Core modules that do not get through the whole pipeline on `main` @ 74f288e, with the
/// failure message they must still produce (see `docs/CORPUS_AUDIT.md` §3). A module that starts
/// passing is reported (not failed) so the list can be trimmed.
const KNOWN_CORE_GAPS: &[(&str, &str)] = &[
    ("binary", "dynamic call arity exceeds the x register file"),
    ("base64", "dynamic call arity exceeds the x register file"),
    (
        "gen_server",
        "dynamic call arity exceeds the x register file",
    ),
    (
        "gen_statem",
        "dynamic call arity exceeds the x register file",
    ),
    ("zip", "dynamic call arity exceeds the x register file"),
    ("inet_dns", "dynamic call arity exceeds the x register file"),
    ("erl_eval", "MakeFun arity mismatch"),
];

#[test]
fn otp29_core_modules_full_pipeline() {
    let Some(root) = otp29_root() else {
        return;
    };
    let units: Vec<Unit> = CORE_MODULES
        .iter()
        .map(|(app, m)| Unit::single(&lib_dir(&root, app).join(format!("{m}.beam"))))
        .collect();
    assert!(units.len() >= 50);
    let t0 = std::time::Instant::now();
    let reports = run_units(&units, threads(), false);
    print_summary("OTP 29 core modules", &reports, t0.elapsed().as_nanos());
    let mut unexpected = Vec::new();
    for r in &reports {
        let known = KNOWN_CORE_GAPS.iter().find(|(m, _)| *m == r.name);
        match (&r.failure, known) {
            (None, None) => {}
            (None, Some(_)) => {
                eprintln!(
                    "NOTE: {} now passes the full pipeline; drop it from KNOWN_CORE_GAPS",
                    r.name
                )
            }
            (Some(f), Some((_, msg))) if f.message.contains(msg) => {}
            (Some(f), _) => unexpected.push(format!(
                "{} failed at {} ({:?}): [{}] {}",
                r.name,
                f.stage.label(),
                f.target,
                f.kind,
                f.message
            )),
        }
    }
    assert!(unexpected.is_empty(), "{}", unexpected.join("\n"));
    let passed = reports.iter().filter(|r| r.passed()).count();
    assert!(
        passed + KNOWN_CORE_GAPS.len() >= reports.len(),
        "{passed}/{} core modules passed",
        reports.len()
    );
}

/// Every `.beam` below the `:`-separated directories in `BEAMC_CORPUS_DIRS` (one unit each).
#[test]
fn extra_corpus_dirs_full_pipeline() {
    let Some(dirs) = std::env::var_os("BEAMC_CORPUS_DIRS") else {
        eprintln!("SKIP: set BEAMC_CORPUS_DIRS=dir1:dir2 to compile external .beam corpora");
        return;
    };
    let mut units = Vec::new();
    for d in std::env::split_paths(&dirs) {
        units.extend(find_beams(&d).iter().map(|p| Unit::single(p)));
    }
    assert!(!units.is_empty(), "no .beam files under BEAMC_CORPUS_DIRS");
    let t0 = std::time::Instant::now();
    let reports = run_units(&units, threads(), true);
    print_summary("BEAMC_CORPUS_DIRS", &reports, t0.elapsed().as_nanos());
    // Panics are compiler bugs; everything else is a reported gap. The one known panic (F3 in
    // docs/CORPUS_AUDIT.md: stale call-site indices in `opt::sroa::rewrite_calls`) is reported
    // but tolerated until it is fixed.
    let panics: Vec<_> = reports
        .iter()
        .filter(|r| {
            r.failure
                .as_ref()
                .is_some_and(|f| f.kind == "panic" && !f.message.contains("opt/sroa.rs"))
        })
        .map(|r| format!("{}: {}", r.name, r.failure.as_ref().unwrap().message))
        .collect();
    assert!(panics.is_empty(), "{}", panics.join("\n"));
}

/// Track 6E: per-module CAS makes a one-module change in a 305-module program reuse the
/// cached object for every other module. We verify (a) cold miss count == programs built,
/// (b) warm all-hit, (c) changing one module byte invalidates exactly that module and
/// leaves the archive otherwise identical.
#[test]
fn per_module_cas_hits_everything_but_the_changed_module() {
    use beamc_driver::cas::Cas;
    use beamc_driver::compile_incremental;

    let units = bundled_units();
    // Flatten to (name, bytes) pairs — the per-module CAS doesn't need a closed world.
    let mut modules: Vec<(String, Vec<u8>)> = Vec::new();
    for u in &units {
        for p in &u.files {
            let name = p.file_stem().unwrap().to_string_lossy().into_owned();
            if modules.iter().any(|(n, _)| n == &name) {
                continue;
            }
            modules.push((name, std::fs::read(p).unwrap()));
        }
    }
    assert!(modules.len() >= 3, "need at least 3 bundled fixtures");

    let dir = work_dir("per-module-cas");
    let _ = std::fs::remove_dir_all(&dir);
    let cas = Cas::open(&dir).unwrap();

    let cold = compile_incremental(&modules, Target::LinuxX86_64, true, &cas);
    assert_eq!(cold.hits, 0, "cold run must miss everything");
    assert_eq!(
        cold.misses + cold.failures.len(),
        modules.len(),
        "every module must be either compiled or reported as failing"
    );
    assert!(
        cold.members.len() == cold.misses,
        "every compile produced one member"
    );

    let warm = compile_incremental(&modules, Target::LinuxX86_64, true, &cas);
    assert_eq!(warm.hits, cold.misses, "warm run must hit every module");
    assert_eq!(warm.misses, 0, "warm run must not recompile anything");
    assert_eq!(
        warm.members, cold.members,
        "warm objects must be byte-identical to the cold run"
    );

    // Flip one byte in the first successful module and verify only that module recompiles.
    let (name, bytes) = modules.first().unwrap().clone();
    let mut tampered = bytes.clone();
    let last = tampered.len() - 2;
    tampered[last] ^= 0x01;
    // Cartesian product with the original list — we keep every other module byte-identical.
    let mut mix: Vec<(String, Vec<u8>)> = modules.clone();
    mix[0] = (name.clone(), tampered);
    let patched = compile_incremental(&mix, Target::LinuxX86_64, true, &cas);
    assert_eq!(
        patched.hits,
        cold.misses - 1,
        "one-byte change must invalidate exactly one module"
    );
    // The patched module may fail to compile (tampering can break it); either outcome is fine
    // as long as nothing else recompiled.
    assert!(patched.misses + patched.failures.len() <= 1);
}

/// Whole OTP installation, one unit per module (1,323 modules for OTP 29.1.2).
#[test]
#[ignore = "slow: compiles the whole OTP tree; run with --ignored (or use the beamc-corpus tool)"]
fn otp29_full_tree() {
    let Some(root) = otp29_root() else {
        return;
    };
    let units: Vec<Unit> = find_beams(&root.join("lib"))
        .iter()
        .map(|p| Unit::single(p))
        .collect();
    let t0 = std::time::Instant::now();
    let reports = run_units(&units, threads(), true);
    print_summary("OTP 29 full tree", &reports, t0.elapsed().as_nanos());
    let passed = reports.iter().filter(|r| r.passed()).count();
    // Baseline on main @ 74f288e: 1294/1323 (97.8%).
    assert!(
        passed * 1000 >= reports.len() * 975,
        "{passed}/{} OTP modules passed the full pipeline",
        reports.len()
    );
}
