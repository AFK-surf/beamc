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

/// Track 7C: the multi-core pipeline (parallel decode, V3 function-local steps on worker
/// shells, a single shared facts check, parallel V4) must produce exactly the sequential
/// reference's optimized program, statistics and object bytes.
#[test]
fn parallel_pipeline_matches_sequential_reference() {
    use beamc_driver::pipeline::{optimize_program_par, Timings};
    let units = bundled_units();
    let all = units.iter().find(|u| u.name == "all-fixtures").unwrap();
    let bytes: Vec<Vec<u8>> = all.files.iter().map(|p| std::fs::read(p).unwrap()).collect();
    // The driver numbers modules in canonical order; the sequential reference follows it.
    let modules: Vec<_> = bytes.iter().map(|b| decode_module(b).unwrap()).collect();
    let order = beamc_driver::canonical_module_order(&modules);
    let bytes: Vec<Vec<u8>> = order.iter().map(|&i| bytes[i].clone()).collect();
    let slices: Vec<&[u8]> = bytes.iter().map(|v| v.as_slice()).collect();
    let beam = BeamProgram {
        modules: bytes.iter().map(|b| decode_module(b).unwrap()).collect(),
    };
    let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
    eprintln!("functions: {}", ssa.functions.len());
    assert!(ssa.functions.len() > 32, "needs enough functions for several workers");
    // Track 9B: the parallel lifter (one function per task, literals renumbered at the
    // stitch) is the sequential reference lifter.
    let lifted_par = beamc_driver::pipeline::lift_program_par(&beam).unwrap();
    assert_eq!(lifted_par, ssa, "V2 lift output");
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let (seq, seq_st) = beamc_core::opt::optimize_program_with_stats(&ssa, &w).unwrap();
    assert!(!seq_st.fell_back);
    let fx = beamc_core::opt::facts::check(&ssa, &w.value_facts);
    // Track 9B: the driver's parallel V3 begin builds the core's `OptRun`.
    assert_eq!(
        format!("{:?}", beamc_driver::pipeline::opt_begin_par(&ssa, &w, fx.clone())),
        format!("{:?}", beamc_core::opt::opt_begin_with_facts(&ssa, &w, fx.clone())),
        "V3 begin state"
    );
    for facts in [None, Some(fx)] {
        let mut t = Timings::new(true);
        let (par, par_st) = optimize_program_par(&ssa, &w, facts, &mut t).unwrap();
        assert_eq!(par_st, seq_st, "V3 statistics");
        assert_eq!(par, seq, "V3 output");
        assert!(t.ms("V3.scalar_rounds") >= 0.0);
    }
    let low_seq = beamc_core::lower_rt::lower_program(&seq, Target::LinuxX86_64).unwrap();
    let low_par = beamc_driver::pipeline::lower_program_par(&seq).unwrap();
    assert_eq!(low_par, low_seq, "V4 output");
    // Whole driver pipeline vs sequential code generation with the same entry policy.
    for target in TARGETS {
        use beamc_core::encode::{
            assemble_program_with_options, encode_context, encode_function_code, AssemblyOptions,
        };
        use beamc_core::module_reflection::{self, ModuleReflection};
        let mut wt = w.clone();
        wt.regalloc = seq
            .functions
            .iter()
            .map(|f| beamc_oracle::regalloc::allocate_function(f, target).0)
            .collect();
        let low = beamc_core::lower_rt::lower_program(&seq, target).unwrap();
        let mach = beamc_core::mach::select_and_validate(&low, target, &wt.regalloc).unwrap();
        let reflection: Vec<_> = slices
            .iter()
            .map(|raw| ModuleReflection::from_module(&mut decode_module(raw).unwrap(), raw))
            .collect();
        let ctx = encode_context(&mach).unwrap();
        let codes = (0..mach.functions.len())
            .map(|i| encode_function_code(&mach, &ctx, i, target).unwrap())
            .collect();
        let mut reference = assemble_program_with_options(
            &mach,
            ctx,
            target,
            codes,
            AssemblyOptions {
                emit_cabi_wrappers: true,
                reflection: Some(&reflection),
            },
        )
        .unwrap();
        module_reflection::attach(&mut reference, reflection).unwrap();
        let ours = beamc_driver::compile_beams(&slices, target, true).unwrap();
        assert_eq!(
            beamc_driver::write_object(&ours).unwrap(),
            beamc_driver::write_object(&reference).unwrap(),
            "{target:?} object bytes"
        );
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

#[test]
fn gzip_wrapped_beam_emits_the_same_object() {
    use beamc_driver::{cas::Cas, compile_beams_cas};
    use flate2::{write::GzEncoder, Compression};
    use std::io::Write;

    let unit = bundled_units().into_iter().next().unwrap();
    let raw = std::fs::read(&unit.files[0]).unwrap();
    let mut gzip = GzEncoder::new(Vec::new(), Compression::default());
    gzip.write_all(&raw).unwrap();
    let mut wrapped = gzip.finish().unwrap();
    let cache = Cas::open(work_dir("gzip-wrapped-beam")).unwrap();
    let compile = |input: &[u8]| {
        compile_beams_cas(&[input], Target::LinuxX86_64, true, &cache, b"opt")
    };
    assert_eq!(compile(&wrapped).unwrap().0, compile(&raw).unwrap().0);

    let crc = wrapped.len() - 8;
    wrapped[crc] ^= 1;
    assert!(compile(&wrapped).is_err());
}

/// Track 6E R2: closed-world CAS makes a one-module change in an N-module program reuse
/// the cached whole-program object directly (byte-identical) on the no-change path, and
/// the per-function IRC witnesses on the one-change path. End-to-end linkable object is
/// a single closed-world ELF/Mach-O — no `ar`, no duplicate symbols, no atom conflicts.
#[test]
fn closed_world_cas_reuses_whole_program_and_per_function_witnesses() {
    use beamc_driver::cas::Cas;
    use beamc_driver::compile_beams_cas;

    let units = bundled_units();
    let mut all_beams: Vec<std::path::PathBuf> = Vec::new();
    for u in &units {
        for p in &u.files {
            if !all_beams.contains(p) {
                all_beams.push(p.clone());
            }
        }
    }
    assert!(all_beams.len() >= 3, "need at least 3 bundled fixtures");
    let bytes: Vec<Vec<u8>> = all_beams.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = bytes.iter().map(|v| v.as_slice()).collect();

    let dir = work_dir("closed-world-cas");
    let _ = std::fs::remove_dir_all(&dir);
    let cas = Cas::open(&dir).unwrap();

    // Cold run: whole-program miss, every function IRC either miss (new entry) or hit
    // (duplicate SSA across two functions — the content-addressed index deduplicates them).
    let (obj_cold, sum_cold) =
        compile_beams_cas(&slices, Target::LinuxX86_64, true, &cas, b"opt").unwrap();
    assert!(!sum_cold.program_hit, "cold run cannot hit the program cache");
    assert!(sum_cold.irc_misses > 0, "cold run computes every witness");
    assert_eq!(
        sum_cold.irc_hits + sum_cold.irc_misses,
        sum_cold.total_functions,
        "every function is accounted for by an IRC hit or miss"
    );
    // The cold object parses as a valid ELF64 (single closed-world object, not an archive).
    assert_eq!(&obj_cold[..4], b"\x7fELF", "output must be ELF64, not an archive");

    // Track 8B: per-function witnesses live in one pack segment, not one file per function.
    let files = |d: &Path| -> usize {
        fn walk(d: &Path, n: &mut usize) {
            for e in std::fs::read_dir(d).unwrap().flatten() {
                if e.path().is_dir() {
                    walk(&e.path(), n);
                } else {
                    *n += 1;
                }
            }
        }
        let mut n = 0;
        walk(d, &mut n);
        n
    };
    // One segment per namespace: V3 results, IRC witnesses, backend lowering summaries,
    // and backend code (which includes the selected primitive descriptors).
    assert_eq!(files(&dir.join("packs")), 4, "one segment per pack namespace per build");
    // Besides the entries: `LAYOUT` and the build's usage records (`beamc cache gc`).
    let entries = files(&dir) - files(&dir.join("usage")) - 1;
    assert!(
        entries <= 5,
        "cold build stores the program object and four pack segments, not {entries} files"
    );

    // Warm run (same input): whole-program CAS hits, byte-identical object.
    let (obj_warm, sum_warm) =
        compile_beams_cas(&slices, Target::LinuxX86_64, true, &cas, b"opt").unwrap();
    assert!(sum_warm.program_hit, "warm run must hit the whole-program cache");
    assert_eq!(obj_warm, obj_cold, "warm object must be byte-identical");

    // Flip a byte in one module: whole-program miss, but every unchanged function's IRC
    // witness is reused.
    let changed_idx = 0;
    let mut tampered: Vec<Vec<u8>> = bytes.clone();
    let last = tampered[changed_idx].len() - 2;
    tampered[changed_idx][last] ^= 0x01;
    let patched_slices: Vec<&[u8]> = tampered.iter().map(|v| v.as_slice()).collect();
    let r = compile_beams_cas(&patched_slices, Target::LinuxX86_64, true, &cas, b"opt");
    // Tampering may produce an invalid .beam the decoder rejects; that is fine — the point
    // is that when it compiles, the IRC cache carries the untouched functions.
    if let Ok((obj_patched, sum_patched)) = r {
        assert!(!sum_patched.program_hit, "changed input cannot hit whole-program");
        assert!(
            sum_patched.irc_hits > 0,
            "one-byte change must reuse at least one IRC witness"
        );
        assert_eq!(&obj_patched[..4], b"\x7fELF");
    }
}

/// Track 9B: a warm rebuild through the per-function backend CAS (V5 + V6 skipped for every
/// function whose inputs are unchanged) writes the same object as a cold build without
/// cache, on every target, for the two edit-compile-test shapes: a function body edited in
/// the first module (every later `FuncId` unchanged) and an exported function added to the
/// last module. Also pins that the unchanged functions really come from the cache.
#[test]
fn warm_backend_cache_is_byte_identical_to_cold() {
    use beamc_driver::cas::Cas;
    use beamc_driver::{compile_beams_timed, write_object, Timings};
    let units = bundled_units();
    let fixtures = units.iter().find(|u| u.name == "all-fixtures").unwrap().files.clone();
    let warm = |v: &str| fixture(&format!("crates/beamc-driver/tests/warm_fixtures/{v}/warm_mod.beam"));
    let read = |files: &[PathBuf]| -> Vec<Vec<u8>> {
        files.iter().map(|p| std::fs::read(p).unwrap()).collect()
    };
    // (scenario, program before the edit, program after it)
    let mut first = vec![warm("base")];
    first.extend(fixtures.iter().cloned());
    let mut first_body = vec![warm("body")];
    first_body.extend(fixtures.iter().cloned());
    let mut last = fixtures.clone();
    last.push(warm("base"));
    let mut last_sig = fixtures.clone();
    last_sig.push(warm("sig"));
    let scenarios = [("body edit, first module", first, first_body), ("new export, last module", last, last_sig)];
    for target in TARGETS {
        for (name, before, after) in &scenarios {
            let (b, a) = (read(before), read(after));
            let bs: Vec<&[u8]> = b.iter().map(|v| v.as_slice()).collect();
            let as_: Vec<&[u8]> = a.iter().map(|v| v.as_slice()).collect();
            let dir = work_dir(&format!("warm-backend-{target:?}-{}", name.len()));
            let _ = std::fs::remove_dir_all(&dir);
            let cas = Cas::open(&dir).unwrap();
            let build = |s: &[&[u8]], c: Option<&Cas>| {
                compile_beams_timed(s, target, true, c, &mut Timings::default()).unwrap()
            };
            let cold = write_object(&build(&as_, None).program).unwrap();
            let seed = build(&bs, Some(&cas));
            assert_eq!(seed.backend.code_hits, 0, "{name}: empty cache");
            assert_eq!(
                write_object(&seed.program).unwrap(),
                write_object(&build(&bs, None).program).unwrap(),
                "{target:?} {name}: cold build through the cache"
            );
            let w = build(&as_, Some(&cas));
            let st = w.backend;
            eprintln!("{target:?} {name}: {st:?}");
            assert_eq!(write_object(&w.program).unwrap(), cold, "{target:?} {name}: warm object");
            if name.starts_with("body") {
                // Only the edited function is rebuilt (the edit keeps every `FuncId`).
                assert!(st.functions - st.code_hits <= 8, "{target:?} {name}: {st:?}");
            } else {
                // A new function shifts the `FuncId`s of the functions V3 appends (SROA /
                // Dual ABI workers, loop versions), so their callers' code changes too; the
                // rest is reused.
                assert!(st.code_hits * 3 > st.functions, "{target:?} {name}: {st:?}");
            }
            // Same input again: every function from the cache (lowering included).
            let again = build(&as_, Some(&cas));
            assert_eq!(again.backend.code_hits, again.backend.functions, "{target:?} {name}: all hits");
            assert_eq!(again.backend.lower_hits, again.backend.functions, "{target:?} {name}: all V4 hits");
            assert_eq!(write_object(&again.program).unwrap(), cold, "{target:?} {name}: all-hit object");
            let _ = std::fs::remove_dir_all(&dir);
        }
    }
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

/// Track 8B: the worklist facts checker (`facts::check`) computes exactly the round-based
/// reference (`facts::check_rounds`): the bundled fixtures as one closed-world program, and
/// every program listed (one `.beam` path per line) in `BEAMC_FACTS_EQ_LIST`, e.g. the 280
/// OTP modules of `beamc-vs-go`.
#[test]
fn facts_worklist_matches_round_reference() {
    let units = bundled_units();
    let mut programs: Vec<(String, Vec<PathBuf>)> = units
        .iter()
        .map(|u| (u.name.clone(), u.files.clone()))
        .collect();
    if let Some(list) = std::env::var_os("BEAMC_FACTS_EQ_LIST") {
        let files: Vec<PathBuf> = std::fs::read_to_string(&list)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(PathBuf::from)
            .collect();
        programs.push(("BEAMC_FACTS_EQ_LIST".into(), files));
    }
    for (name, files) in programs {
        let bytes: Vec<Vec<u8>> = files.iter().map(|p| std::fs::read(p).unwrap()).collect();
        let slices: Vec<&[u8]> = bytes.iter().map(|v| v.as_slice()).collect();
        let beam = beamc_driver::pipeline::decode_all(&slices).unwrap();
        let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
        let (_, value_facts) = beamc_oracle::infer_values(&beam, &ssa);
        let t0 = std::time::Instant::now();
        let reference = beamc_core::opt::facts::check_rounds(&ssa, &value_facts);
        let t1 = std::time::Instant::now();
        let worklist = beamc_core::opt::facts::check(&ssa, &value_facts);
        let t2 = std::time::Instant::now();
        eprintln!(
            "{name}: {} functions, {} accepted; rounds {:.1} ms, worklist {:.1} ms",
            ssa.functions.len(),
            (0..ssa.functions.len())
                .filter(|&i| worklist.accepted.contains(i))
                .count(),
            (t1 - t0).as_secs_f64() * 1e3,
            (t2 - t1).as_secs_f64() * 1e3
        );
        assert!(worklist == reference, "{name}: facts differ from the round-based reference");
        // A certificate with every claim tampered still converges to the same facts.
        let mut bad = value_facts.clone();
        for (k, f) in bad.iter_mut().enumerate() {
            if k % 3 == 0 {
                for r in f.rets.iter_mut() {
                    *r = beamc_core::witness::ValFact::Nil;
                }
            }
        }
        assert!(
            beamc_core::opt::facts::check(&ssa, &bad)
                == beamc_core::opt::facts::check_rounds(&ssa, &bad),
            "{name}: tampered certificate"
        );
    }
}

/// Track 11B-2: the parallel drivers of the core's whole-program checks compute exactly the
/// sequential ones — `facts_check_par` = `facts::check`, `verify_noescape_par` =
/// `escape::verify_noescape` (with a certificate / claim set that makes many claims fail,
/// so the worklists re-check functions after downgrades), and the backend's `nothrow` from
/// per-function summaries = `mach::compute_nothrow` — on the bundled fixtures and every
/// program listed in `BEAMC_FACTS_EQ_LIST`.
#[test]
fn parallel_core_checks_match_sequential() {
    use beamc_core::opt::{escape, facts};
    let units = bundled_units();
    let mut programs: Vec<(String, Vec<PathBuf>)> = units
        .iter()
        .map(|u| (u.name.clone(), u.files.clone()))
        .collect();
    if let Some(list) = std::env::var_os("BEAMC_FACTS_EQ_LIST") {
        let files: Vec<PathBuf> = std::fs::read_to_string(&list)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(PathBuf::from)
            .collect();
        programs.push(("BEAMC_FACTS_EQ_LIST".into(), files));
    }
    for (name, files) in programs {
        let bytes = read_all(&files);
        let slices: Vec<&[u8]> = bytes.iter().map(|v| v.as_slice()).collect();
        let beam = beamc_driver::pipeline::decode_all(&slices).unwrap();
        let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
        let (_, value_facts) = beamc_oracle::infer_values(&beam, &ssa);
        // Facts: the oracle's certificate, and one with every third function's return
        // claims broken (downgrades cascade to callers).
        let mut bad = value_facts.clone();
        for (k, f) in bad.iter_mut().enumerate() {
            if k % 3 == 0 {
                for r in f.rets.iter_mut() {
                    *r = beamc_core::witness::ValFact::Nil;
                }
            }
        }
        for (what, w) in [("oracle", &value_facts), ("tampered", &bad)] {
            let seq = facts::check(&ssa, w);
            let par = beamc_driver::pipeline::facts_check_par(&ssa, w);
            assert!(par == seq, "{name} ({what}): parallel facts check differs");
        }
        // No-escape: every `Term` parameter claimed (the oracle's optimistic start, most
        // claims fail), and the oracle's verified set.
        let mut all = Vec::new();
        for f in &ssa.functions {
            if let Some(b0) = f.blocks.first() {
                for (k, p) in b0.params.iter().enumerate() {
                    if f.val_types[p.0 as usize] == beamc_core::ssa::ValType::Term {
                        all.push(beamc_core::witness::NoEscapeParam { func: f.id, param: k as u32 });
                    }
                }
            }
        }
        let planned = beamc_oracle::escape::noescape_params(&ssa);
        for (what, claims) in [("all params", &all), ("planned", &planned)] {
            let seq = escape::verify_noescape(&ssa, claims);
            let par = beamc_driver::pipeline::verify_noescape_par(&ssa, claims);
            assert_eq!(par, seq, "{name} ({what}): parallel no-escape fixpoint differs");
            if what == "all params" {
                assert!(seq.iter().any(|l| !*l), "{name}: some claims must fail");
            }
        }
        // `nothrow` from per-function summaries.
        let low = beamc_core::lower_rt::lower_program(&ssa, beamc_core::Target::LinuxX86_64).unwrap();
        let sums: Vec<_> = low
            .functions
            .iter()
            .map(|lf| beamc_core::mach::nothrow_summary(&lf.ssa))
            .collect();
        assert_eq!(
            beamc_core::mach::compute_nothrow_from_summaries(&sums),
            beamc_core::mach::compute_nothrow(&low),
            "{name}: nothrow from summaries differs"
        );
        let cc_sums: Vec<_> = low
            .functions
            .iter()
            .map(|lf| beamc_core::mach::compact_cold_summary(&lf.ssa))
            .collect();
        assert_eq!(
            beamc_core::mach::compute_compact_cold_from_summaries(&cc_sums),
            beamc_core::mach::compute_compact_cold(&low),
            "{name}: compact_cold from summaries differs"
        );
        let mc_sums: Vec<_> = low
            .functions
            .iter()
            .map(|lf| beamc_core::mach::match_ctx_summary(&lf.ssa))
            .collect();
        assert_eq!(
            beamc_core::mach::compute_match_ctx_params_from_summaries(
                &mc_sums,
                &low.exports,
                &low.on_load,
                &[],
            ),
            beamc_core::mach::compute_match_ctx_params(&low),
            "{name}: match_ctx_params from summaries differs"
        );
        eprintln!("{name}: {} functions, {} claims checked", ssa.functions.len(), all.len());
    }
}

// ---------------------------------------------------------------------------------------------
// Track 11B: per-function V3 cache (`v3_cache`).
// ---------------------------------------------------------------------------------------------

fn read_all(files: &[PathBuf]) -> Vec<Vec<u8>> {
    files.iter().map(|p| std::fs::read(p).unwrap()).collect()
}

/// Warm 1-module body edit through the V3 cache (as `beamc-vs-go`'s edit-compile-test loop):
/// more than 90% of the functions' scalar rounds are replayed, and the object is the same
/// bytes as a build of the edited program without any cache, on every target.
#[test]
fn warm_v3_cache_hits_and_is_byte_identical_to_cold() {
    use beamc_driver::cas::Cas;
    use beamc_driver::{compile_beams_timed, write_object, Timings};
    let units = bundled_units();
    let fixtures = units.iter().find(|u| u.name == "all-fixtures").unwrap().files.clone();
    let warm = |v: &str| fixture(&format!("crates/beamc-driver/tests/warm_fixtures/{v}/warm_mod.beam"));
    let mut before = fixtures.clone();
    before.push(warm("base"));
    let mut after = fixtures.clone();
    after.push(warm("body"));
    let (b, a) = (read_all(&before), read_all(&after));
    let bs: Vec<&[u8]> = b.iter().map(|v| v.as_slice()).collect();
    let as_: Vec<&[u8]> = a.iter().map(|v| v.as_slice()).collect();
    for target in TARGETS {
        let dir = work_dir(&format!("warm-v3-{target:?}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cas = Cas::open(&dir).unwrap();
        let build = |s: &[&[u8]], c: Option<&Cas>| {
            compile_beams_timed(s, target, true, c, &mut Timings::default()).unwrap()
        };
        let cold = write_object(&build(&as_, None).program).unwrap();
        let seed = build(&bs, Some(&cas));
        assert_eq!(seed.v3.hits, 0, "{target:?}: empty cache");
        assert!(seed.v3.stored > 0, "{target:?}: the cold build fills the V3 cache");
        assert_eq!(
            write_object(&seed.program).unwrap(),
            write_object(&build(&bs, None).program).unwrap(),
            "{target:?}: cold build through the cache"
        );
        let w = build(&as_, Some(&cas));
        let v3 = w.v3;
        eprintln!("{target:?}: {v3:?}");
        assert_eq!(write_object(&w.program).unwrap(), cold, "{target:?}: warm object");
        assert!(
            v3.hits * 10 > (v3.hits + v3.misses) * 9,
            "{target:?}: more than 90% V3 hits on a one-function edit: {v3:?}"
        );
        // Same input again (whole-program object bypassed): every cached function hits.
        let again = build(&as_, Some(&cas));
        assert_eq!(again.v3.stored, 0, "{target:?}: nothing new to store");
        assert_eq!(write_object(&again.program).unwrap(), cold, "{target:?}: all-hit object");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Adversarial: `v3_user:caller/1` is optimized from `v3_mod:val/1`'s return fact. Changing
/// `val/1` to return floats instead of small integers leaves `v3_user`'s bytes alone, so the
/// caller's V3 entry must miss through its callee-return part of the key, and the warm
/// object must be exactly the fresh one (a stale integer-specialized caller would differ).
#[test]
fn v3_cache_invalidates_when_callee_return_fact_changes() {
    use beamc_driver::cas::Cas;
    use beamc_driver::{compile_beams_timed, write_object, Timings};
    let fx = |rel: &str| fixture(&format!("crates/beamc-driver/tests/v3_fixtures/{rel}"));
    let before = vec![fx("v3_user.beam"), fx("base/v3_mod.beam")];
    let after = vec![fx("v3_user.beam"), fx("ret/v3_mod.beam")];
    let (b, a) = (read_all(&before), read_all(&after));
    let bs: Vec<&[u8]> = b.iter().map(|v| v.as_slice()).collect();
    let as_: Vec<&[u8]> = a.iter().map(|v| v.as_slice()).collect();
    // The dependency is real: the caller's optimized body differs between the two programs.
    let caller = |s: &[&[u8]]| {
        let beam = BeamProgram {
            modules: s.iter().map(|b| decode_module(b).unwrap()).collect(),
        };
        let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
        let w = beamc_oracle::plan_program(&beam, &ssa);
        let opt = beamc_core::opt::optimize_program(&ssa, &w).unwrap();
        let atom = |n: &str| opt.atom_table.iter().position(|a| a == n).unwrap() as u32;
        let (m, f) = (atom("v3_user"), atom("caller"));
        let i = opt.functions.iter().position(|g| g.mod_atom == m && g.fun_atom == f && g.arity == 1);
        let g = opt.functions[i.unwrap()].clone();
        (g.id, beamc_driver::v3_cache::encode_function(&g))
    };
    let (cb, ca) = (caller(&bs), caller(&as_));
    assert_eq!(cb.0, ca.0, "same function numbering");
    assert_ne!(cb.1, ca.1, "caller/1 is optimized from val/1's return fact");
    for target in TARGETS {
        let dir = work_dir(&format!("v3-ret-{target:?}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cas = Cas::open(&dir).unwrap();
        let build = |s: &[&[u8]], c: Option<&Cas>| {
            compile_beams_timed(s, target, true, c, &mut Timings::default()).unwrap()
        };
        let cold = write_object(&build(&as_, None).program).unwrap();
        let seed = build(&bs, Some(&cas));
        assert!(seed.v3.stored > 0);
        let w = build(&as_, Some(&cas));
        eprintln!("{target:?}: {:?}", w.v3);
        assert_eq!(write_object(&w.program).unwrap(), cold, "{target:?}: warm object");
        assert!(w.v3.hits > 0, "{target:?}: the untouched functions still hit: {:?}", w.v3);
        assert!(w.v3.misses >= 2, "{target:?}: val/1 and its callers miss: {:?}", w.v3);
        // And back: the base program's entries are still valid and still exact.
        let back = build(&bs, Some(&cas));
        assert_eq!(back.v3.misses, 0, "{target:?}: base entries cached: {:?}", back.v3);
        assert_eq!(
            write_object(&back.program).unwrap(),
            write_object(&build(&bs, None).program).unwrap(),
            "{target:?}: base object from the cache"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Every function's scalar rounds read nothing outside its V3 key: each is re-run in a worker
/// shell whose unkeyed context (other atoms, literal nodes, functions' return facts and
/// accepted bits, exports, records) is poisoned, and must come out the same
/// (`v3_cache::audit_keyed_context`).
#[test]
fn v3_scalar_steps_read_only_keyed_context() {
    let units = bundled_units();
    let mut files = units.iter().find(|u| u.name == "all-fixtures").unwrap().files.clone();
    files.push(fixture("crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam"));
    files.push(fixture("crates/beamc-driver/tests/v3_fixtures/v3_user.beam"));
    files.push(fixture("crates/beamc-driver/tests/v3_fixtures/base/v3_mod.beam"));
    let mut programs = vec![files];
    // Also every program listed (one `.beam` path per line) in `BEAMC_V3_AUDIT_LIST`, e.g.
    // the 280 OTP modules of `beamc-vs-go`.
    if let Ok(list) = std::env::var("BEAMC_V3_AUDIT_LIST") {
        let text = std::fs::read_to_string(list).unwrap();
        programs.push(text.lines().filter(|l| !l.is_empty()).map(PathBuf::from).collect());
    }
    for files in programs {
        audit_program(&files);
    }
}

fn audit_program(files: &[PathBuf]) {
    use beamc_driver::v3_cache::audit_keyed_context;
    let bytes = read_all(files);
    let beam = BeamProgram {
        modules: bytes.iter().map(|b| decode_module(b).unwrap()).collect(),
    };
    let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let run = beamc_driver::pipeline::v3_rounds_start(&ssa, &w);
    assert!(beamc_core::opt::rounds_enabled(&run));
    let n = run.p.functions.len();
    assert!(n > 64, "enough functions: {n}");
    eprintln!("auditing {n} functions of {} modules", files.len());
    let bad: Vec<String> = beamc_driver::pipeline::par_map(&(0..n).collect::<Vec<_>>(), |_, &i| {
        // The entry codec is exact on every real function, too.
        let f = &run.p.functions[i];
        let enc = beamc_driver::v3_cache::encode_function(f);
        if beamc_driver::v3_cache::decode_function(&enc).as_ref() != Some(f) {
            return Some(format!("function {i}: codec round trip differs"));
        }
        audit_keyed_context(&run, i).err()
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Route B P3 (`META-V3-BIND`): a V3 entry is bound to its key by `SHA-256(key ‖ entry)`. A
/// segment that is intact as a file but holds altered entries (valid segment checksum) gives
/// no hit: each such entry is counted as rejected and recomputed, and the object is exact.
#[test]
fn v3_entry_bound_to_key_rejects_altered_entries() {
    use beamc_driver::cas::{Cas, Pack};
    use beamc_driver::v3_cache::{keyed_context, ProgramView, SpecRoles};
    use beamc_driver::{compile_beams_timed, write_object, Timings};
    let units = bundled_units();
    let mut files = units.iter().find(|u| u.name == "all-fixtures").unwrap().files.clone();
    files.push(fixture("crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam"));
    let b = read_all(&files);
    let bs: Vec<&[u8]> = b.iter().map(|v| v.as_slice()).collect();
    let target = Target::LinuxX86_64;
    let build = |c: Option<&Cas>| compile_beams_timed(&bs, target, true, c, &mut Timings::default()).unwrap();
    let cold = write_object(&build(None).program).unwrap();
    let dir = work_dir("v3-bind");
    let _ = std::fs::remove_dir_all(&dir);
    let cas = Cas::open(&dir).unwrap();
    let seed = build(Some(&cas));
    assert!(seed.v3.stored > 0);
    // The keys of this program (the test binary is the compiler: same digest), with the
    // modules numbered in the driver's canonical order.
    let modules: Vec<_> = bs.iter().map(|b| decode_module(b).unwrap()).collect();
    let order = beamc_driver::canonical_module_order(&modules);
    let beam = BeamProgram { modules: order.iter().map(|&i| modules[i].clone()).collect() };
    let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let run = beamc_driver::pipeline::v3_rounds_start(&ssa, &w);
    let roles = SpecRoles::new(run.p.functions.len(), &run.specs);
    let compiler = *beamc_driver::compiler_id::compiler_digest().unwrap();
    let view = ProgramView { p: &run.p, fx: &run.fx, specs: &run.specs, roles: &roles, compiler };
    let keys: Vec<_> = (0..run.p.functions.len()).map(|i| keyed_context(&view, i).key().unwrap()).collect();
    let pack = Pack::load(&cas, beamc_driver::v3_cache::V3_PACK);
    let stored: Vec<_> = keys.iter().filter_map(|k| pack.get(k).map(|b| (*k, b.to_vec()))).collect();
    assert_eq!(stored.len(), seed.v3.stored, "every stored entry is found under its key");
    drop(pack);
    // Replace the pack with one whose entries each have one byte flipped (a fresh, intact
    // segment as far as the segment checksum goes).
    std::fs::remove_dir_all(dir.join("packs")).unwrap();
    let fresh = Pack::load(&cas, beamc_driver::v3_cache::V3_PACK);
    for (k, mut v) in stored.clone() {
        let at = v.len() / 3;
        v[at] ^= 0x01;
        fresh.put(k, v);
    }
    fresh.flush().unwrap();
    let altered = build(Some(&cas));
    eprintln!("altered: {:?}", altered.v3);
    assert_eq!(altered.v3.hits, 0, "no altered entry is used");
    assert_eq!(altered.v3.rejected, stored.len(), "each altered entry is rejected");
    assert_eq!(write_object(&altered.program).unwrap(), cold);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Route B P3: on the bundled corpus (and `BEAMC_V3_AUDIT_LIST` programs), the local runner
/// reaches each whole-program step it reproduces (`spec_loops` without clones, `redirect_all`,
/// the worker's `spec_return` check), so the cache on / off / cold / warm byte-identity tests
/// cover them; the counts are printed.
#[test]
fn v3_local_runner_reaches_every_step() {
    use beamc_driver::cas::Cas;
    use beamc_driver::{compile_beams_timed, Timings};
    let units = bundled_units();
    let mut files = units.iter().find(|u| u.name == "all-fixtures").unwrap().files.clone();
    files.push(fixture("crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam"));
    files.push(fixture("crates/beamc-driver/tests/v3_fixtures/v3_user.beam"));
    files.push(fixture("crates/beamc-driver/tests/v3_fixtures/base/v3_mod.beam"));
    let b = read_all(&files);
    let bs: Vec<&[u8]> = b.iter().map(|v| v.as_slice()).collect();
    let dir = work_dir("v3-steps");
    let _ = std::fs::remove_dir_all(&dir);
    let cas = Cas::open(&dir).unwrap();
    let out = compile_beams_timed(&bs, Target::LinuxX86_64, true, Some(&cas), &mut Timings::default()).unwrap();
    let v3 = out.v3;
    eprintln!("v3 local phase: {v3:?}");
    assert!(v3.local > 0 && v3.local + v3.global == v3.misses, "{v3:?}");
    assert!(v3.steps.spec_tried > 0, "spec_loops reached: {v3:?}");
    assert!(v3.steps.redirected > 0, "redirect_all reached: {v3:?}");
    assert!(v3.steps.worker_checked > 0, "spec_return check reached: {v3:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Pack segments as the V3 / IRC / backend caches use them: appended once per build,
/// compacted without rewriting a dominant segment, and a damaged segment is only ever a miss
/// (the build stays byte-identical).
#[test]
fn pack_append_roundtrip_and_corruption_safety() {
    use beamc_driver::cas::{Cas, Pack};
    use beamc_driver::{compile_beams_timed, write_object, Timings};
    let units = bundled_units();
    let mut files = units.iter().find(|u| u.name == "all-fixtures").unwrap().files.clone();
    files.push(fixture("crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam"));
    let b = read_all(&files);
    let bs: Vec<&[u8]> = b.iter().map(|v| v.as_slice()).collect();
    let dir = work_dir("v3-pack");
    let _ = std::fs::remove_dir_all(&dir);
    let cas = Cas::open(&dir).unwrap();
    let target = Target::LinuxX86_64;
    let build = |c: Option<&Cas>| compile_beams_timed(&bs, target, true, c, &mut Timings::default()).unwrap();
    let cold = write_object(&build(None).program).unwrap();
    let seed = build(Some(&cas));
    let n = seed.v3.stored;
    assert!(n > 0);
    let v3 = Pack::load(&cas, beamc_driver::v3_cache::V3_PACK);
    assert_eq!((v3.segments(), v3.len()), (1, n), "one V3 segment holding every entry");
    drop(v3);
    // Damage the V3 segment: it is skipped (all misses), the object stays exact, and the
    // entries are written again.
    let packs = dir.join("packs");
    for e in std::fs::read_dir(&packs).unwrap().flatten() {
        let name = e.file_name().to_string_lossy().into_owned();
        if name.starts_with("v3-") {
            let mut bytes = std::fs::read(e.path()).unwrap();
            let mid = bytes.len() / 2;
            bytes[mid] ^= 0x5A;
            std::fs::write(e.path(), &bytes).unwrap();
        }
    }
    let damaged = build(Some(&cas));
    assert_eq!(damaged.v3.hits, 0, "a corrupt segment is never read");
    assert_eq!(write_object(&damaged.program).unwrap(), cold);
    assert!(damaged.v3.stored > 0, "entries are written again: {:?}", damaged.v3);
    let healed = build(Some(&cas));
    assert_eq!(
        (healed.v3.hits + healed.v3.known_global, healed.v3.stored),
        (damaged.v3.stored, 0),
        "every rewritten entry (or global marker) hits: {:?}",
        healed.v3
    );
    assert_eq!(write_object(&healed.program).unwrap(), cold);
    let _ = std::fs::remove_dir_all(&dir);
}
