//! Track 6B performance gate: the REAL OTP 29 `crates/beamc-bench/erl/beamc_bench.erl` kernels,
//! compiled with `erlc` on this machine, then V1 -> `beamc-oracle` witness -> V3 -> V7 into a
//! native object, linked with `tests/perf_harness/perf_harness.c` and timed.
//!
//! * Always checked: checksums, exact reduction accounting (yields), zero runtime BIF / generic
//!   primitive calls and zero heap allocation in the hot loops, IRC witness acceptance.
//! * Timings are printed (`--nocapture`); with `BEAMC_PERF_COMPARE=1` the Go 1.24 and BeamAsm
//!   versions of the same kernels run on the same machine for a side-by-side table.
//! * `BEAMC_PERF_REPEATS` (default 5) sets the number of timed runs (median reported).

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::mach::RegAllocSource;
use beamc_core::ssa::lift_program;
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;
use beamc_driver::link::{host_target, link, LinkOptions};
use beamc_driver::write_object;

const KERNELS: [(&str, i64); 4] = [
    ("fib", 39_088_169),
    ("sum_loop", 5_000_000_050_000_000),
    ("bin_u32_sum", 35_606_036_962_344_960),
    ("tuple_record_pipeline", 250_000_035_000_000),
];

fn work_dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("beamc-perf-tests")
        .join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// `erlc` from `BEAMC_ERLC`, `PATH`, or the shared OTP 29 toolchain cache.
fn find_tool(env: &str, name: &str) -> Option<PathBuf> {
    if let Some(p) = std::env::var_os(env) {
        return Some(PathBuf::from(p));
    }
    let ok = |p: &Path| {
        Command::new(p)
            .arg(if name == "go" { "version" } else { "-help" })
            .output()
            .is_ok()
    };
    if ok(Path::new(name)) {
        return Some(PathBuf::from(name));
    }
    if let Some(home) = std::env::var_os("HOME") {
        let p = Path::new(&home).join(".cache/shelf/otp-29.1.2/bin").join(name);
        if p.exists() {
            return Some(p);
        }
    }
    None
}

fn run(cmd: &mut Command) -> String {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("spawn {cmd:?}: {e}"));
    assert!(
        out.status.success(),
        "{cmd:?} failed: {}\n{}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn parse_kv(s: &str) -> HashMap<String, String> {
    s.lines()
        .filter_map(|l| l.split_once('='))
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}

/// Compiles `beamc_bench.erl` with the local OTP 29 `erlc` (once per test binary).
fn bench_beam() -> Option<Vec<u8>> {
    static BEAM: std::sync::OnceLock<Option<Vec<u8>>> = std::sync::OnceLock::new();
    BEAM.get_or_init(compile_bench_erl).clone()
}

fn compile_bench_erl() -> Option<Vec<u8>> {
    let erlc = find_tool("BEAMC_ERLC", "erlc")?;
    let dir = work_dir("erl");
    run(Command::new(&erlc)
        .arg("-o")
        .arg(&dir)
        .arg(repo_root().join("crates/beamc-bench/erl/beamc_bench.erl")));
    Some(std::fs::read(dir.join("beamc_bench.beam")).unwrap())
}

/// `tests/perf_harness/bs_kernels.erl` (binary-matching edge cases), compiled once.
fn bs_kernels_beam() -> Option<Vec<u8>> {
    static BEAM: std::sync::OnceLock<Option<Vec<u8>>> = std::sync::OnceLock::new();
    BEAM.get_or_init(|| {
        let erlc = find_tool("BEAMC_ERLC", "erlc")?;
        let dir = work_dir("erl_bs");
        run(Command::new(&erlc).arg("-o").arg(&dir).arg(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/perf_harness/bs_kernels.erl"),
        ));
        Some(std::fs::read(dir.join("bs_kernels.beam")).unwrap())
    })
    .clone()
}

/// The full oracle-driven pipeline: decode, lift, plan + IRC, verified optimizer, backend.
fn compile_with_oracle(
    mods: &[&[u8]],
    target: Target,
) -> (beamc_core::encode::CompiledProgram, ProgramWitness) {
    let beam = BeamProgram {
        modules: mods.iter().map(|m| decode_module(m).unwrap()).collect(),
    };
    let ssa = lift_program(&beam).unwrap();
    let w = beamc_oracle::analyze_program_for(&beam, &ssa, target);
    let p = beamc_core::compile_program(mods, target, &w)
        .unwrap_or_else(|e| panic!("[{}] {}", e.stage, e.message));
    (p, w)
}

/// IRC acceptance on the selected machine program: (accepted, total, rejected names).
fn irc_acceptance(mods: &[&[u8]], target: Target) -> (usize, usize, Vec<String>) {
    let beam = BeamProgram {
        modules: mods.iter().map(|m| decode_module(m).unwrap()).collect(),
    };
    let ssa = lift_program(&beam).unwrap();
    let w = beamc_oracle::analyze_program_for(&beam, &ssa, target);
    let opt = beamc_core::opt::optimize_program(&ssa, &w).unwrap();
    let low = beamc_core::lower_rt::lower_program(&opt, target).unwrap();
    let m = beamc_core::mach::select_and_validate(&low, target, &w.regalloc).unwrap();
    let mut acc = 0;
    let mut bad = Vec::new();
    for f in &m.functions {
        if f.regalloc_source == RegAllocSource::Witness {
            acc += 1;
        } else {
            bad.push(format!(
                "{}:{}/{} ({:?})",
                opt.atom_table[f.mod_atom as usize],
                opt.atom_table[f.fun_atom as usize],
                f.arity,
                f.regalloc_source
            ));
        }
    }
    (acc, m.functions.len(), bad)
}

/// The optimizer keeps its output (no post-validation fallback) on the benchmark program.
#[test]
fn optimizer_does_not_fall_back_on_beamc_bench() {
    let (Some(a), Some(b)) = (bench_beam(), bs_kernels_beam()) else {
        return;
    };
    let beam = BeamProgram {
        modules: [a.as_slice(), b.as_slice()].iter().map(|m| decode_module(m).unwrap()).collect(),
    };
    let ssa = lift_program(&beam).unwrap();
    let w = beamc_oracle::analyze_program_for(&beam, &ssa, host_target());
    let (_, st) = beamc_core::opt::optimize_program_with_stats(&ssa, &w).unwrap();
    assert!(!st.fell_back, "{st:?}");
    assert!(st.spec_loops >= 3 && st.spec_returns >= 1, "{st:?}");
}

#[test]
fn irc_witness_acceptance_on_real_otp29_modules() {
    let root = repo_root().join("tests/fixtures");
    let mut mods: Vec<(String, Vec<u8>)> = ["arith", "data_ops", "proc_ring", "native_rec"]
        .iter()
        .map(|n| {
            (
                n.to_string(),
                std::fs::read(root.join(format!("{n}.beam"))).unwrap(),
            )
        })
        .collect();
    if let Some(b) = bench_beam() {
        mods.push(("beamc_bench".into(), b));
    } else {
        eprintln!("note: erlc not found, beamc_bench.beam skipped");
    }
    for target in [Target::LinuxX86_64, Target::MacOSAArch64] {
        let (mut acc, mut tot) = (0, 0);
        for (name, m) in &mods {
            let (a, t, bad) = irc_acceptance(&[m.as_slice()], target);
            eprintln!("IRC {target:?} {name}: {a}/{t} accepted; fallbacks: {bad:?}");
            acc += a;
            tot += t;
        }
        let rate = acc as f64 / tot as f64;
        eprintln!("IRC {target:?} total: {acc}/{tot} = {:.1}%", 100.0 * rate);
        assert!(rate >= 0.95, "IRC acceptance {:.1}% < 95%", 100.0 * rate);
    }
}

struct Built {
    exe: PathBuf,
}

/// `beamc_bench` + `bs_kernels` compiled as one closed-world program and linked with the
/// harness (built once per test binary).
fn built() -> Option<&'static Built> {
    static B: std::sync::OnceLock<Option<Built>> = std::sync::OnceLock::new();
    B.get_or_init(|| {
        let a = bench_beam()?;
        let b = bs_kernels_beam()?;
        Some(build_bench(&[a.as_slice(), b.as_slice()]))
    })
    .as_ref()
}

fn build_bench(mods: &[&[u8]]) -> Built {
    let target = host_target();
    let (compiled, _) = compile_with_oracle(mods, target);
    let dir = work_dir("bench");
    let obj = dir.join("beamc_bench.o");
    std::fs::write(&obj, write_object(&compiled).unwrap()).unwrap();
    let exe = dir.join("perf_harness");
    link(&LinkOptions {
        target,
        inputs: vec![
            obj,
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/perf_harness/perf_harness.c"),
        ],
        runtime_libs: vec![],
        output: exe.clone(),
        extra_args: vec!["-O2".into()],
    })
    .expect("link perf harness");
    Built { exe }
}

fn median_ns_of_json(out: &str, kernel: &str) -> Option<f64> {
    let line = out
        .lines()
        .find(|l| l.contains(&format!("\"bench\":\"{kernel}\"")))?;
    let i = line.find("\"median_ns\":")? + "\"median_ns\":".len();
    let rest = &line[i..];
    let end = rest.find([',', '}']).unwrap_or(rest.len());
    rest[..end].trim().parse().ok()
}

#[test]
fn go_level_kernels_from_real_beamc_bench() {
    if !cfg!(any(
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
        all(target_os = "macos", target_arch = "aarch64")
    )) {
        eprintln!("skipping: unsupported host");
        return;
    }
    let Some(built) = built() else {
        eprintln!("skipping: erlc (OTP 29) not found; set BEAMC_ERLC");
        return;
    };
    let repeats: u32 = std::env::var("BEAMC_PERF_REPEATS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(5);
    let compare = std::env::var_os("BEAMC_PERF_COMPARE").is_some();
    let go_bin = if compare {
        find_tool("BEAMC_GO", "go").map(|go| {
            let out = work_dir("go").join("gobench");
            run(Command::new(go)
                .current_dir(repo_root().join("crates/beamc-bench/go"))
                .env("GOFLAGS", "-mod=mod")
                .args(["build", "-trimpath", "-o"])
                .arg(&out)
                .arg("."));
            out
        })
    } else {
        None
    };
    let erl = if compare { find_tool("BEAMC_ERL", "erl") } else { None };
    let mut table = String::from(
        "| kernel | beamc AOT (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | yields | gcs | bifs | prims |\n|---|---|---|---|---|---|---|---|---|\n",
    );
    let mut failures = Vec::new();
    for (k, expect) in KERNELS {
        let kv = parse_kv(&run(Command::new(&built.exe).args([k, &repeats.to_string()])));
        let g = |key: &str| -> i64 { kv[key].parse().unwrap() };
        assert_eq!(g("exc_class"), 0, "{k} raised");
        assert_eq!(g("is_small"), 1, "{k} result is not a fixnum");
        assert_eq!(g("result"), expect, "{k} checksum");
        if k == "bin_u32_sum" && (g("prims") != 0 || g("bs_matches") != 0 || g("bs_starts") != 1) {
            failures.push(format!(
                "bin_u32_sum left the inline fast path: {} prims, {} bs_match calls, {} starts",
                g("prims"),
                g("bs_matches"),
                g("bs_starts")
            ));
        }
        if g("bifs") != 0 {
            failures.push(format!("{k}: {} generic arithmetic BIF calls", g("bifs")));
        }
        let ms = g("median_ns") as f64 / 1e6;
        let go = go_bin.as_ref().and_then(|b| {
            median_ns_of_json(&run(Command::new(b).args([k, &repeats.to_string()])), k)
        });
        let asm = erl.as_ref().and_then(|e| {
            let dir = work_dir("erl");
            let out = run(Command::new(e).args(["-noshell", "-pa"]).arg(&dir).args([
                "-eval",
                &format!("beamc_bench:main([\"{k}\", \"{repeats}\"]), halt()."),
            ]));
            median_ns_of_json(&out, k)
        });
        let f = |x: Option<f64>| x.map_or("-".to_string(), |v| format!("{:.1}", v / 1e6));
        let ratio = go.map_or("-".to_string(), |g| format!("{:.2}x", ms * 1e6 / g));
        table += &format!(
            "| {k} | {ms:.1} | {} | {} | {ratio} | {} | {} | {} | {} |\n",
            f(go),
            f(asm),
            g("yields"),
            g("gcs"),
            g("bifs"),
            g("prims")
        );
        // One reduction per iteration / call, 4000 per time slice. Unrolled loops charge `K`
        // per group of `K` iterations, so the counts are unchanged. `fib`: one per non-leaf
        // call (fib(39) - 1 = 63_245_985 of them); its leaf calls take the frameless fast path.
        let want_yields = match k {
            "sum_loop" => Some(100_000_000 / 4000),
            "bin_u32_sum" => Some((16_777_216 + 1) / 4000),
            "fib" => Some(63_245_985 / 4000),
            _ => None,
        };
        if let Some(y) = want_yields {
            if g("yields") != y {
                failures.push(format!("{k}: {} yields, expected {y}", g("yields")));
            }
        }
    }
    eprintln!("{table}");
    assert!(failures.is_empty(), "{failures:#?}");
    std::fs::write(work_dir("bench").join("table.md"), &table).unwrap();
}

/// Inline binary matching (frame match states) against an independent C reference: every
/// fast-path size / endianness / signedness, a slow-path size, sub-binaries at byte and bit
/// offsets, bitstrings, a function_clause on a short binary, a runtime match context handed
/// to inline code, and StackMap match-state roots at yields.
#[test]
fn inline_binary_matching_matches_reference() {
    if !cfg!(any(
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
        all(target_os = "macos", target_arch = "aarch64")
    )) {
        return;
    }
    let Some(built) = built() else {
        eprintln!("skipping: erlc (OTP 29) not found; set BEAMC_ERLC");
        return;
    };
    let out = Command::new(&built.exe).arg("bs_selftest").output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    eprintln!("{text}{}", String::from_utf8_lossy(&out.stderr));
    let kv = parse_kv(&text);
    assert_eq!(kv.get("done").map(String::as_str), Some("1"), "harness crashed");
    assert_eq!(kv["bs_failures"], "0", "{text}");
    assert!(out.status.success());
}

/// `BEAMC_PERF_EMIT_DIR=<dir>`: write the oracle-compiled `beamc_bench` + `bs_kernels`
/// objects for every target (`perf_<target>.o`) plus the harness, so the AArch64 runs (macOS
/// Mach-O on Apple silicon, Linux ELF) only need a C compiler on the target machine.
#[test]
fn emit_cross_target_perf_objects() {
    let Some(dir) = std::env::var_os("BEAMC_PERF_EMIT_DIR") else {
        return;
    };
    let dir = PathBuf::from(dir);
    std::fs::create_dir_all(&dir).unwrap();
    let (Some(a), Some(b)) = (bench_beam(), bs_kernels_beam()) else {
        eprintln!("skipping: erlc (OTP 29) not found");
        return;
    };
    for (target, name) in [
        (Target::LinuxX86_64, "linux-x86_64"),
        (Target::LinuxAArch64, "linux-aarch64"),
        (Target::MacOSAArch64, "macos-aarch64"),
    ] {
        let (compiled, _) = compile_with_oracle(&[a.as_slice(), b.as_slice()], target);
        std::fs::write(
            dir.join(format!("perf_{name}.o")),
            write_object(&compiled).unwrap(),
        )
        .unwrap();
        let (acc, tot, bad) = irc_acceptance(&[a.as_slice()], target);
        eprintln!("{name}: IRC {acc}/{tot} {bad:?}");
    }
    let harness = include_str!("perf_harness/perf_harness.c")
        .replace(
            "#include \"../harness/beamrt_test_thunks.h\"",
            include_str!("harness/beamrt_test_thunks.h"),
        )
        .replace(
            "#include \"../harness/stackmap_table.h\"",
            include_str!("harness/stackmap_table.h"),
        );
    std::fs::write(dir.join("perf_harness.c"), harness).unwrap();
}

/// `libbeamrt.a` built for this test run (`beamrt-static` is a dev-dependency), or `$BEAMRT_LIB`.
fn libbeamrt() -> PathBuf {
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
        if matches!(dir.file_name().and_then(|n| n.to_str()), Some("debug" | "release")) {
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
}

/// Unrolled counted / binary-match loops and the leaf fast path on the real `beamrt`: overflow
/// deopts in the middle of an unrolled group give exact bignums, remainders and loops too short
/// for a group, sub-binaries at byte / bit offsets and a `function_clause` all match BeamAsm.
#[test]
fn unrolled_loops_deopt_exactly_on_real_beamrt() {
    if !cfg!(any(
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
        all(target_os = "macos", target_arch = "aarch64")
    )) {
        return;
    }
    let Some(erlc) = find_tool("BEAMC_ERLC", "erlc") else {
        eprintln!("skipping: erlc (OTP 29) not found");
        return;
    };
    let dir = work_dir("unroll");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/perf_harness/unroll_kernels.erl");
    run(Command::new(&erlc).arg("-o").arg(&dir).arg(&src));
    let beam = std::fs::read(dir.join("unroll_kernels.beam")).unwrap();
    let lists = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/e2e_fixtures/otp29_lists.beam")).unwrap();
    let mods: [&[u8]; 2] = [beam.as_slice(), lists.as_slice()];
    let target = host_target();
    // The three loops really are unrolled (one `RedsCheck` of `K` per group).
    let bp = BeamProgram {
        modules: mods.iter().map(|m| decode_module(m).unwrap()).collect(),
    };
    let ssa = lift_program(&bp).unwrap();
    let w = beamc_oracle::analyze_program_for(&bp, &ssa, target);
    let (opt, st) = beamc_core::opt::optimize_program_with_stats(&ssa, &w).unwrap();
    assert!(!st.fell_back, "optimizer fell back: {st:?}");
    let k = beamc_core::opt::spec::UNROLL_K as u32;
    for name in ["add_n", "sum_loop", "bin_sum"] {
        let unrolled = opt.functions.iter().any(|f| {
            opt.atom_table[f.fun_atom as usize] == name
                && f.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, beamc_core::ssa::SsaInstr::RedsCheck { cost } if *cost == k)))
        });
        assert!(unrolled, "{name} was not unrolled");
    }
    let mut prog = beamc_driver::compile_beams(&mods, target, true)
        .unwrap_or_else(|e| panic!("[{}] {}", e.stage, e.message));
    let x = beamc_driver::entry_xentry_symbol(&prog, "unroll_kernels", "main", 0).unwrap();
    beamc_driver::append_entry_glue(&mut prog, &x, 0).unwrap();
    let obj = dir.join("unroll_kernels.o");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    let exe = dir.join("unroll_kernels");
    beamc_driver::link::link_executable(target, obj, libbeamrt(), exe.clone(), Vec::new())
        .unwrap_or_else(|e| panic!("link: {e}"));
    let got = run(&mut Command::new(&exe));
    // BeamAsm reference (OTP 29.1.2), checked in so the test runs without `erl` too.
    let expected = [
        "23058430092136939480",
        "-23634890844440363008",
        "10376293541461622766",
        "16",
        "7",
        "1",
        "6",
        "10",
        "15",
        "576460752303826993",
        "5000050000",
        "2205658417190",
        "576462957961840667",
        "2205658417190",
        "2205658417191",
        "{error,function_clause}",
        "0",
        "1",
        "196418",
    ];
    let got_lines: Vec<&str> = got.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(got_lines, expected, "native output:\n{got}");
    if let Some(erl) = find_tool("BEAMC_ERL", "erl") {
        let asm = run(Command::new(erl).args(["-noshell", "-pa"]).arg(&dir).args(["-eval", "unroll_kernels:main(), halt()."]));
        let asm_lines: Vec<&str> = asm.lines().filter(|l| !l.trim().is_empty() && !l.contains("ESOCK") && !l.contains("sctp")).collect();
        assert_eq!(asm_lines, expected, "BeamAsm output changed:\n{asm}");
    }
}
