//! The Computer Language Benchmarks Game (CLBG): all 10 official Erlang programs, compiled
//! unmodified by beamc into standalone native executables and checked byte-for-byte against
//! OTP 29.1.2 `erl` (whose output for these sizes is also the official CLBG reference output).
//!
//! Fixtures (`tests/clbg_fixtures/`, provenance in its `README.md`):
//! - `<task>.erl` — verbatim upstream source; `<task>.beam` — OTP 29.1.2 `erlc +deterministic`.
//! - `go/<task>/main.go` — the matching official Go program (benchmark mode only).
//! - `otp29/*.beam` — OTP 29.1.2's own `stdlib`/`kernel` modules (`lists`, `io_lib`, `io`,
//!   `file`, ...), unchanged: output and input go through OTP's real `io` / `file` to
//!   beamrt's group leader (`user`, `beamrt::stdio`), `open_port({fd, 0, 1}, _)` ports and
//!   `re`, exactly as under `erl`.
//! - `shim/rpc.erl` — NOT upstream, binarytrees only: `rpc:pmap/3` needs the kernel
//!   application's `rex` server / `erpc` (G6), which a standalone executable does not start.
//! - `expected/<task>.out` — `erl -noshell -run <task> main <N>` stdout (OTP 29.1.2).
//!
//! All 10 run; see `docs/CLBG_BENCHMARKS.md`. Benchmark mode (beamc vs official CLBG Go vs
//! OTP 29 BeamAsm):
//!
//! ```sh
//! BEAMC_CLBG_BENCH=1 cargo test --release -p beamc-driver --test clbg_tests -- --nocapture
//! ```

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use common::TempDir;

use beamc_core::encode::CompiledProgram;
use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};

/// The 10 CLBG tasks: `(task, correctness N, benchmark N)`. Tasks with correctness N = "0"
/// read a FASTA file on stdin: `<task>-input.txt` (the official CLBG test input) for
/// correctness, and the official Go fasta program's output for `fasta <benchmark N>` in
/// benchmark mode (their own argument is then "0", as on the CLBG site).
const TASKS: &[(&str, &str, &str)] = &[
    ("binarytrees", "10", "18"),
    ("fannkuchredux", "7", "10"),
    ("fasta", "1000", "2500000"),
    ("knucleotide", "0", "250000"),
    ("mandelbrot", "200", "2000"),
    ("nbody", "1000", "200000"),
    ("pidigits", "30", "5000"),
    ("regexredux", "0", "250000"),
    ("revcomp", "0", "50000"),
    ("spectralnorm", "100", "1000"),
];

/// Tasks that read stdin through OTP's `io` / `file` (they need erl's `standard_io` server).
const IO_STDIN: &[&str] = &["knucleotide", "revcomp"];

/// Tasks whose beamc executable runs the correctness input but must not be benchmarked yet.
/// (Empty since PR #16 made variable-size `bs_skip` O(1): knucleotide runs at bench size.)
const BENCH_SKIP_BEAMC: &[(&str, &str)] = &[];

/// OTP 29.1.2 modules every closed world gets: `io` (`otp29/io_real.beam`, OTP's own
/// `io.beam`) -> group leader, and `io_lib:format/2` (run by the `user` server).
const OTP_MODULES: &[&str] = &["lists", "io_lib", "io_lib_format", "io_real"];
/// What `~p` additionally reaches (`io_lib_pretty:print/2` -> `epp:default_encoding/0`).
const OTP_PRETTY: &[&str] = &["io_lib_pretty", "epp"];
/// Tasks that format with `~p` (regexredux only on its bad-input path).
const USES_PRETTY: &[&str] = &["fannkuchredux", "regexredux"];
/// Tasks that read stdin with `file:read(standard_io, N)` (OTP's `file`, `file_real.beam`).
const USES_FILE: &[&str] = &["revcomp"];
/// Tasks calling `rpc:pmap/3` (G6: the `rpc` shim, see the module docs).
const USES_RPC: &[&str] = &["binarytrees"];

fn fixture(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/clbg_fixtures")
        .join(rel)
}

/// The `libbeamrt.a` cargo built for this test run (`beamrt-static` is a dev-dependency), or
/// `$BEAMRT_LIB` (same lookup as `e2e_beamrt_tests.rs`).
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

/// The closed world of `tasks`: their unmodified `.beam` files and the OTP 29.1.2 modules
/// they reach (only `rpc` is a shim, for binarytrees).
fn world(tasks: &[&str]) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = tasks
        .iter()
        .map(|t| fixture(&format!("{t}.beam")))
        .collect();
    let uses = |set: &[&str]| tasks.iter().any(|t| set.contains(t));
    let mut otp: Vec<&str> = OTP_MODULES.to_vec();
    if uses(USES_PRETTY) {
        otp.extend(OTP_PRETTY);
    }
    if uses(USES_FILE) {
        otp.push("file_real");
    }
    v.extend(otp.iter().map(|m| fixture(&format!("otp29/{m}.beam"))));
    if uses(USES_RPC) {
        v.push(fixture("shim/rpc.beam"));
    }
    v
}

fn compile(beams: &[PathBuf], use_oracle: bool) -> CompiledProgram {
    let raw: Vec<Vec<u8>> = beams.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    compile_beams(&slices, host_target(), use_oracle)
        .unwrap_or_else(|e| panic!("compile: [{}] {}", e.stage, e.message))
}

/// Links `prog` with `task:main/1` (argv as a list of strings, like `erl -run task main N`)
/// as the init process entry.
fn link_entry(prog: &CompiledProgram, task: &str, exe: &Path) {
    let mut p = prog.clone();
    let x = entry_xentry_symbol(&p, task, "main", 1).unwrap();
    append_entry_glue(&mut p, &x, 1).unwrap();
    let obj = exe.with_extension("o");
    std::fs::write(&obj, write_object(&p).unwrap()).unwrap();
    link_executable(
        host_target(),
        obj.clone(),
        libbeamrt().to_path_buf(),
        exe.to_path_buf(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {task}: {e}"));
    let _ = std::fs::remove_file(&obj);
}

struct Run {
    stdout: Vec<u8>,
    stderr: String,
    ok: bool,
    wall: Duration,
}

fn run(mut cmd: Command, stdin: Option<&Path>) -> Run {
    cmd.stdin(match stdin {
        Some(p) => Stdio::from(std::fs::File::open(p).unwrap()),
        None => Stdio::null(),
    });
    let t = Instant::now();
    let out = cmd.output().unwrap();
    let wall = t.elapsed();
    Run {
        stdout: out.stdout,
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        ok: out.status.success(),
        wall,
    }
}

fn correctness_input(task: &str) -> Option<PathBuf> {
    let p = fixture(&format!("{task}-input.txt"));
    p.exists().then_some(p)
}

fn correctness_n(task: &str) -> &'static str {
    TASKS.iter().find(|t| t.0 == task).unwrap().1
}

/// The tasks that run today: all 10.
const RUNNING: &[&str] = &[
    "binarytrees",
    "fannkuchredux",
    "fasta",
    "knucleotide",
    "mandelbrot",
    "nbody",
    "pidigits",
    "regexredux",
    "revcomp",
    "spectralnorm",
];

fn check_task(task: &str, prog: &CompiledProgram) {
    let dir = TempDir::new(&format!("clbg-{task}"));
    let exe = dir.join(task);
    link_entry(prog, task, &exe);
    let mut cmd = Command::new(&exe);
    cmd.arg(correctness_n(task));
    let r = run(cmd, correctness_input(task).as_deref());
    let expected = std::fs::read(fixture(&format!("expected/{task}.out"))).unwrap();
    assert!(r.ok, "{task} failed\nstderr: {}", r.stderr);
    assert!(
        r.stdout == expected,
        "{task}: stdout differs from OTP 29.1.2 erl\n--- got ---\n{}\n--- expected ---\n{}\nstderr: {}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&expected),
        r.stderr
    );
}

/// Compiles `task` with the oracle in its own closed world, runs it on the correctness input
/// and asserts byte-for-byte stdout parity with OTP 29.1.2 `erl`.
fn check_running(task: &str) {
    assert!(RUNNING.contains(&task));
    check_task(task, &compile(&world(&[task]), true));
}

#[test]
fn clbg_binarytrees() {
    check_running("binarytrees");
}

#[test]
fn clbg_fannkuchredux() {
    check_running("fannkuchredux");
}

#[test]
fn clbg_fasta() {
    check_running("fasta");
}

#[test]
fn clbg_knucleotide() {
    check_running("knucleotide");
}

#[test]
fn clbg_mandelbrot() {
    check_running("mandelbrot");
}

#[test]
fn clbg_nbody() {
    check_running("nbody");
}

#[test]
fn clbg_pidigits() {
    check_running("pidigits");
}

#[test]
fn clbg_regexredux() {
    check_running("regexredux");
}

#[test]
fn clbg_revcomp() {
    check_running("revcomp");
}

#[test]
fn clbg_spectralnorm() {
    check_running("spectralnorm");
}

/// mandelbrot with 200-byte rows: `lists:reverse/2` traps (its continuation lives in
/// `Process::trap`) while the young heap is exhausted, i.e. exactly where `beamrt_apply_mfa`
/// is re-entered with a collection wanted. A collection there would move the list under the
/// saved continuation (Track 9C regression: truncated output or a crash, every run). Every
/// row must come out, every run, identically.
#[test]
fn clbg_mandelbrot_trapping_bifs_under_gc_pressure() {
    let prog = compile(&world(&["mandelbrot"]), true);
    let dir = TempDir::new("clbg-mandelbrot-trap");
    let exe = dir.join("mandelbrot_trap");
    link_entry(&prog, "mandelbrot", &exe);
    let n = 1600;
    let mut first: Option<Vec<u8>> = None;
    for _ in 0..3 {
        let mut cmd = Command::new(&exe);
        cmd.arg(n.to_string());
        let r = run(cmd, None);
        assert!(r.ok, "mandelbrot {n} failed\nstderr: {}", r.stderr);
        let header = format!("P4\n{n} {n}\n");
        assert_eq!(r.stdout.len(), header.len() + n * n / 8, "stderr: {}", r.stderr);
        assert!(r.stdout.starts_with(header.as_bytes()));
        match &first {
            Some(f) => assert!(*f == r.stdout, "runs differ"),
            None => first = Some(r.stdout),
        }
    }
}

/// Runtime semantics the CLBG programs rely on, on a small probe module
/// (`clbg_fixtures/probe/rt_probe.erl`, not upstream) in the same unmodified-OTP closed
/// world, each mode checked against OTP 29.1.2 `erl` stdout (`probe/<mode>.out`):
/// - `late` / `chain` (G5): the executable outlives `main/1` while other processes work;
/// - `stuck`: a process blocked forever in `receive` does not hang the executable
///   (`erl -noshell` would wait for ever; beamc exits 0 once nothing can wake it);
/// - `undef` (P3): the first stacktrace frame is the missing `{M, F, Args, []}`;
/// - `st`: a BIF error's stacktrace, caught directly and after `erlang:raise/3`, is a list
///   of 4-tuples including the catching function (Track 9C: symbolized lazily);
/// - `gl` (G1): `group_leader/0` is `user` and inherited; `io:put_chars/fwrite/setopts/
///   get_line/get_chars` through OTP's real `io` on stdin/stdout.
#[test]
fn clbg_runtime_probe() {
    let mut beams = vec![fixture("probe/rt_probe.beam")];
    beams.extend(
        OTP_MODULES
            .iter()
            .chain(OTP_PRETTY)
            .map(|m| fixture(&format!("otp29/{m}.beam"))),
    );
    let prog = compile(&beams, true);
    let dir = TempDir::new("clbg-rt-probe");
    let exe = dir.join("rt_probe");
    link_entry(&prog, "rt_probe", &exe);
    for mode in ["late", "chain", "stuck", "undef", "st", "gl"] {
        let input = (mode == "gl").then(|| fixture("probe/gl-input.txt"));
        let mut child = Command::new(&exe)
            .arg(mode)
            .stdin(match &input {
                Some(p) => Stdio::from(std::fs::File::open(p).unwrap()),
                None => Stdio::null(),
            })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let t = Instant::now();
        let status = loop {
            if let Some(s) = child.try_wait().unwrap() {
                break s;
            }
            if t.elapsed() > Duration::from_secs(20) {
                let _ = child.kill();
                panic!("rt_probe {mode}: still running after 20 s (hang)");
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        let out = child.wait_with_output().unwrap();
        let expected = std::fs::read(fixture(&format!("probe/{mode}.out"))).unwrap();
        assert!(
            status.success() && out.stdout == expected,
            "rt_probe {mode}: {status}\n--- got ---\n{}\n--- expected ---\n{}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&expected),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

// ---------------------------------------------------------------------------------------
// Benchmark mode: BEAMC_CLBG_BENCH=1 (release build recommended).
// ---------------------------------------------------------------------------------------

const BENCH_RUNS: usize = 5;

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn erl_bin() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("BEAMC_CLBG_ERL") {
        return Some(PathBuf::from(p));
    }
    let shelf =
        std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache/shelf/otp-29.1.2/bin/erl"));
    if let Some(p) = shelf.filter(|p| p.exists()) {
        return Some(p);
    }
    Command::new("erl")
        .args(["-noshell", "-eval", "halt()."])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|_| PathBuf::from("erl"))
}

fn go_build(task: &str, dir: &Path) -> Option<PathBuf> {
    let exe = dir.join(format!("{task}-go"));
    let out = Command::new(std::env::var("BEAMC_CLBG_GO").unwrap_or_else(|_| "go".into()))
        .args(["build", "-o"])
        .arg(&exe)
        .arg(fixture(&format!("go/{task}/main.go")))
        .env("GO111MODULE", "off")
        .output()
        .ok()?;
    if !out.status.success() {
        eprintln!("go build {task}: {}", String::from_utf8_lossy(&out.stderr));
        return None;
    }
    Some(exe)
}

struct Bench {
    median: Duration,
    stdout: Vec<u8>,
}

fn bench(mk: &dyn Fn() -> Command, stdin: Option<&Path>) -> Result<Bench, String> {
    let mut times = Vec::new();
    let mut stdout = Vec::new();
    for _ in 0..BENCH_RUNS {
        let r = run(mk(), stdin);
        if !r.ok {
            return Err(r.stderr.lines().next().unwrap_or("failed").to_string());
        }
        times.push(r.wall);
        stdout = r.stdout;
    }
    Ok(Bench {
        median: median(times),
        stdout,
    })
}

fn ms(d: Duration) -> String {
    format!("{:.1}", d.as_secs_f64() * 1e3)
}

#[test]
fn clbg_bench() {
    if std::env::var_os("BEAMC_CLBG_BENCH").is_none() {
        eprintln!("clbg_bench: set BEAMC_CLBG_BENCH=1 to run the CLBG benchmarks");
        return;
    }
    let dir = TempDir::new("clbg-bench");
    let erl = erl_bin();
    if erl.is_none() {
        eprintln!("clbg_bench: no OTP `erl` (set BEAMC_CLBG_ERL): BeamAsm column skipped");
    }
    // BeamAsm needs the `.beam` files on its code path.
    let beam_dir = fixture("");

    // Stdin inputs: the official Go fasta program's output at the benchmark sizes.
    let fasta_go = go_build("fasta", &dir).expect("go build fasta (needed for the inputs)");
    let input_for = |n: &str| {
        let input = dir.join(format!("fasta-{n}.txt"));
        if !input.exists() {
            let out = Command::new(&fasta_go).arg(n).output().unwrap();
            assert!(out.status.success());
            std::fs::write(&input, out.stdout).unwrap();
        }
        input
    };
    let only = std::env::var("BEAMC_CLBG_ONLY").ok();

    // Erlang startup baseline (included in every BeamAsm number, as on the CLBG site).
    if let Some(erl) = &erl {
        let b = bench(
            &|| {
                let mut c = Command::new(erl);
                c.args(["-noshell", "-eval", "halt()."]);
                c
            },
            None,
        )
        .unwrap();
        println!(
            "erl startup (`erl -noshell -eval 'halt().'`): {} ms",
            ms(b.median)
        );
    }

    println!(
        "| task | N | beamc compile (ms) | beamc (ms) | Go (ms) | BeamAsm (ms) | beamc/Go | beamc/BeamAsm | stdout |"
    );
    println!("|---|---|---|---|---|---|---|---|---|");
    for (task, check_n, n) in TASKS {
        if only
            .as_deref()
            .is_some_and(|o| !o.split(',').any(|t| t == *task))
        {
            continue;
        }
        let input = (*check_n == "0").then(|| input_for(n));
        let stdin = input.as_deref();
        let arg = if stdin.is_some() { "0" } else { n };
        // Each task in its own closed world, compiled with the oracle (release pipeline).
        let skip = BENCH_SKIP_BEAMC.iter().find(|s| s.0 == *task);
        if let Some((_, why)) = skip {
            println!("<!-- {task}: beamc not benchmarked: {why} -->");
        }
        let running = RUNNING.contains(task) && skip.is_none();
        let (beamc, compile_ms) = if running {
            let t = Instant::now();
            let prog = compile(&world(&[task]), true);
            let exe = dir.join(task);
            link_entry(&prog, task, &exe);
            let c = t.elapsed();
            let r = bench(
                &|| {
                    let mut c = Command::new(&exe);
                    c.arg(arg);
                    c
                },
                stdin,
            );
            (Some(r), Some(c))
        } else {
            (None, None)
        };
        let go = go_build(task, &dir).map(|g| {
            bench(
                &|| {
                    let mut c = Command::new(&g);
                    c.arg(arg);
                    c
                },
                stdin,
            )
        });
        let beamasm = erl.as_ref().map(|erl| {
            bench(
                &|| {
                    let mut c = Command::new(erl);
                    c.arg("-noshell");
                    // Programs that read stdin through a `{fd,0,1}` port, or not at all, run
                    // with `-noinput`: otherwise the shell's `prim_tty` owns fd 0 and erl
                    // prints a "stealing control of fd=0" error report to stdout.
                    if !IO_STDIN.contains(task) {
                        c.arg("-noinput");
                    }
                    c.arg("-pa")
                        .arg(&beam_dir)
                        .args(["-run", task, "main", arg]);
                    c
                },
                stdin,
            )
        });
        let cell = |r: &Option<Result<Bench, String>>| match r {
            Some(Ok(b)) => ms(b.median),
            Some(Err(e)) => format!("error: {e}"),
            None => "-".into(),
        };
        let beamc_cell = match (&beamc, skip) {
            (None, Some(_)) => "skipped (gap)".to_string(),
            (None, None) => "gap".to_string(),
            (r, _) => cell(r),
        };
        let ratio =
            |a: &Option<Result<Bench, String>>, b: &Option<Result<Bench, String>>| match (a, b) {
                (Some(Ok(a)), Some(Ok(b))) => {
                    format!("{:.2}x", a.median.as_secs_f64() / b.median.as_secs_f64())
                }
                _ => "-".into(),
            };
        let parity = match (&beamc, &beamasm, &go) {
            (Some(Ok(b)), Some(Ok(e)), _) if b.stdout == e.stdout => "beamc == erl".to_string(),
            (Some(Ok(_)), Some(Ok(_)), _) => "beamc != erl (MISMATCH)".to_string(),
            (_, Some(Ok(e)), Some(Ok(g))) if e.stdout == g.stdout => "Go == erl".to_string(),
            _ => "-".to_string(),
        };
        println!(
            "| {task} | {n} | {} | {} | {} | {} | {} | {} | {parity} |",
            compile_ms.map(ms).unwrap_or_else(|| "-".into()),
            beamc_cell,
            cell(&go),
            cell(&beamasm),
            ratio(&beamc, &go),
            ratio(&beamc, &beamasm),
        );
        if let (Some(Ok(b)), Some(Ok(e))) = (&beamc, &beamasm) {
            assert!(
                b.stdout == e.stdout,
                "{task}: beamc stdout differs from erl"
            );
        }
    }
}
