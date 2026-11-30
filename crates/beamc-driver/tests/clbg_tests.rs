//! The Computer Language Benchmarks Game (CLBG): all 10 official Erlang programs, compiled
//! unmodified by beamc into standalone native executables and checked byte-for-byte against
//! OTP 29.1.2 `erl` (whose output for these sizes is also the official CLBG reference output).
//!
//! Fixtures (`tests/clbg_fixtures/`, provenance in its `README.md`):
//! - `<task>.erl` — verbatim upstream source; `<task>.beam` — OTP 29.1.2 `erlc +deterministic`.
//! - `go/<task>/main.go` — the matching official Go program (benchmark mode only).
//! - `otp29/*.beam` — OTP 29.1.2's own `stdlib` modules (`lists`, `io_lib`, ...), unchanged.
//! - `shim/*.erl` — NOT upstream: beamrt has no group leader / `standard_io` server yet, so
//!   the `io`, `file` and `rpc` modules of the closed world are small shims (formatting still
//!   goes through OTP's real `io_lib`). The benchmark `.beam` files are untouched.
//! - `expected/<task>.out` — `erl -noshell -run <task> main <N>` stdout (OTP 29.1.2).
//!
//! Programs that cannot run yet are `#[ignore = "gap: ..."]` with the exact missing piece; see
//! `docs/CLBG_BENCHMARKS.md`. Benchmark mode (beamc vs official CLBG Go vs OTP 29 BeamAsm):
//!
//! ```sh
//! BEAMC_CLBG_BENCH=1 cargo test --release -p beamc-driver --test clbg_tests -- --nocapture
//! ```

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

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
const BENCH_SKIP_BEAMC: &[(&str, &str)] = &[(
    "knucleotide",
    "gap: variable-size binary match `<<_:Dec/binary, Key:Len/binary, _/binary>>` is O(Dec) \
     time and heap per match; > 1.5 GB RSS at a 100 KB input, glibc heap-corruption abort at 1 MB",
)];

/// OTP 29.1.2 `stdlib` modules every closed world gets (`io:format/2` -> `io_lib:format/2`).
const OTP_MODULES: &[&str] = &["lists", "io_lib", "io_lib_format"];
/// What `~p` additionally reaches (`io_lib_pretty:print/2` -> `epp:default_encoding/0`).
const OTP_PRETTY: &[&str] = &["io_lib_pretty", "epp"];
/// Tasks that format with `~p`.
const USES_PRETTY: &[&str] = &["fannkuchredux"];
const SHIM_MODULES: &[&str] = &["io", "file", "rpc", "clbg_stdin"];

fn fixture(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/clbg_fixtures")
        .join(rel)
}

fn out_dir() -> PathBuf {
    let d = std::env::temp_dir().join(format!("beamc-clbg-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// The `libbeamrt.a` cargo built for this test run (`beamrt` is a dev-dependency), or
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

/// How the closed world around the unmodified benchmark `.beam` provides `io` / `file` / `rpc`.
#[derive(Clone, Copy, PartialEq)]
enum Io {
    /// `shim/*.beam` (see the module docs).
    Shim,
    /// OTP 29.1.2's real `io` module and no shims at all: the fully unmodified closed world.
    RealOtp,
}

fn world(tasks: &[&str], io: Io) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = tasks
        .iter()
        .map(|t| fixture(&format!("{t}.beam")))
        .collect();
    let pretty = io == Io::RealOtp || tasks.iter().any(|t| USES_PRETTY.contains(t));
    let otp = OTP_MODULES
        .iter()
        .chain(if pretty { OTP_PRETTY } else { &[] });
    v.extend(otp.map(|m| fixture(&format!("otp29/{m}.beam"))));
    match io {
        Io::Shim => v.extend(
            SHIM_MODULES
                .iter()
                .map(|m| fixture(&format!("shim/{m}.beam"))),
        ),
        Io::RealOtp => v.push(fixture("otp29/io_real.beam")),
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
        obj,
        libbeamrt().to_path_buf(),
        exe.to_path_buf(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {task}: {e}"));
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

/// The tasks that run today.
const RUNNING: &[&str] = &[
    "binarytrees",
    "fannkuchredux",
    "knucleotide",
    "nbody",
    "revcomp",
    "spectralnorm",
];

fn check_task(task: &str, prog: &CompiledProgram) {
    let exe = out_dir().join(task);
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
fn check_alone(task: &str, io: Io) {
    check_task(task, &compile(&world(&[task], io), true));
}

fn check_running(task: &str) {
    assert!(RUNNING.contains(&task));
    check_alone(task, Io::Shim);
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
#[ignore = "gap: open_port({fd,0,1}, [out,binary]) -> badarg (beamrt port.rs only has spawn/spawn_executable)"]
fn clbg_fasta() {
    check_alone("fasta", Io::Shim);
}

#[test]
#[cfg_attr(
    not(target_os = "linux"),
    ignore = "the clbg_stdin shim reads /proc/<pid>/fd/0 (Linux)"
)]
fn clbg_knucleotide() {
    check_running("knucleotide");
}

#[test]
#[ignore = "gap: open_port({fd,0,1}, [out]) -> badarg in the printer process; and the program exits 0 when main/1 returns although OTP keeps running until the chain's halt(0)"]
fn clbg_mandelbrot() {
    check_alone("mandelbrot", Io::Shim);
}

#[test]
fn clbg_nbody() {
    check_running("nbody");
}

#[test]
#[ignore = "gap: open_port({fd,0,1}, [out]) -> badarg (beamrt port.rs only has spawn/spawn_executable)"]
fn clbg_pidigits() {
    check_alone("pidigits", Io::Shim);
}

#[test]
#[ignore = "gap: open_port({fd,0,1}, [in,binary,{line,256}]) -> badarg; then re:compile/2, re:run/3, re:replace/4 (no `re` BIFs in beamrt)"]
fn clbg_regexredux() {
    check_alone("regexredux", Io::Shim);
}

#[test]
#[cfg_attr(
    not(target_os = "linux"),
    ignore = "the clbg_stdin shim reads /proc/<pid>/fd/0 (Linux)"
)]
fn clbg_revcomp() {
    check_running("revcomp");
}

#[test]
fn clbg_spectralnorm() {
    check_running("spectralnorm");
}

/// The fully unmodified closed world: OTP's real `io` (no shims). Tracks the root I/O gap.
#[test]
#[ignore = "gap: erlang:group_leader/0 (io:default_output/0 -> undef) and no standard_io server (OTP `user`) in beamrt; also rpc:pmap/3 (kernel `rex`/`erpc`) and file:read(standard_io, N)"]
fn clbg_all_with_real_otp_io() {
    for (task, _, _) in TASKS {
        check_alone(task, Io::RealOtp);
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
    let dir = out_dir().join("bench");
    std::fs::create_dir_all(&dir).unwrap();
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
            let prog = compile(&world(&[task], Io::Shim), true);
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
