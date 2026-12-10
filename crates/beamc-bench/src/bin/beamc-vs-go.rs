//! `beamc-vs-go`: head-to-head compile-speed benchmark of `beamc` and `go build` on the same
//! host (Track 7C).
//!
//! ```text
//! cargo run -p beamc-bench --release --bin beamc-vs-go -- \
//!     [--otp-lib DIR] [--steps 40,80,160,280] [--runs N] [--out DIR] \
//!     [--beamc PATH] [--beamrt-lib PATH] [--go PATH] [--erlc PATH]
//! ```
//!
//! Cases (each timed `--runs` times, best wall time reported, with user+sys CPU):
//!
//! 1. **single program**: `beamc_bench.erl` (+ `lists`, closed world) vs `go/main.go`.
//!    * `beamc` cold: `.beam` -> object (`--emit obj`) and -> linked executable (`--emit exe`
//!      against the prebuilt `libbeamrt.a`);
//!    * `go build` user-cold: `GOCACHE` holds the runtime/stdlib (as `libbeamrt.a` is
//!      prebuilt for `beamc`) but not the program; `go build -a` all-cold: empty `GOCACHE`
//!      (rebuilds runtime + every imported stdlib package).
//! 2. **N modules** (`--steps`): the first N name-sorted OTP 29 modules of
//!    stdlib/kernel/compiler/syntax_tools/tools that `beamc` compiles on their own
//!    ("clean"), closed world, vs a generated Go module with one package per OTP module, the
//!    same number of functions per package and as many Go statements as the module has
//!    BEAM instructions (the package bodies are independent, so `go build` can use every
//!    core). `go build` user-cold as above.
//! 3. **warm rebuild**: no change (`beamc --cache-dir` whole-program hit vs `go build` with
//!    a warm `GOCACHE`) and one module changed, twice: a function body edited (`beamc_bench`
//!    `mk_point/1` constant / a constant of one Go function) and an exported function added
//!    (`beamc_bench` variant / one Go package), each against a cache of the unchanged program.
//!
//! Writes `beamc-vs-go.md` under `--out` (default `<workspace>/target/beamc-vs-go`) and
//! prints it.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

fn usage() -> ! {
    eprintln!(
        "usage: beamc-vs-go [--otp-lib DIR] [--steps 40,80,160,280] [--runs N] [--out DIR] [--beamc PATH] [--beamrt-lib PATH] [--go PATH] [--erlc PATH]"
    );
    std::process::exit(2);
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn which(name: &str) -> Option<PathBuf> {
    std::env::var_os("PATH").and_then(|p| {
        std::env::split_paths(&p)
            .map(|d| d.join(name))
            .find(|p| p.is_file())
    })
}

/// One measured command: wall seconds, user+sys CPU seconds, stderr.
#[derive(Clone, Debug, Default)]
struct Run {
    wall: f64,
    cpu: f64,
    stderr: String,
}

/// Runs `cmd` under `/usr/bin/time` (for the children's CPU time); panics on failure.
fn timed(cmd: &mut Command) -> Run {
    let prog = cmd.get_program().to_owned();
    let args: Vec<_> = cmd.get_args().map(|a| a.to_owned()).collect();
    let envs: Vec<_> = cmd
        .get_envs()
        .map(|(k, v)| (k.to_owned(), v.map(|v| v.to_owned())))
        .collect();
    let mut c = Command::new("/usr/bin/time");
    c.arg("-f").arg("@@TIME %e %U %S").arg(prog).args(args);
    if let Some(d) = cmd.get_current_dir() {
        c.current_dir(d);
    }
    for (k, v) in envs {
        match v {
            Some(v) => c.env(k, v),
            None => c.env_remove(k),
        };
    }
    let t0 = Instant::now();
    let out = c.output().expect("spawn /usr/bin/time");
    let wall = t0.elapsed().as_secs_f64();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    if !out.status.success() {
        panic!(
            "{cmd:?} failed:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            stderr
        );
    }
    let cpu = stderr
        .lines()
        .rev()
        .find_map(|l| l.strip_prefix("@@TIME "))
        .map(|l| {
            let v: Vec<f64> = l.split_whitespace().filter_map(|x| x.parse().ok()).collect();
            v.get(1).copied().unwrap_or(0.0) + v.get(2).copied().unwrap_or(0.0)
        })
        .unwrap_or(0.0);
    Run { wall, cpu, stderr }
}

/// Best (minimum wall) of `runs` runs; `prep` runs before each one (not timed).
fn best(runs: usize, mut prep: impl FnMut(), mut cmd: impl FnMut() -> Command) -> Run {
    let mut b: Option<Run> = None;
    for _ in 0..runs.max(1) {
        prep();
        let r = timed(&mut cmd());
        if b.as_ref().is_none_or(|x| r.wall < x.wall) {
            b = Some(r);
        }
    }
    b.unwrap()
}

fn sh(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("{cmd:?}: {e}"));
    if !out.status.success() {
        panic!(
            "{cmd:?} failed: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn rm(p: &Path) {
    let _ = std::fs::remove_dir_all(p);
}

/// `.beam` files of the bundled OTP applications, sorted by file name.
fn otp_beams(lib: &Path) -> Vec<PathBuf> {
    let mut v = Vec::new();
    for app in ["stdlib", "kernel", "compiler", "syntax_tools", "tools"] {
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(lib)
            .unwrap_or_else(|e| panic!("{}: {e}", lib.display()))
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .is_some_and(|n| n.to_string_lossy().starts_with(&format!("{app}-")))
            })
            .collect();
        dirs.sort();
        if let Some(d) = dirs.pop() {
            for e in std::fs::read_dir(d.join("ebin")).into_iter().flatten().flatten() {
                let p = e.path();
                if p.extension().is_some_and(|x| x == "beam") {
                    v.push(p);
                }
            }
        }
    }
    v.sort_by_key(|p| p.file_name().map(|n| n.to_owned()));
    v
}

/// Modules `beamc` compiles on their own (checked in parallel, once).
fn clean_modules(beamc: &Path, all: &[PathBuf]) -> Vec<PathBuf> {
    let ok: Vec<bool> = std::thread::scope(|s| {
        let chunks: Vec<_> = all
            .chunks(all.len().div_ceil(8).max(1))
            .map(|c| {
                s.spawn(move || {
                    c.iter()
                        .map(|p| {
                            Command::new(beamc)
                                .args(["-o", "/dev/null"])
                                .arg(p)
                                .output()
                                .is_ok_and(|o| o.status.success())
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        chunks.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    all.iter()
        .zip(ok)
        .filter(|(_, ok)| *ok)
        .map(|(p, _)| p.clone())
        .collect()
}

/// `(functions, BEAM instructions)` of a module.
fn module_size(p: &Path) -> (usize, usize) {
    let b = std::fs::read(p).unwrap();
    let m = beamc_core::beam::decode_module(&b).unwrap();
    (m.function_count as usize, m.code.len())
}

/// A Go package with `funcs` functions and about `stmts` statements in total.
fn go_package(name: &str, funcs: usize, stmts: usize, salt: usize) -> String {
    let funcs = funcs.max(1);
    let per = (stmts / funcs).max(3);
    let mut s = format!("package {name}\n\n");
    for f in 0..funcs {
        let _ = writeln!(s, "func F{f}(a, b int) int {{");
        let _ = writeln!(s, "\tx := a + {}", f + salt);
        let mut k = 1;
        while k + 2 < per {
            match k % 4 {
                0 => {
                    let _ = writeln!(s, "\tif x > b {{\n\t\tx -= b + {k}\n\t}}");
                }
                1 => {
                    let _ = writeln!(s, "\tx = x*{} + (b ^ {k})", k % 7 + 2);
                }
                2 => {
                    let _ = writeln!(
                        s,
                        "\tswitch x & 3 {{\n\tcase 0:\n\t\tx += {k}\n\tcase 1:\n\t\tx -= b\n\tdefault:\n\t\tx ^= {k}\n\t}}"
                    );
                }
                _ => {
                    let _ = writeln!(s, "\tfor i := 0; i < b&7; i++ {{\n\t\tx += i * {k}\n\t}}");
                }
            }
            k += 1;
        }
        if f > 0 {
            let _ = writeln!(s, "\treturn x + F{}(b, x&15)", f - 1);
        } else {
            let _ = writeln!(s, "\treturn x");
        }
        let _ = writeln!(s, "}}\n");
    }
    s
}

/// Generated Go module mirroring `beams` (one package per module); returns its directory.
fn go_module(dir: &Path, beams: &[PathBuf]) -> (PathBuf, usize, usize) {
    rm(dir);
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join("go.mod"), "module gencorpus\n\ngo 1.24\n").unwrap();
    let mut main = String::from("package main\n\nimport (\n");
    let mut calls = String::new();
    let (mut tf, mut ts) = (0, 0);
    for (i, b) in beams.iter().enumerate() {
        let (funcs, stmts) = module_size(b);
        tf += funcs;
        ts += stmts;
        let name = format!("m{i}");
        let pd = dir.join(&name);
        std::fs::create_dir_all(&pd).unwrap();
        std::fs::write(pd.join("m.go"), go_package(&name, funcs, stmts, 0)).unwrap();
        let _ = writeln!(main, "\t\"gencorpus/{name}\"");
        let _ = writeln!(calls, "\ts += {name}.F{}(s, 3)", funcs.max(1) - 1);
    }
    let _ = write!(
        main,
        ")\n\nfunc main() {{\n\ts := 1\n{calls}\tif s == 42 {{\n\t\tprintln(s)\n\t}}\n}}\n"
    );
    std::fs::write(dir.join("main.go"), main).unwrap();
    (dir.to_path_buf(), tf, ts)
}

/// Parses `beamc --timings` stderr into `(stage, ms)` rows plus the base / beam-extra split.
fn timing_rows(stderr: &str) -> Vec<(String, f64, String)> {
    let mut rows = Vec::new();
    let mut on = false;
    for l in stderr.lines() {
        if l.starts_with("beamc timings") {
            on = true;
            continue;
        }
        if !on || !l.starts_with("  ") {
            continue;
        }
        let t = l.trim();
        let Some(ms_at) = t.find(" ms") else { continue };
        let head = &t[..ms_at];
        let mut parts = head.rsplitn(2, char::is_whitespace);
        let ms: f64 = parts.next().and_then(|x| x.trim().parse().ok()).unwrap_or(0.0);
        let name = parts.next().unwrap_or("").trim().to_string();
        let tag = if t.contains("[beam-extra]") { "beam-extra" } else { "" };
        rows.push((name, ms, tag.to_string()));
    }
    rows
}

struct Cli {
    otp_lib: PathBuf,
    steps: Vec<usize>,
    runs: usize,
    out: PathBuf,
    beamc: PathBuf,
    beamrt: PathBuf,
    go: PathBuf,
    erlc: PathBuf,
}

fn parse() -> Cli {
    let home = std::env::var_os("HOME").map(PathBuf::from).unwrap_or_default();
    let target = workspace_root().join("target");
    let mut c = Cli {
        otp_lib: home.join(".cache/shelf/otp-29.1.2/erlang/lib"),
        steps: vec![40, 80, 160, 280],
        runs: 3,
        out: workspace_root().join("target/beamc-vs-go"),
        beamc: target.join("release/beamc"),
        beamrt: target.join("runtime/libbeamrt.a"),
        go: which("go").unwrap_or_else(|| "go".into()),
        erlc: home.join(".cache/shelf/otp-29.1.2/bin/erlc"),
    };
    let a: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < a.len() {
        let v = || a.get(i + 1).cloned().unwrap_or_else(|| usage());
        match a[i].as_str() {
            "--otp-lib" => c.otp_lib = v().into(),
            "--steps" => c.steps = v().split(',').filter_map(|x| x.parse().ok()).collect(),
            "--runs" => c.runs = v().parse().unwrap_or_else(|_| usage()),
            "--out" => c.out = v().into(),
            "--beamc" => c.beamc = v().into(),
            "--beamrt-lib" => c.beamrt = v().into(),
            "--go" => c.go = v().into(),
            "--erlc" => c.erlc = v().into(),
            _ => usage(),
        }
        i += 2;
    }
    c
}

fn main() {
    let cli = parse();
    std::fs::create_dir_all(&cli.out).unwrap();
    let out = cli.out.canonicalize().unwrap();
    for (what, p, build) in [
        ("beamc", &cli.beamc, "cargo build --release -p beamc-driver"),
        (
            "libbeamrt.a",
            &cli.beamrt,
            "cargo build --profile runtime -p beamrt-static",
        ),
        ("erlc", &cli.erlc, "OTP 29.1.2"),
    ] {
        if !p.is_file() {
            eprintln!("{what} not found at {} ({build})", p.display());
            std::process::exit(2);
        }
    }
    let runs = cli.runs;
    let gocache_warm = out.join("gocache-runtime");
    let gopath = out.join("gopath");
    let go = |cache: &Path, dir: &Path| {
        let mut c = Command::new(&cli.go);
        c.current_dir(dir)
            .env("GOCACHE", cache)
            .env("GOPATH", &gopath)
            .env("GOFLAGS", "-mod=mod")
            .env("GOTOOLCHAIN", "local");
        c
    };
    let beamc = |args: &[&str], inputs: &[PathBuf]| {
        let mut c = Command::new(&cli.beamc);
        c.args(args).args(inputs);
        c
    };
    let mut md = String::new();
    let nproc = std::thread::available_parallelism().map_or(1, |n| n.get());
    let load = std::fs::read_to_string("/proc/loadavg").unwrap_or_default();
    let gover = sh(Command::new(&cli.go).arg("version"));
    let _ = writeln!(
        md,
        "# beamc vs go build: compile speed\n\nHost: {nproc} cores, load at start `{}`; {}; best of {runs} runs (wall), CPU = user+sys of that run.\n",
        load.trim(),
        gover.trim()
    );

    // Seed a GOCACHE with the runtime and the stdlib packages the benchmarks import.
    let seed = out.join("go-seed");
    rm(&seed);
    std::fs::create_dir_all(&seed).unwrap();
    std::fs::write(seed.join("go.mod"), "module seed\n\ngo 1.24\n").unwrap();
    std::fs::write(
        seed.join("main.go"),
        "package main\n\nimport (\n\t_ \"encoding/binary\"\n\t_ \"fmt\"\n\t_ \"os\"\n\t_ \"runtime\"\n\t_ \"sort\"\n\t_ \"strconv\"\n\t_ \"sync\"\n\t_ \"time\"\n)\n\nfunc main() {}\n",
    )
    .unwrap();
    sh(go(&gocache_warm, &seed).args(["build", "-o", "/dev/null", "."]));

    // ---------------------------------------------------------------- 1. single program
    let erl_dir = out.join("erl");
    std::fs::create_dir_all(&erl_dir).unwrap();
    let src = workspace_root().join("crates/beamc-bench/erl/beamc_bench.erl");
    sh(Command::new(&cli.erlc).arg("-o").arg(&erl_dir).arg(&src));
    let bench_beam = erl_dir.join("beamc_bench.beam");
    let lists = cli
        .otp_lib
        .read_dir()
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .find(|p| p.file_name().unwrap().to_string_lossy().starts_with("stdlib-"))
        .unwrap()
        .join("ebin/lists.beam");
    let single = vec![bench_beam.clone(), lists.clone()];
    let gosrc = out.join("gobench");
    rm(&gosrc);
    std::fs::create_dir_all(&gosrc).unwrap();
    for f in ["go.mod", "main.go"] {
        std::fs::copy(workspace_root().join("crates/beamc-bench/go").join(f), gosrc.join(f)).unwrap();
    }
    let rt = cli.beamrt.to_string_lossy().into_owned();
    let b_obj = best(runs, || {}, || beamc(&["--timings", "-o", "/dev/null"], &single));
    let exe = out.join("beamc_bench_aot");
    let exe_s = exe.to_string_lossy().into_owned();
    let b_exe = best(runs, || {}, || {
        beamc(&["--emit", "exe", "--runtime", &rt, "-o", &exe_s], &single)
    });
    let go_user_cache = out.join("gocache-user");
    let g_user = best(
        runs,
        || {
            rm(&go_user_cache);
            sh(Command::new("cp").arg("-a").arg(&gocache_warm).arg(&go_user_cache));
        },
        || go(&go_user_cache, &gosrc).args(["build", "-o", "/dev/null", "."]).clone_cmd(),
    );
    let go_cold_cache = out.join("gocache-cold");
    let g_all = best(
        runs,
        || rm(&go_cold_cache),
        || go(&go_cold_cache, &gosrc).args(["build", "-a", "-o", "/dev/null", "."]).clone_cmd(),
    );
    let gosrc_loc = std::fs::read_to_string(gosrc.join("main.go")).unwrap().lines().count();
    let erl_loc = std::fs::read_to_string(&src).unwrap().lines().count();
    let _ = writeln!(
        md,
        "## 1. Single program (`beamc_bench.erl` {erl_loc} lines + `lists` vs `go/main.go` {gosrc_loc} lines)\n\n| build | wall s | CPU s | beamc / go (user-cold) |\n|---|---:|---:|---:|"
    );
    for (name, r) in [
        ("beamc cold, `.beam` -> object", &b_obj),
        ("beamc cold, `.beam` -> linked executable", &b_exe),
        ("go build, program cold (runtime/stdlib cached)", &g_user),
        ("go build -a, everything cold (empty GOCACHE)", &g_all),
    ] {
        let _ = writeln!(
            md,
            "| {name} | {:.3} | {:.3} | {:.2}x |",
            r.wall,
            r.cpu,
            r.wall / g_user.wall
        );
    }
    let _ = writeln!(md);

    // ---------------------------------------------------------------- 2. N modules
    eprintln!("selecting clean OTP modules…");
    let clean = clean_modules(&cli.beamc, &otp_beams(&cli.otp_lib));
    let _ = writeln!(
        md,
        "## 2. N modules, closed world (`{}` clean OTP 29 modules available)\n\nGo: generated module, one package per OTP module, same function count, one Go statement per BEAM instruction; runtime/stdlib cached.\n\n| N | functions | BEAM instrs | beamc wall s | beamc CPU s | beamc fn/s | go build wall s | go CPU s | go fn/s | beamc / go |\n|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        clean.len()
    );
    let mut last_timings = String::new();
    let mut scaling: Vec<(usize, f64, f64)> = Vec::new();
    for &n in &cli.steps {
        let mods: Vec<PathBuf> = clean.iter().take(n).cloned().collect();
        if mods.len() < n {
            eprintln!("only {} clean modules, skipping N={n}", mods.len());
            continue;
        }
        eprintln!("N={n}…");
        let b = best(runs, || {}, || beamc(&["--timings", "-o", "/dev/null"], &mods));
        let gdir = out.join(format!("gen-{n}"));
        let (gdir, funcs, stmts) = go_module(&gdir, &mods);
        let gc = out.join("gocache-gen");
        let g = best(
            runs,
            || {
                rm(&gc);
                sh(Command::new("cp").arg("-a").arg(&gocache_warm).arg(&gc));
            },
            || go(&gc, &gdir).args(["build", "-o", "/dev/null", "."]).clone_cmd(),
        );
        let _ = writeln!(
            md,
            "| {n} | {funcs} | {stmts} | {:.2} | {:.2} | {:.0} | {:.2} | {:.2} | {:.0} | {:.2}x |",
            b.wall,
            b.cpu,
            funcs as f64 / b.wall,
            g.wall,
            g.cpu,
            funcs as f64 / g.wall,
            b.wall / g.wall
        );
        scaling.push((funcs, b.wall, b.cpu));
        last_timings = b.stderr.clone();
    }
    if scaling.len() >= 2 {
        let (f0, t0, c0) = scaling[0];
        let (f1, t1, c1) = scaling[scaling.len() - 1];
        let r = (f1 as f64 / f0 as f64).ln();
        let kw = (t1 / t0).ln() / r;
        let kc = (c1 / c0).ln() / r;
        let _ = writeln!(
            md,
            "\nbeamc scaling exponents (first to last N): CPU `t ~ F^{kc:.2}`, wall `t ~ F^{kw:.2}` (wall is noisy on a loaded host)."
        );
    }
    let rows = timing_rows(&last_timings);
    if !rows.is_empty() {
        let _ = writeln!(
            md,
            "\n### `beamc --timings`, largest N (best run)\n\n| stage | ms | class |\n|---|---:|---|"
        );
        for (n, ms, tag) in &rows {
            let class = if n.starts_with("base") || n == "beam-extra" || n == "total" {
                "**sum**"
            } else if tag.is_empty() {
                "base (Go-equivalent)"
            } else {
                "BEAM-specific"
            };
            let _ = writeln!(md, "| {n} | {ms:.1} | {class} |");
        }
    }
    let _ = writeln!(md);

    // ---------------------------------------------------------------- 3. warm rebuilds
    let n_warm = *cli.steps.last().unwrap_or(&40);
    let mut warm_mods: Vec<PathBuf> = clean
        .iter()
        .filter(|p| !p.ends_with("lists.beam"))
        .take(n_warm.saturating_sub(2))
        .cloned()
        .collect();
    warm_mods.push(lists.clone());
    let variant_dir = out.join("erl-variant");
    std::fs::create_dir_all(&variant_dir).unwrap();
    let variant_src = variant_dir.join("beamc_bench.erl");
    let mut vs = std::fs::read_to_string(&src).unwrap();
    vs = vs.replace("-export([main/1,", "-export([beamc_7c_extra/1, main/1,");
    vs.push_str("\nbeamc_7c_extra(X) -> X * 3 + 1.\n");
    std::fs::write(&variant_src, vs).unwrap();
    sh(Command::new(&cli.erlc).arg("-o").arg(&variant_dir).arg(&variant_src));
    // Track 9B: the edit-compile-test inner loop — one function body edited, same functions,
    // exports, atoms and literals.
    let body_dir = out.join("erl-body");
    std::fs::create_dir_all(&body_dir).unwrap();
    let body_src = body_dir.join("beamc_bench.erl");
    let orig_src = std::fs::read_to_string(&src).unwrap();
    let edited = orig_src.replacen("y = N * 3}", "y = N * 5}", 1);
    assert_ne!(edited, orig_src, "body-edit anchor `y = N * 3}}` not found in beamc_bench.erl");
    std::fs::write(&body_src, edited).unwrap();
    sh(Command::new(&cli.erlc).arg("-o").arg(&body_dir).arg(&body_src));
    let mut prog_a = warm_mods.clone();
    prog_a.push(bench_beam.clone());
    let mut prog_b = warm_mods.clone();
    prog_b.push(variant_dir.join("beamc_bench.beam"));
    let mut prog_c = warm_mods.clone();
    prog_c.push(body_dir.join("beamc_bench.beam"));
    let cache = out.join("beamc-cas");
    let cache_s = cache.to_string_lossy().into_owned();
    rm(&cache);
    let b_cold_cas = timed(&mut beamc(&["--cache-dir", &cache_s, "-o", "/dev/null"], &prog_a));
    let b_warm = best(runs, || {}, || beamc(&["--cache-dir", &cache_s, "-o", "/dev/null"], &prog_a));
    let b_change = best(
        runs,
        || {
            // Forget the changed program's whole-program object (keep the IRC entries).
            rm(&cache);
            sh(Command::new(&cli.beamc)
                .args(["--cache-dir", &cache_s, "-o", "/dev/null"])
                .args(&prog_a));
        },
        || beamc(&["--timings", "--cache-dir", &cache_s, "-o", "/dev/null"], &prog_b),
    );
    let b_body = best(
        runs,
        || {
            rm(&cache);
            sh(Command::new(&cli.beamc)
                .args(["--cache-dir", &cache_s, "-o", "/dev/null"])
                .args(&prog_a));
        },
        || beamc(&["--timings", "--cache-dir", &cache_s, "-o", "/dev/null"], &prog_c),
    );
    // Go: the generated module of the same modules + gobench as package `main`.
    let gw = out.join("gen-warm");
    let (gw, _, _) = go_module(&gw, &warm_mods);
    let gc = out.join("gocache-warm");
    rm(&gc);
    sh(Command::new("cp").arg("-a").arg(&gocache_warm).arg(&gc));
    sh(go(&gc, &gw).args(["build", "-o", "/dev/null", "."]));
    let g_warm = best(runs, || {}, || go(&gc, &gw).args(["build", "-o", "/dev/null", "."]).clone_cmd());
    let changed = gw.join("m0/m.go");
    let orig = std::fs::read_to_string(&changed).unwrap();
    let mut flip = 0usize;
    let g_change = best(
        runs,
        || {
            flip += 1;
            std::fs::write(&changed, format!("{orig}\nfunc Extra{flip}(x int) int {{ return x*3 + {flip} }}\n")).unwrap();
        },
        || go(&gc, &gw).args(["build", "-o", "/dev/null", "."]).clone_cmd(),
    );
    std::fs::write(&changed, &orig).unwrap();
    sh(go(&gc, &gw).args(["build", "-o", "/dev/null", "."]));
    let anchor = "\tx := a + 0\n";
    assert!(orig.contains(anchor), "Go body-edit anchor not found");
    let mut flip = 0usize;
    let g_body = best(
        runs,
        || {
            flip += 1;
            std::fs::write(&changed, orig.replacen(anchor, &format!("\tx := a + {}\n", 100 + flip), 1)).unwrap();
        },
        || go(&gc, &gw).args(["build", "-o", "/dev/null", "."]).clone_cmd(),
    );
    std::fs::write(&changed, &orig).unwrap();
    let _ = writeln!(
        md,
        "## 3. Rebuilds of a {}-module program\n\n| rebuild | beamc wall s | beamc CPU s | go build wall s | go CPU s | beamc / go |\n|---|---:|---:|---:|---:|---:|\n| cold (beamc with empty `--cache-dir`) | {:.2} | {:.2} | — | — | — |\n| no change (warm cache) | {:.3} | {:.3} | {:.3} | {:.3} | {:.2}x |\n| one module changed: function body edited | {:.2} | {:.2} | {:.3} | {:.3} | {:.2}x |\n| one module changed: exported function added | {:.2} | {:.2} | {:.3} | {:.3} | {:.2}x |\n",
        prog_a.len(),
        b_cold_cas.wall,
        b_cold_cas.cpu,
        b_warm.wall,
        b_warm.cpu,
        g_warm.wall,
        g_warm.cpu,
        b_warm.wall / g_warm.wall,
        b_body.wall,
        b_body.cpu,
        g_body.wall,
        g_body.cpu,
        b_body.wall / g_body.wall,
        b_change.wall,
        b_change.cpu,
        g_change.wall,
        g_change.cpu,
        b_change.wall / g_change.wall
    );
    for (what, r) in [("body edit", &b_body), ("added function", &b_change)] {
        let rows = timing_rows(&r.stderr);
        if !rows.is_empty() {
            let _ = writeln!(md, "One-module-change ({what}) `--timings`: {}\n", rows
                .iter()
                .filter(|(n, ms, _)| *ms >= 50.0 && n != "total")
                .map(|(n, ms, _)| format!("`{n}` {ms:.0} ms"))
                .collect::<Vec<_>>()
                .join(", "));
        }
    }
    let _ = writeln!(
        md,
        "\nSingle-program `--timings` (object): {}",
        timing_rows(&b_obj.stderr)
            .iter()
            .filter(|(n, _, _)| n == "total" || n.starts_with("base") || n == "beam-extra")
            .map(|(n, ms, _)| format!("`{n}` {ms:.1} ms"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let path = out.join("beamc-vs-go.md");
    std::fs::write(&path, &md).unwrap();
    println!("{md}");
    eprintln!("wrote {}", path.display());
}

/// `Command` builders above borrow temporaries; this moves the configured command out.
trait CloneCmd {
    fn clone_cmd(&mut self) -> Command;
}

impl CloneCmd for Command {
    fn clone_cmd(&mut self) -> Command {
        let mut c = Command::new(self.get_program());
        c.args(self.get_args());
        if let Some(d) = self.get_current_dir() {
            c.current_dir(d);
        }
        for (k, v) in self.get_envs() {
            match v {
                Some(v) => c.env(k, v),
                None => c.env_remove(k),
            };
        }
        c
    }
}
