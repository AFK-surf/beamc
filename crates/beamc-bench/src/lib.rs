//! Cross-language benchmark suite (AOT BEAM vs Go vs BeamAsm) & soft-RT p99
//! latency probe (Track 5).
//!
//! The same six kernels exist as Go (`go/main.go`) and Erlang
//! (`erl/beamc_bench.erl`). Each run prints one JSON line per kernel with a
//! checksum; the runner verifies all implementations agree before comparing
//! times, and renders JSON + Markdown reports.
//!
//! | kernel                  | measures                                              |
//! |-------------------------|-------------------------------------------------------|
//! | `fib`                   | `fib(38)`: call/return + fixnum arithmetic            |
//! | `sum_loop`              | 10⁸-iteration tail loop: unboxed loop + reduction cost |
//! | `bin_u32_sum`           | 64 MiB binary scan of little-endian `u32`s             |
//! | `tuple_record_pipeline` | 10⁷ `{ok, #point{}}` allocations (SROA/escape/FBIP)    |
//! | `ring_100k`             | 100 000 processes/goroutines passing a token 11 laps  |
//! | `p99_preempt_latency`   | 1 ms timer wakeup + ping-pong RTT under full-core flood |

pub mod corpus;
pub mod headline;
pub mod machcut;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// Kernel names in report order.
pub const KERNELS: [&str; 6] = [
    "fib",
    "sum_loop",
    "bin_u32_sum",
    "tuple_record_pipeline",
    "ring_100k",
    "p99_preempt_latency",
];

/// One flat JSON object (string or number values).
pub type Record = BTreeMap<String, String>;

/// Parses a flat JSON object line such as `{"bench":"fib","median_ns":123}`.
pub fn parse_record(line: &str) -> Option<Record> {
    let s = line.trim();
    let inner = s.strip_prefix('{')?.strip_suffix('}')?;
    let mut out = Record::new();
    let b = inner.as_bytes();
    let mut i = 0;
    let skip_ws = |i: &mut usize| {
        while *i < b.len() && (b[*i] == b' ' || b[*i] == b',') {
            *i += 1;
        }
    };
    let read_str = |i: &mut usize| -> Option<String> {
        if b.get(*i) != Some(&b'"') {
            return None;
        }
        *i += 1;
        let mut v = String::new();
        while *i < b.len() && b[*i] != b'"' {
            if b[*i] == b'\\' && *i + 1 < b.len() {
                *i += 1;
            }
            v.push(b[*i] as char);
            *i += 1;
        }
        *i += 1;
        Some(v)
    };
    loop {
        skip_ws(&mut i);
        if i >= b.len() {
            break;
        }
        let k = read_str(&mut i)?;
        while i < b.len() && (b[i] == b' ' || b[i] == b':') {
            i += 1;
        }
        let v = if b.get(i) == Some(&b'"') {
            read_str(&mut i)?
        } else {
            let st = i;
            while i < b.len() && b[i] != b',' {
                i += 1;
            }
            inner[st..i].trim().to_owned()
        };
        out.insert(k, v);
    }
    Some(out)
}

/// Which implementation produced a record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Impl {
    Go,
    BeamAsm,
    Beamc,
}

impl Impl {
    pub fn label(self) -> &'static str {
        match self {
            Impl::Go => "Go",
            Impl::BeamAsm => "BeamAsm (OTP JIT)",
            Impl::Beamc => "beamc AOT",
        }
    }
}

/// Toolchain locations.
#[derive(Debug, Clone)]
pub struct Tools {
    pub go: PathBuf,
    pub erl: PathBuf,
    pub erlc: PathBuf,
    /// A beamc-compiled executable of `beamc_bench` (accepts `<kernel> <repeats>`).
    pub beamc_exe: Option<PathBuf>,
}

/// How to build the beamc AOT executable of `beamc_bench` (`--beamc-compile`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeamcCompile {
    /// The `beamc` driver (default: `<workspace>/target/release/beamc`, built on demand).
    pub beamc: Option<PathBuf>,
    /// `libbeamrt.a` (default: `<workspace>/target/runtime/libbeamrt.a`, built on demand).
    pub runtime: Option<PathBuf>,
    /// OTP modules compiled into the closed world next to `beamc_bench` (default `lists`).
    pub with: Vec<String>,
}

/// Parsed command line of the `beamc-bench` runner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cli {
    pub out: PathBuf,
    pub only: Option<Vec<String>>,
    pub repeat: Option<u32>,
    pub go: Option<PathBuf>,
    pub erl: Option<PathBuf>,
    pub erlc: Option<PathBuf>,
    pub beamc_exe: Option<PathBuf>,
    pub beamc_compile: Option<BeamcCompile>,
    pub help: bool,
}

pub const USAGE: &str = "usage: beamc-bench [--out DIR] [--only K1,K2] [--repeat N] [--go P] [--erl P] [--erlc P]
                   [--beamc-exe P | --beamc-compile [--beamc P] [--beamrt-lib P] [--beamc-with M1,M2]]";

/// The workspace root (two levels above this crate).
pub fn workspace_root() -> PathBuf {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    p.canonicalize().unwrap_or(p)
}

/// Parses runner arguments; `out` defaults to `<workspace>/target/beamc-bench`.
pub fn parse_args(args: &[String]) -> Result<Cli, String> {
    let mut cli = Cli {
        out: workspace_root().join("target/beamc-bench"),
        only: None,
        repeat: None,
        go: None,
        erl: None,
        erlc: None,
        beamc_exe: None,
        beamc_compile: None,
        help: false,
    };
    let mut bc = BeamcCompile {
        beamc: None,
        runtime: None,
        with: vec!["lists".to_owned()],
    };
    let mut compile = false;
    let mut compile_opts = false;
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if flag == "-h" || flag == "--help" {
            cli.help = true;
            i += 1;
            continue;
        }
        if flag == "--beamc-compile" {
            compile = true;
            i += 1;
            continue;
        }
        let v = args
            .get(i + 1)
            .cloned()
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag {
            "--out" => cli.out = PathBuf::from(v),
            "--only" => {
                let ks: Vec<String> = v.split(',').map(str::to_owned).collect();
                if let Some(k) = ks.iter().find(|k| !KERNELS.contains(&k.as_str())) {
                    return Err(format!(
                        "unknown kernel {k} (kernels: {})",
                        KERNELS.join(", ")
                    ));
                }
                cli.only = Some(ks);
            }
            "--repeat" => {
                let n: u32 = v
                    .parse()
                    .map_err(|_| format!("--repeat: not a number: {v}"))?;
                if n == 0 {
                    return Err("--repeat must be at least 1".into());
                }
                cli.repeat = Some(n);
            }
            "--go" => cli.go = Some(PathBuf::from(v)),
            "--erl" => cli.erl = Some(PathBuf::from(v)),
            "--erlc" => cli.erlc = Some(PathBuf::from(v)),
            "--beamc-exe" => cli.beamc_exe = Some(PathBuf::from(v)),
            "--beamc" => {
                bc.beamc = Some(PathBuf::from(v));
                compile_opts = true;
            }
            "--beamrt-lib" => {
                bc.runtime = Some(PathBuf::from(v));
                compile_opts = true;
            }
            "--beamc-with" => {
                bc.with = v
                    .split(',')
                    .filter(|m| !m.is_empty())
                    .map(str::to_owned)
                    .collect();
                compile_opts = true;
            }
            other => return Err(format!("unknown argument {other}")),
        }
        i += 2;
    }
    if compile_opts && !compile {
        return Err("--beamc / --beamrt-lib / --beamc-with need --beamc-compile".into());
    }
    if compile && cli.beamc_exe.is_some() {
        return Err("--beamc-exe and --beamc-compile are exclusive".into());
    }
    if compile {
        cli.beamc_compile = Some(bc);
    }
    Ok(cli)
}

/// Refuses output directories inside the source tree (anything under the workspace root except
/// `target/`), so a benchmark run never dirties the git tree.
pub fn check_out_dir(workspace: &Path, out: &Path) -> Result<(), String> {
    let ws = workspace.canonicalize().map_err(|e| e.to_string())?;
    // `out` may not exist yet: canonicalize its nearest existing ancestor.
    let mut probe = out.to_path_buf();
    let mut tail = Vec::new();
    let base = loop {
        if let Ok(c) = probe.canonicalize() {
            break c;
        }
        match (probe.file_name(), probe.parent()) {
            (Some(n), Some(p)) => {
                tail.push(n.to_owned());
                probe = p.to_path_buf();
            }
            _ => break std::env::current_dir().map_err(|e| e.to_string())?,
        }
    };
    let mut full = base;
    for n in tail.iter().rev() {
        full.push(n);
    }
    if full.starts_with(&ws) && !full.starts_with(ws.join("target")) {
        return Err(format!(
            "--out {} is inside the source tree; use a directory under {}/target or outside the workspace",
            full.display(),
            ws.display()
        ));
    }
    Ok(())
}

/// Source directory of the kernels (`BEAMC_BENCH_SRC` overrides it when the
/// runner binary is copied to another machine).
pub fn sources_dir() -> PathBuf {
    std::env::var_os("BEAMC_BENCH_SRC")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")))
}

fn run(cmd: &mut Command) -> Result<String, String> {
    let out = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{cmd:?} failed: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Builds the Go binary and the Erlang `.beam` into `out`.
pub fn build(tools: &Tools, out: &Path) -> Result<(PathBuf, PathBuf), String> {
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let go_bin = out.join("gobench");
    run(Command::new(&tools.go)
        .current_dir(sources_dir().join("go"))
        .env("GOFLAGS", "-mod=mod")
        .args(["build", "-trimpath", "-o"])
        .arg(&go_bin)
        .arg("."))?;
    run(Command::new(&tools.erlc)
        .arg("-o")
        .arg(out)
        .arg(sources_dir().join("erl/beamc_bench.erl")))?;
    Ok((go_bin, out.join("beamc_bench.beam")))
}

/// Path of an OTP module's `.beam` (`code:which/1` of `erl`).
pub fn otp_beam(erl: &Path, module: &str) -> Result<PathBuf, String> {
    let out = run(Command::new(erl).args([
        "-noshell",
        "-eval",
        &format!("io:format(\"~nBEAM=~s~n\", [code:which({module})]), halt()."),
    ]))?;
    out.lines()
        .find_map(|l| l.trim().strip_prefix("BEAM="))
        .filter(|p| p.ends_with(".beam"))
        .map(PathBuf::from)
        .ok_or_else(|| format!("OTP module {module} not found by {}", erl.display()))
}

/// Compiles `beamc_bench.beam` (+ `cfg.with` OTP modules) into a native executable with the
/// workspace `beamc` driver and `libbeamrt.a`, building both on demand.
pub fn build_beamc_exe(
    tools: &Tools,
    cfg: &BeamcCompile,
    out: &Path,
    bench_beam: &Path,
) -> Result<PathBuf, String> {
    let target = workspace_root().join("target");
    let beamc = cfg
        .beamc
        .clone()
        .unwrap_or_else(|| target.join("release/beamc"));
    let runtime = cfg
        .runtime
        .clone()
        .unwrap_or_else(|| target.join("runtime/libbeamrt.a"));
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    if cfg.beamc.is_none() && !beamc.is_file() {
        run(Command::new(&cargo).current_dir(workspace_root()).args([
            "build",
            "--release",
            "-p",
            "beamc-driver",
        ]))?;
    }
    if cfg.runtime.is_none() && !runtime.is_file() {
        run(Command::new(&cargo).current_dir(workspace_root()).args([
            "build",
            "--profile",
            "runtime",
            "-p",
            "beamrt-static",
        ]))?;
    }
    let mut inputs = vec![bench_beam.to_path_buf()];
    for m in &cfg.with {
        inputs.push(otp_beam(&tools.erl, m)?);
    }
    let exe = out.join("beamc_bench_aot");
    run(Command::new(&beamc)
        .args(["--emit", "exe", "--cache-dir"])
        .arg(out.join("beamc-cache"))
        .arg("--runtime")
        .arg(&runtime)
        .arg("-o")
        .arg(&exe)
        .args(&inputs))?;
    Ok(exe)
}

/// Runs one kernel on one implementation and parses its JSON line.
pub fn run_kernel(
    imp: Impl,
    tools: &Tools,
    out: &Path,
    kernel: &str,
    repeats: u32,
) -> Result<Record, String> {
    let reps = repeats.to_string();
    let stdout = match imp {
        Impl::Go => run(Command::new(out.join("gobench")).args([kernel, &reps]))?,
        Impl::BeamAsm => run(Command::new(&tools.erl)
            .args(["-noshell", "-pa"])
            .arg(out)
            .args([
                "-eval",
                &format!("beamc_bench:main([\"{kernel}\", \"{reps}\"]), halt()."),
            ]))?,
        Impl::Beamc => {
            let exe = tools
                .beamc_exe
                .as_ref()
                .ok_or("no beamc executable (pass --beamc-exe PATH or --beamc-compile)")?;
            run(Command::new(exe).args([kernel, &reps]))?
        }
    };
    stdout
        .lines()
        .filter_map(parse_record)
        .find(|r| r.get("bench").map(String::as_str) == Some(kernel))
        .ok_or_else(|| format!("{} {kernel}: no result line in {stdout:?}", imp.label()))
}

/// Host description for reports.
pub fn host_info(tools: &Tools) -> Record {
    let mut r = Record::new();
    let cpu = std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("model name"))
                .map(|l| l.split(':').nth(1).unwrap_or("").trim().to_owned())
        })
        .unwrap_or_else(|| std::env::consts::ARCH.to_owned());
    r.insert("cpu".into(), cpu);
    r.insert(
        "cores".into(),
        std::thread::available_parallelism()
            .map_or(1, |n| n.get())
            .to_string(),
    );
    r.insert(
        "os".into(),
        format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
    );
    if let Ok(l) = std::fs::read_to_string("/proc/loadavg") {
        r.insert(
            "loadavg_at_start".into(),
            l.split_whitespace().take(3).collect::<Vec<_>>().join(" "),
        );
    }
    if let Ok(v) = run(Command::new(&tools.go).arg("version")) {
        r.insert("go".into(), v.trim().to_owned());
    }
    if let Ok(v) = run(Command::new(&tools.erl).args([
        "-noshell",
        "-eval",
        "io:format(\"OTP ~s erts-~s ~s\", [erlang:system_info(otp_release), erlang:system_info(version), erlang:system_info(emu_flavor)]), halt().",
    ])) {
        let line = v.lines().rev().find(|l| l.starts_with("OTP ")).unwrap_or("").trim();
        r.insert("otp".into(), line.to_owned());
    }
    r
}

/// Results of one kernel across implementations.
#[derive(Debug, Default, Clone)]
pub struct KernelResult {
    pub kernel: String,
    pub runs: BTreeMap<Impl, Result<Record, String>>,
}

impl KernelResult {
    fn num(&self, imp: Impl, key: &str) -> Option<f64> {
        self.runs.get(&imp)?.as_ref().ok()?.get(key)?.parse().ok()
    }

    /// ns per operation.
    pub fn ns_per_op(&self, imp: Impl) -> Option<f64> {
        Some(self.num(imp, "median_ns")? / self.num(imp, "ops")?.max(1.0))
    }

    /// Throughput for byte-scanning kernels.
    pub fn mb_per_s(&self, imp: Impl) -> Option<f64> {
        Some(self.num(imp, "bytes")? / (1 << 20) as f64 / (self.num(imp, "median_ns")? / 1e9))
    }

    /// Whether all successful implementations produced the same checksum.
    pub fn checksums_agree(&self) -> bool {
        let mut seen: Option<&String> = None;
        for r in self.runs.values().flatten() {
            if let Some(c) = r.get("result") {
                match seen {
                    Some(s) if s != c => return false,
                    _ => seen = Some(c),
                }
            }
        }
        true
    }
}

fn cell(v: Option<f64>, unit: &str) -> String {
    let sep = if unit.is_empty() { "" } else { " " };
    match v {
        Some(x) if x >= 100.0 => format!("{x:.0}{sep}{unit}"),
        Some(x) if x >= 10.0 => format!("{x:.1}{sep}{unit}"),
        Some(x) => format!("{x:.2}{sep}{unit}"),
        None => "n/a".into(),
    }
}

fn ratio(a: Option<f64>, b: Option<f64>) -> String {
    match (a, b) {
        (Some(x), Some(y)) if y > 0.0 => format!("{:.2}×", x / y),
        _ => "n/a".into(),
    }
}

/// Renders the Markdown report.
pub fn render_markdown(host: &Record, results: &[KernelResult]) -> String {
    let mut md = String::new();
    let _ = writeln!(md, "# beamc-bench results\n");
    for (k, v) in host {
        let _ = writeln!(md, "- **{k}**: {v}");
    }
    let _ = writeln!(
        md,
        "\n## Throughput kernels (median of repeats; lower ns/op is better)\n"
    );
    let _ = writeln!(
        md,
        "| kernel | Go | BeamAsm | beamc AOT | BeamAsm ÷ Go | beamc ÷ Go | checksums |"
    );
    let _ = writeln!(md, "|---|---|---|---|---|---|---|");
    for r in results.iter().filter(|r| r.kernel != "p99_preempt_latency") {
        let (go, asm, aot) = (
            r.ns_per_op(Impl::Go),
            r.ns_per_op(Impl::BeamAsm),
            r.ns_per_op(Impl::Beamc),
        );
        let (go_s, asm_s, aot_s) = if r.kernel == "fib" {
            (
                cell(go.map(|x| x / 1e6), "ms"),
                cell(asm.map(|x| x / 1e6), "ms"),
                cell(aot.map(|x| x / 1e6), "ms"),
            )
        } else if r.kernel == "bin_u32_sum" {
            (
                format!(
                    "{} ({})",
                    cell(go, "ns/op"),
                    cell(r.mb_per_s(Impl::Go), "MB/s")
                ),
                format!(
                    "{} ({})",
                    cell(asm, "ns/op"),
                    cell(r.mb_per_s(Impl::BeamAsm), "MB/s")
                ),
                format!(
                    "{} ({})",
                    cell(aot, "ns/op"),
                    cell(r.mb_per_s(Impl::Beamc), "MB/s")
                ),
            )
        } else {
            (cell(go, "ns/op"), cell(asm, "ns/op"), cell(aot, "ns/op"))
        };
        let _ = writeln!(
            md,
            "| `{}` | {} | {} | {} | {} | {} | {} |",
            r.kernel,
            go_s,
            asm_s,
            aot_s,
            ratio(asm, go),
            ratio(aot, go),
            if r.checksums_agree() {
                "equal"
            } else {
                "**MISMATCH**"
            }
        );
    }
    if let Some(r) = results.iter().find(|r| r.kernel == "p99_preempt_latency") {
        let _ = writeln!(
            md,
            "\n## Soft real-time: latency while every core runs a CPU hog (µs)\n"
        );
        let _ = writeln!(md, "| impl | metric | p50 | p95 | p99 | max |");
        let _ = writeln!(md, "|---|---|---|---|---|---|");
        for imp in [Impl::Go, Impl::BeamAsm, Impl::Beamc] {
            for (m, label) in [
                ("oneway", "one-way message wakeup"),
                ("rtt", "ping-pong round trip"),
                ("wake", "1 ms timer lateness"),
            ] {
                let g = |q: &str| cell(r.num(imp, &format!("{m}_{q}_us")), "");
                let _ = writeln!(
                    md,
                    "| {} | {label} | {} | {} | {} | {} |",
                    imp.label(),
                    g("p50"),
                    g("p95"),
                    g("p99"),
                    g("max")
                );
            }
        }
        let _ = writeln!(
            md,
            "\nBEAM timers have 1 ms granularity, so its timer lateness is bounded below by tick rounding; \
             the beamc soft-RT target is p99 ≤ 20 µs scheduling delay."
        );
    }
    // One line per distinct error, listing the kernels/implementations it affected.
    let mut errors: Vec<(String, Vec<String>)> = Vec::new();
    for r in results {
        for (imp, v) in &r.runs {
            if let Err(e) = v {
                let one_line = e.split_whitespace().collect::<Vec<_>>().join(" ");
                let who = format!("`{}` {}", r.kernel, imp.label());
                match errors.iter_mut().find(|(m, _)| *m == one_line) {
                    Some((_, w)) => w.push(who),
                    None => errors.push((one_line, vec![who])),
                }
            }
        }
    }
    if !errors.is_empty() {
        let _ = writeln!(md, "\n## Not run\n");
        for (e, who) in errors {
            let _ = writeln!(md, "- {}: {e}", who.join(", "));
        }
    }
    md
}

/// JSON string literal (quotes, backslashes and control characters escaped).
pub fn json_string(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// A JSON number literal for `v` if it is one (finite, JSON syntax), else `None`.
fn json_number(v: &str) -> Option<&str> {
    let t = v.strip_prefix('-').unwrap_or(v);
    let ok = !t.is_empty()
        && t.as_bytes()[0].is_ascii_digit()
        && !(t.len() > 1 && t.starts_with('0') && t.as_bytes()[1].is_ascii_digit())
        && v.parse::<f64>().is_ok_and(f64::is_finite)
        && t.bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'));
    ok.then_some(v)
}

/// Renders a JSON document of all raw records.
pub fn render_json(host: &Record, results: &[KernelResult]) -> String {
    let obj = |r: &Record| -> String {
        let fields: Vec<String> = r
            .iter()
            // Checksums stay strings: they can exceed 2^53 (e.g. `sum_loop`).
            .map(|(k, v)| match json_number(v).filter(|_| k != "result") {
                Some(n) => format!("{}:{n}", json_string(k)),
                None => format!("{}:{}", json_string(k), json_string(v)),
            })
            .collect();
        format!("{{{}}}", fields.join(","))
    };
    let mut kernels = Vec::new();
    for r in results {
        let mut runs = Vec::new();
        for (imp, v) in &r.runs {
            match v {
                Ok(rec) => runs.push(format!("{}:{}", json_string(imp.label()), obj(rec))),
                Err(e) => runs.push(format!(
                    "{}:{{\"error\":{}}}",
                    json_string(imp.label()),
                    json_string(e)
                )),
            }
        }
        kernels.push(format!("{}:{{{}}}", json_string(&r.kernel), runs.join(",")));
    }
    format!(
        "{{\"host\":{},\"kernels\":{{{}}}}}\n",
        obj(host),
        kernels.join(",")
    )
}

/// Default per-kernel repeat counts (heavier kernels repeat less).
pub fn default_repeats(kernel: &str) -> u32 {
    match kernel {
        "ring_100k" | "p99_preempt_latency" => 3,
        _ => 5,
    }
}

/// Rough upper bound used by callers to schedule work.
pub fn expected_runtime(kernel: &str) -> Duration {
    match kernel {
        "p99_preempt_latency" => Duration::from_secs(10),
        _ => Duration::from_secs(30),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(s: &str) -> Vec<String> {
        s.split_whitespace().map(str::to_owned).collect()
    }

    fn rec(s: &str) -> Record {
        parse_record(s).unwrap()
    }

    #[test]
    fn parses_kernel_lines_and_renders() {
        let go =
            parse_record(r#"{"bench":"fib","ops":1,"median_ns":200000000,"result":"39088169"}"#)
                .unwrap();
        let be =
            parse_record(r#"{"bench":"fib","ops":1,"median_ns":600000000,"result":"39088169"}"#)
                .unwrap();
        assert_eq!(go["result"], "39088169");
        let mut r = KernelResult {
            kernel: "fib".into(),
            runs: BTreeMap::new(),
        };
        r.runs.insert(Impl::Go, Ok(go));
        r.runs.insert(Impl::BeamAsm, Ok(be));
        r.runs.insert(
            Impl::Beamc,
            Err("no beamc executable (pass --beamc-exe PATH or --beamc-compile)".into()),
        );
        assert!(r.checksums_agree());
        assert_eq!(r.ns_per_op(Impl::BeamAsm), Some(6e8));
        let md = render_markdown(&Record::new(), &[r.clone()]);
        assert!(
            md.contains("| `fib` | 200 ms | 600 ms | n/a | 3.00× | n/a | equal |"),
            "{md}"
        );
        assert!(
            md.contains("## Not run\n\n- `fib` beamc AOT: no beamc executable"),
            "{md}"
        );
        let js = render_json(&Record::new(), &[r]);
        assert!(js.contains("\"Go\":{\"bench\":\"fib\""));
    }

    #[test]
    fn parse_record_handles_spacing_escapes_and_garbage() {
        let r = rec(r#" { "bench" : "x", "ops":3 , "s":"a\"b" } "#);
        assert_eq!(r["bench"], "x");
        assert_eq!(r["ops"], "3");
        assert_eq!(r["s"], "a\"b");
        assert!(parse_record("=ESOCK WARNING MSG====").is_none());
        assert!(parse_record("{\"unterminated\":1").is_none());
        assert_eq!(parse_record("{}").unwrap().len(), 0);
    }

    #[test]
    fn checksum_comparison() {
        let mut r = KernelResult {
            kernel: "sum_loop".into(),
            runs: BTreeMap::new(),
        };
        r.runs.insert(
            Impl::Go,
            Ok(rec(r#"{"bench":"sum_loop","result":"5000000050000000"}"#)),
        );
        r.runs.insert(
            Impl::BeamAsm,
            Ok(rec(r#"{"bench":"sum_loop","result":"5000000050000000"}"#)),
        );
        // Failed runs and runs without a result do not count.
        r.runs.insert(Impl::Beamc, Err("crashed".into()));
        assert!(r.checksums_agree());
        r.runs.insert(
            Impl::Beamc,
            Ok(rec(r#"{"bench":"sum_loop","median_ns":5}"#)),
        );
        assert!(r.checksums_agree());
        r.runs.insert(
            Impl::Beamc,
            Ok(rec(r#"{"bench":"sum_loop","result":"5000000050000001"}"#)),
        );
        assert!(!r.checksums_agree());
        let mut r2 = r.clone();
        r2.kernel = "fib".into();
        r2.runs.insert(Impl::Go, Err("crashed".into()));
        r2.runs.insert(Impl::Beamc, Err("crashed".into()));
        let md = render_markdown(&Record::new(), &[r, r2]);
        assert!(md.contains("**MISMATCH**"), "{md}");
        // Identical errors are listed once with every affected run.
        assert!(
            md.contains("- `fib` Go, `fib` beamc AOT: crashed\n"),
            "{md}"
        );
        let empty = KernelResult::default();
        assert!(empty.checksums_agree());
    }

    #[test]
    fn markdown_renders_bytes_and_latency_tables() {
        let mut b = KernelResult {
            kernel: "bin_u32_sum".into(),
            runs: BTreeMap::new(),
        };
        b.runs.insert(
            Impl::Go,
            Ok(rec(r#"{"bench":"bin_u32_sum","ops":16777216,"bytes":67108864,"median_ns":32000000,"result":"7"}"#)),
        );
        let mut p = KernelResult {
            kernel: "p99_preempt_latency".into(),
            runs: BTreeMap::new(),
        };
        p.runs.insert(
            Impl::BeamAsm,
            Ok(rec(r#"{"bench":"p99_preempt_latency","cores":8,"wake_p50_us":51.2,"wake_p95_us":80.0,"wake_p99_us":120.5,"wake_max_us":900.0,"oneway_p50_us":3.1,"oneway_p95_us":4.0,"oneway_p99_us":7.0,"oneway_max_us":12.0,"rtt_p50_us":5.0,"rtt_p95_us":6.0,"rtt_p99_us":9.0,"rtt_max_us":30.0,"result":"ok"}"#)),
        );
        let md = render_markdown(&Record::new(), &[b, p]);
        // 64 MiB in 32 ms = 2000 MiB/s; 32e6 ns / 16 Mi ops = 1.91 ns/op.
        assert!(
            md.contains("| `bin_u32_sum` | 1.91 ns/op (2000 MB/s) |"),
            "{md}"
        );
        assert!(
            md.contains("| BeamAsm (OTP JIT) | 1 ms timer lateness | 51.2 | 80.0 | 120 | 900 |"),
            "{md}"
        );
        assert!(
            md.contains("| beamc AOT | ping-pong round trip | n/a | n/a | n/a | n/a |"),
            "{md}"
        );
        assert!(
            !md.contains("p99_preempt_latency` |"),
            "latency kernel is not a throughput row"
        );
    }

    #[test]
    fn json_is_escaped_and_keeps_checksums_as_strings() {
        let mut r = KernelResult {
            kernel: "sum_loop".into(),
            runs: BTreeMap::new(),
        };
        r.runs.insert(
            Impl::Go,
            Ok(rec(r#"{"bench":"sum_loop","ops":100000000,"median_ns":12,"result":"5000000050000000"}"#)),
        );
        r.runs.insert(
            Impl::Beamc,
            Err("beamc compile failed: \"x\"\n\tat line 1".into()),
        );
        let mut host = Record::new();
        host.insert("cpu".into(), "AMD \"EPYC\"".into());
        host.insert("loadavg_at_start".into(), "0.1 0.2 0.3".into());
        let js = render_json(&host, &[r]);
        assert!(js.contains(r#""cpu":"AMD \"EPYC\"""#), "{js}");
        assert!(js.contains(r#""loadavg_at_start":"0.1 0.2 0.3""#), "{js}");
        assert!(js.contains(r#""ops":100000000,"#), "{js}");
        assert!(js.contains(r#""result":"5000000050000000""#), "{js}");
        assert!(
            js.contains(r#""beamc AOT":{"error":"beamc compile failed: \"x\"\n\tat line 1"}"#),
            "{js}"
        );
        assert!(!js.contains('\t') && js.ends_with("}\n"));
        assert_eq!(json_number("012"), None);
        assert_eq!(json_number("inf"), None);
        assert_eq!(json_number("-1.5e3"), Some("-1.5e3"));
    }

    #[test]
    fn cli_parsing() {
        let c = parse_args(&[]).unwrap();
        assert!(c.out.ends_with("target/beamc-bench"));
        assert_eq!((c.only, c.repeat, c.beamc_compile), (None, None, None));
        let c = parse_args(&args(
            "--only fib,ring_100k --repeat 3 --out /tmp/x --erl /opt/erl",
        ))
        .unwrap();
        assert_eq!(c.only, Some(vec!["fib".to_owned(), "ring_100k".to_owned()]));
        assert_eq!(c.repeat, Some(3));
        assert_eq!(c.out, PathBuf::from("/tmp/x"));
        assert_eq!(c.erl, Some(PathBuf::from("/opt/erl")));
        let c = parse_args(&args(
            "--beamc-compile --beamc-with lists,maps --beamrt-lib /l/libbeamrt.a",
        ))
        .unwrap();
        assert_eq!(
            c.beamc_compile,
            Some(BeamcCompile {
                beamc: None,
                runtime: Some(PathBuf::from("/l/libbeamrt.a")),
                with: vec!["lists".into(), "maps".into()],
            })
        );
        assert_eq!(
            parse_args(&args("--beamc-compile"))
                .unwrap()
                .beamc_compile
                .unwrap()
                .with,
            vec!["lists".to_owned()]
        );
        assert!(parse_args(&args("--help")).unwrap().help);
        for bad in [
            "--only nope",
            "--repeat x",
            "--repeat 0",
            "--out",
            "--frobnicate 1",
            "--beamc-with lists",
            "--beamc-exe /x --beamc-compile",
        ] {
            assert!(parse_args(&args(bad)).is_err(), "{bad}");
        }
    }

    #[test]
    fn out_dir_must_not_be_in_the_source_tree() {
        let ws = workspace_root();
        assert!(check_out_dir(&ws, &ws.join("target/beamc-bench")).is_ok());
        assert!(check_out_dir(&ws, &ws.join("target/new/deeper")).is_ok());
        assert!(check_out_dir(&ws, &std::env::temp_dir().join("beamc-bench-x")).is_ok());
        assert!(check_out_dir(&ws, &ws.join("crates/beamc-bench/out")).is_err());
        assert!(check_out_dir(&ws, &ws.join("crates/../results")).is_err());
        assert!(check_out_dir(&ws, &ws).is_err());
    }

    #[test]
    fn erlang_kernels_match_the_go_kernel_list() {
        let erl = std::fs::read_to_string(sources_dir().join("erl/beamc_bench.erl")).unwrap();
        let go = std::fs::read_to_string(sources_dir().join("go/main.go")).unwrap();
        for k in KERNELS {
            assert!(erl.contains(&format!("\"{k}\" ->")), "erl misses {k}");
            assert!(go.contains(&format!("case \"{k}\":")), "go misses {k}");
        }
        // The Erlang side must not depend on `io`/`io_lib`/`timer` (absent from a closed world
        // that only adds `lists`).
        for m in ["io:", "io_lib:", "timer:"] {
            assert!(!erl.contains(m), "beamc_bench.erl calls {m}");
        }
    }
}
