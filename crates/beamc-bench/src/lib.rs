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
                .ok_or("beamc-driver does not emit executables yet")?;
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
    match v {
        Some(x) if x >= 100.0 => format!("{x:.0} {unit}"),
        Some(x) if x >= 10.0 => format!("{x:.1} {unit}"),
        Some(x) => format!("{x:.2} {unit}"),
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
    let errors: Vec<String> = results
        .iter()
        .flat_map(|r| {
            r.runs.iter().filter_map(move |(imp, v)| {
                v.as_ref()
                    .err()
                    .map(|e| format!("- `{}` {}: {e}", r.kernel, imp.label()))
            })
        })
        .collect();
    if !errors.is_empty() {
        let _ = writeln!(md, "\n## Not run\n");
        for e in errors {
            let _ = writeln!(md, "{e}");
        }
    }
    md
}

/// Renders a JSON document of all raw records.
pub fn render_json(host: &Record, results: &[KernelResult]) -> String {
    let obj = |r: &Record| -> String {
        let fields: Vec<String> = r
            .iter()
            .map(|(k, v)| {
                if v.parse::<f64>().is_ok() {
                    format!("\"{k}\":{v}")
                } else {
                    format!(
                        "\"{k}\":\"{}\"",
                        v.replace('\\', "\\\\").replace('"', "\\\"")
                    )
                }
            })
            .collect();
        format!("{{{}}}", fields.join(","))
    };
    let mut kernels = Vec::new();
    for r in results {
        let mut runs = Vec::new();
        for (imp, v) in &r.runs {
            match v {
                Ok(rec) => runs.push(format!("\"{}\":{}", imp.label(), obj(rec))),
                Err(e) => runs.push(format!(
                    "\"{}\":{{\"error\":\"{}\"}}",
                    imp.label(),
                    e.replace('"', "'")
                )),
            }
        }
        kernels.push(format!("\"{}\":{{{}}}", r.kernel, runs.join(",")));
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
            Err("beamc-driver does not emit executables yet".into()),
        );
        assert!(r.checksums_agree());
        assert_eq!(r.ns_per_op(Impl::BeamAsm), Some(6e8));
        let md = render_markdown(&Record::new(), &[r.clone()]);
        assert!(
            md.contains("| `fib` | 200 ms | 600 ms | n/a | 3.00× | n/a | equal |"),
            "{md}"
        );
        let js = render_json(&Record::new(), &[r]);
        assert!(js.contains("\"Go\":{\"bench\":\"fib\""));
    }
}
