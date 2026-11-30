//! `beamc-bench`: runs the Go / BeamAsm / beamc kernels on this machine and
//! writes `results.json` + `results.md`.
//!
//! ```text
//! cargo run -p beamc-bench --release -- [--out DIR] [--only fib,ring_100k] [--repeat N]
//!     [--go PATH] [--erl PATH] [--erlc PATH] [--beamc-exe PATH]
//! ```

use beamc_bench::*;
use std::path::PathBuf;

fn which(name: &str) -> Option<PathBuf> {
    std::env::var_os("PATH").and_then(|p| {
        std::env::split_paths(&p)
            .map(|d| d.join(name))
            .find(|p| p.is_file())
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // Default to the workspace `target/` so build outputs are never inside a tracked directory.
    let mut out = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/beamc-bench");
    let mut only: Option<Vec<String>> = None;
    let mut repeat: Option<u32> = None;
    let mut go = which("go");
    let mut erl = which("erl");
    let mut erlc = which("erlc");
    let mut beamc_exe = None;
    let mut i = 0;
    while i < args.len() {
        let v = args.get(i + 1).cloned();
        match args[i].as_str() {
            "--out" => out = PathBuf::from(v.expect("--out DIR")),
            "--only" => {
                only = Some(
                    v.expect("--only K1,K2")
                        .split(',')
                        .map(str::to_owned)
                        .collect(),
                )
            }
            "--repeat" => repeat = Some(v.expect("--repeat N").parse().expect("number")),
            "--go" => go = v.map(PathBuf::from),
            "--erl" => erl = v.map(PathBuf::from),
            "--erlc" => erlc = v.map(PathBuf::from),
            "--beamc-exe" => beamc_exe = v.map(PathBuf::from),
            "-h" | "--help" => {
                println!("usage: beamc-bench [--out DIR] [--only K1,K2] [--repeat N] [--go P] [--erl P] [--erlc P] [--beamc-exe P]");
                println!("kernels: {}", KERNELS.join(", "));
                return;
            }
            other => {
                eprintln!("unknown argument {other}");
                std::process::exit(2);
            }
        }
        i += 2;
    }
    let (Some(go), Some(erl), Some(erlc)) = (go, erl, erlc) else {
        eprintln!("beamc-bench needs `go`, `erl` and `erlc` (on PATH or via --go/--erl/--erlc)");
        std::process::exit(2);
    };
    let tools = Tools {
        go,
        erl,
        erlc,
        beamc_exe,
    };
    std::fs::create_dir_all(&out).expect("create --out dir");
    let out = out.canonicalize().expect("canonical --out dir");
    if let Err(e) = build(&tools, &out) {
        eprintln!("build failed: {e}");
        std::process::exit(1);
    }
    let host = host_info(&tools);
    let mut results = Vec::new();
    for k in KERNELS {
        if only.as_ref().is_some_and(|o| !o.iter().any(|x| x == k)) {
            continue;
        }
        let reps = repeat.unwrap_or_else(|| default_repeats(k));
        let mut r = KernelResult {
            kernel: k.to_owned(),
            ..Default::default()
        };
        for imp in [Impl::Go, Impl::BeamAsm, Impl::Beamc] {
            eprintln!("running {k} on {} ({reps} repeats)…", imp.label());
            r.runs.insert(imp, run_kernel(imp, &tools, &out, k, reps));
        }
        if !r.checksums_agree() {
            eprintln!("WARNING: {k}: implementations disagree on the checksum");
        }
        results.push(r);
    }
    let md = render_markdown(&host, &results);
    std::fs::write(out.join("results.md"), &md).expect("write results.md");
    std::fs::write(out.join("results.json"), render_json(&host, &results))
        .expect("write results.json");
    println!("{md}");
    eprintln!("wrote {}/results.{{md,json}}", out.display());
}
