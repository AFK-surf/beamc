//! `beamc-bench`: runs the Go / BeamAsm / beamc kernels on this machine and
//! writes `results.json` + `results.md`.
//!
//! ```text
//! cargo run -p beamc-bench --release -- [--out DIR] [--only fib,ring_100k] [--repeat N]
//!     [--go PATH] [--erl PATH] [--erlc PATH]
//!     [--beamc-exe PATH | --beamc-compile [--beamc PATH] [--beamrt-lib PATH] [--beamc-with lists]]
//! ```
//!
//! All outputs (Go binary, `.beam`, beamc executable and CAS cache, reports) go under `--out`
//! (default `<workspace>/target/beamc-bench`); directories inside the source tree are refused.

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
    let cli = parse_args(&args).unwrap_or_else(|e| {
        eprintln!("{e}\n{USAGE}");
        std::process::exit(2);
    });
    if cli.help {
        println!("{USAGE}");
        println!("kernels: {}", KERNELS.join(", "));
        return;
    }
    if let Err(e) = check_out_dir(&workspace_root(), &cli.out) {
        eprintln!("{e}");
        std::process::exit(2);
    }
    let (Some(go), Some(erl), Some(erlc)) = (
        cli.go.clone().or_else(|| which("go")),
        cli.erl.clone().or_else(|| which("erl")),
        cli.erlc.clone().or_else(|| which("erlc")),
    ) else {
        eprintln!("beamc-bench needs `go`, `erl` and `erlc` (on PATH or via --go/--erl/--erlc)");
        std::process::exit(2);
    };
    let mut tools = Tools {
        go,
        erl,
        erlc,
        beamc_exe: cli.beamc_exe.clone(),
    };
    std::fs::create_dir_all(&cli.out).expect("create --out dir");
    let out = cli.out.canonicalize().expect("canonical --out dir");
    let bench_beam = match build(&tools, &out) {
        Ok((_, beam)) => beam,
        Err(e) => {
            eprintln!("build failed: {e}");
            std::process::exit(1);
        }
    };
    // A failed beamc build is reported per kernel; Go and BeamAsm still run.
    let mut beamc_error = None;
    if let Some(cfg) = &cli.beamc_compile {
        eprintln!(
            "compiling beamc_bench with beamc (closed world: beamc_bench + {})…",
            cfg.with.join(", ")
        );
        match build_beamc_exe(&tools, cfg, &out, &bench_beam) {
            Ok(exe) => tools.beamc_exe = Some(exe),
            Err(e) => {
                eprintln!("beamc compile failed: {e}");
                beamc_error = Some(format!("beamc compile failed: {e}"));
            }
        }
    }
    let host = host_info(&tools);
    let mut results = Vec::new();
    for k in KERNELS {
        if cli.only.as_ref().is_some_and(|o| !o.iter().any(|x| x == k)) {
            continue;
        }
        let reps = cli.repeat.unwrap_or_else(|| default_repeats(k));
        let mut r = KernelResult {
            kernel: k.to_owned(),
            ..Default::default()
        };
        for imp in [Impl::Go, Impl::BeamAsm, Impl::Beamc] {
            if imp == Impl::Beamc {
                if let Some(e) = &beamc_error {
                    r.runs.insert(imp, Err(e.clone()));
                    continue;
                }
            }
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
