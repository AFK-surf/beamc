//! `beamc-corpus`: real-corpus audit of the full `beamc` pipeline.
//!
//! ```text
//! cargo run -p beamc-bench --release --bin beamc-corpus -- \
//!     [--otp] [--otp-closed-world APP1,APP2] [--dir NAME=DIR]... [--group NAME=DIR]...
//!     [--scale DIR --scale-steps 10,20,40] [--threads N] [--out DIR]
//! ```
//!
//! * `--otp`: every `.beam` of the OTP installation of `erl` on `PATH` (one unit per module).
//! * `--otp-closed-world APPS`: the listed OTP applications compiled together as one unit.
//! * `--dir NAME=DIR`: every `.beam` under `DIR`, one unit per module.
//! * `--group NAME=DIR`: all `.beam` under `DIR` compiled together as one closed-world unit.
//! * `--scale DIR`: whole-program scaling of lift / oracle plan / V3 optimize on the first N
//!   modules (sorted by name) of `DIR`, for each N of `--scale-steps`.
//!
//! Writes `corpus-<NAME>.{json,md}` and `coverage.md` (BIF / `PrimOp` / runtime-symbol coverage
//! against `beamrt`) under `--out` (default `<workspace>/target/beamc-corpus`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use beamc_bench::corpus::*;

fn usage() -> ! {
    eprintln!(
        "usage: beamc-corpus [--otp] [--otp-closed-world APPS] [--dir NAME=DIR]... [--group NAME=DIR]... [--scale DIR [--scale-steps N1,N2]] [--threads N] [--out DIR]"
    );
    std::process::exit(2);
}

fn otp_root() -> Option<PathBuf> {
    let out = Command::new("erl")
        .args([
            "-noshell",
            "-eval",
            "io:format(\"~nOTP_ROOT=~s~n\", [code:root_dir()]), halt().",
        ])
        .output()
        .ok()?;
    // `erl` may print warnings (e.g. a missing libsctp) on stdout before our line.
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .find_map(|l| l.trim().strip_prefix("OTP_ROOT=").map(PathBuf::from))
}

fn named(v: &str) -> (String, PathBuf) {
    match v.split_once('=') {
        Some((n, d)) => (n.to_owned(), PathBuf::from(d)),
        None => usage(),
    }
}

/// Global symbols defined by `libbeamrt.a` (`nm -g --defined-only`), building the static library
/// (`cargo build --profile runtime -p beamrt-static`) when it is missing. Returns the source of the list too.
fn beamrt_symbols(ws: &Path) -> (BTreeSet<String>, String) {
    let lib = ws.join("target/runtime/libbeamrt.a");
    if !lib.is_file() {
        let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let _ = Command::new(cargo)
            .current_dir(ws)
            .args(["build", "--profile", "runtime", "-p", "beamrt-static"])
            .status();
    }
    let out = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&lib)
        .output();
    let mut syms = BTreeSet::new();
    if let Ok(o) = out {
        for l in String::from_utf8_lossy(&o.stdout).lines() {
            let mut it = l.split_whitespace().rev();
            if let (Some(name), Some(kind)) = (it.next(), it.next()) {
                if kind.len() == 1 && kind != "U" {
                    syms.insert(name.trim_start_matches('_').to_owned());
                    syms.insert(name.to_owned());
                }
            }
        }
    }
    let src = if syms.is_empty() {
        "unavailable (no `nm` or libbeamrt.a)".to_owned()
    } else {
        format!("`nm -g --defined-only {}`", lib.display())
    };
    (syms, src)
}

/// `file:line` of the first `.rs` line under `src` containing `needle` (to locate error sites).
fn locate(src: &Path, needle: &str) -> Option<String> {
    if needle.len() < 8 {
        return None;
    }
    let mut stack = vec![src.to_path_buf()];
    let mut files = Vec::new();
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "rs") {
                files.push(p);
            }
        }
    }
    files.sort();
    for p in files {
        let s = std::fs::read_to_string(&p).unwrap_or_default();
        if let Some((n, _)) = s.lines().enumerate().find(|(_, l)| l.contains(needle)) {
            let root = src.parent()?.parent()?.parent()?;
            let rel = p.strip_prefix(root).unwrap_or(&p);
            return Some(format!("{}:{}", rel.display(), n + 1));
        }
    }
    None
}

/// Whole-program scaling: lift, oracle planning and the verified optimizer on growing prefixes
/// of the (name-sorted) modules of `dir`.
fn scale(dir: &Path, steps: &[usize]) -> String {
    use beamc_core::beam::{decode_module, BeamProgram};
    let beams = find_beams(dir);
    let mut md = format!(
        "## Whole-program scaling on `{}` ({} modules)\n\n| modules | functions | lift | oracle plan | V3 optimize | optimizer fell back | result |\n|---|---|---|---|---|---|---|\n",
        dir.display(),
        beams.len()
    );
    for &n in steps {
        let files = &beams[..n.min(beams.len())];
        let mut mods = Vec::new();
        for f in files {
            match std::fs::read(f)
                .map_err(|e| e.to_string())
                .and_then(|b| decode_module(&b).map_err(|e| e.message))
            {
                Ok(m) => mods.push(m),
                Err(e) => eprintln!("scale: skip {}: {e}", f.display()),
            }
        }
        let beam = BeamProgram { modules: mods };
        let t = Instant::now();
        let ssa = match beamc_core::ssa::lift_program(&beam) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(md, "| {n} | – | lift error: {} | | | | |", e.message);
                continue;
            }
        };
        let tl = t.elapsed();
        let t = Instant::now();
        let w = std::panic::catch_unwind(|| beamc_oracle::plan_program(&beam, &ssa));
        let tp = t.elapsed();
        let Ok(w) = w else {
            let _ = writeln!(
                md,
                "| {n} | {} | {tl:.2?} | panic | | | |",
                ssa.functions.len()
            );
            continue;
        };
        let t = Instant::now();
        let r = std::panic::catch_unwind(|| beamc_core::opt::optimize_program_with_stats(&ssa, &w));
        let to = t.elapsed();
        let (fb, res) = match r {
            Ok(Ok((_, st))) => (st.fell_back.to_string(), "ok".to_owned()),
            Ok(Err(e)) => ("–".into(), format!("error: {}", e.message)),
            Err(_) => ("–".into(), "panic".into()),
        };
        let _ = writeln!(
            md,
            "| {} | {} | {tl:.2?} | {tp:.2?} | {to:.2?} | {fb} | {res} |",
            files.len(),
            ssa.functions.len()
        );
        eprintln!("scale: {} modules done", files.len());
    }
    md
}

struct Corpus {
    name: String,
    units: Vec<Unit>,
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let ws = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root");
    let mut out = ws.join("target/beamc-corpus");
    let mut threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut corpora: Vec<Corpus> = Vec::new();
    let mut scale_dir: Option<PathBuf> = None;
    let mut scale_steps: Vec<usize> = vec![10, 20, 40, 80];
    let mut i = 0;
    while i < args.len() {
        let v = args.get(i + 1).cloned();
        match args[i].as_str() {
            "--otp" => {
                let root = otp_root().unwrap_or_else(|| {
                    eprintln!("--otp: `erl` not found on PATH");
                    std::process::exit(2)
                });
                corpora.push(Corpus {
                    name: "otp".into(),
                    units: find_beams(&root.join("lib"))
                        .iter()
                        .map(|p| Unit::single(p))
                        .collect(),
                });
                i += 1;
                continue;
            }
            "--otp-closed-world" => {
                let apps = v.unwrap_or_else(|| usage());
                let root = otp_root().unwrap_or_else(|| {
                    eprintln!("--otp-closed-world: `erl` not found on PATH");
                    std::process::exit(2)
                });
                let beams = find_beams(&root.join("lib"));
                let world: Vec<PathBuf> = beams
                    .into_iter()
                    .filter(|p| {
                        let app = p
                            .parent()
                            .and_then(|d| d.parent())
                            .and_then(|d| d.file_name())
                            .map(|n| n.to_string_lossy().into_owned())
                            .unwrap_or_default();
                        apps.split(',').any(|a| app.starts_with(&format!("{a}-")))
                    })
                    .collect();
                corpora.push(Corpus {
                    name: "otp-closed-world".into(),
                    units: vec![Unit {
                        name: apps.replace(',', "+"),
                        files: world,
                    }],
                });
            }
            "--scale" => scale_dir = Some(PathBuf::from(v.unwrap_or_else(|| usage()))),
            "--scale-steps" => {
                scale_steps = v
                    .unwrap_or_else(|| usage())
                    .split(',')
                    .map(|x| x.parse().unwrap_or_else(|_| usage()))
                    .collect()
            }
            "--dir" => {
                let (n, d) = named(&v.unwrap_or_else(|| usage()));
                corpora.push(Corpus {
                    name: n,
                    units: find_beams(&d).iter().map(|p| Unit::single(p)).collect(),
                });
            }
            "--group" => {
                let (n, d) = named(&v.unwrap_or_else(|| usage()));
                corpora.push(Corpus {
                    name: n.clone(),
                    units: vec![Unit {
                        name: n,
                        files: find_beams(&d),
                    }],
                });
            }
            "--threads" => threads = v.and_then(|x| x.parse().ok()).unwrap_or_else(|| usage()),
            "--out" => out = PathBuf::from(v.unwrap_or_else(|| usage())),
            _ => usage(),
        }
        i += 2;
    }
    if corpora.is_empty() && scale_dir.is_none() {
        usage();
    }
    std::fs::create_dir_all(&out).expect("create --out");
    if let Some(dir) = &scale_dir {
        let md = scale(dir, &scale_steps);
        std::fs::write(out.join("scale.md"), &md).unwrap();
        println!("{md}");
        if corpora.is_empty() {
            return;
        }
    }
    let core_src = ws.join("crates/beamc-core/src");
    let mut all: Vec<UnitReport> = Vec::new();
    let mut index = String::new();
    for c in &corpora {
        eprintln!(
            "corpus {}: {} units on {threads} threads",
            c.name,
            c.units.len()
        );
        let t0 = Instant::now();
        let reports = run_units(&c.units, threads, true);
        let wall = t0.elapsed().as_nanos();
        let s = summarize(&reports, wall, threads);
        let mut md = render_markdown(&c.name, &reports, &s);
        let groups = group_failures(&reports);
        if !groups.is_empty() {
            let _ = writeln!(md, "\n#### Failure sites and full example lists\n");
            for (gi, g) in groups.iter().enumerate() {
                let raw = reports
                    .iter()
                    .find(|r| r.name == g.units[0])
                    .and_then(|r| r.failure.as_ref())
                    .map(|f| f.message.clone())
                    .unwrap_or_default();
                let site = if raw.contains(" at ") {
                    raw.rsplit(" at ").next().map(str::to_owned)
                } else {
                    locate(&core_src, &raw)
                };
                let _ = writeln!(
                    md,
                    "{}. `{}` — site: {} — first message: `{}`\n   - units ({}): {}",
                    gi + 1,
                    g.message.replace('\n', " "),
                    site.unwrap_or_else(|| "?".into()),
                    raw.replace('\n', " "),
                    g.units.len(),
                    g.units.join(", ")
                );
            }
        }
        std::fs::write(out.join(format!("corpus-{}.md", c.name)), &md).unwrap();
        std::fs::write(
            out.join(format!("corpus-{}.json", c.name)),
            render_json(&c.name, &reports, &s),
        )
        .unwrap();
        println!("{md}");
        index.push_str(&md);
        if c.name != "otp-closed-world" {
            all.extend(reports);
        }
    }
    // Coverage of BIFs / PrimOps / runtime symbols against beamrt.
    let implemented: BTreeSet<String> = beamrt::bif::BIFS
        .iter()
        .map(|b| format!("{}:{}/{}", b.module, b.name, b.arity))
        .collect();
    let mut bif_users: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut prim_total: BTreeMap<String, (u32, u32, usize)> = BTreeMap::new();
    let mut syms: BTreeMap<String, usize> = BTreeMap::new();
    let mut ext: BTreeMap<String, usize> = BTreeMap::new();
    for r in &all {
        for b in &r.bifs {
            bif_users.entry(b.clone()).or_default().push(r.name.clone());
        }
        for (p, n) in &r.prims {
            let e = prim_total.entry(p.clone()).or_default();
            e.0 += n;
            e.2 += 1;
        }
        for (p, n) in &r.runtime_prims {
            prim_total.entry(p.clone()).or_default().1 += n;
        }
        for s in &r.undefined_symbols {
            *syms.entry(s.clone()).or_default() += 1;
        }
        for e in &r.external_calls {
            *ext.entry(e.clone()).or_default() += 1;
        }
    }
    let (rt_syms, rt_src) = beamrt_symbols(&ws);
    let mut cov = String::new();
    let called = bif_users.len();
    let have = bif_users
        .keys()
        .filter(|b| implemented.contains(*b))
        .count();
    let calls_total: usize = bif_users.values().map(Vec::len).sum();
    let calls_have: usize = bif_users
        .iter()
        .filter(|(b, _)| implemented.contains(*b))
        .map(|(_, u)| u.len())
        .sum();
    let _ = writeln!(cov, "# BIF / PrimOp / runtime-symbol coverage\n");
    let _ = writeln!(
        cov,
        "Units: {} (all per-module corpora). beamrt `bif::BIFS` registry: {} entries.\n",
        all.len(),
        implemented.len()
    );
    let _ = writeln!(
        cov,
        "- Distinct BIF MFAs called (`CallBif`/`TailCallBif` after lifting): **{called}**, implemented in beamrt: **{have} ({})**.",
        pct(have, called)
    );
    let _ = writeln!(
        cov,
        "- (unit, BIF) call pairs: {calls_total}, resolved by beamrt: {calls_have} ({}).",
        pct(calls_have, calls_total)
    );
    let fully = all
        .iter()
        .filter(|r| r.passed_stage(Stage::Lift) && r.bifs.iter().all(|b| implemented.contains(b)))
        .count();
    let lifted = all.iter().filter(|r| r.passed_stage(Stage::Lift)).count();
    let _ = writeln!(
        cov,
        "- Lifted units whose every BIF is implemented: {fully}/{lifted} ({}).\n",
        pct(fully, lifted)
    );
    let _ = writeln!(cov, "## BIF matrix (sorted by number of calling units)\n");
    let _ = writeln!(cov, "| BIF | units | beamrt | example caller |");
    let _ = writeln!(cov, "|---|---|---|---|");
    let mut rows: Vec<(&String, &Vec<String>)> = bif_users.iter().collect();
    rows.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(b.0)));
    for (b, u) in rows {
        let _ = writeln!(
            cov,
            "| `{}` | {} | {} | {} |",
            b,
            u.len(),
            if implemented.contains(b) {
                "yes"
            } else {
                "**missing**"
            },
            u[0]
        );
    }
    let _ = writeln!(cov, "\n## PrimOp usage (lifted SSA) and runtime dispatch\n");
    let _ = writeln!(
        cov,
        "Runtime-dispatched = selected as `call beamrt_prim(ctx, desc, nargs)` (linux-x86_64 selection). \
         `beamrt_prim` exported by beamrt: **{}**.\n",
        if rt_syms.contains("beamrt_prim") { "yes" } else { "no" }
    );
    let _ = writeln!(cov, "| PrimOp | occurrences | units | via beamrt_prim |");
    let _ = writeln!(cov, "|---|---|---|---|");
    let mut prows: Vec<_> = prim_total.iter().collect();
    prows.sort_by_key(|p| std::cmp::Reverse(p.1 .0));
    for (p, (n, rt, u)) in prows {
        let _ = writeln!(cov, "| `{p}` | {n} | {u} | {rt} |");
    }
    let _ = writeln!(cov, "\n## Runtime symbols referenced by compiled objects\n");
    let _ = writeln!(cov, "Defined symbols of the runtime from {rt_src}.\n");
    let _ = writeln!(cov, "| symbol | units | defined by libbeamrt.a |");
    let _ = writeln!(cov, "|---|---|---|");
    for (s, n) in &syms {
        let _ = writeln!(
            cov,
            "| `{s}` | {n} | {} |",
            if rt_syms.contains(s) { "yes" } else { "**no**" }
        );
    }
    let _ = writeln!(
        cov,
        "\n## Calls leaving each unit (`CallApply` with constant M:F, top 40 of {})\n",
        ext.len()
    );
    let mut erows: Vec<_> = ext.iter().collect();
    erows.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    for (e, n) in erows.into_iter().take(40) {
        let _ = writeln!(cov, "- `{e}`: {n} units");
    }
    std::fs::write(out.join("coverage.md"), &cov).unwrap();
    println!("{cov}");
    eprintln!(
        "wrote {}/{{corpus-*.md,corpus-*.json,coverage.md}}",
        out.display()
    );
}
