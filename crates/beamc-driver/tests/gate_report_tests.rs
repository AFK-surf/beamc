//! Per-function gate report (`BEAMC_GATE_REPORT=<path>`): one TSV row per selected function
//! with the linear checker's and `verify_selection`'s verdicts, `cached` rows for code reused
//! from the backend cache, and one `*` row for a whole object served from the cache.
//!
//! The report path and the gate modes are read once per process, so each case runs in a child
//! process of this test binary with its own environment.

use beamc_core::Target;
use std::path::{Path, PathBuf};

const CHILD: &str = "BEAMC_GATE_REPORT_TEST_CHILD";

fn fixture() -> Vec<u8> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures/binarytrees.beam");
    std::fs::read(p).expect("binarytrees.beam")
}

fn scratch(name: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!("beamc-gate-report-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

/// The rows of a report (header checked and dropped), split into fields.
fn rows(path: &Path) -> Vec<Vec<String>> {
    let text = std::fs::read_to_string(path).expect("gate report written");
    let mut lines = text.lines();
    assert_eq!(
        lines.next(),
        Some(beamc_driver::pipeline::GATE_REPORT_HEADER)
    );
    lines
        .map(|l| {
            let f: Vec<String> = l.split('\t').map(str::to_owned).collect();
            assert_eq!(f.len(), 7, "row {l:?}");
            f
        })
        .collect()
}

fn verdict_ok(v: &str) -> bool {
    v == "accepted" || v.starts_with("uncovered:") || v.starts_with("mismatch:")
}

/// Runs `case` in a child with `env`, returning the report path.
fn child(case: &str, env: &[(&str, &str)]) -> PathBuf {
    let dir = scratch(case);
    let report = dir.join("gates.tsv");
    let mut cmd = std::process::Command::new(std::env::current_exe().unwrap());
    cmd.args(["--exact", "gate_report_rows", "--nocapture"])
        .env(CHILD, case)
        .env("BEAMC_GATE_REPORT", &report)
        .env("BEAMC_GATE_REPORT_TEST_DIR", &dir)
        .env_remove("BEAMC_LINEAR_CHECK")
        .env_remove("BEAMC_VERIFY_SELECTION");
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "{case}: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    report
}

fn run_child(case: &str) {
    let beam = fixture();
    let raw: &[&[u8]] = &[&beam];
    let dir = PathBuf::from(std::env::var_os("BEAMC_GATE_REPORT_TEST_DIR").unwrap());
    match case {
        "uncached" => {
            for t in [Target::LinuxX86_64, Target::LinuxAArch64] {
                beamc_driver::compile_beams(raw, t, true).expect("compile");
            }
        }
        "cached" => {
            let cache = beamc_driver::cas::Cas::open(dir.join("cas")).unwrap();
            let t = Target::LinuxX86_64;
            beamc_driver::compile_beams_with_cache(raw, t, true, Some(&cache)).expect("seed");
            beamc_driver::compile_beams_with_cache(raw, t, true, Some(&cache)).expect("reuse");
            let (_, first) =
                beamc_driver::compile_beams_cas(raw, t, true, &cache, b"gate").unwrap();
            let (_, second) =
                beamc_driver::compile_beams_cas(raw, t, true, &cache, b"gate").unwrap();
            assert!(!first.program_hit && second.program_hit);
        }
        other => panic!("unknown case {other}"),
    }
}

#[test]
fn gate_report_rows() {
    if let Ok(case) = std::env::var(CHILD) {
        run_child(&case);
        return;
    }

    // Both gates in report mode: every selected function has a verdict from each.
    let report = child("uncached", &[("BEAMC_VERIFY_SELECTION", "report")]);
    let rs = rows(&report);
    for target in ["x86_64-linux", "aarch64-linux"] {
        let of: Vec<&Vec<String>> = rs.iter().filter(|r| r[2] == target).collect();
        assert!(of.len() > 2, "{target}: {rs:?}");
        for r in &of {
            assert_eq!(r[0], "binarytrees", "{r:?}");
            assert!(
                r[1].starts_with("binarytrees:") && r[1].contains('/'),
                "{r:?}"
            );
            assert!(verdict_ok(&r[3]) && verdict_ok(&r[4]), "{r:?}");
            let mi = r[1] == "binarytrees:module_info/0" || r[1] == "binarytrees:module_info/1";
            assert_eq!(r[5], if mi { "1" } else { "0" }, "{r:?}");
        }
        // `module_info/0,1` are tail calls of F0 builtins: inside the linear fragment.
        for name in ["binarytrees:module_info/0", "binarytrees:module_info/1"] {
            let r = of.iter().find(|r| r[1] == name).expect(name);
            assert_eq!(r[3], "accepted", "{r:?}");
        }
        // Clones keep their origin's name: rows are unique by (function, index), and the
        // indices of one target are 0..n.
        let mut keys: Vec<(&str, usize)> = of
            .iter()
            .map(|r| (r[1].as_str(), r[6].parse::<usize>().expect("index")))
            .collect();
        keys.sort_unstable();
        keys.dedup();
        assert_eq!(keys.len(), of.len(), "one row per function and target");
        let mut idx: Vec<usize> = keys.iter().map(|k| k.1).collect();
        idx.sort_unstable();
        assert_eq!(idx, (0..of.len()).collect::<Vec<_>>());
    }

    // Gates off: the linear checker still labels every function, `verify_selection` did not
    // run; reused backend code is `cached`, a whole cached object one `*` row.
    let report = child("cached", &[]);
    let rs = rows(&report);
    let checked: Vec<_> = rs
        .iter()
        .filter(|r| r[0] != "*" && r[3] != "cached")
        .collect();
    let cached: Vec<_> = rs
        .iter()
        .filter(|r| r[0] != "*" && r[3] == "cached")
        .collect();
    assert!(!checked.is_empty() && !cached.is_empty(), "{rs:?}");
    for r in &checked {
        assert!(verdict_ok(&r[3]), "{r:?}");
        assert_eq!(r[4], "-", "{r:?}");
    }
    for r in &cached {
        assert_eq!(r[4], "cached", "{r:?}");
    }
    let mut seeded: Vec<&str> = checked.iter().map(|r| r[1].as_str()).collect();
    let mut reused: Vec<&str> = cached.iter().map(|r| r[1].as_str()).collect();
    for r in &cached {
        assert!(r[6].parse::<usize>().is_ok(), "{r:?}");
    }
    seeded.sort_unstable();
    reused.sort_unstable();
    reused.dedup();
    assert!(
        reused.iter().all(|n| seeded.binary_search(n).is_ok()),
        "{rs:?}"
    );
    let whole: Vec<_> = rs.iter().filter(|r| r[0] == "*").collect();
    assert_eq!(whole.len(), 1, "{rs:?}");
    assert_eq!(
        whole[0][1..],
        [
            "*",
            "x86_64-linux",
            "cached:program",
            "cached:program",
            "-",
            "-"
        ]
        .map(String::from)
    );
}

/// `beamc` with a report at `report`: (success, stderr).
fn beamc_cli(dir: &Path, report: &Path, extra: &[&str]) -> (bool, String) {
    let beam = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures/binarytrees.beam");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args(extra)
        .args(["--emit", "obj", "-o"])
        .arg(dir.join("out.o"))
        .arg(beam)
        .env("BEAMC_GATE_REPORT", report)
        .env_remove("BEAMC_LINEAR_CHECK")
        .env_remove("BEAMC_VERIFY_SELECTION")
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn gate_report_cli_creates_fails_closed_and_refuses_certified() {
    let dir = scratch("cli");

    // A report left by an earlier build is replaced when the build starts.
    let report = dir.join("gates.tsv");
    std::fs::write(&report, "stale\n").unwrap();
    let (ok, err) = beamc_cli(&dir, &report, &[]);
    assert!(ok, "{err}");
    let rs = rows(&report);
    assert!(
        rs.len() > 2 && rs.iter().all(|r| r[0] == "binarytrees"),
        "{rs:?}"
    );

    // `--certified` does not select through the gated pipeline: refused, nothing written.
    let certified = dir.join("certified.tsv");
    let (ok, err) = beamc_cli(&dir, &certified, &["--certified"]);
    assert!(!ok && err.contains("BEAMC_GATE_REPORT"), "{err}");
    assert!(!certified.exists());

    // An I/O error fails the build, reported once.
    let mut unwritable = vec![dir.join("missing-dir").join("gates.tsv")];
    if Path::new("/dev/full").exists() {
        unwritable.push(PathBuf::from("/dev/full"));
    }
    for path in unwritable {
        let (ok, err) = beamc_cli(&dir, &path, &[]);
        assert!(!ok, "{path:?}: {err}");
        assert_eq!(err.matches("the report is incomplete").count(), 1, "{err}");
    }
    let _ = std::fs::remove_dir_all(dir);
}
