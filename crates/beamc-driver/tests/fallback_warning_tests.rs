//! A whole-program optimizer fallback is not silent: `beamc` warns on stderr (stage, IR rule,
//! function) and marks the build summary, and never caches the fallen-back object as a whole.
//!
//! `fallback_fixtures/xmerl_sax_parser_latin1.beam` (OTP 29 xmerl 2.2) used to fall back:
//! inlining `parse_pe_reference/2` into `parse_doctype_decl/2` left a `BsStartMatch` on a match
//! context whose failure path conses the context, which the IR contract rejected as an escape
//! after inline/tco. `opt::bsm::resume_known_starts` removes such starts, so it is now
//! optimized: no warning, no fallback mark, and a rebuild with the same cache is a program hit.

use std::path::{Path, PathBuf};
use std::process::Command;

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fallback_fixtures/xmerl_sax_parser_latin1.beam")
}

fn work(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("beamc-fallback-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("work dir");
    dir
}

fn build(dir: &Path, cache: bool) -> (bool, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cmd.args(["--target", "linux-x86_64", "--emit", "obj", "-o"]).arg(dir.join("out.o"));
    if cache {
        cmd.arg("--cache-dir").arg(dir.join("cas"));
    }
    let o = cmd.arg(fixture()).output().expect("run beamc");
    (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
}

fn assert_optimized(err: &str, what: &str) {
    assert!(!err.contains("optimizer falls back"), "fallback warning ({what}): {err}");
    assert!(!err.contains("OPTIMIZER FELL BACK"), "summary marked as fallen back ({what}): {err}");
}

#[test]
fn xmerl_is_optimized_without_warning() {
    let dir = work("plain");
    let (ok, err) = build(&dir, false);
    assert!(ok, "build failed: {err}");
    assert_optimized(&err, "no cache");
    let _ = std::fs::remove_dir_all(&dir);
}

/// An optimized program is cached as a whole again: the second build is a program hit.
#[test]
fn optimized_program_is_cached() {
    let dir = work("cas");
    let (ok, err) = build(&dir, true);
    assert!(ok, "first build failed: {err}");
    assert_optimized(&err, "first cached build");
    let (ok, err) = build(&dir, true);
    assert!(ok, "second build failed: {err}");
    assert!(err.contains("program-hit"), "second build not served from the whole-program cache: {err}");
    let _ = std::fs::remove_dir_all(&dir);
}
