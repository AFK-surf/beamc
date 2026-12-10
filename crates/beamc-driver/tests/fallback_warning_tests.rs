//! A whole-program optimizer fallback is not silent: `beamc` warns on stderr (stage, IR rule,
//! function) and marks the build summary.
//!
//! `fallback_fixtures/xmerl_sax_parser_latin1.beam` (OTP 29 xmerl 2.2) currently falls back:
//! inlining `parse_pe_reference/2` into `parse_doctype_decl/2` leaves a `BsStartMatch` on a
//! match context whose failure path conses the context, which the IR contract rejects as an
//! escape after inline/tco. When the optimizer fix lands, this test flips to asserting that no
//! warning is printed.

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

#[test]
fn whole_program_fallback_is_reported() {
    for cache in [false, true] {
        let dir = work(if cache { "cas" } else { "plain" });
        let (ok, err) = build(&dir, cache);
        assert!(ok, "build failed: {err}");
        assert!(
            err.contains("beamc: warning: optimizer falls back for the whole program (IR contract after inline/tco: binary match context escapes to non-match use"),
            "no fallback warning (cache {cache}): {err}"
        );
        assert!(err.contains("xmerl_sax_parser_latin1:parse_doctype_decl/2"), "function not named: {err}");
        if cache {
            assert!(err.contains("OPTIMIZER FELL BACK: program compiled unoptimized"), "summary not marked: {err}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
