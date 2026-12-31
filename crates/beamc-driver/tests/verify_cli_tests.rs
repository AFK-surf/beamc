//! `--verify-encoded` at the command line: with a warm `--cache-dir`, the CLI's own
//! whole-object caches (pre-tree-shake object, executable object) are not reused and the
//! validator runs; a Wasm target is refused instead of passing unvalidated.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/e2e_fixtures/e2e_arith.beam")
}

fn work(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("beamc-verify-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("work dir");
    dir
}

fn beamc(args: &[&str], dir: &Path, verify: bool) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cmd.env_remove("BEAMC_VERIFY_ENCODED");
    cmd.args(["--emit", "obj", "--timings", "--cache-dir"]).arg(dir.join("cas"));
    if verify {
        cmd.arg("--verify-encoded");
    }
    cmd.args(args).arg("-o").arg(dir.join("out.o")).arg(fixture());
    cmd.output().expect("run beamc")
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// Build twice without the switch (the second build must hit `hit`), then with it: the cached
/// object must not be served and the validator must run.
fn check_cache_bypassed(name: &str, args: &[&str], hit: &str) {
    let dir = work(name);
    for _ in 0..2 {
        let o = beamc(args, &dir, false);
        assert!(o.status.success(), "{name}: unverified build failed: {}", stderr(&o));
    }
    let warm = beamc(args, &dir, false);
    assert!(stderr(&warm).contains(hit), "{name}: the warm build should report {hit}: {}", stderr(&warm));
    let unverified = std::fs::read(dir.join("out.o")).expect("object");
    let o = beamc(args, &dir, true);
    let err = stderr(&o);
    assert!(o.status.success(), "{name}: verified build failed: {err}");
    assert!(!err.contains("-hit"), "{name}: a cached object was reused with --verify-encoded: {err}");
    assert!(err.contains("V6.verify.finish"), "{name}: the validator did not run: {err}");
    let verified = std::fs::read(dir.join("out.o")).expect("object");
    assert_eq!(verified, unverified, "{name}: object bytes differ");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn pre_tree_shake_object_cache_is_bypassed() {
    check_cache_bypassed(
        "treeshake",
        &["--tree-shake", "--keep-module", "e2e_arith"],
        "pre-treeshake-hit",
    );
}

#[test]
fn executable_object_cache_is_bypassed() {
    check_cache_bypassed("exe", &["--entry", "e2e_arith:main"], "exe-object-hit");
}

#[test]
fn wasm_target_is_refused() {
    let dir = work("wasm");
    let o = Command::new(env!("CARGO_BIN_EXE_beamc"))
        .env_remove("BEAMC_VERIFY_ENCODED")
        .args(["--target", "wasm32-wasip1", "--verify-encoded", "-o"])
        .arg(dir.join("out.wasm"))
        .arg(fixture())
        .output()
        .expect("run beamc");
    let err = stderr(&o);
    assert!(!o.status.success(), "a Wasm build with --verify-encoded must fail: {err}");
    assert!(err.contains("verify_encoded validates native targets only"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}
