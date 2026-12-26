//! Where the tests find a stock OTP 29.1.2, and what they do without one. Test files of other
//! crates include this one by path.

#![allow(dead_code)]

use std::path::{Path, PathBuf};

/// Prints that `what`, a part of a stock OTP 29 installation, is missing; the caller then skips
/// its test. In GitHub Actions it fails the test: there a skipped test would show as passed.
#[track_caller]
pub fn missing(what: &str) {
    assert!(
        std::env::var_os("GITHUB_ACTIONS").is_none(),
        "no {what}: this job must install OTP 29.1.2"
    );
    eprintln!("SKIP: no {what} (OTP 29)");
}

/// `BEAMC_OTP29_BIN`, the `bin` directory of the installation; [`missing`] is called for `None`.
pub fn bin() -> Option<PathBuf> {
    let bin = std::env::var_os("BEAMC_OTP29_BIN").filter(|v| !v.is_empty());
    if bin.is_none() {
        missing("BEAMC_OTP29_BIN");
    }
    bin.map(PathBuf::from)
}

/// The `lib` directory below `BEAMC_OTP29` (`code:root_dir()`), or of the shared toolchain cache;
/// [`missing`] is called for `None`.
pub fn lib_dir() -> Option<PathBuf> {
    let root = std::env::var_os("BEAMC_OTP29").filter(|v| !v.is_empty()).map(PathBuf::from);
    let root = root.or_else(|| Some(Path::new(&std::env::var_os("HOME")?).join(".cache/shelf/otp-29.1.2/erlang")));
    let lib = root.map(|r| r.join("lib")).filter(|l| l.is_dir());
    if lib.is_none() {
        missing("BEAMC_OTP29 with a lib directory");
    }
    lib
}
