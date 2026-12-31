use std::path::Path;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-env-changed=BEAMC_VERSION");
    let git_head = Path::new("../../.git/HEAD");
    if git_head.is_file() {
        println!("cargo:rerun-if-changed=../../.git/HEAD");
    }

    let version = std::env::var("BEAMC_VERSION")
        .ok()
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
        .or_else(git_exact_tag)
        .unwrap_or_else(|| env!("CARGO_PKG_VERSION").to_string());

    println!("cargo:rustc-env=BEAMC_VERSION={version}");

    // What a certified build (`--certified`) links with, baked in by the build that also built
    // the runtime (the release pipeline): the SHA-256 of that linux-x86_64 `libbeamrt.a`, and the
    // absolute paths and SHA-256 of clang and ld.lld. Without them this beamc makes no certified
    // executable.
    for key in [
        "BEAMC_CERTIFIED_RUNTIME_SHA256",
        "BEAMC_CERTIFIED_CLANG",
        "BEAMC_CERTIFIED_CLANG_SHA256",
        "BEAMC_CERTIFIED_LLD",
        "BEAMC_CERTIFIED_LLD_SHA256",
    ] {
        println!("cargo:rerun-if-env-changed={key}");
        let value = std::env::var(key).unwrap_or_default().trim().to_string();
        if key.ends_with("_SHA256") {
            let value = value.to_ascii_lowercase();
            assert!(
                value.is_empty() || (value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit())),
                "{key} must be 64 hex digits"
            );
            println!("cargo:rustc-env=BEAMC_BAKED_{}={value}", &key["BEAMC_CERTIFIED_".len()..]);
        } else {
            assert!(value.is_empty() || Path::new(&value).is_absolute(), "{key} must be an absolute path");
            println!("cargo:rustc-env=BEAMC_BAKED_{}={value}", &key["BEAMC_CERTIFIED_".len()..]);
        }
    }
}

fn git_exact_tag() -> Option<String> {
    let out = Command::new("git")
        .args(["describe", "--tags", "--exact-match"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let tag = String::from_utf8(out.stdout).ok()?;
    let tag = tag.trim();
    (!tag.is_empty()).then(|| tag.to_string())
}
