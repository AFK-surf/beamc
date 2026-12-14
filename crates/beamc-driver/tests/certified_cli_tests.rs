//! CERTIFIED-CLOSED-INPUTS: a certified build refuses, before compiling, every option and
//! environment variable outside `certified_inputs`' lists (naming it), an object output, a
//! runtime archive whose SHA-256 is not the one baked into beamc, and, from a beamc built without
//! one, an executable.

use std::path::Path;
use std::process::Command;

fn beamc(args: &[&str], env: &[(&str, &str)]) -> (bool, String) {
    let f0 = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_beamc"));
    for (key, _) in std::env::vars_os() {
        let key = key.to_string_lossy().into_owned();
        if beamc_driver::certified_inputs::ENV_PREFIXES
            .iter()
            .any(|p| key.starts_with(p))
        {
            cmd.env_remove(key);
        }
    }
    cmd.envs(env.iter().copied());
    cmd.args(["--certified", "--target", "linux-x86_64"])
        .args(args)
        .arg(&f0);
    let out = cmd.output().expect("run beamc");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn a_certified_build_takes_only_closed_inputs() {
    let dir =
        std::env::temp_dir().join(format!("beamc-certified-cli-closed-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let out = dir.join("x");
    let out = out.to_str().unwrap();
    let file = dir.join("file");
    std::fs::write(&file, b"not a runtime").unwrap();
    let file = file.to_str().unwrap();

    for option in [
        &["--linker", file][..],
        &["--sysroot", file],
        &["--runtime-dir", file],
        &["--embed", "app/priv=/tmp"],
        &["--keep-symbols"],
        &["--pack-relative-relocs"],
        &["--no-pack-relative-relocs"],
        &["--app-dir", "/tmp"],
        &["--keep-app", "kernel"],
    ] {
        let mut args = vec!["--emit", "check", "-o", out];
        args.extend_from_slice(option);
        let (ok, err) = beamc(&args, &[]);
        assert!(
            !ok && err.contains(&format!("does not accept {}", option[0])),
            "{option:?}: {err}"
        );
    }
    let (ok, err) = beamc(&["--emit", "obj", "-o", out], &[]);
    assert!(!ok && err.contains("does not accept --emit obj"), "{err}");
    let (ok, err) = beamc(&["-o", out], &[]);
    assert!(
        !ok && err.contains("not an object to link elsewhere"),
        "{err}"
    );

    for var in [
        "BEAMC_LINKER",
        "BEAMC_CC",
        "BEAMC_SYSROOT",
        "BEAMRT_LIB_LINUX_X86_64",
        "WASM_LD",
        "BEAMC_CERTIFIED_WITHOUT_SELECTION_CHECK",
        "BEAMC_OPT_VERIFY",
        "BEAMC_THREADS",
    ] {
        let (ok, err) = beamc(&["--emit", "check", "-o", out], &[(var, "1")]);
        assert!(
            !ok && err.contains(&format!("does not run with {var} set")),
            "{var}: {err}"
        );
    }

    let (ok, err) = beamc(
        &[
            "--emit",
            "exe",
            "--entry",
            "f0:f/0",
            "--runtime",
            file,
            "-o",
            out,
        ],
        &[],
    );
    // A runtime archive whose content is not the baked one is refused (or, from a beamc built
    // without the hash, any).
    let refused = match beamc_driver::certified_inputs::baked_runtime_sha256() {
        Some(_) => "not the",
        None => "without a baked SHA-256",
    };
    assert!(!ok && err.contains(refused), "{err}");
    assert!(!Path::new(out).exists(), "nothing is written");

    // Tolerated variables do not stop a check.
    let (ok, err) = beamc(&["--emit", "check", "-o", out], &[("BEAMC_TIMINGS", "1")]);
    assert!(ok, "{err}");
    assert!(!Path::new(out).exists(), "--emit check writes nothing");
    let _ = std::fs::remove_dir_all(&dir);
}
