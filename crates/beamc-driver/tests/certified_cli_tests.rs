//! CERTIFIED-CLOSED-INPUTS: a certified build refuses, before compiling, every option and
//! environment variable outside `certified_inputs`' lists (naming it), an object output, a
//! runtime archive whose SHA-256 is not the one baked into beamc, and, from a beamc built without
//! one, an executable. CERTIFIED-NO-BOOT-SEGMENTS: it refuses an executable that does not boot OTP
//! and links a module whose `on_load/0` the runtime calls before the entry.

use std::path::Path;
use std::process::Command;

fn beamc(args: &[&str], env: &[(&str, &str)]) -> (bool, String) {
    let f0 = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam");
    beamc_on(&[&f0], args, env)
}

fn beamc_on(inputs: &[&Path], args: &[&str], env: &[(&str, &str)]) -> (bool, String) {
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
        .args(inputs);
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

/// CERTIFIED-NO-BOOT-SEGMENTS refuses an executable that has such a module and no OTP boot, and
/// nothing else. A build it lets through stops at the next check, the runtime archive's.
#[test]
fn only_an_otp_boot_links_modules_the_runtime_enters_before_the_entry() {
    const REFUSED: &str = "CERTIFIED-NO-BOOT-SEGMENTS";
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let f0 = root.join("../../tests/fixtures/f0/f0.beam");
    let prim_buffer = root.join("tests/e2e_fixtures/embedded_files/otp/prim_buffer.beam");
    let dir = std::env::temp_dir().join(format!("beamc-certified-cli-boot-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = |name: &str, from: &Path| {
        let path = dir.join(name);
        std::fs::copy(from, &path).unwrap();
        path
    };
    let out = dir.join("x");
    let runtime = file("runtime", &f0);
    let exe = |inputs: &[&Path], entry: &str, more: &[&str]| {
        let mut args = vec!["--emit", "exe", "--entry", entry, "-o", out.to_str().unwrap()];
        args.extend(["--runtime", runtime.to_str().unwrap()]);
        args.extend(more);
        let (ok, err) = beamc_on(inputs, &args, &[]);
        assert!(!ok && !out.exists(), "the runtime archive is none: {err}");
        err
    };
    let reaches_the_runtime = |err: &str| !err.contains(REFUSED) && err.contains("runtime archive");

    // No OTP boot, with such a module, whatever its file is called.
    let renamed = file("other.beam", &prim_buffer);
    for with in [&prim_buffer, &renamed] {
        let err = exe(&[&f0, with], "f0:f/0", &[]);
        assert!(err.contains(REFUSED) && err.contains("cannot link prim_buffer:"), "{err}");
    }
    // No OTP boot and no such module, or one that tree-shaking leaves out.
    let err = exe(&[&f0], "f0:f/0", &[]);
    assert!(reaches_the_runtime(&err), "{err}");
    let err = exe(&[&f0, &prim_buffer], "f0:f/0", &["--tree-shake"]);
    assert!(reaches_the_runtime(&err), "{err}");
    // An OTP boot, which needs them (by file name here: the rest are stand-ins).
    let boot: Vec<_> = ["erl_init", "zlib", "erl_tracer", "prim_file"]
        .map(|m| file(&format!("{m}.beam"), &f0))
        .into_iter()
        .chain([prim_buffer.clone()])
        .collect();
    let boot: Vec<&Path> = boot.iter().map(|p| p.as_path()).collect();
    let err = exe(&boot, "init:boot/1", &[]);
    assert!(reaches_the_runtime(&err), "{err}");
    // A check links nothing.
    let args = ["--emit", "check", "--entry", "f0:f/0", "-o", out.to_str().unwrap()];
    let (_, err) = beamc_on(&[&f0, &prim_buffer], &args, &[]);
    assert!(!err.contains(REFUSED), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}
