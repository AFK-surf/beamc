//! Harness integrity checks, opt-in upstream OTP 29.1.2 smoke test, and live BIF registry dump.
//! See `docs/OTP29_CONFORMANCE.md` for installation and invocation.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::{SystemTime, UNIX_EPOCH};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn otp_cache() -> Option<PathBuf> {
    let cache = env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))?;
    Some(cache.join("beamc-otp-tests/OTP-29.1.2"))
}

fn runtime_archive() -> PathBuf {
    if let Some(path) = env::var_os("BEAMRT_LIB") {
        return path.into();
    }
    let exe = env::current_exe().expect("cannot locate test executable");
    let mut cands: Vec<PathBuf> = Vec::new();
    let mut scan = |dir: &Path, prefix: &str| {
        if let Ok(rd) = fs::read_dir(dir) {
            for entry in rd.flatten() {
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.starts_with(prefix) && name.ends_with(".a") {
                    cands.push(entry.path());
                }
            }
        }
    };
    for dir in exe.ancestors() {
        if matches!(
            dir.file_name().and_then(|n| n.to_str()),
            Some("debug" | "release")
        ) {
            scan(dir, "libbeamrt");
            scan(&dir.join("deps"), "libbeamrt-");
            if let Ok(rd) = fs::read_dir(dir.join("build").join("beamrt")) {
                for entry in rd.flatten() {
                    scan(&entry.path().join("out"), "libbeamrt-");
                }
            }
            break;
        }
    }
    cands
        .into_iter()
        .max_by_key(|path| path.metadata().and_then(|meta| meta.modified()).ok())
        .expect("Cargo did not build libbeamrt.a. Set BEAMRT_LIB to its path.")
}

#[test]
fn otp29_harness_manifest_and_cli_smoke() {
    let tools = repo_root().join("tools/otp_suites");
    for rel in [
        "suites.json",
        "closed_world.json",
        "run_otp_suites.py",
        "bif_matrix.py",
        "beamc_ct_runner.erl",
        "beamc_ct_inventory.erl",
        "ct.erl",
        "test_server.erl",
        "native_adapters/application.erl",
        "erts_debug_shim/erts_debug.erl",
    ] {
        let path = tools.join(rel);
        assert!(path.is_file(), "missing harness asset {}", path.display());
    }

    let check = Command::new("python3")
        .arg("-c")
        .arg(
            "import json, sys; from pathlib import Path; \
             t = Path(sys.argv[1]); \
             m = json.loads((t / 'suites.json').read_text()); \
             cw = json.loads((t / 'closed_world.json').read_text()); \
             names = [n + '_SUITE' for d in m.values() for ns in d.values() for n in ns]; \
             assert len(names) == len(set(names)), 'duplicate suite in suites.json'; \
             assert set(cw).issubset(set(names)), f'unknown closed_world suite: {set(cw) - set(names)}'",
        )
        .arg(&tools)
        .output()
        .expect("failed to invoke python3 for manifest check");
    assert!(
        check.status.success(),
        "manifest check failed:\n{}\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );

    let help = Command::new("python3")
        .arg(tools.join("run_otp_suites.py"))
        .arg("--help")
        .output()
        .expect("failed to invoke run_otp_suites.py --help");
    assert!(
        help.status.success(),
        "run_otp_suites.py --help failed:\n{}\n{}",
        String::from_utf8_lossy(&help.stdout),
        String::from_utf8_lossy(&help.stderr)
    );
    let stdout = String::from_utf8_lossy(&help.stdout);
    assert!(
        stdout.contains("--suites") && stdout.contains("--layer"),
        "expected --suites and --layer flags in CLI help"
    );
}

#[test]
fn otp29_official_suite_smoke() {
    let explicit = env::var_os("BEAMC_OTP_SOURCE").map(PathBuf::from);
    let download = env::var_os("BEAMC_OTP_SUITES").is_some_and(|value| value == "1");
    let source = explicit.or_else(otp_cache);
    if !download && !source.as_ref().is_some_and(|path| path.is_dir()) {
        eprintln!("OTP source cache absent. Set BEAMC_OTP_SUITES=1 to fetch it.");
        return;
    }
    let repo = repo_root();
    let beamc = Path::new(env!("CARGO_BIN_EXE_beamc"));
    let runtime = runtime_archive();
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock before Unix epoch")
        .as_nanos();
    let output_dir = env::temp_dir().join(format!("beamc-otp29-{}-{nonce}", process::id()));

    let mut command = Command::new("python3");
    command
        .arg(repo.join("tools/otp_suites/run_otp_suites.py"))
        .args([
            "--suite",
            "num_bif_SUITE",
            "--case",
            "t_abs",
            "--require-pass",
        ])
        .arg("--beamc")
        .arg(beamc)
        .arg("--runtime")
        .arg(runtime)
        .arg("--output")
        .arg(&output_dir);
    if let Some(source) = source {
        command.arg("--otp-source").arg(source);
    }
    if let Some(bin) = env::var_os("BEAMC_OTP_BIN") {
        command.arg("--otp-bin").arg(bin);
    }
    if download {
        command.arg("--download");
    }

    let output = command.output().expect("could not start OTP suite runner");
    assert!(
        output.status.success(),
        "OTP smoke failed (logs in {})\n{}\n{}",
        output_dir.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    fs::remove_dir_all(output_dir).expect("cleanup OTP smoke output");
}

#[test]
fn otp29_unblock_differential() {
    let Some(bin) = env::var_os("BEAMC_OTP_BIN").map(PathBuf::from) else {
        eprintln!("Set BEAMC_OTP_BIN to the pinned OTP release bin directory");
        return;
    };
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock before Unix epoch")
        .as_nanos();
    let output_dir = env::temp_dir().join(format!("beamc-otp29-unblock-{}-{nonce}", process::id()));
    fs::create_dir(&output_dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/e2e_fixtures/otp29_unblock.erl");
    let erl = bin.join("erl");
    let erlc = bin.join("erlc");
    let run = |command: &mut Command| {
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{command:?}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    };
    run(Command::new(erlc)
        .env("ERL_FLAGS", "+S 2:2")
        .arg("-o")
        .arg(&output_dir)
        .arg(source));
    let stock = run(Command::new(&erl)
        .args(["+S", "2:2", "-noshell", "-pa"])
        .arg(&output_dir)
        .args([
            "-eval",
            r#"
                Root = code:root_dir(),
                {ok, <<"29.1.2\n">>} =
                    file:read_file(filename:join([Root,"releases","29","OTP_VERSION"])),
                [Dir] = init:get_plain_arguments(),
                otp29_unblock:main([Dir]),
                halt().
            "#,
            "-extra",
        ])
        .arg(&output_dir));
    let deps = run(Command::new(erl).args([
        "+S",
        "2:2",
        "-noshell",
        "-eval",
        r#"lists:foreach(fun(M) -> io:format("beam=~s~n", [code:which(M)]) end,
                             [net_kernel, lists, maps]), halt()."#,
    ]));
    let deps = String::from_utf8(deps).unwrap();
    let deps: Vec<_> = deps
        .lines()
        .filter_map(|line| line.strip_prefix("beam="))
        .collect();
    assert_eq!(deps.len(), 3);
    let exe = output_dir.join("otp29_unblock");
    run(Command::new(env!("CARGO_BIN_EXE_beamc"))
        .args([
            "--emit",
            "exe",
            "--entry",
            "otp29_unblock:main/1",
            "--runtime",
        ])
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe)
        .arg(output_dir.join("otp29_unblock.beam"))
        .args(deps));
    let native = run(Command::new(exe)
        .env("BEAMRT_CODE_PATH", &output_dir)
        .arg(&output_dir));
    let sentinel = b"otp29_unblock_ok";
    for output in [&stock, &native] {
        assert!(
            output
                .split(|&byte| byte == b'\n')
                .any(|line| line.strip_suffix(b"\r").unwrap_or(line) == sentinel),
            "{}",
            String::from_utf8_lossy(output)
        );
    }
    fs::remove_dir_all(output_dir).unwrap();
}

#[test]
fn otp29_bif_registry() {
    if env::var_os("BEAMC_OTP_BIF_MATRIX").is_none_or(|value| value != "1") {
        return;
    }

    for &(module, function, arity) in beamc_core::ssa::bifs::BIFS {
        let registered = beamrt::bif::lookup(
            beamrt::atom::atom(module),
            beamrt::atom::atom(function),
            usize::from(arity),
        )
        .is_some();
        println!("beamc-bif\t{module}\t{function}\t{arity}\t{registered}");
    }
}
