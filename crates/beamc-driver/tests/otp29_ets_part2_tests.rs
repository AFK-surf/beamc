//! OTP 29.1.2 differential E2E tests for Part 2 ETS match-spec engine, 28 ETS/erts_internal
//! BIFs, `erlang:halt/1,2` validation, `erlang:system_flag(max_heap_size, ...)`,
//! `erlang:system_info({wordsize, ...} | ethread_info | max_heap_size)`, and iterative walkers.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};

fn out_dir() -> PathBuf {
    let d = std::env::temp_dir().join(format!("beamc-otp29-ets-part2-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn libbeamrt() -> &'static Path {
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    LIB.get_or_init(|| {
        if let Some(p) = std::env::var_os("BEAMRT_LIB") {
            return PathBuf::from(p);
        }
        let exe = std::env::current_exe().unwrap();
        let mut cands: Vec<PathBuf> = Vec::new();
        let mut scan = |dir: &Path, prefix: &str| {
            if let Ok(rd) = std::fs::read_dir(dir) {
                for e in rd.flatten() {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.starts_with(prefix) && n.ends_with(".a") {
                        cands.push(e.path());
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
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt")) {
                    for e in rd.flatten() {
                        scan(&e.path().join("out"), "libbeamrt-");
                    }
                }
                break;
            }
        }
        cands
            .into_iter()
            .max_by_key(|p| p.metadata().and_then(|m| m.modified()).ok())
            .expect("libbeamrt.a not found (set BEAMRT_LIB if running outside cargo)")
    })
}

fn build_exe(name: &str, beams: &[PathBuf], entry: &str, arity: u16) -> PathBuf {
    let target = host_target();
    let raw: Vec<Vec<u8>> = beams
        .iter()
        .map(|p| std::fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display())))
        .collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let mut prog = compile_beams(&slices, target, false)
        .unwrap_or_else(|e| panic!("compile {name}: [{}] {}", e.stage, e.message));
    let x = entry_xentry_symbol(&prog, entry, "main", arity).unwrap();
    append_entry_glue(&mut prog, &x, arity).unwrap();
    let dir = out_dir();
    let obj = dir.join(format!("{name}.o"));
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    let exe = dir.join(name);
    link_executable(
        target,
        obj,
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {name}: {e}"));
    exe
}

fn otp29_root(bin: &Path) -> PathBuf {
    let output = Command::new(bin.join("erl"))
        .args([
            "+S",
            "2:2",
            "-noshell",
            "-eval",
            "true = erlang:system_info(otp_release) =:= \"29\", io:format(\"OTP_ROOT=~s~n\", [code:root_dir()]), halt().",
        ])
        .env("ERL_CRASH_DUMP", "/dev/null")
        .output()
        .unwrap();
    assert!(output.status.success(), "OTP 29 required: {:?}", output);
    let text = String::from_utf8(output.stdout).unwrap();
    PathBuf::from(
        text.lines()
            .find_map(|line| line.strip_prefix("OTP_ROOT="))
            .unwrap(),
    )
}

fn otp29_module(root: &Path, app: &str, module: &str) -> PathBuf {
    let prefix = format!("{app}-");
    root.join("lib")
        .read_dir()
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().starts_with(&prefix))
        .map(|e| e.path().join("ebin").join(format!("{module}.beam")))
        .find(|path| path.is_file())
        .unwrap_or_else(|| panic!("OTP distribution is missing {app}/{module}.beam"))
}

#[test]
fn otp29_ets_part2_differential() {
    let Some(bin) = std::env::var_os("BEAMC_OTP29_BIN").map(PathBuf::from) else {
        eprintln!("Set BEAMC_OTP29_BIN to exercise this OTP 29 differential test");
        return;
    };
    let root = otp29_root(&bin);
    let dir = out_dir();
    let module = "otp29_ets_part2";
    let source = include_str!("../../beamrt/tests/otp29/otp29_ets_part2.erl");
    let source_file = format!("{module}.erl");
    std::fs::write(dir.join(&source_file), source).unwrap();

    let compile = Command::new(bin.join("erlc"))
        .current_dir(&dir)
        .env("ERL_FLAGS", "+S 2:2")
        .arg(&source_file)
        .output()
        .unwrap();
    assert!(compile.status.success(), "{compile:?}");

    let expected = Command::new(bin.join("erl"))
        .current_dir(&dir)
        .env("ERL_CRASH_DUMP", "/dev/null")
        .args([
            "+S",
            "2:2",
            "-pa",
            ".",
            "-noshell",
            "-eval",
            &format!("{module}:main(), halt()."),
        ])
        .output()
        .unwrap();
    assert!(expected.status.success(), "{expected:?}");
    let expected: Vec<u8> = expected
        .stdout
        .split(|&byte| byte == b'\n')
        .filter(|line| line.starts_with(b"{"))
        .map(|line| line.strip_suffix(b"\r").unwrap_or(line))
        .flat_map(|line| line.iter().copied().chain(*b"\n"))
        .collect();
    assert!(!expected.is_empty());

    let imports = [
        ("stdlib", "ets"),
        ("stdlib", "lists"),
        ("stdlib", "maps"),
        ("stdlib", "re"),
        ("stdlib", "unicode"),
    ];
    let mut beams = vec![dir.join(format!("{module}.beam"))];
    beams.extend(imports.iter().map(|(app, m)| otp29_module(&root, app, m)));

    let exe = build_exe(module, &beams, module, 0);
    let actual = Command::new(&exe).current_dir(&dir).output().unwrap();
    assert!(
        actual.status.success(),
        "native executable failed: {:?}\nstdout: {}\nstderr: {}",
        actual.status,
        String::from_utf8_lossy(&actual.stdout),
        String::from_utf8_lossy(&actual.stderr),
    );
    assert_eq!(
        String::from_utf8(actual.stdout).unwrap(),
        String::from_utf8(expected).unwrap(),
    );
}
