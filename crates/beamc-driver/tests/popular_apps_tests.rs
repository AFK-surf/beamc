//! Track 7E: real popular Erlang apps, compiled by beamc and run natively (`docs/POPULAR_APPS_AUDIT.md`).
//!
//! `popular_apps_fixtures/eunit/` holds the upstream eunit tests of 15 modules from four popular
//! Erlang projects (cowlib 2.22.0, cowboy 2.21.0, jsx 3.1.0, ra 3.3.0, from Hex, recompiled
//! with `-DTEST` and `eunit_autoexport`, then `beam_lib:strip`ped). `pa_eunit` is a minimal eunit
//! runner that prints only with `erlang:display/1`. `pa_ci:main/1` runs the modules named in argv.
//! The OTP 29.1.3 `stdlib` modules these tests use are in `popular_apps_fixtures/otp/`
//! (stripped). Every module must print exactly what `erl` prints (`eunit/expected.txt`).
//!
//! `popular_apps_fixtures/gaps/` holds minimal reproducers of the defects the audit found, each
//! as a test that asserts the OTP output (a new gap starts as `#[ignore = "gap: ..."]`; remove
//! the `ignore` once it is fixed). All four (P0-1, P0-2, P1-1, P2-1) are fixed and active.
//!
//! Timing: on `main` (with `[profile.dev]` `opt-level = 2` for `beamc-core`/`beamc-oracle`),
//! the default fast set + the four gap regression tests finish in ~2–3 s in debug builds.
//!
//! Regenerating `expected` files (OTP 29 on `PATH`):
//! `erl -noshell -pa eunit -pa otp -eval 'pa_ci:main(["cow_uri"]), halt().'`, and for a gap
//! module `erl -noshell -pa gaps -pa otp -s pa_gap_bifs main -s init stop`.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};
use common::{shared_dir, BuiltExe, TempDir};

fn fixture(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/popular_apps_fixtures")
        .join(rel)
}

/// The `libbeamrt.a` cargo built for this test run (`beamrt-static` is a dev-dependency), or `$BEAMRT_LIB`.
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
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt-static")) {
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
            .expect("libbeamrt.a not found (beamrt-static is a dev-dependency; or set BEAMRT_LIB)")
    })
}

/// Oracle witnesses off: keeps the debug-build check within the 10 s pre-commit budget (the
/// oracle doubles the compile time of this closure). Every module here also matches `erl` with
/// the oracle on (`beamc` CLI, release; see `docs/POPULAR_APPS_AUDIT.md` §2).
const ORACLE: bool = false;

/// Compiles `beams` (closed world) into an executable in `dir` running `entry:main/arity`.
fn build_exe_in(dir: &Path, name: &str, beams: &[PathBuf], entry: &str, arity: u16) -> PathBuf {
    let target = host_target();
    let raw: Vec<Vec<u8>> = beams
        .iter()
        .map(|p| std::fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display())))
        .collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let mut prog = compile_beams(&slices, target, ORACLE)
        .unwrap_or_else(|e| panic!("compile {name}: [{}] {}", e.stage, e.message));
    let x = entry_xentry_symbol(&prog, entry, "main", arity).unwrap();
    append_entry_glue(&mut prog, &x, arity).unwrap();
    let obj = dir.join(format!("{name}.o"));
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    let exe = dir.join(name);
    link_executable(
        target,
        obj.clone(),
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {name}: {e}"));
    let _ = std::fs::remove_file(&obj);
    exe
}

/// Compiles `beams` (closed world) into a per-test executable deleted on drop.
fn build_exe(name: &str, beams: &[PathBuf], entry: &str, arity: u16) -> BuiltExe {
    let dir = TempDir::new(&format!("popular-{name}"));
    let exe = build_exe_in(dir.path(), name, beams, entry, arity);
    BuiltExe::new(dir, exe)
}

fn otp(mods: &[&str]) -> Vec<PathBuf> {
    mods.iter()
        .map(|m| fixture(&format!("otp/{m}.beam")))
        .collect()
}

/// Runs `exe args...`; returns (stdout, success).
fn run(exe: &Path, args: &[&str]) -> (String, bool) {
    let out = Command::new(exe).args(args).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    if !out.status.success() {
        eprintln!(
            "{} {args:?}: {:?}\nstderr: {}",
            exe.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    (stdout, out.status.success())
}

// ------------------------------------------------------------------------------------------
// Upstream eunit tests that already pass natively (byte-for-byte equal to `erl`)
// ------------------------------------------------------------------------------------------

/// Modules of the default (fast) set: their closure compiles in a few seconds even in a debug
/// build. The other passing modules (`SLOW`) need large modules (`cow_http2`, `ra_server`,
/// `jsx_parser`, ...) whose debug-build compile alone takes ~15 s; they run with `--ignored`.
const FAST: &[&str] = &[
    "cow_base64url",
    "cow_http1",
    "cow_iolists",
    "jsx_config",
    "ra_li",
    "ra_lol",
    "cowboy_clock",
    "cowboy_stream",
];
const FAST_OTP: &[&str] = &["lists", "binary", "math", "base64", "calendar"];
const SLOW: &[&str] = &[
    "cow_http2",
    "cow_uri",
    "jsx",
    "jsx_parser",
    "jsx_encoder",
    "ra_server",
    "ra_log_segment",
    "cowboy_http",
    "cowboy_req",
];
const SLOW_OTP: &[&str] = &["maps"];

fn eunit_beams(sets: &[&[&str]], otp_sets: &[&[&str]]) -> Vec<PathBuf> {
    let mut beams = vec![fixture("eunit/pa_ci.beam"), fixture("eunit/pa_eunit.beam")];
    for set in sets {
        beams.extend(set.iter().map(|m| fixture(&format!("eunit/{m}.beam"))));
    }
    for set in otp_sets {
        beams.extend(otp(set));
    }
    beams
}

fn fast_exe() -> &'static Path {
    static EXE: OnceLock<PathBuf> = OnceLock::new();
    EXE.get_or_init(|| {
        build_exe_in(
            &shared_dir("popular-fast"),
            "pa_ci_fast",
            &eunit_beams(&[FAST], &[FAST_OTP]),
            "pa_ci",
            1,
        )
    })
}

fn full_exe() -> &'static Path {
    static EXE: OnceLock<PathBuf> = OnceLock::new();
    EXE.get_or_init(|| {
        build_exe_in(
            &shared_dir("popular-full"),
            "pa_ci_full",
            &eunit_beams(&[FAST, SLOW], &[FAST_OTP, SLOW_OTP]),
            "pa_ci",
            1,
        )
    })
}

/// `erl`'s output for module `m`: its `{m, Passed, Failed}` line and any `{fail, m, ...}` lines.
fn expected_for(m: &str) -> Vec<String> {
    let all = std::fs::read_to_string(fixture("eunit/expected.txt")).unwrap();
    let mine: Vec<String> = all
        .lines()
        .filter(|l| l.starts_with(&format!("{{{m},")) || l.starts_with(&format!("{{fail,{m},")))
        .map(str::to_owned)
        .collect();
    assert!(!mine.is_empty(), "{m} is not in eunit/expected.txt");
    mine
}

fn check_module(exe: &Path, m: &str) {
    let (out, ok) = run(exe, &[m]);
    let got: Vec<&str> = out.lines().filter(|l| !l.starts_with("{total,")).collect();
    assert!(ok, "{m}: native run failed\n{out}");
    assert_eq!(got, expected_for(m), "{m}: native output differs from erl");
}

macro_rules! eunit_tests {
    ($exe:ident: $($name:ident => $m:literal),* $(,)?) => {$(
        #[test]
        fn $name() {
            check_module($exe(), $m);
        }
    )*};
}

eunit_tests! { fast_exe:
    cowlib_cow_base64url => "cow_base64url",
    cowlib_cow_http1 => "cow_http1",
    cowlib_cow_iolists => "cow_iolists",
    jsx_jsx_config => "jsx_config",
    ra_ra_li => "ra_li",
    ra_ra_lol => "ra_lol",
    cowboy_cowboy_clock => "cowboy_clock",
    cowboy_cowboy_stream => "cowboy_stream",
}

/// The whole passing set (fast + slow modules) in one program, as `erl` runs it.
#[test]
#[ignore = "slow in debug builds (~20 s compile): cargo test --release -p beamc-driver --test popular_apps_tests -- --ignored eunit_all"]
fn eunit_all_modules_match_erl() {
    let all = std::fs::read_to_string(fixture("eunit/expected.txt")).unwrap();
    let mods: Vec<&str> = all
        .lines()
        .filter(|l| !l.starts_with("{total,") && !l.starts_with("{fail,"))
        .map(|l| l.trim_start_matches('{').split(',').next().unwrap())
        .collect();
    let (out, ok) = run(full_exe(), &mods);
    assert!(ok, "native run failed\n{out}");
    assert_eq!(out, all, "native output differs from erl");
}

// ------------------------------------------------------------------------------------------
// Gaps found by the audit (docs/POPULAR_APPS_AUDIT.md §4). Each asserts the OTP output.
// ------------------------------------------------------------------------------------------

fn check_gap(m: &str, extra_otp: &[&str]) {
    let mut beams = vec![fixture(&format!("gaps/{m}.beam"))];
    beams.extend(otp(extra_otp));
    let exe = build_exe(m, &beams, m, 0);
    let mut expected = std::fs::read_to_string(fixture(&format!("gaps/{m}.expected"))).unwrap();
    if cfg!(target_os = "macos") {
        expected = expected.replace("{unix,linux}", "{unix,darwin}");
    }
    let (out, ok) = run(&exe, &[]);
    assert!(ok, "{m}: native run failed\n{out}");
    assert_eq!(out, expected, "{m}: native output differs from erl");
}

/// Regression guard for P0-1 (`lower_rt.rs` `bs_webs` `uf_union` preserving `bad` marks across
/// union; fixed in PR #21 `46278e6`).
#[test]
fn gap_p0_select_val_after_bs_match() {
    check_gap("pa_gap_bs_select", &[]);
}

/// Regression guard for P0-2 (OTP `json:decode/1` C-heap corruption from `gc.rs` old-heap
/// fullsweep retry; fixed in PR #19 `30b7268`).
#[test]
fn gap_p0_json_decode_heap_corruption() {
    check_gap("pa_gap_json_decode", &["lists", "json", "binary", "maps"]);
}

/// Regression guard for P1-1 / P1-2: the 29 BIFs popular apps reach at run time
/// (`float_to_list/2`, `convert_time_unit/3`, `is_integer/3`, `monitor/3`, `md5/1`,
/// `system_info(os_type)`, `decode_packet/3`, ...; Track 11A `beamrt::bif_apps`).
#[test]
fn gap_p1_missing_bifs() {
    check_gap("pa_gap_bifs", &["lists", "binary", "maps"]);
}

/// Regression guard for P2-1: four times the input takes about four times the
/// work. Copying the accumulator at every step would take about sixteen times
/// the work. The wall-clock cap also catches a large slowdown at both sizes.
#[test]
fn gap_p2_binary_append_quadratic() {
    let name = "pa_gap_bin_append";
    let mut beams = vec![fixture("gaps/pa_gap_bin_append.beam")];
    beams.extend(otp(&["lists", "binary"]));
    let exe = build_exe(name, &beams, name, 1);
    let sizes = ["16384", "65536"];
    let order = [0, 1, 1, 0, 0, 1];
    let args = order.map(|index| sizes[index]);
    let (out, ok) = run(&exe, &args);
    assert!(ok, "{name}: native run failed\n{out}");
    let mut lines = out.lines();
    let mut samples = [[0; 3]; 2];
    for (sample, index) in order.into_iter().enumerate() {
        let line = lines
            .next()
            .expect("an append timing for each requested size");
        let (size, elapsed) = line
            .strip_prefix("{append,")
            .and_then(|line| line.strip_suffix('}'))
            .and_then(|line| line.split_once(','))
            .unwrap_or_else(|| panic!("invalid append timing: {line}"));
        assert_eq!(size, sizes[index], "unexpected append size");
        let ns = elapsed.parse::<u64>().expect("elapsed nanoseconds");
        assert!(ns > 0, "append timer did not advance");
        samples[index][sample / 2] = ns;
    }
    assert!(lines.next().is_none(), "unexpected append output\n{out}");
    let [small_ns, large_ns] = samples.map(|mut values| {
        values.sort_unstable();
        values[1]
    });
    let limit_ns = if cfg!(debug_assertions) {
        750_000_000
    } else {
        250_000_000
    };
    assert!(
        large_ns <= limit_ns && large_ns <= small_ns.saturating_mul(8),
        "append medians for 16 and 64 KiB: {small_ns} and {large_ns} ns, limit {limit_ns} ns\n{out}"
    );
}

// Set BEAMC_OTP29_BIN to the bin directory of a stock OTP 29 installation to
// run these tests. They compile the shipped .beam files without rewriting them.
fn otp29_root(bin: &Path) -> PathBuf {
    let output = Command::new(bin.join("erl"))
        .args(["+S", "2:2", "-noshell", "-eval",
            "true = erlang:system_info(otp_release) =:= \"29\", io:format(\"OTP_ROOT=~s~n\", [code:root_dir()]), halt()."])
        .env("ERL_CRASH_DUMP", "/dev/null")
        .output().unwrap();
    assert!(output.status.success(), "OTP 29 required: {:?}", output);
    let text = String::from_utf8(output.stdout).unwrap();
    PathBuf::from(text.lines().find_map(|line| line.strip_prefix("OTP_ROOT=")).unwrap())
}

fn otp29_module(root: &Path, app: &str, module: &str) -> PathBuf {
    let prefix = format!("{app}-");
    root.join("lib").read_dir().unwrap().filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().starts_with(&prefix))
        .map(|e| e.path().join("ebin").join(format!("{module}.beam")))
        .find(|path| path.is_file())
        .unwrap_or_else(|| panic!("OTP distribution is missing {app}/{module}.beam"))
}

fn otp29_differential(module: &str, source: &str, imports: &[(&str, &str)], prepare_regex: bool) {
    let Some(bin) = std::env::var_os("BEAMC_OTP29_BIN").map(PathBuf::from) else {
        eprintln!("Set BEAMC_OTP29_BIN to exercise this OTP differential test");
        return;
    };
    let root = otp29_root(&bin);
    let dir = TempDir::new(&format!("popular-{module}-fixture"));
    let erl = |eval: &str| {
        Command::new(bin.join("erl")).current_dir(&dir)
            .env("ERL_CRASH_DUMP", "/dev/null")
            .args(["+S", "2:2", "-pa", ".", "-noshell", "-eval", eval])
            .output().unwrap()
    };
    if prepare_regex {
        let output = erl(r#" {ok, Exp} = re:compile("(?<z>b+)(?<a>a+)", [caseless, unicode, export]),
            ok = file:write_file("otp29_regex_export.hrl", io_lib:format("-define(OTP_EXPORTED, ~w).~n", [Exp])), halt()."#);
        assert!(output.status.success(), "{output:?}");
    }
    let source_file = format!("{module}.erl");
    std::fs::write(dir.join(&source_file), source).unwrap();
    let compile = Command::new(bin.join("erlc")).current_dir(&dir)
        .env("ERL_FLAGS", "+S 2:2").arg(&source_file).output().unwrap();
    assert!(compile.status.success(), "{compile:?}");
    let expected = erl(&format!("{module}:main(), halt()."));
    assert!(expected.status.success(), "{expected:?}");
    // Some stock builds print an SCTP loader notice before the fixture starts.
    let expected: Vec<_> = expected.stdout.split(|&byte| byte == b'\n')
        .filter(|line| line.starts_with(b"{"))
        .map(|line| line.strip_suffix(b"\r").unwrap_or(line))
        .flat_map(|line| line.iter().copied().chain(*b"\n")).collect();
    assert!(!expected.is_empty());
    let mut beams = vec![dir.join(format!("{module}.beam"))];
    beams.extend(imports.iter().map(|(app, m)| otp29_module(&root, app, m)));
    let executable = build_exe_in(dir.path(), module, &beams, module, 0);
    let actual = Command::new(&executable).current_dir(&dir).output().unwrap();
    assert!(actual.status.success(), "{actual:?}");
    assert_eq!(
        String::from_utf8(actual.stdout).unwrap(),
        String::from_utf8(expected).unwrap(),
    );
}

#[test]
fn otp29_file() {
    otp29_differential(
        "otp29_file",
        include_str!("../../beamrt/tests/otp29/otp29_file.erl"),
        &[
            ("erts", "prim_file"), ("erts", "prim_buffer"),
            ("kernel", "file"), ("kernel", "file_server"), ("kernel", "file_io_server"), ("kernel", "raw_file_io"),
            ("stdlib", "lists"), ("stdlib", "maps"), ("stdlib", "gen"),
            ("stdlib", "gen_server"), ("stdlib", "proc_lib"), ("stdlib", "proplists"),
            ("stdlib", "unicode"), ("stdlib", "io"),
        ],
        false,
    );
}

#[test]
fn otp29_inet() {
    otp29_differential(
        "otp29_inet",
        include_str!("../../beamrt/tests/otp29/otp29_inet.erl"),
        &[("erts", "prim_inet"), ("stdlib", "lists")],
        false,
    );
}

#[test]
fn otp29_inet_send() {
    otp29_differential(
        "otp29_inet_send",
        include_str!("../../beamrt/tests/otp29/otp29_inet_send.erl"),
        &[("erts", "prim_inet"), ("stdlib", "lists")],
        false,
    );
}

#[test]
fn otp29_trace() {
    otp29_differential(
        "otp29_trace",
        include_str!("../../beamrt/tests/otp29/otp29_trace.erl"),
        &[("erts", "erlang"), ("stdlib", "lists"), ("stdlib", "ets")],
        false,
    );
}

#[test]
fn otp29_zlib() {
    otp29_differential(
        "otp29_zlib",
        include_str!("../../beamrt/tests/otp29/otp29_zlib.erl"),
        &[("erts", "zlib"), ("stdlib", "lists")],
        false,
    );
}

#[test]
fn otp29_regex() {
    otp29_differential(
        "otp29_regex",
        include_str!("../../beamrt/tests/otp29/otp29_regex.erl"),
        &[("stdlib", "re")],
        true,
    );
}

#[test]
fn otp29_hibernate() {
    otp29_differential(
        "otp29_hibernate",
        include_str!("../../beamrt/tests/otp29/otp29_hibernate.erl"),
        &[],
        false,
    );
}

#[test]
fn otp29_process() {
    otp29_differential(
        "otp29_process",
        include_str!("../../beamrt/tests/otp29/otp29_process.erl"),
        &[("stdlib", "lists"), ("stdlib", "binary")],
        false,
    );
}

#[test]
fn otp29_core() {
    otp29_differential(
        "otp29_core",
        include_str!("../../beamrt/tests/otp29/otp29_core.erl"),
        &[("stdlib", "lists")],
        false,
    );
}
