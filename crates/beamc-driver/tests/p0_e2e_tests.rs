//! End-to-end native AOT regression tests for Track SSOT-P0:
//! compiles real OTP 29 `.beam` modules into standalone native executables linked against
//! `libbeamrt.a`, executes them, asserts exact output, and cross-checks byte-for-byte
//! against the local OTP 29 `erl` VM whenever `erl` is on `PATH`.
//!
//! Covered regressions:
//! 1. `repro_bs_neg_size`: negative bitstring/binary/float sizes raise `badarg` (no `SIGABRT`).
//! 2. `repro_fun_etf`: closures with 0/1/8 free variables round-trip through `term_to_binary`
//!    ↔ `binary_to_term`, ETS `insert`/`lookup`, and `garbage_collect`, remaining callable & `=:=`.
//! 3. `repro_short_float`: `float_to_binary(F, [short])` ties-to-even shortest round-trip
//!    (`2^-25` = `2.9802322387695312e-8`, powers of 2, subnormals, extremes).
//! 4. `repro_literal_maps`: literal maps of sizes `N = 0, 1, 15, 16, 31, 32, 33, 47, 63`
//!    (SSOT fix for `LitNode::Map` encoding `encode_small(n << 2)` instead of raw `n`).
//! 5. `repro_deep_list_etf`: 50,000-deep left-nested lists and nested tuples across
//!    `term_to_binary` ↔ `binary_to_term`, `=:=`, `<`, `phash2`, ETS (no OS stack overflow).
//! 6. `repro_ets_mixed_boxed`: ETS `ordered_set` with closures, HAMT maps, refc binaries,
//!    unaligned sub-binaries, refs, GC, `ets:select`, `ets:first`/`ets:next` (no 17.5 TB OOM).

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};
use common::TempDir;

fn p0_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/p0_fixtures")
        .join(name)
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

fn find_erl() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("BEAMC_ERL") {
        return Some(PathBuf::from(p));
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join("erl"))
            .find(|p| p.is_file())
    })
}

fn build_and_run_native(module: &str) -> String {
    build_and_run_native_with_oracle(module, true)
}

fn build_and_run_native_with_oracle(module: &str, use_oracle: bool) -> String {
    let target = host_target();
    let beam = p0_fixture(&format!("{module}.beam"));
    let raw = std::fs::read(&beam).unwrap_or_else(|e| panic!("read {}: {e}", beam.display()));
    let mut prog = compile_beams(&[raw.as_slice()], target, use_oracle)
        .unwrap_or_else(|e| panic!("compile {module}: [{}] {}", e.stage, e.message));
    let x = entry_xentry_symbol(&prog, module, "main", 0).unwrap();
    append_entry_glue(&mut prog, &x, 0).unwrap();
    let obj_bytes = write_object(&prog).unwrap();
    let mode = if use_oracle { "opt" } else { "noopt" };
    let dir = TempDir::new(&format!("p0-e2e-{module}-{mode}"));
    let obj = dir.join(format!("{module}.o"));
    std::fs::write(&obj, obj_bytes).unwrap();
    let exe = dir.join(module);
    link_executable(
        target,
        obj.clone(),
        libbeamrt().to_path_buf(),
        exe.clone(),
        Vec::new(),
    )
    .unwrap_or_else(|e| panic!("link {module}: {e}"));
    let _ = std::fs::remove_file(&obj);
    let out = Command::new(&exe).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "native {module} ({mode}) failed with {:?}\nstdout: {stdout}\nstderr: {stderr}",
        out.status
    );
    stdout.replace("\r\n", "\n")
}

fn run_on_otp(module: &str) -> Option<String> {
    let erl = find_erl()?;
    let out = Command::new(erl)
        .args([
            "-noshell",
            "-pa",
            p0_fixture("").to_str().unwrap(),
            "-s",
            module,
            "main",
            "-s",
            "init",
            "stop",
        ])
        .output()
        .ok()?;
    assert!(
        out.status.success(),
        "erl {module} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let raw_out = String::from_utf8_lossy(&out.stdout);
    let cleaned: Vec<&str> = raw_out
        .lines()
        .map(|l| l.trim_end_matches('\r'))
        .filter(|l| !l.starts_with("=ESOCK") && !l.starts_with("[UNIX-ESSIO]"))
        .collect();
    let mut s = cleaned.join("\n");
    if !s.is_empty() {
        s.push('\n');
    }
    Some(s)
}

fn assert_matches_expected_and_otp(module: &str, expected: &str) {
    let native = build_and_run_native(module);
    assert_eq!(native, expected, "native output mismatch for {module}");
    if let Some(otp) = run_on_otp(module) {
        assert_eq!(
            native, otp,
            "native vs OTP 29 erl byte-for-byte mismatch for {module}"
        );
    } else {
        common::otp29::missing("erl");
    }
}

#[test]
fn e2e_repro_bs_neg_size() {
    assert_matches_expected_and_otp(
        "repro_bs_neg_size",
        "{badarg,badarg,badarg,badarg,badarg,badarg,badarg,<<\"heA\">>}\n",
    );
}

#[test]
fn e2e_repro_fun_etf() {
    assert_matches_expected_and_otp(
        "repro_fun_etf",
        "{{true,true,true,true,15},{true,true,true,true,{<<\"cap1\">>,14}},{true,true,true,true,{go,1,<<\"two\">>,{3,4},[5,6],#{a=>7},8.500000e+00,nine,10}}}\n",
    );
}

#[test]
fn e2e_repro_short_float() {
    assert_matches_expected_and_otp(
        "repro_short_float",
        "[<<\"2.9802322387695312e-8\">>,<<\"5.960464477539063e-8\">>,<<\"1.4901161193847656e-8\">>,<<\"1.1920928955078125e-7\">>,<<\"2.220446049250313e-16\">>,<<\"1.1102230246251565e-16\">>,<<\"7.888609052210118e-31\">>,<<\"9.007199254740992e15\">>,<<\"1.8014398509481984e16\">>,<<\"3.602879701896397e16\">>,<<\"1.152921504606847e18\">>,<<\"1.2676506002282294e30\">>,<<\"5.0e-324\">>,<<\"2.2250738585072014e-308\">>,<<\"1.7976931348623157e308\">>,<<\"0.1\">>,<<\"0.0\">>,<<\"-0.0\">>,<<\"1.0e23\">>,<<\"1.0e-5\">>,<<\"0.0001\">>]\n",
    );
}

#[test]
fn e2e_repro_literal_maps() {
    assert_matches_expected_and_otp(
        "repro_literal_maps",
        "[{0,true,true,true,true,true,true,true,true},{1,true,true,true,true,true,true,true,true},{15,true,true,true,true,true,true,true,true},{16,true,true,true,true,true,true,true,true},{31,true,true,true,true,true,true,true,true},{32,true,true,true,true,true,true,true,true},{33,true,true,true,true,true,true,true,true},{47,true,true,true,true,true,true,true,true},{63,true,true,true,true,true,true,true,true}]\n",
    );
}

/// A 20-key map pattern (one `get_map_elements` that `split_wide_ops` chunks) under GC
/// pressure, including misses in the first and the last chunk.
#[test]
fn e2e_repro_wide_map_match() {
    assert_matches_expected_and_otp("repro_wide_map_match", "9481500\n");
}

/// A 35-key map pattern: three chunks, with misses in the first, the middle and the last chunk.
#[test]
fn e2e_repro_wide_map_match3() {
    assert_matches_expected_and_otp("repro_wide_map_match3", "28444500\n");
}

#[test]
fn e2e_repro_deep_list_etf() {
    assert_matches_expected_and_otp("repro_deep_list_etf", "{true,true,true,true,true}\n");
}

#[test]
fn e2e_repro_ets_mixed_boxed() {
    assert_matches_expected_and_otp("repro_ets_mixed_boxed", "{4,[2,3,4],42,128,40,74}\n");
}

#[test]
fn e2e_repro_bs_start_match_live_bin() {
    let expected = concat!(
        "{a_same_proc,{fstat,<<\"STATE 0 0 000000811c9dc5\">>}}\n",
        "{inside_reader_before_send,<<\"STATE 0 0 000000811c9dc5\">>,24}\n",
        "{c_recv_send,<<\"STATE 0 0 000000811c9dc5\">>,24}\n",
        "{inside_reader_before_send,<<\"STATE 0 0 000000811c9dc5\">>,24}\n",
        "{d_fresh_send,<<\"STATE 0 0 000000811c9dc5\">>,24}\n",
    );
    assert_matches_expected_and_otp("repro_bs_start_match_live_bin", expected);
    let noopt = build_and_run_native_with_oracle("repro_bs_start_match_live_bin", false);
    assert_eq!(noopt, expected, "repro_bs_start_match_live_bin (--no-opt) mismatch");
}
