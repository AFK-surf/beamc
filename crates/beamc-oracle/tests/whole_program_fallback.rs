//! The optimizer falls back to its input for the *whole program* when a stage boundary fails
//! the IR contract (`opt::opt_checkpoint`, `opt::opt_result`). These programs must be
//! optimized, not silently passed through:
//! * `xmerl_sax_parser_latin1` (OTP 29 xmerl 2.2, the fixture of
//!   `beamc-driver/tests/fallback_warning_tests.rs`): inlining `parse_pe_reference/2` into
//!   `parse_doctype_decl/2` left a `BsStartMatch` on a match context whose failure path conses
//!   the context, which `wf` rejects as an escape (`bsm::resume_known_starts` removes it);
//! * the W1 bundle (164 modules as one program) and W2 (`unicode_util`);
//! * with an OTP 29.1.2 installation (`BEAMC_OTP29`, or the shelf cache), every OTP
//!   library compiled as one program.

#[path = "../../beamc-driver/tests/common/otp29.rs"]
mod otp29;

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt;
use beamc_core::ssa::lift_program;
use std::path::{Path, PathBuf};

/// `Some(true)` if the program falls back, `None` if it does not load.
fn falls_back(paths: &[PathBuf]) -> Option<bool> {
    let mut modules = Vec::new();
    for p in paths {
        modules.push(decode_module(&std::fs::read(p).ok()?).ok()?);
    }
    let beam = BeamProgram { modules };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let (_, st) = opt::optimize_program_with_stats(&ssa, &w).ok()?;
    Some(st.fell_back)
}

fn here() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

#[test]
fn xmerl_sax_parser_latin1_is_optimized() {
    let p = here().join("../beamc-driver/tests/fallback_fixtures/xmerl_sax_parser_latin1.beam");
    assert_eq!(falls_back(&[p]), Some(false));
}

#[test]
fn w1_and_w2_are_optimized() {
    let root = here().join("../..");
    let list = std::fs::read_to_string(here().join("tests/fixtures/w1.list")).unwrap();
    let w1: Vec<PathBuf> = list.split_whitespace().map(|l| root.join(l)).collect();
    assert_eq!(w1.len(), 164);
    assert_eq!(falls_back(&w1), Some(false), "W1");
    let w2 = root.join("crates/beamc-driver/tests/e2e_fixtures/l4h/unicode_util.beam");
    assert_eq!(falls_back(&[w2]), Some(false), "W2");
}

#[test]
fn otp_libraries_are_optimized_when_available() {
    let Some(lib) = otp29::lib_dir() else { return };
    let rd = std::fs::read_dir(&lib).unwrap();
    let mut libs: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    libs.sort();
    let mut jobs: Vec<(PathBuf, Vec<PathBuf>, u64)> = Vec::new();
    for l in libs {
        let Ok(ebin) = std::fs::read_dir(l.join("ebin")) else { continue };
        let mut beams: Vec<PathBuf> = ebin.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "beam")).collect();
        beams.sort();
        let bytes = beams.iter().filter_map(|p| std::fs::metadata(p).ok().map(|m| m.len())).sum();
        jobs.push((l, beams, bytes));
    }
    // Schedule largest OTP libraries first so no heavy library finishes alone in the tail.
    jobs.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    let workers = std::thread::available_parallelism().map_or(1, usize::from).min(4).min(jobs.len().max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<Option<bool>>>> = (0..jobs.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|s| {
        for _ in 0..workers {
            let jobs = &jobs;
            let next = &next;
            let slots = &slots;
            s.spawn(move || loop {
                let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some((_, beams, _)) = jobs.get(idx) else { break };
                *slots[idx].lock().unwrap() = Some(falls_back(beams));
            });
        }
    });
    let (mut loaded, mut fell, mut refused) = (0, Vec::new(), Vec::new());
    for ((l, _, _), slot) in jobs.iter().zip(slots) {
        match slot.into_inner().unwrap().unwrap() {
            Some(true) => fell.push(l.display().to_string()),
            Some(false) => loaded += 1,
            None => refused.push(l.file_name().unwrap().to_string_lossy().into_owned()),
        }
    }
    fell.sort();
    refused.sort();
    assert!(loaded > 0, "no library loaded from {}", lib.display());
    assert!(refused.is_empty(), "OTP libraries that do not load: {refused:?}");
    eprintln!("OTP libraries optimized: {loaded}, fell back: {fell:?}");
    assert!(fell.is_empty(), "whole-program fallback on {fell:?}");
}
