//! `verify_encoded` (V1b) gate. The validator is off by default (`BEAMC_VERIFY_ENCODED=1` or
//! `--verify-encoded` turns it on), so CI keeps it from rotting here:
//! - it only reads the output: compiling with it on and off yields the same object bytes;
//! - it accepts every module of the repository corpus on every native target (zero false
//!   rejects), with the same bytes as a build with it off.
//!
//! The mutation gate (corrupted outputs must be rejected) is in
//! `crates/beamc-bench/src/bin/beamc-verify-check.rs`. One test per binary: the switch is
//! process-wide.
//!
//! The builds with the switch off also carry the `verify_object_tables` (V1.7d) corpus gate
//! (`objtab`): for every module of the object-table corpus on every native target, the written
//! stack-map, line and primitive tables are the validated ones, plain and with startup glue.
//! It reuses these builds rather than compiling the corpus a second time; the mutation tests of
//! the decoder are in `object_tables_tests`.
//!
//! They also carry the fused-step liveness and dense-dispatch gate (`fused_liveness`): for every
//! module of its corpus on Linux x86-64 and AArch64, it scans the selected (Mach) program of
//! that build (`compile_beams_with_mach`).

mod fused_liveness;
mod objtab;

use beamc_core::Target;
use std::path::{Path, PathBuf};

const TARGETS: [Target; 3] = [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];

fn build(refs: &[&[u8]], target: Target, verify: bool) -> Result<Vec<u8>, String> {
    beamc_driver::set_verify_encoded(verify);
    let p = beamc_driver::compile_beams(refs, target, true).map_err(|e| format!("{e:?}"))?;
    beamc_driver::write_object(&p).map_err(|e| format!("{e:?}"))
}

/// Every `.beam` in the repository's test fixtures, one per module name (sorted by path).
fn repo_corpus() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut dirs = vec![
        root.join("tests/fixtures"),
        root.join("crates/beamc-core/tests/fixtures"),
        root.join("crates/beamc-driver/tests"),
    ];
    let mut files = Vec::new();
    while let Some(d) = dirs.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "beam") {
                files.push(p);
            }
        }
    }
    files.sort();
    let mut seen = std::collections::BTreeSet::new();
    files.retain(|p| seen.insert(p.file_name().map(|n| n.to_os_string())));
    files
}

#[test]
fn validator_on_and_off_produce_identical_objects() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let mut raws = Vec::new();
    for name in ["arith.beam", "data_ops.beam", "native_rec.beam", "proc_ring.beam"] {
        raws.push(std::fs::read(root.join(name)).expect("fixture"));
    }
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    for target in TARGETS {
        let before = beamc_driver::verified_outputs();
        let on = build(&refs, target, true).expect("verified build");
        assert_eq!(beamc_driver::verified_outputs(), before + 1, "{target:?}: the validator did not run");
        let off = build(&refs, target, false).expect("unverified build");
        assert_eq!(on, off, "{target:?}: object bytes differ");
    }

    // With the switch on, cached outputs are not reused: a warm whole-program object (same key)
    // and warm per-function code (another program key, same functions) both come back
    // validated in this build, with the bytes of the cold build.
    let dir = std::env::temp_dir().join(format!("beamc-verify-switch-cas-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let cas = beamc_driver::cas::Cas::open(&dir).expect("open temp CAS");
    for target in TARGETS {
        beamc_driver::set_verify_encoded(false);
        let (cold, _) = beamc_driver::compile_beams_cas(&refs, target, true, &cas, b"").expect("cold");
        let (_, warm) = beamc_driver::compile_beams_cas(&refs, target, true, &cas, b"").expect("warm");
        assert!(warm.program_hit, "{target:?}: the warm build should hit the program cache");
        beamc_driver::set_verify_encoded(true);
        for salt in [b"".as_slice(), b"other program key".as_slice()] {
            let before = beamc_driver::verified_outputs();
            let (obj, sum) = beamc_driver::compile_beams_cas(&refs, target, true, &cas, salt).expect("verified");
            assert!(!sum.program_hit, "{target:?}: a cached object was reused with the switch on");
            assert_eq!(beamc_driver::verified_outputs(), before + 1, "{target:?}: the validator did not run");
            if salt.is_empty() {
                assert_eq!(obj, cold, "{target:?}: object bytes differ from the cold build");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);

    // Repository corpus, one module per program: a module the pipeline rejects with the
    // validator off is not the validator's business; every other one must pass it. All builds
    // with the switch off run first and then all with it on (the switch is process-wide), each
    // phase spread over the available cores.
    let corpus = repo_corpus();
    assert!(corpus.len() >= 100, "repository corpus not found ({} files)", corpus.len());
    let raws: Vec<Vec<u8>> = corpus.iter().map(|f| std::fs::read(f).expect("read")).collect();
    // The object-table gate covers `objtab::corpus()`, a subset of this corpus (no module of it
    // is left out).
    let tables_corpus: std::collections::BTreeSet<PathBuf> = objtab::corpus().into_iter().collect();
    let missing: Vec<_> = tables_corpus.iter().filter(|f| !corpus.contains(f)).collect();
    assert!(missing.is_empty(), "object-table corpus modules outside the repository corpus: {missing:?}");
    let in_tables: Vec<bool> = corpus.iter().map(|f| tables_corpus.contains(f)).collect();
    // Likewise the fused-step liveness gate and `fused_liveness::corpus()`.
    let liveness_corpus: std::collections::BTreeSet<PathBuf> = fused_liveness::corpus().into_iter().collect();
    let missing: Vec<_> = liveness_corpus.iter().filter(|f| !corpus.contains(f)).collect();
    assert!(missing.is_empty(), "fused-liveness corpus modules outside the repository corpus: {missing:?}");
    let in_liveness: Vec<bool> = corpus.iter().map(|f| liveness_corpus.contains(f)).collect();
    let planted: Vec<fused_liveness::Planted> =
        fused_liveness::TARGETS.iter().map(|_| fused_liveness::Planted::default()).collect();
    let jobs: Vec<(usize, Target)> =
        (0..raws.len()).flat_map(|i| TARGETS.into_iter().map(move |t| (i, t))).collect();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8);
    // Reduction-check sites the validated builds hand out (`CompiledProgram.reds_sites`).
    let sites = std::sync::atomic::AtomicUsize::new(0);
    // Each build's object, and with the switch off, for a module of the object-table corpus, what
    // the object-table gate found, and for a module of the fused-liveness corpus on one of its
    // targets, what that scan found.
    type Built = (Result<Vec<u8>, String>, Option<objtab::Outcome>, Option<fused_liveness::Tally>);
    let run_all = |verify: bool| -> Vec<Built> {
        beamc_driver::set_verify_encoded(verify);
        let mut results: Vec<Option<Built>> = (0..jobs.len()).map(|_| None).collect();
        // Each thread takes the next job from a shared counter, largest module first: the module
        // sizes differ a lot, and fixed chunks left cores idle while the thread with the large
        // modules finished.
        let mut order: Vec<usize> = (0..jobs.len()).collect();
        order.sort_by_key(|&k| std::cmp::Reverse(raws[jobs[k].0].len()));
        let next = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 0..threads {
                let raws = &raws;
                let sites = &sites;
                let jobs = &jobs;
                let next = &next;
                let order = &order;
                let corpus = &corpus;
                let in_tables = &in_tables;
                let in_liveness = &in_liveness;
                let planted = &planted;
                workers.push(scope.spawn(move || beamc_driver::pipeline::with_serial_workers(|| {
                    let mut out = Vec::new();
                    while let Some(&k) = order.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        let (i, target) = jobs[k];
                        let mut tables = None;
                        let mut liveness = None;
                        let scan = fused_liveness::TARGETS.iter().position(|&t| t == target).filter(|_| !verify && in_liveness[i]);
                        let built = match scan {
                            Some(ti) => beamc_driver::compile_beams_with_mach(&[&raws[i]], target, true).map(|(p, mach)| {
                                let mach = mach.expect("the build selected a Mach program");
                                liveness = Some(fused_liveness::check(&corpus[i], target, &mach, &planted[ti]));
                                p
                            }),
                            None => beamc_driver::compile_beams(&[&raws[i]], target, true),
                        };
                        let r = built
                            .map_err(|e| format!("{e:?}"))
                            .and_then(|p| {
                                assert!(verify || p.reds_sites.is_empty(), "reds_sites without validation");
                                assert_eq!(verify, !p.step_addrs.is_empty(), "step_addrs exactly with validation");
                                assert!(
                                    p.step_addrs.iter().flatten().all(|&a| (a as usize) <= p.text.len()),
                                    "{target:?}: a step address past .text"
                                );
                                // `safepoint_rets`: one row per function, like `step_addrs`; every
                                // kept safepoint has a stack-map row at its return address.
                                assert_eq!(p.safepoint_rets.len(), p.step_addrs.len(), "safepoint_rets per function");
                                assert!(
                                    p.safepoint_rets.iter().flatten().all(|&(a, kept)| !kept
                                        || p.stack_maps.iter().any(|e| e.pc_offset == a)),
                                    "{target:?}: a kept safepoint without a stack-map row at its return address"
                                );
                                let sorted = p.reds_sites.windows(2).all(|w| w[0].0 < w[1].0);
                                let inside = p.reds_sites.iter().all(|&(a, c)| (a as usize) < p.text.len() && c > 0);
                                assert!(
                                    sorted && inside,
                                    "{target:?}: reds_sites out of order or outside .text (text {} B): {:?}",
                                    p.text.len(),
                                    p.reds_sites.windows(2).find(|w| w[0].0 >= w[1].0).or(p.reds_sites.iter().find(|&&(a, c)| a as usize >= p.text.len() || c == 0).map(|x| [*x, *x]).as_ref().map(|x| &x[..]))
                                );
                                // REDS-SITE shape: every site is the plain decrement the Lean reduction
                                // models read (`X86Reduction`: `sub r14, imm`; `A64Reduction`:
                                // `subs x27, x27, #imm`), never a rewritten form.
                                for &(a, c) in &p.reds_sites {
                                    let b = &p.text[a as usize..];
                                    let ok = if target == Target::LinuxX86_64 {
                                        (b.len() >= 4 && b[..3] == [0x49, 0x83, 0xEE] && u32::from(b[3]) == c)
                                            || (b.len() >= 7
                                                && b[..3] == [0x49, 0x81, 0xEE]
                                                && u32::from_le_bytes(b[3..7].try_into().unwrap()) == c)
                                    } else {
                                        let w = u32::from_le_bytes(b[..4].try_into().unwrap());
                                        w & 0xFFC0_03FF == 0xF100_037B && (w >> 10) & 0xFFF == c
                                    };
                                    assert!(ok, "{target:?}: reds site {a:#x} (cost {c}) is not the plain decrement: {:02x?}", &b[..b.len().min(8)]);
                                }
                                sites.fetch_add(p.reds_sites.len(), std::sync::atomic::Ordering::Relaxed);
                                let obj = beamc_driver::write_object(&p).map_err(|e| format!("{e:?}"));
                                if !verify && in_tables[i] {
                                    tables = Some(match &obj {
                                        Ok(obj) => objtab::check(&corpus[i], target, &p, obj),
                                        Err(e) => objtab::Outcome {
                                            failures: vec![format!("{target:?} {}: object: {e}", corpus[i].display())],
                                            ..Default::default()
                                        },
                                    });
                                }
                                obj
                            });
                        out.push((k, (r, tables, liveness)));
                    }
                    out
                })));
            }
            for w in workers {
                for (k, r) in w.join().unwrap_or_else(|e| std::panic::resume_unwind(e)) {
                    results[k] = Some(r);
                }
            }
        });
        results.into_iter().map(|r| r.expect("build ran")).collect()
    };
    let off = run_all(false);
    let before = beamc_driver::verified_outputs();
    let on = run_all(true);
    let ran = beamc_driver::verified_outputs() - before;
    assert!(sites.load(std::sync::atomic::Ordering::Relaxed) > 0, "no reduction-check sites from the validated builds");
    let mut checked = 0usize;
    let mut failures = Vec::new();
    for (k, &(i, target)) in jobs.iter().enumerate() {
        let Ok(off) = &off[k].0 else { continue };
        match &on[k].0 {
            Ok(on) if on == off => checked += 1,
            Ok(_) => failures.push(format!("{target:?} {}: object bytes differ", corpus[i].display())),
            Err(e) => failures.push(format!("{target:?} {}: rejected: {e}", corpus[i].display())),
        }
    }
    beamc_driver::set_verify_encoded(false);
    assert!(failures.is_empty(), "verify_encoded gate failed:\n{}", failures.join("\n"));
    assert!(checked >= 300, "too few module builds checked: {checked}");
    // Every successful build with the switch on went through the validator (none was served
    // unvalidated, e.g. from a cache).
    let succeeded = on.iter().filter(|r| r.0.is_ok()).count() as u64;
    assert_eq!(ran, succeeded, "validator runs {ran} != successful verified builds {succeeded}");

    // Object-table gate, per target, over the modules of its corpus that compile.
    for target in TARGETS {
        let outcomes: Vec<&objtab::Outcome> = jobs
            .iter()
            .zip(&off)
            .filter(|((_, t), _)| *t == target)
            .filter_map(|(_, built)| built.1.as_ref())
            .collect();
        objtab::gate(target, &outcomes);
    }

    // Fused-step liveness gate, per target, over the modules of its corpus that compile.
    for (ti, &target) in fused_liveness::TARGETS.iter().enumerate() {
        let tallies: Vec<&fused_liveness::Tally> = jobs
            .iter()
            .zip(&off)
            .filter(|((_, t), _)| *t == target)
            .filter_map(|(_, built)| built.2.as_ref())
            .collect();
        fused_liveness::gate(target, &tallies, &planted[ti]);
    }
}

/// The fused-step liveness gate over `corpus()` and the `SCAN_DIRS` trees (e.g. the OTP 29 `lib`
/// tree): `SCAN_DIRS=… cargo test -p beamc-driver --test verify_switch_tests -- --ignored`.
#[test]
#[ignore]
fn fused_liveness_scan_dirs() {
    let files = fused_liveness::corpus_with_scan_dirs();
    for target in fused_liveness::TARGETS {
        let planted = fused_liveness::Planted::default();
        let mut tallies = Vec::new();
        for file in &files {
            let raw = std::fs::read(file).expect("read");
            let Ok((_, Some(mach))) = beamc_driver::compile_beams_with_mach(&[&raw], target, true) else { continue };
            tallies.push(fused_liveness::check(file, target, &mach, &planted));
        }
        fused_liveness::gate(target, &tallies.iter().collect::<Vec<_>>(), &planted);
    }
}
