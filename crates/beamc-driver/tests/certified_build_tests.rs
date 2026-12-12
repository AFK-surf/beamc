//! Certified build (`--certified`, DRIVER-PIPELINE ruling 2026-12-10): the image is exactly what
//! core `compile_program_certified` returns, with no build cache. One test per binary: the
//! switch is process-wide.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;
use beamc_driver::{cas::Cas, target::BuildTarget, wasm, Bundle, Timings};
use std::path::Path;

fn driver(refs: &[&[u8]], oracle: bool) -> Result<Vec<u8>, String> {
    let p = beamc_driver::compile_beams(refs, Target::LinuxX86_64, oracle)
        .map_err(|e| format!("{e:?}"))?;
    beamc_driver::write_object(&p)
}

/// The reference: core `compile_program_certified` on uncompressed inputs already in
/// canonical module order.
fn core(raws: &[&[u8]], oracle: bool) -> Vec<u8> {
    let w = if oracle {
        let beam = BeamProgram { modules: raws.iter().map(|r| decode_module(r).unwrap()).collect() };
        let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
        beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64)
    } else {
        ProgramWitness::default()
    };
    let p = beamc_core::compile_program_certified(raws, Target::LinuxX86_64, &w).unwrap();
    beamc_driver::write_object(&p).unwrap()
}

fn gzip(raw: &[u8]) -> Vec<u8> {
    use std::io::Write;
    let mut e = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
    e.write_all(raw).unwrap();
    e.finish().unwrap()
}

#[test]
fn certified_build_is_core_compile_program_certified_and_uses_no_cache() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    // The narrow certified build accepts only the F0 fragment (`ssa::program::check_narrow`).
    let raws: Vec<Vec<u8>> = ["f0/f0.beam"]
        .iter()
        .map(|n| std::fs::read(root.join(n)).expect("fixture"))
        .collect();

    // The selection validator is not wired into the certified build yet: without the internal
    // measurement switch the certified path is refused (library and CLI, checked below).
    beamc_driver::set_certified_build(true);
    let refused = driver(&[raws[0].as_slice()], true);
    assert!(
        refused.as_ref().is_err_and(|e| e.contains("selection validator")),
        "--certified is refused while the selection validator is not wired in: {refused:?}"
    );
    std::env::set_var(beamc_driver::pipeline::CERTIFIED_WITHOUT_SELECTION_CHECK, "1");
    let checked_before = beamc_driver::checked_objects();
    let mut results = Vec::new();
    for raw in &raws {
        let refs = [raw.as_slice()];
        for oracle in [true, false] {
            let a = driver(&refs, oracle);
            let b = driver(&refs, oracle);
            results.push((a, b, core(&refs, oracle)));
        }
    }

    // A multi-module program, given in two different input orders and partly gzip-compressed.
    let clbg = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures");
    let multi: Vec<Vec<u8>> = [
        "binarytrees.beam",
        "otp29/lists.beam",
        "otp29/io_lib.beam",
        "otp29/io_lib_format.beam",
        "otp29/io_real.beam",
        "shim/rpc.beam",
    ]
    .iter()
    .map(|n| std::fs::read(clbg.join(n)).expect("clbg fixture"))
    .collect();
    let modules: Vec<_> = multi.iter().map(|r| decode_module(r).unwrap()).collect();
    let order = beamc_driver::canonical_module_order(&modules);
    let canonical: Vec<&[u8]> = order.iter().map(|&i| multi[i].as_slice()).collect();
    let zipped = gzip(&multi[2]);
    let forward: Vec<&[u8]> =
        multi.iter().enumerate().map(|(i, r)| if i == 2 { &zipped[..] } else { &r[..] }).collect();
    let backward: Vec<&[u8]> = forward.iter().rev().copied().collect();
    // Outside the allowlist: the driver refuses it in either input order, fail-closed.
    let _ = &canonical;
    for oracle in [true, false] {
        for refs in [&forward, &backward] {
            let refused = driver(refs, oracle);
            assert!(
                refused.as_ref().is_err_and(|e| e.contains("allowlist")),
                "the narrow certified build refuses a program outside its allowlist: {refused:?}"
            );
        }
    }

    let dir = std::env::temp_dir().join(format!("beamc-certified-cas-{}", std::process::id()));
    let cas = Cas::open(&dir).expect("open CAS");
    let refs = [raws[0].as_slice()];
    let native_cached =
        beamc_driver::compile_beams_with_cache(&refs, Target::LinuxX86_64, true, Some(&cas));
    let whole_cached = beamc_driver::compile_beams_cas(&refs, Target::LinuxX86_64, true, &cas, b"");
    let boot = beamc_driver::compile_beams_timed_with_mode(
        &refs,
        Target::LinuxX86_64,
        true,
        None,
        true,
        &mut Timings::default(),
    );
    let options = wasm::Options {
        target: BuildTarget::Wasm32Wasi,
        use_oracle: true,
        defer_on_load: false,
        stress_gc: false,
        tier: beamc_wasm::Tier::Direct,
        entry: None,
        bundle: &Bundle::default(),
    };
    let wasm = wasm::compile_beams(&refs, &options, None, None, None, &mut Timings::default());
    let ssa_entry = beamc_driver::compile_ssa(
        &Default::default(),
        Target::LinuxX86_64,
        &ProgramWitness::default(),
    );
    let checked = beamc_driver::checked_objects() - checked_before;
    beamc_driver::set_certified_build(false);
    let _ = std::fs::remove_dir_all(&dir);
    // Every object serialized in the certified build had its stack-map and line tables
    // decoded and checked against the compiled program's (`verify_object_tables`). The CLI
    // object below goes through the same `write_object`.
    let written = results.iter().map(|(a, b, c)| usize::from(a.is_ok()) + usize::from(b.is_ok()) + usize::from(!c.is_empty())).sum::<usize>();
    assert_eq!(checked as usize, written, "a certified write_object checks the object's tables");

    for (a, b, c) in results {
        let a = a.expect("certified build");
        assert_eq!(a, b.expect("certified build"), "byte-identical across two runs");
        assert_eq!(a, c, "the object is core compile_program_certified's image");
    }
    assert!(native_cached.is_err(), "--certified with a cache must fail (native)");
    assert!(whole_cached.is_err(), "--certified with a cache must fail (whole-program CAS)");
    assert!(boot.is_err(), "--certified rejects the deferred on_load (init:boot/1) lift");
    assert!(wasm.is_err(), "--certified rejects Wasm targets (core has none)");
    assert!(ssa_entry.is_err(), "the SSA-level backend entry is not a certified build");

    // The CLI refuses --cache-dir before any work.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"))
        .env_remove("BEAMC_LINEAR_CHECK")
        .args(["--certified", "--cache-dir"])
        .arg(&dir)
        .arg("-o")
        .arg(dir.join("x.o"))
        .arg(root.join("arith.beam"))
        .output()
        .expect("run beamc");
    assert!(!out.status.success(), "beamc --certified --cache-dir must fail");
    assert!(String::from_utf8_lossy(&out.stderr).contains("--cache-dir"));
    assert!(!dir.exists(), "no cache directory is created");

    // The CLI object is core's image too (oracle on, as by default). The target is explicit:
    // `core()` builds for Linux x86-64, and the CLI defaults to the host's target.
    let out_dir = std::env::temp_dir().join(format!("beamc-certified-cli-{}", std::process::id()));
    std::fs::create_dir_all(&out_dir).unwrap();
    let obj = out_dir.join("f0.o");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"))
        .env_remove("BEAMC_LINEAR_CHECK")
        .args(["--certified", "--target", "linux-x86_64"])
        .arg("-o")
        .arg(&obj)
        .arg(root.join("f0/f0.beam"))
        .output()
        .expect("run beamc");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let cli = std::fs::read(&obj).unwrap();
    assert_eq!(cli, core(&[raws[0].as_slice()], true), "beamc --certified -o x.o is core's image");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("not a certified build"),
        "the internal measurement path says it is not a certified build"
    );

    // Without the switch the CLI refuses --certified before any work.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"))
        .env_remove("BEAMC_LINEAR_CHECK")
        .env_remove(beamc_driver::pipeline::CERTIFIED_WITHOUT_SELECTION_CHECK)
        .arg("--certified")
        .arg("-o")
        .arg(out_dir.join("refused.o"))
        .arg(root.join("arith.beam"))
        .output()
        .expect("run beamc");
    assert!(!out.status.success(), "beamc --certified without the switch must fail");
    assert!(String::from_utf8_lossy(&out.stderr).contains("selection validator"));
    assert!(!out_dir.join("refused.o").exists());
    let _ = std::fs::remove_dir_all(&out_dir);
}
