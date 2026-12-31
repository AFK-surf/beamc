//! Certified build (`--certified`, DRIVER-PIPELINE ruling 2026-12-10): the image is exactly what
//! core `compile_program_certified` returns, with no build cache. One test per binary: the
//! switch is process-wide.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;
use beamc_driver::{cas::Cas, target::BuildTarget, wasm, Bundle, Timings};
use std::path::Path;

fn driver(refs: &[&[u8]], oracle: bool) -> Result<Vec<u8>, String> {
    let built = beamc_driver::compile_beams_timed(refs, Target::LinuxX86_64, oracle, None, &mut Timings::default())
        .map_err(|e| format!("{e:?}"))?;
    beamc_driver::write_object_with(&built.program, built.certified.as_ref())
}

/// The reference: core `compile_program_certified` on uncompressed inputs already in
/// canonical module order (`Err`: the stage that refused the program).
fn core(raws: &[&[u8]], oracle: bool) -> Result<Vec<u8>, String> {
    core_certified(raws, oracle)
        .map(|c| {
            let (program, image) = beamc_driver::CertifiedImage::split(c);
            beamc_driver::write_object_with(&program, Some(&image)).unwrap()
        })
        .map_err(str::to_string)
}

/// Core's certified program itself (`Err`: the stage that refused it).
fn core_program(raws: &[&[u8]], oracle: bool) -> Result<beamc_core::encode::CompiledProgram, &'static str> {
    core_certified(raws, oracle).map(|c| c.program)
}

/// Core's certified build: the program and its literal snapshot (`Err`: the stage that refused it).
fn core_certified(raws: &[&[u8]], oracle: bool) -> Result<beamc_core::CertifiedProgram, &'static str> {
    let w = if oracle {
        let beam = BeamProgram { modules: raws.iter().map(|r| decode_module(r).unwrap()).collect() };
        let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
        beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64)
    } else {
        ProgramWitness::default()
    };
    beamc_core::compile_program_certified(raws, Target::LinuxX86_64, &w).map_err(|e| e.stage)
}

/// The driver's certified build is core's: the same image when core accepts the program, and
/// a failure at core's stage when it does not.
fn same_as_core(a: &Result<Vec<u8>, String>, c: &Result<Vec<u8>, String>, what: &str) {
    match (a, c) {
        (Ok(a), Ok(c)) => assert_eq!(a, c, "{what}: the object is core compile_program_certified's image"),
        (Err(a), Err(stage)) => assert!(a.contains(stage.as_str()), "{what}: driver fails at core's stage {stage}: {a}"),
        (a, c) => panic!("{what}: driver {:?} but core {:?}", a.as_ref().map(|_| "object"), c.as_ref().map(|_| "object")),
    }
}

/// `beamc` with none of the variables a certified build refuses (a CI job may set WASM_LD).
fn certified_cli() -> std::process::Command {
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"));
    for (key, _) in std::env::vars_os() {
        let key = key.to_string_lossy().into_owned();
        if beamc_driver::certified_inputs::ENV_PREFIXES.iter().any(|p| key.starts_with(p)) {
            cmd.env_remove(key);
        }
    }
    cmd.env_remove("BEAMC_LINEAR_CHECK");
    cmd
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
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    // Programs of the fragment the narrow certified build accepts (`ssa::program::check_narrow`).
    let raws: Vec<Vec<u8>> = [
        root.join("f0/f0.beam"),
        root.join("f0lit/f0lit.beam"),
        root.join("twinlit/twinlit.beam"),
        fixtures.join("e2e_fixtures/e2e_family_none.beam"),
        fixtures.join("e2e_fixtures/cache_const/v1/e2e_cache_const.beam"),
        fixtures.join("popular_apps_fixtures/otp/math.beam"),
    ]
    .iter()
    .map(|n| std::fs::read(n).expect("fixture"))
    .collect();

    // The selection gate runs inside core (`check_program_strict`): a program with a function
    // it does not accept fails there, in the driver as in core.
    beamc_driver::set_certified_build(true);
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

    // An accepted program of several modules, in two input orders and partly gzip-compressed: core's
    // image of the modules in canonical order.
    let accepted_multi = [&raws[0], &raws[1], &raws[2], &raws[5]];
    let modules: Vec<_> = accepted_multi.iter().map(|r| decode_module(r).unwrap()).collect();
    let canonical: Vec<&[u8]> =
        beamc_driver::canonical_module_order(&modules).iter().map(|&i| accepted_multi[i].as_slice()).collect();
    let zipped = gzip(accepted_multi[1]);
    let forward: Vec<&[u8]> =
        accepted_multi.iter().enumerate().map(|(i, r)| if i == 1 { &zipped[..] } else { &r[..] }).collect();
    let backward: Vec<&[u8]> = forward.iter().rev().copied().collect();
    for oracle in [true, false] {
        results.push((driver(&forward, oracle), driver(&backward, oracle), core(&canonical, oracle)));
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
    let written = results.iter().map(|(a, b, c)| usize::from(a.is_ok()) + usize::from(b.is_ok()) + usize::from(c.is_ok())).sum::<usize>();
    assert_eq!(checked as usize, written, "a certified write_object checks the object's tables");

    for (i, (a, b, c)) in results.iter().enumerate() {
        assert_eq!(a, b, "build {i}: the same result across two runs");
        same_as_core(a, c, &format!("build {i}"));
        // Every one is a program core accepts, so each byte comparison ran.
        assert!(c.is_ok(), "build {i}: core refuses it: {:?}", c.as_ref().err());
    }
    assert!(native_cached.is_err(), "--certified with a cache must fail (native)");
    assert!(whole_cached.is_err(), "--certified with a cache must fail (whole-program CAS)");
    // The OTP boot entry (`init:boot/1`, deferred on_load) is not refused for the entry itself:
    // it is accepted exactly when core accepts the program, and then its image is core's but
    // for the on_load table header's `extra` word (`META-DRIVER-OTP-BOOT-MARK`); otherwise it
    // fails at core's stage.
    match (&boot, core_program(&refs, true)) {
        (Ok(b), Ok(c)) => {
            assert_eq!(b.program.text, c.text, "OTP boot entry: core's code");
            assert_eq!(b.program.relro, c.relro, "OTP boot entry: core's relro");
            assert_eq!(b.program.rodata.len(), c.rodata.len(), "OTP boot entry: no rodata byte appended");
            let diff: Vec<usize> =
                (0..c.rodata.len()).filter(|&i| b.program.rodata[i] != c.rodata[i]).collect();
            let table = c
                .symbols
                .iter()
                .find(|s| s.name == beamc_core::abi::SYM_ON_LOAD_TABLE)
                .expect("on-load table symbol");
            let marker = table.offset as usize
                + std::mem::offset_of!(beamc_core::abi_names::tables::TableHeader, extra);
            assert!(
                !diff.is_empty() && diff.iter().all(|&i| (marker..marker + 4).contains(&i)),
                "OTP boot entry: only the on_load header's extra word differs from core: {diff:?}"
            );
            assert_eq!(
                b.program.rodata[marker..marker + 4],
                beamc_core::abi_names::tables::ON_LOAD_OTP_BOOT_TABLE.to_le_bytes(),
                "OTP boot entry: the on_load table is marked as the OTP boot table"
            );
        }
        (Err(e), Err(stage)) => assert_eq!(e.stage, stage, "OTP boot entry fails at core's stage: {e:?}"),
        (b, c) => panic!(
            "OTP boot entry: driver {:?} but core {:?}",
            b.as_ref().map(|_| "program").map_err(|e| e.stage),
            c.as_ref().map(|_| "program")
        ),
    }
    assert!(wasm.is_err(), "--certified rejects Wasm targets (core has none)");
    assert!(ssa_entry.is_err(), "the SSA-level backend entry is not a certified build");

    // The CLI refuses --cache-dir before any work.
    let out = certified_cli()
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

    // The CLI refuses native code linked in (`--link-extra`) before compiling or linking, even a
    // file that does not exist (CERTIFIED-NO-NATIVE-INPUTS).
    let nif = dir.with_extension("nif.a");
    let out = certified_cli()
        .args(["--certified", "--target", "linux-x86_64", "--link-extra"])
        .arg(&nif)
        .arg("-o")
        .arg(dir.with_extension("native.o"))
        .arg(root.join("f0/f0.beam"))
        .output()
        .expect("run beamc");
    assert!(!out.status.success(), "beamc --certified --link-extra must fail");
    // Refused by the option list (CERTIFIED-CLOSED-INPUTS) before the CERTIFIED-NO-NATIVE-INPUTS check.
    assert!(String::from_utf8_lossy(&out.stderr).contains("does not accept --link-extra"));
    assert!(!dir.with_extension("native.o").exists(), "no object is written");

    // The CLI makes no object to link elsewhere (CERTIFIED-CLOSED-INPUTS); `--emit check` runs
    // core's certified compile and every check, writes nothing, and fails where core does. The
    // target is explicit: `core()` builds for Linux x86-64, the CLI defaults to the host's.
    let out_dir = std::env::temp_dir().join(format!("beamc-certified-cli-{}", std::process::id()));
    std::fs::create_dir_all(&out_dir).unwrap();
    let obj = out_dir.join("f0.o");
    let cli = |emit: &str| {
        certified_cli()
            .args(["--certified", "--target", "linux-x86_64", "--emit", emit])
            .arg("-o")
            .arg(&obj)
            .arg(root.join("f0/f0.beam"))
            .output()
            .expect("run beamc")
    };
    let refused = cli("obj");
    assert!(!refused.status.success() && String::from_utf8_lossy(&refused.stderr).contains("--emit obj"));
    assert!(!obj.exists(), "no object is written");
    let out = cli("check");
    match core(&[raws[0].as_slice()], true) {
        Ok(_) => assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr)),
        Err(stage) => assert!(!out.status.success(), "beamc --certified --emit check must fail where core does ({stage})"),
    }
    assert!(!obj.exists(), "--emit check writes nothing");
    let _ = std::fs::remove_dir_all(&out_dir);
}
