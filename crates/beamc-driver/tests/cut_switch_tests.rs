//! CUT-SWITCH (`--certified --cut-switch`): the certified build's selection accepted by Route B
//! (E2 segments made in core + `check_mach` on the oracle's untrusted certificates) instead of the
//! strict linear checker. Default off; every refusal is the build's error.

use beamc_core::witness::ProgramWitness;
use beamc_core::{CertifiedProgram, CompileError, Target};
use beamc_driver::Timings;
use std::path::Path;

const F0: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
const X86: Target = Target::LinuxX86_64;

/// The oracle witness with the Route B certificates of the program core selects, and per
/// function why the search found none.
fn witness_with_certs(raws: &[&[u8]]) -> (ProgramWitness, Vec<Option<String>>) {
    let w = ProgramWitness::default();
    let (low, mach) = beamc_core::certified_selection(raws, X86, &w).expect("certified selection");
    let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&low, &mach);
    (ProgramWitness { cut_certs: certs, ..w }, why)
}

fn cut(w: &ProgramWitness) -> Result<CertifiedProgram, CompileError> {
    beamc_core::compile_program_certified_cut(&[F0], X86, w)
}

/// A module that compares terms of unknown type (`=:=`) goes through the whole CUT build: its
/// slow path calls `beamrt_bif_cmp_thunk`. The strict build refuses the comparing function.
#[test]
fn a_term_comparison_is_built_by_route_b_only() {
    let raws: [&[u8]; 1] = [include_bytes!("fixtures/eq_exact.beam")];
    let (w, why) = witness_with_certs(&raws);
    let missing: Vec<(usize, &String)> = why.iter().enumerate().filter_map(|(i, r)| Some((i, r.as_ref()?))).collect();
    assert!(missing.is_empty(), "functions with no Route B certificate: {missing:?}");
    let b = beamc_core::compile_program_certified_cut(&raws, X86, &w).expect("Route B accepts it").program;
    assert!(b.relocs.iter().any(|r| r.symbol == "beamrt_bif_cmp_thunk"), "no BifCmp call in the image");
    let strict = beamc_core::compile_program_certified(&raws, X86, &ProgramWitness::default());
    assert_eq!(strict.map(|_| ()).map_err(|e| e.stage), Err("linear_check"));
}

/// A module that makes a closure goes through the whole CUT build (`beamrt_make_fun_thunk`); the strict
/// build refuses the function that makes it.
#[test]
fn a_closure_is_made_by_route_b_only() {
    let raws: [&[u8]; 1] = [include_bytes!("fixtures/closure.beam")];
    let (w, why) = witness_with_certs(&raws);
    let missing: Vec<(usize, &String)> = why.iter().enumerate().filter_map(|(i, r)| Some((i, r.as_ref()?))).collect();
    assert!(missing.is_empty(), "functions with no Route B certificate: {missing:?}");
    let b = beamc_core::compile_program_certified_cut(&raws, X86, &w).expect("Route B accepts it").program;
    assert!(b.relocs.iter().any(|r| r.symbol == "beamrt_make_fun_thunk"), "no MakeFun call in the image");
    let strict = beamc_core::compile_program_certified(&raws, X86, &ProgramWitness::default());
    assert_eq!(strict.map(|_| ()).map_err(|e| e.stage), Err("linear_check"));
}

/// No image calls the primitive thunk for a primitive without a row. The image's own check admits the
/// thunk whatever it runs (`certified_rt_symbol` sees the symbol), so the refusal comes earlier: the lift's allowlist
/// has no `try` or `catch` yet, `GetException` and `ReRaise` included, and behind it the cut check tells the
/// primitives apart (`cut_exc_land.rs`, `another_primitive_in_its_place_is_refused`).
#[test]
fn a_module_with_a_catch_is_refused() {
    let raws: [&[u8]; 1] = [include_bytes!("../../beamc-bench/tests/fixtures/exc_land.beam")];
    let r = beamc_core::compile_program_certified_cut(&raws, X86, &ProgramWitness::default());
    assert_eq!(r.map(|_| ()).map_err(|e| e.stage), Err("ssa_lift"));
}

/// A module that calls `M:F(Args)` as a last call goes through the whole CUT build (`beamrt_apply_mfa_thunk`), with no, one
/// and four arguments; the strict build refuses the functions that do.
#[test]
fn a_dynamic_tail_call_is_built_by_route_b_only() {
    let raws: [&[u8]; 1] = [include_bytes!("fixtures/dyn_tail.beam")];
    let (w, why) = witness_with_certs(&raws);
    let missing: Vec<(usize, &String)> = why.iter().enumerate().filter_map(|(i, r)| Some((i, r.as_ref()?))).collect();
    assert!(missing.is_empty(), "functions with no Route B certificate: {missing:?}");
    let b = beamc_core::compile_program_certified_cut(&raws, X86, &w).expect("Route B accepts it").program;
    assert_eq!(b.relocs.iter().filter(|r| r.symbol == "beamrt_apply_mfa_thunk").count(), 3, "the image's ApplyMfa calls");
    let strict = beamc_core::compile_program_certified(&raws, X86, &ProgramWitness::default());
    assert_eq!(strict.map(|_| ()).map_err(|e| e.stage), Err("linear_check"));
}

/// With two or three arguments the target may be `erlang:apply`, which the runtime unwraps and the machine model has no
/// step for. The front end takes the module and the encoder would take the call's relocation; what refuses the
/// functions is the segment producer (`segprod::apply_mfa_tail`), whatever their certificates say.
#[test]
fn a_dynamic_tail_call_with_two_or_three_arguments_is_refused_by_the_segment_producer() {
    use beamc_core::certcheck_mach::{check_function_cut, CUT_NO_SEGMENTS};
    use beamc_core::mach::{MachOp, RtSym};
    let raws: [&[u8]; 1] = [include_bytes!("fixtures/dyn_tail_apply.beam")];
    let (low, mach) = beamc_core::certified_selection(&raws, X86, &ProgramWitness::default()).expect("the front end takes it");
    let applies = |op: &MachOp| matches!(op, MachOp::CallRt { sym: RtSym::ApplyMfa, .. });
    let callers: Vec<usize> = (0..mach.functions.len()).filter(|&g| mach.functions[g].ops.iter().any(applies)).collect();
    let (w, why) = witness_with_certs(&raws);
    let missing: Vec<usize> = (0..why.len()).filter(|&g| why[g].is_some()).collect();
    assert_eq!((callers.len(), &callers), (2, &missing), "`two/4` and `three/5`: {why:?}");
    let sigs: Vec<(u32, u32)> = mach.functions.iter().map(|f| (f.nparams, f.nrets)).collect();
    for g in callers {
        for cert in &w.cut_certs {
            let mut certs = w.cut_certs.clone();
            certs[g] = cert.clone();
            assert_eq!(check_function_cut(&low, X86, &mach, &certs, &sigs, g), CUT_NO_SEGMENTS, "{:?}", why[g]);
        }
    }
    assert_eq!(beamc_core::compile_program_certified_cut(&raws, X86, &w).map(|_| ()).map_err(|e| e.stage), Err("cut_check"));
}

/// F0 is accepted by both routes; the selected program is the same, so the image is too.
#[test]
fn f0_route_b_accepts_and_the_image_is_route_a_s() {
    let (w, why) = witness_with_certs(&[F0]);
    let missing: Vec<(usize, &String)> = why.iter().enumerate().filter_map(|(i, r)| Some((i, r.as_ref()?))).collect();
    assert!(missing.is_empty(), "functions with no Route B certificate: {missing:?}");
    let b = cut(&w).expect("Route B accepts F0");
    let a = beamc_core::compile_program_certified(&[F0], X86, &ProgramWitness::default()).expect("Route A accepts F0");
    assert_eq!(a.program, b.program, "the same selected program encodes to the same image");
}

/// No certificate, or one whose cuts are not the producer's: refused (fail closed).
#[test]
fn missing_or_mislabelled_certificates_are_refused() {
    let stage = |w: &ProgramWitness| cut(w).map(|_| ()).map_err(|e| e.stage);
    assert_eq!(stage(&ProgramWitness::default()), Err("cut_check"));
    let (mut w, _) = witness_with_certs(&[F0]);
    assert_eq!(stage(&w), Ok(()));
    let i = w.cut_certs.iter().position(|c| !c.cut.cuts.is_empty()).expect("a certificate with cuts");
    w.cut_certs[i].cut.cuts.last_mut().unwrap().0 += 1000;
    assert_eq!(stage(&w), Err("cut_check"));
}

/// LITERAL-ADDR-73: a function that takes the address of a literal (`LeaSym _ (Literal n)`) is
/// accepted only when the literal proof covers literal `n` (`cert::literal_lea_ok`); a number
/// that is no literal of the program is not covered, and is refused (`CUT_LITERAL_LEA`), as the
/// strict route refuses it (reason 69). F0 has no literals: its selection with a dead scratch
/// write put before a `Ret` is accepted as a `MovRI` and refused as the `LeaSym` of literal 0.
/// (Compiled functions that take a covered or an uncovered literal: `cut_literal.rs`.)
#[test]
fn the_address_of_no_literal_of_the_program_is_refused_by_route_b() {
    use beamc_core::certcheck_mach::{check_function_cut, CUT_LITERAL_LEA};
    use beamc_core::mach::{MachOp, SymRef};
    let (low, mach) = beamc_core::certified_selection(&[F0], X86, &ProgramWitness::default()).expect("certified selection");
    let fi = 0;
    let ret = mach.functions[fi].ops.iter().position(|op| matches!(op, MachOp::Ret)).expect("a Ret");
    let with = |op: MachOp| {
        let mut m = mach.clone();
        m.functions[fi].ops.insert(ret, op);
        let certs = beamc_oracle::cut_cert::cut_certs_any(&low, &m).0;
        let sigs: Vec<(u32, u32)> = m.functions.iter().map(|f| (f.nparams, f.nrets)).collect();
        check_function_cut(&low, X86, &m, &certs, &sigs, fi)
    };
    let dst = 11;
    assert_eq!(with(MachOp::MovRI { dst, imm: 0 }), beamc_core::opt_verify::VALID, "a dead scratch write is accepted");
    assert_eq!(with(MachOp::LeaSym { dst, sym: SymRef::Literal(0) }), CUT_LITERAL_LEA);
}

fn beamc(args: &[&str]) -> (bool, String) {
    let f0 = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam");
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_beamc"));
    for (key, _) in std::env::vars_os() {
        let key = key.to_string_lossy().into_owned();
        if beamc_driver::certified_inputs::ENV_PREFIXES.iter().any(|p| key.starts_with(p)) {
            cmd.env_remove(key);
        }
    }
    let out = cmd.args(args).args(["--target", "linux-x86_64"]).arg(&f0).output().expect("run beamc");
    (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn the_command_line_takes_the_switch_only_with_certified() {
    let (ok, err) = beamc(&["--certified", "--cut-switch", "--emit", "check"]);
    assert!(ok, "{err}");
    let (ok, err) = beamc(&["--certified", "--cut-switch", "--emit", "check", "--timings"]);
    assert!(ok && err.contains("certified.cut_certs"), "the switch runs Route B: {err}");
    let (ok, err) = beamc(&["--certified", "--emit", "check", "--timings"]);
    assert!(ok && !err.contains("cut_certs"), "the default is the strict route: {err}");
    let (ok, err) = beamc(&["--cut-switch"]);
    assert!(!ok && err.contains("add --certified"), "{err}");
}

/// The driver's CUT build, the only test here that sets the process-wide switches (the others call
/// core or run `beamc`). It is core's CUT build; the written object passes the strict build's three
/// checks and is refused without core's image; a program Route B refuses and the strict route
/// accepts is an error; the switch without `--certified` is one too.
#[test]
fn the_driver_builds_what_route_b_accepts_and_nothing_else() {
    let build = |raw: &[u8]| beamc_driver::compile_beams_timed(&[raw], X86, true, None, &mut Timings::default());
    beamc_driver::set_cut_switch(true);
    assert_eq!(build(F0).map(|_| ()).map_err(|e| e.stage), Err("cut_switch"));
    beamc_driver::set_certified_build(true);

    let built = build(F0).expect("Route B accepts F0");
    let (w, _) = witness_with_certs(&[F0]);
    assert_eq!(built.program, cut(&w).expect("core accepts F0").program);
    let checked = beamc_driver::checked_objects();
    beamc_driver::write_object_with(&built.program, built.certified.as_ref()).expect("the object passes the checks");
    assert_eq!(beamc_driver::checked_objects(), checked + 1);
    assert!(beamc_driver::write_object_with(&built.program, None).is_err(), "no image to check against");
    let mut other = built.program.clone();
    other.text[0] ^= 1;
    assert!(beamc_driver::write_object_with(&other, built.certified.as_ref()).is_err(), "other code than core's");

    // Route B refuses `cv_switch` and the strict route accepts it: no strict build in its place.
    // (When Route B comes to accept it, take another program it refuses.)
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let refused = std::fs::read(root.join("../../tests/fixtures/stage/cv_switch.beam")).expect("fixture");
    let e = build(&refused).map(|_| ()).expect_err("Route B refuses cv_switch");
    assert_eq!(e.stage, "cut_cert");
    assert!(e.message.contains("cv_switch:"), "the refusal names the function: {}", e.message);
    // Where both routes accept, the images are equal; `f0lit` takes a literal's address.
    let both: Vec<Vec<u8>> = ["tests/e2e_fixtures/e2e_family_none.beam", "../../tests/fixtures/f0lit/f0lit.beam"]
        .iter()
        .map(|p| std::fs::read(root.join(p)).expect("fixture"))
        .collect();
    let b: Vec<_> = both.iter().map(|raw| build(raw).expect("Route B accepts it").program).collect();
    beamc_driver::set_cut_switch(false);
    build(&refused).expect("the strict route accepts cv_switch");
    for (raw, b) in both.iter().zip(&b) {
        assert_eq!(&build(raw).expect("the strict route accepts it").program, b);
    }
    beamc_driver::set_certified_build(false);
}
