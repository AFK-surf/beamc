//! CUT-SWITCH (core `compile_program_certified_cut`): the certified build's selection accepted by
//! Route B (E2 segments made in core + `check_mach` on the oracle's untrusted certificates)
//! instead of the strict linear checker.

use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

const F0: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");

/// The oracle witness with the Route B certificates of the program core selects, and per
/// function why the search found none.
fn witness_with_certs(raws: &[&[u8]]) -> (ProgramWitness, Vec<Option<String>>) {
    let w = ProgramWitness::default();
    let (low, mach) = beamc_core::certified_selection(raws, Target::LinuxX86_64, &w).expect("certified selection");
    let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&low, &mach);
    (ProgramWitness { cut_certs: certs, ..w }, why)
}

/// F0 is accepted by both routes; the selected program is the same, so the image is too.
#[test]
fn f0_route_b_accepts_and_the_image_is_route_a_s() {
    let (w, why) = witness_with_certs(&[F0]);
    let missing: Vec<(usize, &String)> = why.iter().enumerate().filter_map(|(i, r)| r.as_ref().map(|r| (i, r))).collect();
    assert!(missing.is_empty(), "functions with no Route B certificate: {missing:?}");
    let b = beamc_core::compile_program_certified_cut(&[F0], Target::LinuxX86_64, &w).expect("Route B accepts F0");
    let a = beamc_core::compile_program_certified(&[F0], Target::LinuxX86_64, &ProgramWitness::default())
        .expect("Route A accepts F0");
    assert_eq!(a, b, "the same selected program encodes to the same image");
}

/// No certificate, or one whose cuts are not the producer's: refused (fail closed).
#[test]
fn missing_or_mislabelled_certificates_are_refused() {
    let none = beamc_core::compile_program_certified_cut(&[F0], Target::LinuxX86_64, &ProgramWitness::default());
    assert_eq!(none.map(|_| ()).map_err(|e| e.stage), Err("cut_check"));
    let (mut w, _) = witness_with_certs(&[F0]);
    let i = w.cut_certs.iter().position(|c| !c.cut.cuts.is_empty()).expect("a certificate with cuts");
    let last = w.cut_certs[i].cut.cuts.len() - 1;
    w.cut_certs[i].cut.cuts[last].0 += 1000;
    let bad = beamc_core::compile_program_certified_cut(&[F0], Target::LinuxX86_64, &w);
    assert_eq!(bad.map(|_| ()).map_err(|e| e.stage), Err("cut_check"));
}

/// CUT-NO-LITERAL-LEA: Route B proves only that a literal's symbol `beamc_lit_n` is loaded, not
/// that the object there is literal `n` (ISA-DATA-RELOC), so a function that takes a literal-pool
/// address (`LeaSym _ (Literal _)`) is refused (`CUT_LITERAL_LEA`), as the strict route refuses
/// it (reason 69). F0's selection with a dead scratch write put before a `Ret`: as a `MovRI` it is
/// accepted, as a literal's `LeaSym` it is refused (without the check Route B accepted it too).
#[test]
fn a_literal_pool_address_is_refused_by_route_b() {
    use beamc_core::certcheck_mach::{check_function_cut, CUT_LITERAL_LEA};
    use beamc_core::mach::{MachOp, SymRef};
    let (low, mach) =
        beamc_core::certified_selection(&[F0], Target::LinuxX86_64, &ProgramWitness::default()).expect("certified selection");
    let fi = 0;
    let ret = mach.functions[fi].ops.iter().position(|op| matches!(op, MachOp::Ret)).expect("a Ret");
    let with = |op: MachOp| {
        let mut m = mach.clone();
        m.functions[fi].ops.insert(ret, op);
        let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&low, &m);
        let sigs: Vec<(u32, u32)> = m.functions.iter().map(|f| (f.nparams, f.nrets)).collect();
        (check_function_cut(&low, Target::LinuxX86_64, &m, &certs, &sigs, fi, &vec![beamc_core::witness::ValFact::Any; low.functions[fi].ssa.val_types.len()]), why[fi].clone())
    };
    let dst = 11;
    let (mov, why) = with(MachOp::MovRI { dst, imm: 0 });
    assert_eq!((mov, why), (beamc_core::opt_verify::VALID, None), "a dead scratch write is accepted");
    let (lea, why) = with(MachOp::LeaSym { dst, sym: SymRef::Literal(0) });
    eprintln!("literal lea: code {lea}, oracle {why:?}");
    assert_eq!(lea, CUT_LITERAL_LEA);
}
