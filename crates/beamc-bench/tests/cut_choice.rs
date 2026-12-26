//! The certificate chooses the cuts, on a compiled program: `conv/1` reads a tuple's fields blocks after
//! it learned the term is a tuple, so it is certified only without a cut at every block label.
use beamc_bench::headline::selected_program;
use beamc_core::certcheck_mach::{check_function_cut, CUT_NO_CERT};
use beamc_core::mach::MachOp;
use beamc_core::opt_verify::VALID;
use beamc_core::witness::ValFact;
use beamc_core::Target;

const T: Target = Target::LinuxX86_64;

/// `fixtures/cut_choice.erl`, compiled.
const CHOICE: &[u8] = include_bytes!("fixtures/cut_choice.beam");

/// `cert_for` tries a cut at every block label first, so an accepted certificate that leaves a label
/// out shows that the first try was refused.
#[test]
fn a_function_is_certified_with_fewer_cuts_than_labels() {
    let s = selected_program(&[CHOICE], T, |b, c| beamc_oracle::analyze_program_for(b, c, T)).unwrap();
    let sigs: Vec<(u32, u32)> = s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect();
    let fi = 0;
    let (f, mf) = (&s.low.functions[fi].ssa, &s.mach.functions[fi]);
    assert_eq!(s.low.atom_table[f.fun_atom as usize], "conv");
    let vals = vec![ValFact::Any; f.val_types.len()];
    let cert = beamc_oracle::cut_cert::cert_for(&s.low, fi, mf, &sigs, &vals).unwrap();
    let bound = |l: u32| mf.ops.iter().any(|o| matches!(o, MachOp::Label(k) if *k == l));
    let left_out: Vec<u32> = (1..f.blocks.len() as u32).filter(|&l| bound(l) && !cert.cut.cuts.iter().any(|c| c.0 == l)).collect();
    assert!(!left_out.is_empty(), "a cut at every block label: {:?}", cert.cut.cuts);
    let mut certs = vec![cert];
    assert_eq!(check_function_cut(&s.low, T, &s.mach, &certs, &sigs, fi), VALID);
    // One label more in the list: the producer cuts there too, and the certificate says nothing of it.
    let cuts = &mut certs[0].cut.cuts;
    let l = left_out[0];
    cuts.insert(cuts.partition_point(|c| c.0 < l), (l, l));
    assert_ne!(check_function_cut(&s.low, T, &s.mach, &certs, &sigs, fi), VALID);
    // A label no block has: never a cut, so the lists differ.
    certs[0].cut.cuts.retain(|c| c.0 != l);
    certs[0].cut.cuts.push((u32::MAX - 1, 0));
    assert_eq!(check_function_cut(&s.low, T, &s.mach, &certs, &sigs, fi), CUT_NO_CERT);
}
