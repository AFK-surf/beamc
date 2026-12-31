//! Selected code that compares two terms of unknown type passes the CUT route's two gates after
//! selection: Route B (`check_program_cut`) accepts it, the slow path of the comparison calling
//! `beamrt_bif_cmp_thunk`, and so does the certified encoding gate (`finish_certified`:
//! `verify_encoded_layout_certified`), which reads the `admitted` column of the runtime-entry
//! table. The strict route's linear check refuses the comparing function.

use beamc_core::certcheck_mach::check_program_cut;
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::mach_verify::linear::linear_check_certified;
use beamc_core::Target;

#[test]
fn selected_code_that_compares_terms_is_encoded_on_the_cut_route_only() {
    let raw: &[u8] = include_bytes!("fixtures/bif_cmp.beam");
    let target = Target::LinuxX86_64;
    let s = beamc_bench::headline::selected_program(&[raw], target, |beam, ssa| {
        beamc_oracle::analyze_program_for(beam, ssa, target)
    })
    .unwrap_or_else(|e| panic!("front end ({}): {}", e.stage, e.message));
    let compares = |op: &&MachOp| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. });
    let g = s.mach.functions.iter().position(|f| f.ops.iter().any(|op| compares(&op))).expect("a BifCmp call is selected");
    // `=:=` (`exact` = 1) and `<` (`exact` = 0).
    assert_eq!(s.mach.functions[g].ops.iter().filter(compares).count(), 2);
    let strict = linear_check_certified(&s.low, g, target, &s.mach.functions[g], &s.match_ctx);
    assert!(!strict.accepted(), "the strict linear check accepts a BifCmp call");

    let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    let (at, verdict) = check_program_cut(&s.low, target, &s.mach, &certs);
    assert_eq!(verdict, 0, "Route B refuses function {at}: {why:?}");
    let out = beamc_core::finish_certified(&s.mach, target, s.reflection)
        .unwrap_or_else(|e| panic!("encoding ({}): {}", e.stage, e.message));
    assert!(out.relocs.iter().any(|r| r.symbol == "beamrt_bif_cmp_thunk"));
}
