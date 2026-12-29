//! Selected code that makes or calls a closure passes the CUT route's two gates after selection: Route B
//! (`check_program_cut`) accepts the calls of `beamrt_make_fun_thunk` and `beamrt_apply_fun_thunk`, and so does the
//! certified encoding gate (`finish_certified`: `verify_encoded_layout_certified`, which reads the `admitted` column of
//! the runtime-entry table, and the check of the linked local fun rows). The strict route's certificate refuses
//! the functions.

use beamc_core::certcheck_mach::check_program_cut;
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::mach_verify::linear::linear_check_certified;
use beamc_core::Target;

fn selected(raw: &[u8], target: Target) -> beamc_bench::headline::Selected {
    beamc_bench::headline::selected_program(&[raw], target, |beam, ssa| beamc_oracle::analyze_program_for(beam, ssa, target))
        .unwrap_or_else(|e| panic!("front end ({}): {}", e.stage, e.message))
}

#[test]
fn selected_code_that_makes_closures_is_encoded_on_the_cut_route_only() {
    let target = Target::LinuxX86_64;
    let s = selected(include_bytes!("fixtures/make_fun.beam"), target);
    let makes = |op: &MachOp| matches!(op, MachOp::CallRt { sym: RtSym::MakeFun, .. });
    let makers: Vec<usize> = (0..s.mach.functions.len()).filter(|&g| s.mach.functions[g].ops.iter().any(makes)).collect();
    // `none/0`, `one/1`, `two/2`.
    assert_eq!(makers.len(), 3);
    for g in makers {
        let strict = linear_check_certified(&s.low, g, target, &s.mach.functions[g], &s.match_ctx);
        assert!(!strict.accepted(), "the strict route accepts the MakeFun call of function {g}");
    }

    let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    let (at, verdict) = check_program_cut(&s.low, target, &s.mach, &certs);
    assert_eq!(verdict, 0, "Route B refuses function {at}: {why:?}");
    let out = beamc_core::finish_certified(&s.mach, target, s.reflection)
        .unwrap_or_else(|e| panic!("encoding ({}): {}", e.stage, e.message));
    assert!(out.relocs.iter().any(|r| r.symbol == "beamrt_make_fun_thunk"));
}

#[test]
fn selected_code_that_calls_a_closure_is_encoded_on_the_cut_route_only() {
    let target = Target::LinuxX86_64;
    let s = selected(include_bytes!("fixtures/call_fun.beam"), target);
    let calls = |op: &MachOp| matches!(op, MachOp::CallRt { sym: RtSym::ApplyFun, .. });
    let callers: Vec<usize> = (0..s.mach.functions.len()).filter(|&g| s.mach.functions[g].ops.iter().any(calls)).collect();
    assert!(!callers.is_empty());
    for g in callers {
        let strict = linear_check_certified(&s.low, g, target, &s.mach.functions[g], &s.match_ctx);
        assert!(!strict.accepted(), "the strict route accepts the ApplyFun call of function {g}");
    }
    let (certs, why) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    let (at, verdict) = check_program_cut(&s.low, target, &s.mach, &certs);
    assert_eq!(verdict, 0, "Route B refuses function {at}: {why:?}");
    let out = beamc_core::finish_certified(&s.mach, target, s.reflection)
        .unwrap_or_else(|e| panic!("encoding ({}): {}", e.stage, e.message));
    assert!(out.relocs.iter().any(|r| r.symbol == "beamrt_apply_fun_thunk"));
}
