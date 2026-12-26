//! Selected code that allocates on the heap passes the CUT route's two gates after selection:
//! Route B (`check_program_cut`) accepts it, its inline heap check calling
//! `beamrt_gc_alloc_thunk` on the slow path, and so does the certified encoding gate
//! (`finish_certified`: `verify_encoded_layout_certified`), which reads the `admitted` column of
//! the runtime-entry table. The strict route's linear check refuses the allocating function.
//!
//! The whole certified build takes the module on the CUT route (`compile_program_certified_cut`)
//! and refuses it on the strict one.

use beamc_core::certcheck_mach::check_program_cut;
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::mach_verify::linear::linear_check_certified;
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

#[test]
fn selected_code_that_allocates_is_encoded_on_the_cut_route_only() {
    let raw: &[u8] = include_bytes!("fixtures/gc_alloc.beam");
    let target = Target::LinuxX86_64;
    let s = beamc_bench::headline::selected_program(&[raw], target, |beam, ssa| {
        beamc_oracle::analyze_program_for(beam, ssa, target)
    })
    .unwrap_or_else(|e| panic!("front end ({}): {}", e.stage, e.message));
    let allocates = |op: &MachOp| matches!(op, MachOp::CallRt { sym: RtSym::GcAlloc, .. });
    let g = s.mach.functions.iter().position(|f| f.ops.iter().any(allocates)).expect("a GcAlloc call is selected");
    let strict = linear_check_certified(&s.low, g, target, &s.mach.functions[g], &s.match_ctx);
    assert!(!strict.accepted(), "the strict linear check accepts a GcAlloc call");

    let (certs, _) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    let (at, verdict) = check_program_cut(&s.low, target, &s.mach, &certs);
    assert_eq!(verdict, 0, "Route B refuses function {at}");
    let out = beamc_core::finish_certified(&s.mach, target, s.reflection)
        .unwrap_or_else(|e| panic!("encoding ({}): {}", e.stage, e.message));
    assert!(out.relocs.iter().any(|r| r.symbol == "beamrt_gc_alloc_thunk"));
}

#[test]
fn the_certified_build_accepts_an_allocating_module_on_the_cut_route_only() {
    let raw: &[u8] = include_bytes!("fixtures/gc_alloc.beam");
    let target = Target::LinuxX86_64;
    let mut witness = ProgramWitness::default();
    let (low, mach) = beamc_core::certified_selection(&[raw], target, &witness)
        .unwrap_or_else(|e| panic!("selection ({}): {}", e.stage, e.message));
    witness.cut_certs = beamc_oracle::cut_cert::cut_certs_any(&low, &mach).0;
    let out = beamc_core::compile_program_certified_cut(&[raw], target, &witness)
        .unwrap_or_else(|e| panic!("CUT route ({}): {}", e.stage, e.message));
    assert!(out.program.relocs.iter().any(|r| r.symbol == "beamrt_gc_alloc_thunk"));
    let strict = beamc_core::compile_program_certified(&[raw], target, &witness)
        .map(|_| ())
        .expect_err("the strict route accepts an allocating module");
    assert_eq!(strict.stage, "linear_check", "{}", strict.message);
}
