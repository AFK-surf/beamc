//! `send` is admitted on the CUT route: the certified build takes a module that sends (`compile_program_certified_cut`),
//! whose code calls `beamrt_send_thunk` and leaves the function when the answer is THE_NON_VALUE, and refuses it
//! once that check is gone. The strict route refuses the module.

use beamc_bench::headline::selected_program;
use beamc_core::certcheck_mach::{check_program_cut, CUT_CALL_PROP};
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

const SEND: &[u8] = include_bytes!("../../../tests/fixtures/stage/cv_cut_send.beam");
const T: Target = Target::LinuxX86_64;

#[test]
fn the_certified_build_accepts_a_send_on_the_cut_route_only() {
    let mut witness = ProgramWitness::default();
    let (low, mach) = beamc_core::certified_selection(&[SEND], T, &witness)
        .unwrap_or_else(|e| panic!("selection ({}): {}", e.stage, e.message));
    witness.cut_certs = beamc_oracle::cut_cert::cut_certs_any(&low, &mach).0;
    let out = beamc_core::compile_program_certified_cut(&[SEND], T, &witness)
        .unwrap_or_else(|e| panic!("CUT route ({}): {}", e.stage, e.message));
    assert_eq!(out.program.relocs.iter().filter(|r| r.symbol == "beamrt_send_thunk").count(), 3);
    let strict = beamc_core::compile_program_certified(&[SEND], T, &witness)
        .map(|_| ())
        .expect_err("the strict route accepts a send");
    assert_eq!(strict.stage, "linear_check", "{}", strict.message);
}

#[test]
fn a_send_without_its_check_is_refused() {
    let mut s = selected_program(&[SEND], T, |beam, ssa| beamc_oracle::analyze_program_for(beam, ssa, T))
        .unwrap_or_else(|e| panic!("front end ({}): {}", e.stage, e.message));
    let n = s.mach.functions.len();
    let (certs, _) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &certs), (n, 0));
    let sends = |op: &MachOp| matches!(op, MachOp::CallRt { sym: RtSym::Send, .. });
    let f = s.mach.functions.iter().position(|m| m.ops.iter().any(sends)).expect("a send");
    let ops = &mut s.mach.functions[f].ops;
    let at = ops.iter().position(sends).expect("the send");
    assert!(matches!(ops[at + 1], MachOp::CmpRI { .. }) && matches!(ops[at + 2], MachOp::Jcc { .. }));
    ops.drain(at + 1..at + 3);
    let (certs, _) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &certs), (f, CUT_CALL_PROP));
}
