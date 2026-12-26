//! The comparisons, `trim` and the opcodes that raise, through the whole certified build on the CUT
//! route: accepted where a comparison is an equality with an immediate, and refused where it needs
//! `CallRt BifCmp`: every order (`<`, `>=`), whatever its operands. Route B's check takes that call;
//! the certified encoding gate (`verify_encoded_layout_certified`) does not, as the row is not
//! admitted (FAILSTOP_GAPS `BIFCMP-MAP-PROBE`), so no certified image has one.

use beamc_core::beam::decode_module;
use beamc_core::certcheck_mach::check_program_cut;
use beamc_core::encode::CompiledProgram;
use beamc_core::witness::ProgramWitness;
use beamc_core::{CompileError, Target};

const TARGET: Target = Target::LinuxX86_64;

/// The CUT build of one module, after Route B alone has accepted its selection.
fn cut_build(raw: &[u8]) -> Result<CompiledProgram, CompileError> {
    let mut witness = ProgramWitness::default();
    let (low, mach) = beamc_core::certified_selection(&[raw], TARGET, &witness)
        .unwrap_or_else(|e| panic!("selection ({}): {}", e.stage, e.message));
    witness.cut_certs = beamc_oracle::cut_cert::cut_certs_any(&low, &mach).0;
    let (at, verdict) = check_program_cut(&low, TARGET, &mach, &witness.cut_certs);
    assert_eq!(verdict, 0, "Route B refuses function {at}");
    beamc_core::compile_program_certified_cut(&[raw], TARGET, &witness).map(|c| c.program)
}

#[test]
fn equality_trim_and_raises_pass_the_cut_build() {
    let raw: &[u8] = include_bytes!("fixtures/flow_ops.beam");
    let code = decode_module(raw).unwrap().code;
    // is_eq_exact, is_ne_exact, trim, badmatch, if_end, case_end, badrecord
    for op in [43, 44, 136, 72, 73, 74, 180] {
        assert!(code.iter().any(|i| i.opcode == op), "the fixture has no opcode {op}");
    }
    let out = cut_build(raw).unwrap_or_else(|e| panic!("CUT build ({}): {}", e.stage, e.message));
    assert!(out.relocs.iter().any(|r| r.symbol == "beamrt_raise_thunk"));
    assert!(out.relocs.iter().all(|r| r.symbol != "beamrt_bif_cmp_thunk"));
}

#[test]
fn an_order_is_refused_at_the_encoding() {
    let raw: &[u8] = include_bytes!("fixtures/flow_cmp.beam");
    let code = decode_module(raw).unwrap().code;
    assert!([39, 40].iter().all(|op| code.iter().any(|i| i.opcode == *op)), "no is_lt or no is_ge");
    // The gate's message also covers relocation windows, so the row itself is checked first.
    let witness = ProgramWitness::default();
    let (_, mach) = beamc_core::certified_selection(&[raw], TARGET, &witness)
        .unwrap_or_else(|e| panic!("selection ({}): {}", e.stage, e.message));
    assert!(format!("{mach:?}").contains("BifCmp"), "the selected code does not call BifCmp");
    let e = cut_build(raw).map(|_| ()).expect_err("an image that calls BifCmp is certified");
    assert!(e.message.contains("a runtime relocation outside the machine model's rows"), "refused by another check ({}): {}", e.stage, e.message);
}
