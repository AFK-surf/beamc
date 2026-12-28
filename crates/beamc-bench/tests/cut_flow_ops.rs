//! The comparisons, `trim` and the opcodes that raise, through the whole certified build on the CUT
//! route. The strict route's linear check refuses every comparison. On the CUT route an equality
//! with an immediate is compared inline; every order (`<`, `>=`), whatever its operands, has a
//! slow path that calls `CallRt BifCmp`.

use beamc_core::beam::{decode_module, BeamArg};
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

fn assert_strict_refuses(raw: &[u8]) {
    let strict = beamc_core::compile_program_certified(&[raw], TARGET, &ProgramWitness::default())
        .map(|_| ())
        .expect_err("the strict route accepts a comparison");
    assert_eq!(strict.stage, "linear_check", "{}", strict.message);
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
    assert_strict_refuses(raw);
}

#[test]
fn an_order_passes_the_cut_build_only_with_its_runtime_call() {
    let raw: &[u8] = include_bytes!("fixtures/flow_cmp.beam");
    let code = decode_module(raw).unwrap().code;
    assert!([39, 40].iter().all(|op| code.iter().any(|i| i.opcode == *op)), "no is_lt or no is_ge");
    let out = cut_build(raw).unwrap_or_else(|e| panic!("CUT build ({}): {}", e.stage, e.message));
    assert!(out.relocs.iter().any(|r| r.symbol == "beamrt_bif_cmp_thunk"));
    assert_strict_refuses(raw);
}

/// The operand forms on the frame: a closure that captures a y register and is made in one, a
/// `select_val` and a `select_tuple_arity` on a y register, a literal moved into a y register, `is_map`.
#[test]
fn operands_in_y_registers_and_is_map_pass_the_cut_build() {
    let raw: &[u8] = include_bytes!("../../../tests/fixtures/stage/cv_yreg.beam");
    let code = decode_module(raw).unwrap().code;
    let y = |a: &BeamArg| matches!(a, BeamArg::YReg(_));
    let captures_y = |a: &BeamArg| matches!(a, BeamArg::List(free) if free.iter().any(y));
    assert!(code.iter().any(|i| i.opcode == 171 && y(&i.args[1]) && captures_y(&i.args[2])), "no make_fun3");
    assert!([59, 60].iter().all(|op| code.iter().any(|i| i.opcode == *op && y(&i.args[0]))), "no switch");
    assert!(code.iter().any(|i| i.opcode == 64 && matches!(i.args[0], BeamArg::LiteralRef(_)) && y(&i.args[1])), "no move");
    assert!(code.iter().any(|i| i.opcode == 156 && y(&i.args[1])), "no is_map");
    cut_build(raw).unwrap_or_else(|e| panic!("CUT build ({}): {}", e.stage, e.message));
}

/// The map instructions pass the certified build's front end (`check_narrow`) and its selection. Their
/// runtime calls have no certified row yet, so both routes refuse the object after it.
#[test]
fn map_instructions_pass_the_front_end_and_stop_at_the_back_end() {
    let raw: &[u8] = include_bytes!("fixtures/flow_map.beam");
    let code = decode_module(raw).unwrap().code;
    // put_map_assoc, put_map_exact, has_map_fields, get_map_elements
    for op in [154, 155, 157, 158] {
        assert!(code.iter().any(|i| i.opcode == op), "the fixture has no opcode {op}");
    }
    let mut witness = ProgramWitness::default();
    let (low, mach) = beamc_core::certified_selection(&[raw], TARGET, &witness)
        .unwrap_or_else(|e| panic!("selection ({}): {}", e.stage, e.message));
    witness.cut_certs = beamc_oracle::cut_cert::cut_certs_any(&low, &mach).0;
    let cut = beamc_core::compile_program_certified_cut(&[raw], TARGET, &witness).map(|_| ());
    assert_eq!(cut.expect_err("the CUT route accepts a map call").stage, "cut_check");
    assert_strict_refuses(raw);
}
