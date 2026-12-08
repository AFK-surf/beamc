import BeamcProofs.Opt.FullPassSound.All12.ArithmeticDecodeChunks

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

private theorem lookupOpcode (op : U32) (index : Usize) (info : beam.opcodes.OpInfo)
    (nonzero : op ≠ 0#u32) (supported : ¬op > beam.opcodes.MAX_GENERIC_OPCODE)
    (cast : UScalar.cast .Usize op = index)
    (read : Array.index_usize beam.opcodes.OPCODES index = ok info) :
    beam.opcodes.op_info op = ok (some info) := by
  rw [beam.opcodes.op_info, ite_eq_right nonzero, ite_eq_right supported, cast]
  change Aeneas.Std.bind (ok index) _ = _
  rw [bind_ok, read, bind_ok]

private theorem opInfoLabel :
    beam.opcodes.op_info 1#u32 = ok (some
      { «name» := toStr "label", arity := 1#u8, spec := toStr "U", obsolete := false }) := by
  apply lookupOpcode _ 1#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoFuncInfo :
    beam.opcodes.op_info 2#u32 = ok (some
      { «name» := toStr "func_info", arity := 3#u8, spec := toStr "AAU", obsolete := false }) := by
  apply lookupOpcode _ 2#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoEnd :
    beam.opcodes.op_info 3#u32 = ok (some
      { «name» := toStr "int_code_end", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOpcode _ 3#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoReturn :
    beam.opcodes.op_info 19#u32 = ok (some
      { «name» := toStr "return", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOpcode _ 19#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoGcBif2 :
    beam.opcodes.op_info 125#u32 = ok (some
      { «name» := toStr "gc_bif2", arity := 6#u8, spec := toStr "LUISSD", obsolete := false }) := by
  apply lookupOpcode _ 125#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

attribute [local cbv_opaque] beam.opcodes.op_info

/- `cbv` reduces opcode operands to scalar structures. Select only the exact
   table equations needed by this fixture, using definitional equality on the
   operand before examining the extracted table. -/
open Lean Meta in
local cbv_simproc ↓ evalFixtureOpcode (beam.opcodes.op_info _) := fun e => do
  for equation in [``opInfoLabel, ``opInfoFuncInfo, ``opInfoEnd, ``opInfoReturn, ``opInfoGcBif2] do
    let proof := mkConst equation
    let some (_, lhs, rhs) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq lhs.appArg! e.appArg!) then
      return .step rhs proof
  return .rfl

theorem arithConstCodeEval :
    beam.parse_code arithConstCodeChunk false =
      ok (.Ok (arithConstBeamModule.code, arithConstBeamModule.max_opcode,
        arithConstBeamModule.label_count, arithConstBeamModule.function_count,
        arithConstBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem arithConstModuleValid : beam.validate.validate_module arithConstBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
