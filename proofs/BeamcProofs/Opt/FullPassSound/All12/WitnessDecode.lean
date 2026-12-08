import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Beam.Funs

namespace BeamcProofs.Opt.FullPassSound.WitnessDecode

open Aeneas Aeneas.Std Result beamc_core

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

private theorem opInfoExactEq :
    beam.opcodes.op_info 43#u32 = ok (some
      { «name» := toStr "is_eq_exact", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOpcode _ 43#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoJump :
    beam.opcodes.op_info 61#u32 = ok (some
      { «name» := toStr "jump", arity := 1#u8, spec := toStr "L", obsolete := false }) := by
  apply lookupOpcode _ 61#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoMove :
    beam.opcodes.op_info 64#u32 = ok (some
      { «name» := toStr "move", arity := 2#u8, spec := toStr "SD", obsolete := false }) := by
  apply lookupOpcode _ 64#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

attribute [scoped cbv_opaque] beam.opcodes.op_info

/- `cbv` reduces opcode operands to scalar structures. Select only the exact
   table equations needed by this fixture, using definitional equality on the
   operand before examining the extracted table. -/
open Lean Meta in
scoped cbv_simproc ↓ evalFixtureOpcode (beam.opcodes.op_info _) := fun e => do
  for equation in [``opInfoLabel, ``opInfoFuncInfo, ``opInfoEnd, ``opInfoReturn,
      ``opInfoExactEq, ``opInfoJump, ``opInfoMove, ``opInfoGcBif2] do
    let proof := mkConst equation
    let some (_, lhs, rhs) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq lhs.appArg! e.appArg!) then
      return .step rhs proof
  return .rfl

/-- Chunk layout of the single-export fixtures with empty imports and no
optional chunks. Offsets count from the start of the BEAM file. -/
def singleExportChunks (codeLength imports exports : Usize) : beam.RawChunks where
  atu8 := some (20#usize, 8#usize)
  atom := none
  code := some (36#usize, codeLength)
  impt := some (imports, 4#usize)
  expt := some (exports, 16#usize)
  loct := none
  funt := none
  strt := none
  litt := none
  line := none
  recs := none
  «meta» := none
  attr := none
  cinf := none
  type_ := none

namespace Validation

attribute [scoped cbv_opaque] beam.validate.validate_module

open Lean Meta in
scoped cbv_simproc ↓ applyFixtureValidation (beam.validate.validate_module _) := fun e => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    unless lhs.getAppFn.isConstOf ``beam.validate.validate_module do continue
    if ← withTransparency .all (isDefEq lhs.appArg! e.appArg!) then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

end Validation

end BeamcProofs.Opt.FullPassSound.WitnessDecode
