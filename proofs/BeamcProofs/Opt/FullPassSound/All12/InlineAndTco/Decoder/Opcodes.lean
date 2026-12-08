import BeamcCore.Beam.Funs

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Evaluation

open Aeneas Aeneas.Std Result beamc_core
set_option maxRecDepth 4096

/-! Checked table entries for the opcodes used by the inline and tail-call fixtures. -/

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

private theorem opInfoCall :
    beam.opcodes.op_info 4#u32 = ok (some
      { «name» := toStr "call", arity := 2#u8, spec := toStr "UL", obsolete := false }) := by
  apply lookupOpcode _ 4#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

private theorem opInfoCallOnly :
    beam.opcodes.op_info 6#u32 = ok (some
      { «name» := toStr "call_only", arity := 2#u8, spec := toStr "UL", obsolete := false }) := by
  apply lookupOpcode _ 6#usize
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

/- Decode the known opcodes without reducing the entire extracted opcode table. -/
open Lean Meta in
scoped cbv_simproc ↓ evalFixtureOpcode (beam.opcodes.op_info _) := fun e => do
  for equation in [``opInfoLabel, ``opInfoFuncInfo, ``opInfoEnd, ``opInfoCall, ``opInfoCallOnly,
      ``opInfoReturn, ``opInfoMove] do
    let proof := mkConst equation
    let some (_, lhs, rhs) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq lhs.appArg! e.appArg!) then
      return .step rhs proof
  return .rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Evaluation
