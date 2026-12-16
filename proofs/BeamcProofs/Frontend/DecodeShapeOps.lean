/-
OTP 29's opcode table entries (`crates/beamc-core/src/beam/opcodes.rs`, `OPCODES`) of the opcodes
`Top.Loader.LoaderShape` constrains, as the extracted `op_info` returns them.
-/
import BeamcProofs.Frontend.DecodeShapeKinds

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

private theorem lookupOp (op : U32) (index : Usize) (info : beam.opcodes.OpInfo)
    (nonzero : op ≠ 0#u32) (supported : ¬op > beam.opcodes.MAX_GENERIC_OPCODE)
    (cast : UScalar.cast .Usize op = index)
    (read : Array.index_usize beam.opcodes.OPCODES index = ok info) :
    beam.opcodes.op_info op = ok (some info) := by
  rw [beam.opcodes.op_info, ite_eq_right nonzero, ite_eq_right supported, cast]
  change Aeneas.Std.bind (ok index) _ = _
  rw [bind_ok, read, bind_ok]

set_option maxRecDepth 4096 in
theorem opInfo_13 :
    beam.opcodes.op_info 13#u32 = ok (some
      { «name» := toStr "allocate_heap", arity := 3#u8, spec := toStr "UMU", obsolete := false }) := by
  apply lookupOp _ 13#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_16 :
    beam.opcodes.op_info 16#u32 = ok (some
      { «name» := toStr "test_heap", arity := 2#u8, spec := toStr "MU", obsolete := false }) := by
  apply lookupOp _ 16#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_22 :
    beam.opcodes.op_info 22#u32 = ok (some
      { «name» := toStr "timeout", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOp _ 22#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_45 :
    beam.opcodes.op_info 45#u32 = ok (some
      { «name» := toStr "is_integer", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 45#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_46 :
    beam.opcodes.op_info 46#u32 = ok (some
      { «name» := toStr "is_float", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 46#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_47 :
    beam.opcodes.op_info 47#u32 = ok (some
      { «name» := toStr "is_number", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 47#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_49 :
    beam.opcodes.op_info 49#u32 = ok (some
      { «name» := toStr "is_pid", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 49#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_50 :
    beam.opcodes.op_info 50#u32 = ok (some
      { «name» := toStr "is_reference", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 50#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_51 :
    beam.opcodes.op_info 51#u32 = ok (some
      { «name» := toStr "is_port", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 51#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_53 :
    beam.opcodes.op_info 53#u32 = ok (some
      { «name» := toStr "is_binary", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 53#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_55 :
    beam.opcodes.op_info 55#u32 = ok (some
      { «name» := toStr "is_list", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 55#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_77 :
    beam.opcodes.op_info 77#u32 = ok (some
      { «name» := toStr "is_function", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 77#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_114 :
    beam.opcodes.op_info 114#u32 = ok (some
      { «name» := toStr "is_boolean", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 114#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_115 :
    beam.opcodes.op_info 115#u32 = ok (some
      { «name» := toStr "is_function2", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 115#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_129 :
    beam.opcodes.op_info 129#u32 = ok (some
      { «name» := toStr "is_bitstr", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 129#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_136 :
    beam.opcodes.op_info 136#u32 = ok (some
      { «name» := toStr "trim", arity := 2#u8, spec := toStr "UU", obsolete := false }) := by
  apply lookupOp _ 136#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_159 :
    beam.opcodes.op_info 159#u32 = ok (some
      { «name» := toStr "is_tagged_tuple", arity := 4#u8, spec := toStr "LSUA", obsolete := false }) := by
  apply lookupOp _ 159#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_172 :
    beam.opcodes.op_info 172#u32 = ok (some
      { «name» := toStr "init_yregs", arity := 1#u8, spec := toStr "l", obsolete := false }) := by
  apply lookupOp _ 172#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_186 :
    beam.opcodes.op_info 186#u32 = ok (some
      { «name» := toStr "is_any_native_record", arity := 2#u8, spec := toStr "LS", obsolete := false }) := by
  apply lookupOp _ 186#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_187 :
    beam.opcodes.op_info 187#u32 = ok (some
      { «name» := toStr "is_native_record", arity := 4#u8, spec := toStr "LSAA", obsolete := false }) := by
  apply lookupOp _ 187#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_190 :
    beam.opcodes.op_info 190#u32 = ok (some
      { «name» := toStr "is_record_accessible", arity := 3#u8, spec := toStr "LSS", obsolete := false }) := by
  apply lookupOp _ 190#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_empty : (toStr "").val = [] := by
  first | rfl | decide +kernel

theorem spec_LS : (toStr "LS").val = [76#u8, 83#u8] := by
  first | rfl | decide +kernel

theorem spec_LSAA : (toStr "LSAA").val = [76#u8, 83#u8, 65#u8, 65#u8] := by
  first | rfl | decide +kernel

theorem spec_LSS : (toStr "LSS").val = [76#u8, 83#u8, 83#u8] := by
  first | rfl | decide +kernel

theorem spec_LSUA : (toStr "LSUA").val = [76#u8, 83#u8, 85#u8, 65#u8] := by
  first | rfl | decide +kernel

theorem spec_MU : (toStr "MU").val = [77#u8, 85#u8] := by
  first | rfl | decide +kernel

theorem spec_UMU : (toStr "UMU").val = [85#u8, 77#u8, 85#u8] := by
  first | rfl | decide +kernel

theorem spec_UU : (toStr "UU").val = [85#u8, 85#u8] := by
  first | rfl | decide +kernel

theorem spec_l : (toStr "l").val = [108#u8] := by
  first | rfl | decide +kernel

/-! ### The F0 opcodes (`DECODE-PROJ` on the narrow build) -/

set_option maxRecDepth 4096 in
theorem opInfo_1 :
    beam.opcodes.op_info 1#u32 = ok (some
      { «name» := toStr "label", arity := 1#u8, spec := toStr "U", obsolete := false }) := by
  apply lookupOp _ 1#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_2 :
    beam.opcodes.op_info 2#u32 = ok (some
      { «name» := toStr "func_info", arity := 3#u8, spec := toStr "AAU", obsolete := false }) := by
  apply lookupOp _ 2#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_3 :
    beam.opcodes.op_info 3#u32 = ok (some
      { «name» := toStr "int_code_end", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOp _ 3#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_19 :
    beam.opcodes.op_info 19#u32 = ok (some
      { «name» := toStr "return", arity := 0#u8, spec := toStr "", obsolete := false }) := by
  apply lookupOp _ 19#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_64 :
    beam.opcodes.op_info 64#u32 = ok (some
      { «name» := toStr "move", arity := 2#u8, spec := toStr "SD", obsolete := false }) := by
  apply lookupOp _ 64#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_78 :
    beam.opcodes.op_info 78#u32 = ok (some
      { «name» := toStr "call_ext_only", arity := 2#u8, spec := toStr "UI", obsolete := false }) := by
  apply lookupOp _ 78#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_153 :
    beam.opcodes.op_info 153#u32 = ok (some
      { «name» := toStr "line", arity := 1#u8, spec := toStr "N", obsolete := false }) := by
  apply lookupOp _ 153#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_61 :
    beam.opcodes.op_info 61#u32 = ok (some
      { «name» := toStr "jump", arity := 1#u8, spec := toStr "L", obsolete := false }) := by
  apply lookupOp _ 61#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_L : (toStr "L").val = [76#u8] := by
  first | rfl | decide +kernel

theorem spec_U : (toStr "U").val = [85#u8] := by
  first | rfl | decide +kernel

theorem spec_AAU : (toStr "AAU").val = [65#u8, 65#u8, 85#u8] := by
  first | rfl | decide +kernel

theorem spec_SD : (toStr "SD").val = [83#u8, 68#u8] := by
  first | rfl | decide +kernel

theorem spec_UI : (toStr "UI").val = [85#u8, 73#u8] := by
  first | rfl | decide +kernel

end BeamcProofs.Frontend
