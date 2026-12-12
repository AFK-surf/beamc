import Batteries.Tactic.OpenPrivate
import BeamcProofs.Frontend.DecodeShapeOps

/-! The handler operand of `catch` 62, `catch_end` 63, `try` 104, `try_end` 105 and `try_case` 106
is a Y register in every validated module: OTP 29's spec of these opcodes is `YL` / `Y`
(`crates/beamc-core/src/beam/opcodes.rs`), and `check_instr_operands` checks it
(`validate.rs`, `operand_kind_ok` byte `Y`). -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftTryOperand

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Frontend
open private lookupOp from BeamcProofs.Frontend.DecodeShapeOps

/-- A Y register operand, as `operand_kind_ok` byte `Y` accepts it. -/
def IsY : BeamArg → Prop
  | .YReg _ => True
  | .TypedReg _ true _ => True
  | _ => False

theorem kind_y {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 89#u8 a = ok true) : IsY a := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | trivial
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | skip
  rename_i isY _
  cases isY
  · exfalso
    have h2 : false = true := Result.ok_injective h
    cases h2
  · trivial

set_option maxRecDepth 4096 in
theorem opInfo_62 :
    beam.opcodes.op_info 62#u32 = ok (some
      { «name» := toStr "catch", arity := 2#u8, spec := toStr "YL", obsolete := false }) := by
  apply lookupOp _ 62#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_63 :
    beam.opcodes.op_info 63#u32 = ok (some
      { «name» := toStr "catch_end", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 63#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_104 :
    beam.opcodes.op_info 104#u32 = ok (some
      { «name» := toStr "try", arity := 2#u8, spec := toStr "YL", obsolete := false }) := by
  apply lookupOp _ 104#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_105 :
    beam.opcodes.op_info 105#u32 = ok (some
      { «name» := toStr "try_end", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 105#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_106 :
    beam.opcodes.op_info 106#u32 = ok (some
      { «name» := toStr "try_case", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 106#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_YL : (toStr "YL").val = [89#u8, 76#u8] := by
  first | rfl | decide +kernel

theorem spec_Y : (toStr "Y").val = [89#u8] := by
  first | rfl | decide +kernel

private theorem cast_op {op : U16} {X : U32} (h : op.val = X.val) : UScalar.cast .U32 op = X :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; exact h)

private theorem first_y {m : BeamModule} {ins : BeamInstr} {spec : Str} {bytes : List U8}
    (hs : spec.val = 89#u8 :: bytes)
    (kinds : ∀ j (hj : j < spec.val.length), ∃ ha : j < (alloc.vec.Vec.deref ins.args).val.length,
      beam.validate.operand_kind_ok m ins.opcode spec.val[j] (alloc.vec.Vec.deref ins.args).val[j] = ok true)
    {a : BeamArg} (at0 : ins.args.val[0]? = some a) : IsY a := by
  obtain ⟨ha, k⟩ := kinds 0 (by rw [hs]; simp)
  have e1 : spec.val[0]'(by rw [hs]; simp) = 89#u8 := by
    have : spec.val[0]? = some 89#u8 := by rw [hs]; rfl
    rw [List.getElem?_eq_getElem (by rw [hs]; simp)] at this
    exact Option.some.inj this
  have e2 : (alloc.vec.Vec.deref ins.args).val[0]'ha = a := by
    have : (alloc.vec.Vec.deref ins.args).val[0]? = some a := by simpa using at0
    rw [List.getElem?_eq_getElem ha] at this
    exact Option.some.inj this
  rw [e1, e2] at k
  exact kind_y k

/-- **The handler operand of a validated `try`/`catch` instruction is a Y register.** -/
theorem handler_operand_y {m : BeamModule} {defined : Slice Bool} {ins : BeamInstr}
    (h : beam.validate.check_instr_operands m defined ins = ok (.Ok ()))
    (op : ins.opcode.val = 62 ∨ ins.opcode.val = 63 ∨ ins.opcode.val = 104 ∨ ins.opcode.val = 105 ∨
      ins.opcode.val = 106)
    {a : BeamArg} (at0 : ins.args.val[0]? = some a) : IsY a := by
  obtain ⟨oi, hoi, _, kinds⟩ := check_instr_operands_facts h
  rcases op with o | o | o | o | o
  · rw [cast_op (X := 62#u32) (by rw [o]; rfl), opInfo_62] at hoi
    cases Option.some.inj (Result.ok_injective hoi)
    exact first_y spec_YL kinds at0
  · rw [cast_op (X := 63#u32) (by rw [o]; rfl), opInfo_63] at hoi
    cases Option.some.inj (Result.ok_injective hoi)
    exact first_y spec_Y kinds at0
  · rw [cast_op (X := 104#u32) (by rw [o]; rfl), opInfo_104] at hoi
    cases Option.some.inj (Result.ok_injective hoi)
    exact first_y spec_YL kinds at0
  · rw [cast_op (X := 105#u32) (by rw [o]; rfl), opInfo_105] at hoi
    cases Option.some.inj (Result.ok_injective hoi)
    exact first_y spec_Y kinds at0
  · rw [cast_op (X := 106#u32) (by rw [o]; rfl), opInfo_106] at hoi
    cases Option.some.inj (Result.ok_injective hoi)
    exact first_y spec_Y kinds at0

end BeamcProofs.Sim.BeamToSsa.LiftTryOperand
