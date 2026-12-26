import BeamcProofs.Sim.BeamToSsa.LiftHandlerPush
import BeamcProofs.Top.LiftExecOutcome
import BeamcProofs.Top.LiftFrameFamily
import BeamcProofs.Top.LoaderShapeDecode

/-! # Handler entry and normal handler exit (G4 and G5 `try`)

`catch` (62) and `try` (104) push a handler, `catch_end` (63) and `try_end` (105) pop it when nothing is caught. The
target's handlers are static, so it stands still at all four. The slot of each is a Y register: the decoder checks the
operand kinds of every instruction (`validate::check_instr_operands`). -/

namespace BeamcProofs.Top.LiftHandlerSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Frontend (kind_label check_instr_operands_facts)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftFrameFamily (single_of_lowered)
open BeamcProofs.Top.LiftOpcodeSites (PlacedAt)

open private lookupOp from BeamcProofs.Frontend.DecodeShapeOps
open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

/-! ## The operands -/

set_option maxRecDepth 4096 in
theorem opInfo_62 : beam.opcodes.op_info 62#u32 = ok (some
    { «name» := toStr "catch", arity := 2#u8, spec := toStr "YL", obsolete := false }) := by
  apply lookupOp _ 62#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_63 : beam.opcodes.op_info 63#u32 = ok (some
    { «name» := toStr "catch_end", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 63#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_104 : beam.opcodes.op_info 104#u32 = ok (some
    { «name» := toStr "try", arity := 2#u8, spec := toStr "YL", obsolete := false }) := by
  apply lookupOp _ 104#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_106 : beam.opcodes.op_info 106#u32 = ok (some
    { «name» := toStr "try_case", arity := 1#u8, spec := toStr "Y", obsolete := false }) := by
  apply lookupOp _ 106#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_YL : (toStr "YL").val = [89#u8, 76#u8] := by first | rfl | decide +kernel

theorem spec_Y : (toStr "Y").val = [89#u8] := by first | rfl | decide +kernel

/-- An operand that names the Y register `r`, typed or not. -/
def IsY (a : beam.BeamArg) (r : U32) : Prop := a = .YReg r ∨ ∃ t, a = .TypedReg r true t

/-- An operand of kind `Y` is a Y register. -/
theorem kind_y {m : beam.BeamModule} {op : U16} {a : beam.BeamArg}
    (h : beam.validate.operand_kind_ok m op 89#u8 a = ok true) : ∃ r, IsY a r := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  case YReg r => exact ⟨r, .inl rfl⟩
  case TypedReg r isY t =>
    cases isY with
    | true => exact ⟨r, .inr ⟨t, rfl⟩⟩
    | false => exact absurd (Result.ok_injective (show ok false = ok true from h)) (by decide)
  all_goals exact absurd (Result.ok_injective (show ok false = ok true from h)) (by decide)

/-- The operands of a handler entry: a Y register and a label. -/
theorem enter_operands {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (opcode : ins.opcode.val = 62 ∨ ins.opcode.val = 104) :
    ∃ a r l, ins.args.val = [a, .Label l] ∧ IsY a r := by
  obtain ⟨d, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts checked
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  rcases opcode with op | op
  · cases Loader.entry_of hoi (X := 62#u32) (by rw [op]; rfl) opInfo_62
    obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
    obtain ⟨r, isY⟩ := kind_y (Loader.kindAt spec_YL kinds' 0 (by simp) _ rfl a0 (by simp [h]))
    obtain ⟨l, rfl⟩ := kind_label (Loader.kindAt spec_YL kinds' 1 (by simp) _ rfl a1 (by simp [h]))
    exact ⟨a0, r, l, h, isY⟩
  · cases Loader.entry_of hoi (X := 104#u32) (by rw [op]; rfl) opInfo_104
    obtain ⟨a0, a1, h⟩ := Loader.len2 (by simpa using len)
    obtain ⟨r, isY⟩ := kind_y (Loader.kindAt spec_YL kinds' 0 (by simp) _ rfl a0 (by simp [h]))
    obtain ⟨l, rfl⟩ := kind_label (Loader.kindAt spec_YL kinds' 1 (by simp) _ rfl a1 (by simp [h]))
    exact ⟨a0, r, l, h, isY⟩

/-- The operand of `catch_end` and of `try_case`: a Y register. -/
theorem landing_operand {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (opcode : ins.opcode.val = 63 ∨ ins.opcode.val = 106) : ∃ a r, ins.args.val = [a] ∧ IsY a r := by
  obtain ⟨d, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts checked
  have kinds' : Loader.Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  rcases opcode with op | op
  · cases Loader.entry_of hoi (X := 63#u32) (by rw [op]; rfl) opInfo_63
    obtain ⟨a0, h⟩ := Loader.len1 (by simpa using len)
    obtain ⟨r, isY⟩ := kind_y (Loader.kindAt spec_Y kinds' 0 (by simp) _ rfl a0 (by simp [h]))
    exact ⟨a0, r, h, isY⟩
  · cases Loader.entry_of hoi (X := 106#u32) (by rw [op]; rfl) opInfo_106
    obtain ⟨a0, h⟩ := Loader.len1 (by simpa using len)
    obtain ⟨r, isY⟩ := kind_y (Loader.kindAt spec_Y kinds' 0 (by simp) _ rfl a0 (by simp [h]))
    exact ⟨a0, r, h, isY⟩

/-- The front end and the lifter read the same Y register. -/
theorem IsY.slot {a : beam.BeamArg} {r y : U32} {slot : Nat} {state : FnLift} (isY : IsY a r)
    (register : Frontend.register a = some slot) (number : FnLift.y_num state a = ok y) : slot = 1024 + y.val := by
  rcases isY with rfl | ⟨t, rfl⟩
  · obtain rfl := Result.ok_injective (show ok r = ok y from number)
    simp only [Frontend.register] at register
    split at register
    · exact (Option.some.inj register).symm
    · cases register
  · obtain rfl := Result.ok_injective (show ok r = ok y from number)
    simp only [Frontend.register] at register
    split at register
    · exact (Option.some.inj register).symm
    · cases register

/-! ## The decoded instructions -/

/-- A handler entry is decoded from its Y slot and its label. -/
theorem enter_decoded {ctx : Frontend.Context} {pc op : Nat} {a : beam.BeamArg} {l : U32} {isCatch : Bool}
    {slot target : Nat} (opcode : op = if isCatch then 62 else 104)
    (single : lowerSingle ctx pc op [a, .Label l] = some (handlerEnterInstruction isCatch slot target)) :
    Frontend.register a = some slot ∧ ctx.pc l.val = some target := by
  have decode : ∀ make : Nat → Nat → FullBeam.Instr,
      (∀ y p, make y p = make slot target → y = slot ∧ p = target) →
      (Frontend.register a >>= fun y => ctx.jumpTarget (.Label l) >>= fun p => some (make y p)) =
        some (make slot target) →
      Frontend.register a = some slot ∧ ctx.pc l.val = some target := by
    intro make injective run
    obtain ⟨y, slotAt, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨p, targetAt, same⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl, rfl⟩ := injective y p (Option.some.inj same)
    refine ⟨slotAt, ?_⟩
    have found : (if l.val = 0 then none else ctx.pc l.val) = some p := targetAt
    split at found
    · cases found
    · exact found
  subst opcode
  cases isCatch with
  | false => exact decode .tryEnter (fun _ _ same => by cases same; exact ⟨rfl, rfl⟩) single
  | true => exact decode .catchEnter (fun _ _ same => by cases same; exact ⟨rfl, rfl⟩) single

/-! ## The sites -/

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}

/-- **`catch` and `try`.** -/
theorem enter_site {isCatch : Bool} {slot target : Nat}
    (p : PlacedAt runtime core real lifted folded entry s t (if isCatch then 62 else 104)
      (.reference (handlerEnterInstruction isCatch slot target))) :
    LiftExecOutcome.ExecOutcome runtime folded lifted core s t := by
  have listed : p.ins.opcode.val = 62 ∨ p.ins.opcode.val = 104 := by
    rw [p.opcode]; cases isCatch
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨a, r, l, args, isY⟩ := enter_operands real p.inModule p.inCode listed
  obtain ⟨more, low, none⟩ := float_lowered p.lowered
  obtain ⟨rfl, single⟩ := single_of_lowered (by omega) low
  have offset := p.next none
  rw [args] at single
  obtain ⟨register, targetAt⟩ := enter_decoded p.opcode single
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have opcode : p.ins.opcode = if isCatch then 62#u16 else 104#u16 := by
    apply UScalar.eq_of_val_eq
    rw [p.opcode]
    cases isCatch <;> rfl
  refine .steps ⟨some 0, .placed p.site (.handlerEnter p.fetched ?_)⟩ ⟨_, _, handler_enter_result p.fetched⟩
  refine LiftHandlerPush.FramePlacement.enter_handler p.site p.found opcode dispatch p.stopAt p.within offset
    p.uncaught ?_ ?_
  · intro operand y operandAt number
    rw [args] at operandAt
    obtain rfl := Option.some.inj operandAt
    exact isY.slot register number
  · intro operand label operandAt labelRun
    rw [args] at operandAt
    obtain rfl := Option.some.inj operandAt
    obtain rfl := Result.ok_injective (show ok l = ok label from labelRun)
    exact targetAt

/-- **`catch_end` and `try_end` with nothing caught.** The step is the source's own (a safe run is not stuck there). -/
theorem end_site {isCatch : Bool} {slot : Nat}
    (p : PlacedAt runtime core real lifted folded entry s t (if isCatch then 63 else 105)
      (.reference (handlerEndInstruction isCatch slot))) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have other : p.ins.opcode.val ≠ 24 ∧ p.ins.opcode.val ≠ 182 := by
    rw [p.opcode]; cases isCatch <;> decide
  obtain ⟨more, low, none⟩ := float_lowered p.lowered
  obtain ⟨rfl, -⟩ := single_of_lowered other low
  have offset := p.next none
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have opcode : p.ins.opcode = if isCatch then 63#u16 else 105#u16 := by
    apply UScalar.eq_of_val_eq
    rw [p.opcode]
    cases isCatch <;> rfl
  exact ⟨_, .placed p.site (.handlerEnd p.found opcode dispatch p.fetched p.uncaught p.stopAt p.within offset)⟩

end BeamcProofs.Top.LiftHandlerSites
